module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Fin
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

/-!
# Discrete Vector Fields, Gradient Paths, and Acyclicity Criteria

Combinatorial foundations of discrete Morse theory on abstract simplicial precomplexes
`PreAbstractSimplicialComplex ι`: augmented face membership `MemAug` (adjoining `∅` as the unique
`(-1)`-simplex), discrete vector fields `DiscreteVectorField`, critical simplices `IsCritical`,
unaugmented restriction `restrictNonempty`, `V`-paths `VPath`, gradient (acyclic) discrete vector
fields `IsGradient`, the first-exit and first-return acyclicity criteria, and concrete gradient and
non-gradient witnesses on the boundary of a `2`-simplex.

## Main declarations

- `PreAbstractSimplicialComplex.MemAug`: augmented membership `σ = ∅ ∨ σ ∈ K`.
- `PreAbstractSimplicialComplex.DiscreteVectorField`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.ofPairs`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.ofCovBy`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.covBy_of_mem`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.disjoint_pairs`: discrete vector fields
  (partial matchings of codimension-one face pairs in `K ∪ {∅}` with disjoint pair endpoints).
- `PreAbstractSimplicialComplex.DiscreteVectorField.IsTail`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.IsHead`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.IsPaired`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.IsCritical`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.isCritical_iff_forall_ne`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.isCritical_iff_forall_mem`.
- `PreAbstractSimplicialComplex.DiscreteVectorField.restrictNonempty`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.empty`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.restrict`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.sdiffSingleton`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.isCritical_restrictNonempty_iff`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.isGradient_restrictNonempty_iff`.
- `PreAbstractSimplicialComplex.DiscreteVectorField.VPath`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.VPath.IsClosed`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.IsGradient`.
- `PreAbstractSimplicialComplex.DiscreteVectorField.VPath.two_le_of_isClosed`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.VPath.notMem_alpha_last_castSucc_of_isClosed`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.VPath.exists_least_notMem_of_isClosed`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.VPath.notMem_alpha_two_of_isClosed`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.VPath.exists_least_mem_of_isClosed`.
- `PreAbstractSimplicialComplex.DiscreteVectorField.isGradient_of_first_exit`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.isGradient_of_first_return`.
- `PreAbstractSimplicialComplex.triangleBoundary`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.triangleGradient`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.isGradient_triangleGradient`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.isCritical_triangleGradient_iff`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.triangleCyclic`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.not_isGradient_triangleCyclic`.

## References

* Anupam Mondal, Pritam Chandra Pramanik, *A note on an application of discrete Morse theoretic
  techniques on the complex of disconnected graphs*, arXiv:2305.08086 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### 1. Augmented membership -/

section MemAug

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {σ τ : Finset ι}

/-- Augmented face membership for a simplicial precomplex `K`: `σ` is either the empty
`(-1)`-simplex `∅` or a nonempty face of `K`. -/
def MemAug (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Prop :=
  σ = ∅ ∨ σ ∈ K

/-- Definitional characterization of `K.MemAug σ`. -/
@[simp, grind =]
theorem memAug_iff : K.MemAug σ ↔ σ = ∅ ∨ σ ∈ K := Iff.rfl

/-- The empty simplex belongs to the augmented face collection of every precomplex. -/
theorem memAug_empty : K.MemAug ∅ := Or.inl rfl

/-- Every face of `K` belongs to the augmented face collection of `K`. -/
theorem memAug_of_mem (hσ : σ ∈ K) : K.MemAug σ := Or.inr hσ

/-- Every nonempty element of the augmented face collection of `K` is a face of `K`. -/
theorem mem_of_memAug_of_nonempty (hσ : K.MemAug σ) (hne : σ.Nonempty) : σ ∈ K :=
  hσ.resolve_left hne.ne_empty

/-- A finite set of positive cardinality in `K.MemAug` is a face of `K`. -/
theorem mem_of_memAug_of_card_pos (hσ : K.MemAug σ) (hcard : 0 < σ.card) : σ ∈ K :=
  mem_of_memAug_of_nonempty hσ (Finset.card_pos.mp hcard)

/-- Augmented face membership is downward closed under inclusion. -/
theorem memAug_of_subset (hσ : K.MemAug σ) (hτσ : τ ⊆ σ) : K.MemAug τ := by
  by_cases hτ : τ.Nonempty
  · exact Or.inr ((K.isRelLowerSet_faces (mem_of_memAug_of_nonempty hσ (hτ.mono hτσ))).2 hτσ hτ)
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hτ)

/-- Augmented membership is monotone in the precomplex. -/
theorem memAug_mono {L : PreAbstractSimplicialComplex ι} (hKL : K ≤ L) (hσ : K.MemAug σ) :
    L.MemAug σ :=
  hσ.imp_right fun h ↦ hKL h

end MemAug

/-! ### 2. Discrete vector fields, tails, heads, and critical simplices -/

section DiscreteVectorField

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- A discrete vector field on a simplicial precomplex `K` is a set of codimension-one face pairs
`(α, β)` in `K ∪ {∅}` such that every simplex appears in at most one pair (either as tail or head,
never both and never twice). -/
@[ext]
structure DiscreteVectorField (K : PreAbstractSimplicialComplex ι) where
  /-- The underlying set of directed pairs `(α, β)` of the discrete vector field. -/
  pairs : Set (Finset ι × Finset ι)
  /-- Every tail lies in the augmented face collection `K ∪ {∅}`. -/
  fst_memAug : ∀ ⦃α β⦄, (α, β) ∈ pairs → K.MemAug α
  /-- Every head lies in the augmented face collection `K ∪ {∅}`. -/
  snd_memAug : ∀ ⦃α β⦄, (α, β) ∈ pairs → K.MemAug β
  /-- Every pair satisfies `α ⊂ β`. -/
  ssubset_of_mem : ∀ ⦃α β⦄, (α, β) ∈ pairs → α ⊂ β
  /-- Every pair has codimension one: `β.card = α.card + 1`. -/
  card_eq_succ : ∀ ⦃α β⦄, (α, β) ∈ pairs → β.card = α.card + 1
  /-- Every simplex appears in at most one pair of the discrete vector field. -/
  unique_mem : ∀ ⦃α₁ β₁ α₂ β₂⦄, (α₁, β₁) ∈ pairs → (α₂, β₂) ∈ pairs →
    (α₁ = α₂ ∨ α₁ = β₂ ∨ β₁ = α₂ ∨ β₁ = β₂) → α₁ = α₂ ∧ β₁ = β₂

namespace DiscreteVectorField

/-- Membership of a pair `(α, β)` in a discrete vector field `V` is membership in `V.pairs`. -/
instance instMembership : Membership (Finset ι × Finset ι) (DiscreteVectorField K) where
  mem V p := p ∈ V.pairs

/-- Definitional characterization of membership in a discrete vector field. -/
theorem mem_def {V : DiscreteVectorField K} {p : Finset ι × Finset ι} :
    p ∈ V ↔ p ∈ V.pairs := Iff.rfl

/-- Extensionality for discrete vector fields in terms of pair membership. -/
theorem ext_mem {V W : DiscreteVectorField K} (h : ∀ p, p ∈ V ↔ p ∈ W) : V = W :=
  DiscreteVectorField.ext (Set.ext h)

/-- Every head of a pair in `V` is nonempty. -/
theorem snd_nonempty {V : DiscreteVectorField K} {α β : Finset ι} (h : (α, β) ∈ V) :
    β.Nonempty :=
  Finset.card_pos.mp (by rw [V.card_eq_succ h]; omega)

/-- Every head of a pair in `V` is a (nonempty) face of `K`. -/
theorem snd_mem {V : DiscreteVectorField K} {α β : Finset ι} (h : (α, β) ∈ V) : β ∈ K :=
  mem_of_memAug_of_nonempty (V.snd_memAug h) (snd_nonempty h)

/-- Every nonempty tail of a pair in `V` is a face of `K`. -/
theorem fst_mem_of_nonempty {V : DiscreteVectorField K} {α β : Finset ι}
    (h : (α, β) ∈ V) (hα : α.Nonempty) : α ∈ K :=
  mem_of_memAug_of_nonempty (V.fst_memAug h) hα

/-- Two pairs in `V` with the same tail have the same head. -/
theorem snd_unique {V : DiscreteVectorField K} {α β₁ β₂ : Finset ι}
    (h₁ : (α, β₁) ∈ V) (h₂ : (α, β₂) ∈ V) : β₁ = β₂ :=
  (V.unique_mem h₁ h₂ (Or.inl rfl)).2

/-- Two pairs in `V` with the same head have the same tail. -/
theorem fst_unique {V : DiscreteVectorField K} {α₁ α₂ β : Finset ι}
    (h₁ : (α₁, β) ∈ V) (h₂ : (α₂, β) ∈ V) : α₁ = α₂ :=
  (V.unique_mem h₁ h₂ (Or.inr (Or.inr (Or.inr rfl)))).1

/-- No simplex can occur simultaneously as the tail of one pair and the head of another in `V`. -/
theorem fst_ne_snd_of_mem {V : DiscreteVectorField K} {α₁ β₁ α₂ β₂ : Finset ι}
    (h₁ : (α₁, β₁) ∈ V) (h₂ : (α₂, β₂) ∈ V) : α₁ ≠ β₂ := by
  intro heq
  obtain ⟨rfl, rfl⟩ := V.unique_mem h₁ h₂ (Or.inr (Or.inl heq))
  exact (V.ssubset_of_mem h₁).ne heq

/-- The two components of every pair in `V` are distinct. -/
theorem ne_of_mem {V : DiscreteVectorField K} {α β : Finset ι} (h : (α, β) ∈ V) : α ≠ β :=
  (V.ssubset_of_mem h).ne

/-- Every pair `(α, β)` in `V` is a covering relation `α ⋖ β` in the face poset. -/
theorem covBy_of_mem {V : DiscreteVectorField K} {α β : Finset ι} (h : (α, β) ∈ V) :
    α ⋖ β := by
  refine ⟨V.ssubset_of_mem h, fun c hac hcb ↦ ?_⟩
  have h1 := Finset.card_lt_card hac
  have h2 := Finset.card_lt_card hcb
  have h3 := V.card_eq_succ h
  omega

/-- Distinct pairs in `V` share no simplex in any position. -/
theorem disjoint_pairs {V : DiscreteVectorField K} {α₁ β₁ α₂ β₂ : Finset ι}
    (h₁ : (α₁, β₁) ∈ V) (h₂ : (α₂, β₂) ∈ V) (hne : (α₁, β₁) ≠ (α₂, β₂)) :
    α₁ ≠ α₂ ∧ α₁ ≠ β₂ ∧ β₁ ≠ α₂ ∧ β₁ ≠ β₂ :=
  ⟨fun h ↦ hne (Prod.ext_iff.mpr (V.unique_mem h₁ h₂ (Or.inl h))),
   fun h ↦ hne (Prod.ext_iff.mpr (V.unique_mem h₁ h₂ (Or.inr (Or.inl h)))),
   fun h ↦ hne (Prod.ext_iff.mpr (V.unique_mem h₁ h₂ (Or.inr (Or.inr (Or.inl h))))),
   fun h ↦ hne (Prod.ext_iff.mpr (V.unique_mem h₁ h₂ (Or.inr (Or.inr (Or.inr h)))))⟩

/-- Construct a `DiscreteVectorField` on `K` from a set of codimension-one pairs in `K ∪ {∅}`
satisfying endpoint disjointness. -/
@[expose] def ofPairs (pairs : Set (Finset ι × Finset ι))
    (mem : ∀ p ∈ pairs, p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1)
    (uniq : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs,
      (p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 ∨ p₁.2 = p₂.1 ∨ p₁.2 = p₂.2) → p₁ = p₂) :
    DiscreteVectorField K where
  pairs := pairs
  fst_memAug _ _ h := memAug_of_subset (memAug_of_mem (mem _ h).1) (mem _ h).2.1
  snd_memAug _ _ h := memAug_of_mem (mem _ h).1
  ssubset_of_mem α β h := Finset.ssubset_iff_subset_ne.mpr
    ⟨(mem (α, β) h).2.1, fun heq ↦ by
      have hc := (mem (α, β) h).2.2; dsimp at hc; rw [heq] at hc; omega⟩
  card_eq_succ _ _ h := (mem _ h).2.2
  unique_mem _ _ _ _ h₁ h₂ h := Prod.ext_iff.mp (uniq _ h₁ _ h₂ h)

/-- Definitional equation for `(DiscreteVectorField.ofPairs ...).pairs`. -/
@[simp]
theorem ofPairs_pairs {pairs : Set (Finset ι × Finset ι)}
    {mem : ∀ p ∈ pairs, p.2 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1}
    {uniq : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs,
      (p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 ∨ p₁.2 = p₂.1 ∨ p₁.2 = p₂.2) → p₁ = p₂} :
    (ofPairs (K := K) pairs mem uniq).pairs = pairs := rfl

/-- Construct a `DiscreteVectorField` on `K` from a set of covering pairs `α ⋖ β` with `β ∈ K`,
`α ∈ K ∪ {∅}`, and pairwise endpoint disjointness. -/
@[expose] def ofCovBy (pairs : Set (Finset ι × Finset ι))
    (upper_mem : ∀ ⦃α β⦄, (α, β) ∈ pairs → β ∈ K)
    (lower_memAug : ∀ ⦃α β⦄, (α, β) ∈ pairs → K.MemAug α)
    (covBy : ∀ ⦃α β⦄, (α, β) ∈ pairs → α ⋖ β)
    (disj : ∀ ⦃α₁ β₁ α₂ β₂⦄, (α₁, β₁) ∈ pairs → (α₂, β₂) ∈ pairs →
      (α₁, β₁) ≠ (α₂, β₂) → α₁ ≠ α₂ ∧ α₁ ≠ β₂ ∧ β₁ ≠ α₂ ∧ β₁ ≠ β₂) :
    DiscreteVectorField K where
  pairs := pairs
  fst_memAug _ _ h := lower_memAug h
  snd_memAug _ _ h := memAug_of_mem (upper_mem h)
  ssubset_of_mem _ _ h := (covBy h).lt
  card_eq_succ α β h := by
    classical
    have hlt := (covBy h).lt
    obtain ⟨x, hxβ, hxα⟩ := Finset.exists_of_ssubset hlt
    have heq : insert x α = β := by
      by_contra hne
      exact (covBy h).2 (Finset.ssubset_insert hxα)
        (lt_of_le_of_ne (Finset.insert_subset_iff.mpr ⟨hxβ, hlt.subset⟩) hne)
    rw [← heq, Finset.card_insert_of_notMem hxα]
  unique_mem α₁ β₁ α₂ β₂ h₁ h₂ hor := by
    by_contra hne
    have hne' : (α₁, β₁) ≠ (α₂, β₂) := fun heq ↦ hne (Prod.ext_iff.mp heq)
    have hdis := disj h₁ h₂ hne'
    rcases hor with h | h | h | h
    · exact hdis.1 h
    · exact hdis.2.1 h
    · exact hdis.2.2.1 h
    · exact hdis.2.2.2 h

/-- Definitional equation for `(DiscreteVectorField.ofCovBy ...).pairs`. -/
@[simp]
theorem ofCovBy_pairs {pairs : Set (Finset ι × Finset ι)}
    {upper_mem : ∀ ⦃α β⦄, (α, β) ∈ pairs → β ∈ K}
    {lower_memAug : ∀ ⦃α β⦄, (α, β) ∈ pairs → K.MemAug α}
    {covBy : ∀ ⦃α β⦄, (α, β) ∈ pairs → α ⋖ β}
    {disj : ∀ ⦃α₁ β₁ α₂ β₂⦄, (α₁, β₁) ∈ pairs → (α₂, β₂) ∈ pairs →
      (α₁, β₁) ≠ (α₂, β₂) → α₁ ≠ α₂ ∧ α₁ ≠ β₂ ∧ β₁ ≠ α₂ ∧ β₁ ≠ β₂} :
    (ofCovBy (K := K) pairs upper_mem lower_memAug covBy disj).pairs = pairs := rfl

/-- A simplex `σ` is a tail of `V` if `(σ, β) ∈ V` for some `β`. -/
def IsTail (V : DiscreteVectorField K) (σ : Finset ι) : Prop :=
  ∃ β, (σ, β) ∈ V

/-- Definitional characterization of `V.IsTail σ`. -/
@[grind =]
theorem isTail_def {V : DiscreteVectorField K} {σ : Finset ι} :
    V.IsTail σ ↔ ∃ β, (σ, β) ∈ V := Iff.rfl

/-- A simplex `σ` is a head of `V` if `(α, σ) ∈ V` for some `α`. -/
def IsHead (V : DiscreteVectorField K) (σ : Finset ι) : Prop :=
  ∃ α, (α, σ) ∈ V

/-- Definitional characterization of `V.IsHead σ`. -/
@[grind =]
theorem isHead_def {V : DiscreteVectorField K} {σ : Finset ι} :
    V.IsHead σ ↔ ∃ α, (α, σ) ∈ V := Iff.rfl

/-- A simplex `σ` is paired in `V` if it is either a tail or a head of some pair in `V`. -/
def IsPaired (V : DiscreteVectorField K) (σ : Finset ι) : Prop :=
  V.IsTail σ ∨ V.IsHead σ

/-- Definitional characterization of `V.IsPaired σ`. -/
@[grind =]
theorem isPaired_def {V : DiscreteVectorField K} {σ : Finset ι} :
    V.IsPaired σ ↔ V.IsTail σ ∨ V.IsHead σ := Iff.rfl

/-- A tail of `V` is never a head of `V`. -/
theorem not_isHead_of_isTail {V : DiscreteVectorField K} {σ : Finset ι}
    (h : V.IsTail σ) : ¬ V.IsHead σ := by
  rintro ⟨α, hα⟩
  obtain ⟨β, hβ⟩ := h
  exact fst_ne_snd_of_mem hβ hα rfl

/-- A head of `V` is never a tail of `V`. -/
theorem not_isTail_of_isHead {V : DiscreteVectorField K} {σ : Finset ι}
    (h : V.IsHead σ) : ¬ V.IsTail σ :=
  fun ht ↦ not_isHead_of_isTail ht h

/-- A nonempty simplex `σ ∈ K` is critical for `V` if it is either unpaired in `V`, or a
`0`-simplex paired with the empty `(-1)`-simplex `(∅, σ) ∈ V`. -/
def IsCritical (V : DiscreteVectorField K) (σ : Finset ι) : Prop :=
  σ ∈ K ∧ (¬ V.IsPaired σ ∨ (σ.card = 1 ∧ (∅, σ) ∈ V))

/-- Definitional characterization of `V.IsCritical σ`. -/
@[grind =]
theorem isCritical_def {V : DiscreteVectorField K} {σ : Finset ι} :
    V.IsCritical σ ↔ σ ∈ K ∧ (¬ V.IsPaired σ ∨ (σ.card = 1 ∧ (∅, σ) ∈ V)) := Iff.rfl

/-- Every critical simplex of `V` is a face of `K`. -/
theorem mem_of_isCritical {V : DiscreteVectorField K} {σ : Finset ι}
    (h : V.IsCritical σ) : σ ∈ K := h.1

/-- An unpaired face of `K` is critical. -/
theorem isCritical_of_not_isPaired {V : DiscreteVectorField K} {σ : Finset ι}
    (hσ : σ ∈ K) (h : ¬ V.IsPaired σ) : V.IsCritical σ :=
  ⟨hσ, Or.inl h⟩

/-- A `0`-simplex paired with `∅` is critical. -/
theorem isCritical_of_empty_mem {V : DiscreteVectorField K} {σ : Finset ι}
    (h : (∅, σ) ∈ V) : V.IsCritical σ :=
  ⟨snd_mem h, Or.inr ⟨by rw [V.card_eq_succ h]; simp, h⟩⟩

/-- Characterization of `V.IsCritical σ` via explicit quantification over pairs `(α, β) ∈ V`. -/
theorem isCritical_iff_forall_ne {V : DiscreteVectorField K} {σ : Finset ι} :
    V.IsCritical σ ↔ σ ∈ K ∧ ((∀ α β, (α, β) ∈ V → σ ≠ α ∧ σ ≠ β) ∨ (∅, σ) ∈ V) := by
  rw [isCritical_def]
  refine and_congr_right fun _ ↦ ?_
  have hpair : ¬ V.IsPaired σ ↔ ∀ α β, (α, β) ∈ V → σ ≠ α ∧ σ ≠ β := by
    simp only [isPaired_def, isTail_def, isHead_def, not_or, not_exists]
    exact ⟨fun ⟨h1, h2⟩ α β h ↦ ⟨fun heq ↦ h1 β (heq ▸ h), fun heq ↦ h2 α (heq ▸ h)⟩,
      fun h ↦ ⟨fun β hmem ↦ (h σ β hmem).1 rfl, fun α hmem ↦ (h α σ hmem).2 rfl⟩⟩
  rw [hpair]
  refine ⟨fun h ↦ h.imp_right And.right, fun h ↦ h.imp_right fun h0 ↦ ?_⟩
  exact ⟨by simpa using V.card_eq_succ h0, h0⟩

/-- Characterization of `V.IsCritical σ` via non-pairing with any face `τ ∈ K`. -/
theorem isCritical_iff_forall_mem {V : DiscreteVectorField K} {σ : Finset ι} :
    V.IsCritical σ ↔ σ ∈ K ∧ ∀ τ ∈ K, (σ, τ) ∉ V ∧ (τ, σ) ∉ V := by
  rw [isCritical_iff_forall_ne]
  refine and_congr_right fun _ ↦ ⟨fun h τ hτ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hnone | hempty
    · exact ⟨fun hστ ↦ (hnone σ τ hστ).1 rfl, fun hτσ ↦ (hnone τ σ hτσ).2 rfl⟩
    · refine ⟨fun hστ ↦ fst_ne_snd_of_mem hστ hempty rfl, fun hτσ ↦ ?_⟩
      have hτ0 : τ = ∅ := fst_unique hτσ hempty
      exact (K.isRelLowerSet_faces hτ).1.ne_empty hτ0
  · by_cases hempty : (∅, σ) ∈ V
    · exact Or.inr hempty
    · refine Or.inl fun α β hmem ↦ ⟨?_, ?_⟩
      · rintro rfl
        exact (h β (snd_mem hmem)).1 hmem
      · rintro rfl
        rcases V.fst_memAug hmem with (rfl : α = ∅) | (hαK : α ∈ K)
        · exact hempty hmem
        · exact (h α hαK).2 hmem

/-- Every pair `(α, β) ∈ V` has a unique vertex `x ∉ α` such that `β = insert x α`. -/
theorem exists_unique_insert_of_mem [DecidableEq ι] {V : DiscreteVectorField K}
    {α β : Finset ι} (h : (α, β) ∈ V) :
    ∃! x : ι, x ∉ α ∧ β = insert x α := by
  have hss := V.ssubset_of_mem h
  have hcard := V.card_eq_succ h
  have hsdiff_card : (β \ α).card = 1 := by
    rw [Finset.card_sdiff_of_subset hss.subset, hcard]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff_card
  have hx_mem : x ∈ β \ α := by rw [hx]; exact Finset.mem_singleton_self x
  have hx_β : x ∈ β := (Finset.mem_sdiff.mp hx_mem).1
  have hx_α : x ∉ α := (Finset.mem_sdiff.mp hx_mem).2
  have hβ_eq : β = insert x α := by
    ext z
    simp only [Finset.mem_insert]
    constructor
    · intro hz
      by_cases hzα : z ∈ α
      · exact Or.inr hzα
      · left
        have hz_sdiff : z ∈ β \ α := Finset.mem_sdiff.mpr ⟨hz, hzα⟩
        rw [hx, Finset.mem_singleton] at hz_sdiff
        exact hz_sdiff
    · rintro (rfl | hzα)
      · exact hx_β
      · exact hss.subset hzα
  refine ⟨x, ⟨hx_α, hβ_eq⟩, ?_⟩
  rintro y ⟨hy_α, hy_eq⟩
  have hy_mem : y ∈ β \ α := Finset.mem_sdiff.mpr ⟨by rw [hy_eq]; exact Finset.mem_insert_self y α,
    hy_α⟩
  rw [hx, Finset.mem_singleton] at hy_mem
  exact hy_mem

/-- The unaugmented restriction of `V`, obtained by removing any pair whose tail is `∅`. -/
def restrictNonempty (V : DiscreteVectorField K) : DiscreteVectorField K where
  pairs := {p ∈ V.pairs | p.1.Nonempty}
  fst_memAug _ _ h := V.fst_memAug h.1
  snd_memAug _ _ h := V.snd_memAug h.1
  ssubset_of_mem _ _ h := V.ssubset_of_mem h.1
  card_eq_succ _ _ h := V.card_eq_succ h.1
  unique_mem _ _ _ _ h₁ h₂ h := V.unique_mem h₁.1 h₂.1 h

/-- Membership characterization for `V.restrictNonempty`. -/
@[simp, grind =]
theorem mem_restrictNonempty_iff {V : DiscreteVectorField K} {α β : Finset ι} :
    (α, β) ∈ V.restrictNonempty ↔ (α, β) ∈ V ∧ α.Nonempty := Iff.rfl

/-- Every tail in `V.restrictNonempty` is a face of `K`. -/
theorem fst_mem_of_mem_restrictNonempty {V : DiscreteVectorField K} {α β : Finset ι}
    (h : (α, β) ∈ V.restrictNonempty) : α ∈ K :=
  fst_mem_of_nonempty h.1 h.2

/-- A simplex is a tail in `V.restrictNonempty` iff it is nonempty and a tail in `V`. -/
@[simp]
theorem isTail_restrictNonempty_iff {V : DiscreteVectorField K} {σ : Finset ι} :
    V.restrictNonempty.IsTail σ ↔ V.IsTail σ ∧ σ.Nonempty := by
  simp only [isTail_def, mem_restrictNonempty_iff]
  exact ⟨fun ⟨β, hβ, hne⟩ ↦ ⟨⟨β, hβ⟩, hne⟩, fun ⟨⟨β, hβ⟩, hne⟩ ↦ ⟨β, hβ, hne⟩⟩

/-- Removing any pair `(∅, β)` preserves the exact set of critical simplices in `K`. -/
@[simp]
theorem isCritical_restrictNonempty_iff {V : DiscreteVectorField K} {σ : Finset ι} :
    V.restrictNonempty.IsCritical σ ↔ V.IsCritical σ := by
  simp only [isCritical_def, isPaired_def, isTail_def, isHead_def, mem_restrictNonempty_iff]
  refine and_congr_right fun hσ ↦ ?_
  have hσ_ne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  constructor
  · rintro (hnot | ⟨_, _, hne⟩)
    · by_cases h0 : (∅, σ) ∈ V
      · exact Or.inr ⟨by rw [V.card_eq_succ h0]; simp, h0⟩
      · left
        rintro (⟨β, hβ⟩ | ⟨α, hα⟩)
        · exact hnot (Or.inl ⟨β, hβ, hσ_ne⟩)
        · by_cases hα_ne : α.Nonempty
          · exact hnot (Or.inr ⟨α, hα, hα_ne⟩)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hα_ne] at hα
            exact h0 hα
    · exact absurd hne Finset.not_nonempty_empty
  · rintro (hnot | ⟨_, h0⟩)
    · left
      rintro (⟨β, hβ, _⟩ | ⟨α, hα, _⟩)
      · exact hnot (Or.inl ⟨β, hβ⟩)
      · exact hnot (Or.inr ⟨α, hα⟩)
    · left
      rintro (⟨β, hβ, _⟩ | ⟨α, hα, hα_ne⟩)
      · exact fst_ne_snd_of_mem hβ h0 rfl
      · have hα_eq : α = ∅ := fst_unique hα h0
        exact hα_ne.ne_empty hα_eq

/-- The empty discrete vector field on `K`, having no pairs. -/
@[expose] def empty (K : PreAbstractSimplicialComplex ι) : DiscreteVectorField K where
  pairs := ∅
  fst_memAug _ _ h := h.elim
  snd_memAug _ _ h := h.elim
  ssubset_of_mem _ _ h := h.elim
  card_eq_succ _ _ h := h.elim
  unique_mem _ _ _ _ h := h.elim

/-- No pair belongs to `DiscreteVectorField.empty K`. -/
@[simp]
theorem notMem_empty (K : PreAbstractSimplicialComplex ι) (p : Finset ι × Finset ι) :
    p ∉ DiscreteVectorField.empty K := id

/-- In the empty discrete vector field, no simplex is a tail. -/
@[simp]
theorem not_isTail_empty (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    ¬ (DiscreteVectorField.empty K).IsTail σ :=
  fun ⟨_, h⟩ ↦ h

/-- In the empty discrete vector field, no simplex is a head. -/
@[simp]
theorem not_isHead_empty (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    ¬ (DiscreteVectorField.empty K).IsHead σ :=
  fun ⟨_, h⟩ ↦ h

/-- In the empty discrete vector field, no simplex is paired. -/
@[simp]
theorem not_isPaired_empty (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    ¬ (DiscreteVectorField.empty K).IsPaired σ :=
  fun h ↦ h.elim (not_isTail_empty K σ) (not_isHead_empty K σ)

/-- Every face of `K` is critical for the empty discrete vector field. -/
@[simp]
theorem isCritical_empty_iff (K : PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    (DiscreteVectorField.empty K).IsCritical σ ↔ σ ∈ K := by
  simp only [isCritical_def, not_isPaired_empty, not_false_eq_true, true_or, and_true]

/-- Bottom element of `DiscreteVectorField K` is `DiscreteVectorField.empty K`. -/
instance : Bot (DiscreteVectorField K) := ⟨DiscreteVectorField.empty K⟩

/-- Definitional equality `(⊥ : DiscreteVectorField K) = DiscreteVectorField.empty K`. -/
@[grind =]
theorem bot_eq_empty (K : PreAbstractSimplicialComplex ι) :
    (⊥ : DiscreteVectorField K) = DiscreteVectorField.empty K := rfl

/-- The bottom discrete vector field has no pairs. -/
@[simp, grind =]
theorem bot_pairs (K : PreAbstractSimplicialComplex ι) :
    (⊥ : DiscreteVectorField K).pairs = ∅ := rfl

/-- Sub-field order on discrete vector fields: `W ≤ V` iff `W.pairs ⊆ V.pairs`. -/
instance : LE (DiscreteVectorField K) where
  le W V := W.pairs ⊆ V.pairs

/-- Partial order on discrete vector fields via inclusion of `pairs`. -/
instance : PartialOrder (DiscreteVectorField K) :=
  PartialOrder.lift (fun V ↦ V.pairs) (fun _ _ h ↦ DiscreteVectorField.ext h)

/-- Definitional characterization of `W ≤ V` on discrete vector fields. -/
@[simp, grind =]
theorem le_iff {W V : DiscreteVectorField K} : W ≤ V ↔ W.pairs ⊆ V.pairs := Iff.rfl

/-- Restrict a discrete vector field on `K` to any precomplex `L` by keeping pairs whose head
simplex lies in `L`. -/
@[expose] def restrict (V : DiscreteVectorField K) (L : PreAbstractSimplicialComplex ι) :
    DiscreteVectorField L where
  pairs := {p ∈ V.pairs | p.2 ∈ L}
  fst_memAug _ _ h := memAug_of_subset (memAug_of_mem h.2) (V.ssubset_of_mem h.1).subset
  snd_memAug _ _ h := memAug_of_mem h.2
  ssubset_of_mem _ _ h := V.ssubset_of_mem h.1
  card_eq_succ _ _ h := V.card_eq_succ h.1
  unique_mem _ _ _ _ h₁ h₂ hor := V.unique_mem h₁.1 h₂.1 hor

/-- Membership characterization for `V.restrict L`. -/
@[simp, grind =]
theorem mem_restrict_iff {V : DiscreteVectorField K} {L : PreAbstractSimplicialComplex ι}
    {p : Finset ι × Finset ι} :
    p ∈ (V.restrict L).pairs ↔ p ∈ V.pairs ∧ p.2 ∈ L := Iff.rfl

/-- Remove a single pair `(α, β)` from a discrete vector field. -/
@[expose] def sdiffSingleton (V : DiscreteVectorField K) (α β : Finset ι) :
    DiscreteVectorField K where
  pairs := V.pairs \ {(α, β)}
  fst_memAug _ _ h := V.fst_memAug h.1
  snd_memAug _ _ h := V.snd_memAug h.1
  ssubset_of_mem _ _ h := V.ssubset_of_mem h.1
  card_eq_succ _ _ h := V.card_eq_succ h.1
  unique_mem _ _ _ _ h₁ h₂ hor := V.unique_mem h₁.1 h₂.1 hor

/-- Membership characterization for `V.sdiffSingleton α β`. -/
@[simp, grind =]
theorem mem_sdiffSingleton_iff {V : DiscreteVectorField K} {α β : Finset ι}
    {p : Finset ι × Finset ι} :
    p ∈ (V.sdiffSingleton α β).pairs ↔ p ∈ V.pairs ∧ p ≠ (α, β) := Iff.rfl

/-- Removing a pair yields a smaller discrete vector field. -/
theorem sdiffSingleton_le (V : DiscreteVectorField K) (α β : Finset ι) :
    V.sdiffSingleton α β ≤ V := Set.sdiff_subset

/-! ### 3. `V`-paths and gradient discrete vector fields -/

/-- A `V`-path of length `k + 1` in a discrete vector field `V` on `K`: a sequence
`α_0, β_0, α_1, β_1, ..., α_k, β_k, α_{k+1}` where `(α_i, β_i) ∈ V` and each `α_{i+1}` is a proper
face of `β_i` of the same cardinality as `α_i` with `α_{i+1} ≠ α_i`. -/
@[ext]
structure VPath (V : DiscreteVectorField K) (k : ℕ) where
  /-- The sequence of `p`-simplices `α_0, ..., α_{k+1}` along the path. -/
  alpha : Fin (k + 2) → Finset ι
  /-- The sequence of `(p + 1)`-simplices `β_0, ..., β_k` paired with `α_0, ..., α_k`. -/
  beta : Fin (k + 1) → Finset ι
  /-- Each step `(α_i, β_i)` is a pair of `V`. -/
  paired : ∀ i : Fin (k + 1), (alpha i.castSucc, beta i) ∈ V
  /-- Each successor `α_{i+1}` is a proper face of `β_i`. -/
  next_ssubset : ∀ i : Fin (k + 1), alpha i.succ ⊂ beta i
  /-- Each successor `α_{i+1}` has the same cardinality as `α_i`. -/
  next_card : ∀ i : Fin (k + 1), (alpha i.succ).card = (alpha i.castSucc).card
  /-- Each step moves to a distinct simplex `α_{i+1} ≠ α_i`. -/
  next_ne : ∀ i : Fin (k + 1), alpha i.succ ≠ alpha i.castSucc

namespace VPath

variable {V : DiscreteVectorField K} {k : ℕ}

/-- A `V`-path is closed if its terminal simplex equals its initial simplex:
`α_{k+1} = α_0`. -/
def IsClosed (γ : V.VPath k) : Prop :=
  γ.alpha (Fin.last (k + 1)) = γ.alpha 0

/-- Definitional characterization of `γ.IsClosed`. -/
@[simp, grind =]
theorem isClosed_iff (γ : V.VPath k) :
    γ.IsClosed ↔ γ.alpha (Fin.last (k + 1)) = γ.alpha 0 := Iff.rfl

/-- All `α`-simplices along a `V`-path have the same cardinality as `α_0`. -/
theorem card_alpha_eq (γ : V.VPath k) (i : Fin (k + 2)) :
    (γ.alpha i).card = (γ.alpha 0).card := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => rw [γ.next_card j, ih]

/-- All `β`-simplices along a `V`-path have cardinality `(γ.alpha 0).card + 1`. -/
theorem card_beta_eq (γ : V.VPath k) (i : Fin (k + 1)) :
    (γ.beta i).card = (γ.alpha 0).card + 1 := by
  rw [V.card_eq_succ (γ.paired i), γ.card_alpha_eq i.castSucc]

/-- Every `α`-simplex along a `V`-path is nonempty (the empty simplex cannot start a `V`-path
because a `0`-simplex has no proper face of cardinality `0` other than `∅`). -/
theorem alpha_nonempty (γ : V.VPath k) (i : Fin (k + 2)) : (γ.alpha i).Nonempty := by
  by_contra hne
  have hcard0 : (γ.alpha 0).card = 0 := by
    rw [← γ.card_alpha_eq i]
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  have hα0 : γ.alpha 0 = ∅ := Finset.card_eq_zero.mp hcard0
  have hcard1 : (γ.alpha (0 : Fin (k + 1)).succ).card = 0 := by
    rw [γ.card_alpha_eq, hcard0]
  have hα1 : γ.alpha (0 : Fin (k + 1)).succ = ∅ := Finset.card_eq_zero.mp hcard1
  exact γ.next_ne 0 (by rw [hα1, Fin.castSucc_zero, hα0])

/-- Every `α`-simplex along a `V`-path belongs to `K`. -/
theorem alpha_mem (γ : V.VPath k) (i : Fin (k + 2)) : γ.alpha i ∈ K := by
  refine i.lastCases ?_ (fun j ↦ fst_mem_of_nonempty (γ.paired j) (γ.alpha_nonempty j.castSucc))
  have hsub : γ.alpha (Fin.last (k + 1)) ⊆ γ.beta (Fin.last k) := by
    have h := (γ.next_ssubset (Fin.last k)).subset
    simpa [Fin.succ_last] using h
  exact (K.isRelLowerSet_faces (snd_mem (γ.paired (Fin.last k)))).2 hsub
    (γ.alpha_nonempty (Fin.last (k + 1)))

/-- Every `β`-simplex along a `V`-path belongs to `K`. -/
theorem beta_mem (γ : V.VPath k) (i : Fin (k + 1)) : γ.beta i ∈ K :=
  snd_mem (γ.paired i)

/-- At each step `i`, there is a unique vertex `x ∉ α_i` such that `β_i = insert x α_i`. -/
theorem exists_unique_insert_beta [DecidableEq ι] (γ : V.VPath k) (i : Fin (k + 1)) :
    ∃! x : ι, x ∉ γ.alpha i.castSucc ∧ γ.beta i = insert x (γ.alpha i.castSucc) :=
  exists_unique_insert_of_mem (γ.paired i)

/-- At each step `i`, there is a unique vertex `y ∈ α_i` such that `α_{i+1} = (β_i).erase y`. -/
theorem exists_unique_erase_alpha [DecidableEq ι] (γ : V.VPath k) (i : Fin (k + 1)) :
    ∃! y : ι, y ∈ γ.alpha i.castSucc ∧ γ.alpha i.succ = (γ.beta i).erase y := by
  have hss := γ.next_ssubset i
  have hcard_β : (γ.beta i).card = (γ.alpha i.succ).card + 1 := by
    rw [V.card_eq_succ (γ.paired i), γ.next_card i]
  have hsdiff_card : (γ.beta i \ γ.alpha i.succ).card = 1 := by
    rw [Finset.card_sdiff_of_subset hss.subset, hcard_β]
    omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiff_card
  have hy_sdiff : y ∈ γ.beta i \ γ.alpha i.succ := by
    rw [hy]; exact Finset.mem_singleton_self y
  have hy_β : y ∈ γ.beta i := (Finset.mem_sdiff.mp hy_sdiff).1
  have hy_not_succ : y ∉ γ.alpha i.succ := (Finset.mem_sdiff.mp hy_sdiff).2
  have hα_eq : γ.alpha i.succ = (γ.beta i).erase y := by
    ext z
    simp only [Finset.mem_erase]
    constructor
    · intro hz
      refine ⟨fun hzy ↦ hy_not_succ (hzy ▸ hz), hss.subset hz⟩
    · rintro ⟨hzy, hzβ⟩
      by_contra hz_not
      have hz_sdiff : z ∈ γ.beta i \ γ.alpha i.succ := Finset.mem_sdiff.mpr ⟨hzβ, hz_not⟩
      rw [hy, Finset.mem_singleton] at hz_sdiff
      exact hzy hz_sdiff
  have hy_α : y ∈ γ.alpha i.castSucc := by
    by_contra hy_not_α
    have hsub : γ.alpha i.castSucc ⊆ γ.alpha i.succ := by
      rw [hα_eq]
      intro z hz
      exact Finset.mem_erase.mpr
        ⟨fun hzy ↦ hy_not_α (hzy ▸ hz), (V.ssubset_of_mem (γ.paired i)).subset hz⟩
    have heq : γ.alpha i.castSucc = γ.alpha i.succ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [γ.next_card i])
    exact γ.next_ne i heq.symm
  refine ⟨y, ⟨hy_α, hα_eq⟩, ?_⟩
  rintro w ⟨hw_α, hw_eq⟩
  have hw_β : w ∈ γ.beta i := (V.ssubset_of_mem (γ.paired i)).subset hw_α
  have hw_not_succ : w ∉ γ.alpha i.succ := by rw [hw_eq]; exact Finset.notMem_erase w _
  have hw_sdiff : w ∈ γ.beta i \ γ.alpha i.succ := Finset.mem_sdiff.mpr ⟨hw_β, hw_not_succ⟩
  rw [hy, Finset.mem_singleton] at hw_sdiff
  exact hw_sdiff

/-- Every non-terminal `α`-simplex along a `V`-path is a tail in `V`. -/
theorem isTail_alpha_castSucc (γ : V.VPath k) (i : Fin (k + 1)) :
    V.IsTail (γ.alpha i.castSucc) :=
  ⟨γ.beta i, γ.paired i⟩

/-- No non-terminal `α`-simplex along a `V`-path is a head in `V`. -/
theorem not_isHead_alpha_castSucc (γ : V.VPath k) (i : Fin (k + 1)) :
    ¬ V.IsHead (γ.alpha i.castSucc) :=
  not_isHead_of_isTail (γ.isTail_alpha_castSucc i)

end VPath

/-- A discrete vector field `V` is a gradient vector field (acyclic matching) if it admits no
closed `V`-path. -/
def IsGradient (V : DiscreteVectorField K) : Prop :=
  ∀ (k : ℕ) (γ : V.VPath k), ¬ γ.IsClosed

/-- Definitional characterization of `V.IsGradient`. -/
theorem isGradient_def (V : DiscreteVectorField K) :
    V.IsGradient ↔ ∀ (k : ℕ) (γ : V.VPath k), ¬ γ.IsClosed := Iff.rfl

/-- The empty discrete vector field is a gradient vector field. -/
theorem isGradient_empty (K : PreAbstractSimplicialComplex ι) :
    (DiscreteVectorField.empty K).IsGradient :=
  fun _ γ _ ↦ (γ.paired 0)

/-- Removing any pair `(∅, β)` preserves whether `V` is a gradient vector field. -/
@[simp]
theorem isGradient_restrictNonempty_iff {V : DiscreteVectorField K} :
    V.restrictNonempty.IsGradient ↔ V.IsGradient := by
  constructor
  · intro hgrad k γ hclosed
    let γ' : V.restrictNonempty.VPath k :=
      { alpha := γ.alpha
        beta := γ.beta
        paired := fun i ↦ ⟨γ.paired i, γ.alpha_nonempty i.castSucc⟩
        next_ssubset := γ.next_ssubset
        next_card := γ.next_card
        next_ne := γ.next_ne }
    exact hgrad k γ' hclosed
  · intro hgrad k γ hclosed
    let γ' : V.VPath k :=
      { alpha := γ.alpha
        beta := γ.beta
        paired := fun i ↦ (γ.paired i).1
        next_ssubset := γ.next_ssubset
        next_card := γ.next_card
        next_ne := γ.next_ne }
    exact hgrad k γ' hclosed

/-! ### 4. First-exit and first-return acyclicity criteria -/

namespace VPath

variable {V : DiscreteVectorField K} {k : ℕ}

/-- In a closed `V`-path `γ : V.VPath k` with `β_0 = insert x α_0` (`x ∉ α_0`), the vertex `x`
cannot belong to `α_k`. -/
theorem notMem_alpha_last_castSucc_of_isClosed [DecidableEq ι] (γ : V.VPath k)
    (hclosed : γ.IsClosed) {x : ι}
    (hx : x ∉ γ.alpha 0) (hβ₀ : γ.beta 0 = insert x (γ.alpha 0)) :
    x ∉ γ.alpha ⟨k, by omega⟩ := by
  intro hx_k
  have hsub_x : insert x (γ.alpha 0) ⊆ γ.beta (Fin.last k) := by
    refine Finset.insert_subset ?_ ?_
    · exact (V.ssubset_of_mem (γ.paired (Fin.last k))).subset hx_k
    · have h := (γ.next_ssubset (Fin.last k)).subset
      rw [Fin.succ_last, hclosed] at h
      exact h
  rw [← hβ₀] at hsub_x
  have hβ_eq : γ.beta 0 = γ.beta (Fin.last k) :=
    Finset.eq_of_subset_of_card_le hsub_x (by rw [γ.card_beta_eq 0, γ.card_beta_eq (Fin.last k)])
  have hα_eq : γ.alpha 0 = γ.alpha ⟨k, by omega⟩ := by
    have h1 := γ.paired 0
    have h2 := γ.paired (Fin.last k)
    rw [← hβ_eq] at h2
    exact fst_unique h1 h2
  exact hx (hα_eq ▸ hx_k)

/-- Every closed `V`-path `γ : V.VPath k` has `2 ≤ k` (i.e., at least `3` arrows). -/
theorem two_le_of_isClosed (γ : V.VPath k) (hclosed : γ.IsClosed) : 2 ≤ k := by
  classical
  obtain ⟨x, ⟨hx, hβ₀⟩, _⟩ := γ.exists_unique_insert_beta 0
  obtain ⟨y, ⟨hy, hα₁⟩, _⟩ := γ.exists_unique_erase_alpha 0
  have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
  have hx_α₁ : x ∈ γ.alpha (0 : Fin (k + 1)).succ := by
    rw [hα₁]
    exact Finset.mem_erase.mpr ⟨hxy, by rw [hβ₀]; exact Finset.mem_insert_self x _⟩
  have hx_not_k : x ∉ γ.alpha ⟨k, by omega⟩ :=
    γ.notMem_alpha_last_castSucc_of_isClosed hclosed hx hβ₀
  have hk0 : k ≠ 0 := by
    intro hk
    subst hk
    have h10 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h10, hclosed] at hx_α₁
    exact hx hx_α₁
  have hk1 : k ≠ 1 := by
    intro hk
    subst hk
    exact hx_not_k hx_α₁
  omega

/-- First-exit criterion for closed `V`-paths: if `γ : V.VPath k` is closed with
`β_0 = insert x α_0` (`x ∉ α_0`) and `α_1 = (β_0).erase y` (`y ∈ α_0`), then there is a least
index `i` with `2 ≤ i ≤ k` such that `x ∉ α_i`, and at this index `α_i = (β_{i-1}).erase x`. -/
theorem exists_least_notMem_of_isClosed [DecidableEq ι] (γ : V.VPath k)
    (hclosed : γ.IsClosed) {x y : ι}
    (hx : x ∉ γ.alpha 0) (hβ₀ : γ.beta 0 = insert x (γ.alpha 0))
    (hy : y ∈ γ.alpha 0) (hα₁ : γ.alpha 1 = (γ.beta 0).erase y) :
    ∃ i : Fin (k + 2), 2 ≤ i.val ∧ i.val ≤ k ∧ x ∉ γ.alpha i ∧
      (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < i.val → x ∈ γ.alpha m) ∧
      ∀ hi : 1 ≤ i.val, γ.alpha i = (γ.beta ⟨i.val - 1, by omega⟩).erase x := by
  have hk : 2 ≤ k := γ.two_le_of_isClosed hclosed
  have hx_not_k : x ∉ γ.alpha ⟨k, by omega⟩ :=
    γ.notMem_alpha_last_castSucc_of_isClosed hclosed hx hβ₀
  have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
  have hx_α₁ : x ∈ γ.alpha 1 := by
    rw [hα₁]
    exact Finset.mem_erase.mpr ⟨hxy, by rw [hβ₀]; exact Finset.mem_insert_self x _⟩
  let P : ℕ → Prop := fun n ↦ ∃ hn : 2 ≤ n ∧ n ≤ k, x ∉ γ.alpha ⟨n, by omega⟩
  have hP_ex : ∃ n, P n := ⟨k, ⟨hk, le_rfl⟩, hx_not_k⟩
  let i₀ : ℕ := Nat.find hP_ex
  have hi₀_spec : P i₀ := Nat.find_spec hP_ex
  obtain ⟨⟨hi₀_ge, hi₀_le⟩, hx_not_i₀⟩ := hi₀_spec
  let i : Fin (k + 2) := ⟨i₀, by omega⟩
  have hmin : ∀ m : Fin (k + 2), 1 ≤ m.val → m.val < i.val → x ∈ γ.alpha m := by
    intro m hm1 hmi
    by_cases hm2 : 2 ≤ m.val
    · by_contra hx_not_m
      have hPm : P m.val := ⟨⟨hm2, by omega⟩, hx_not_m⟩
      exact Nat.find_min hP_ex hmi hPm
    · have hm_eq : m = 1 := by
        ext
        change m.val = 1 % (k + 2)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hm_eq]
      exact hx_α₁
  refine ⟨i, hi₀_ge, hi₀_le, hx_not_i₀, hmin, fun hi ↦ ?_⟩
  let prev : Fin (k + 1) := ⟨i.val - 1, by omega⟩
  have hprev_succ : prev.succ = i := by
    ext
    simp only [Fin.val_succ, prev]
    omega
  have hx_prev : x ∈ γ.alpha prev.castSucc :=
    hmin prev.castSucc (by simp only [Fin.val_castSucc, prev, i]; omega)
      (by simp only [Fin.val_castSucc, prev, i]; omega)
  have hx_βprev : x ∈ γ.beta prev := (V.ssubset_of_mem (γ.paired prev)).subset hx_prev
  have hsub : γ.alpha i ⊆ (γ.beta prev).erase x := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨fun hzx ↦ hx_not_i₀ (hzx ▸ hz), ?_⟩
    have hss := (γ.next_ssubset prev).subset
    rw [hprev_succ] at hss
    exact hss hz
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_erase_of_mem hx_βprev, γ.card_beta_eq prev, γ.card_alpha_eq i]
  omega

/-- In a closed `V`-path `γ : V.VPath k` with `y ∈ α_0` and `α_1 = (β_0).erase y`, the vertex `y`
cannot belong to `α_2`. -/
theorem notMem_alpha_two_of_isClosed [DecidableEq ι] (γ : V.VPath k)
    (hclosed : γ.IsClosed) {y : ι}
    (hy : y ∈ γ.alpha 0) (hα₁ : γ.alpha 1 = (γ.beta 0).erase y) :
    y ∉ γ.alpha ⟨2, by have := γ.two_le_of_isClosed hclosed; omega⟩ := by
  have hk : 2 ≤ k := γ.two_le_of_isClosed hclosed
  intro hy_2
  let idx1 : Fin (k + 1) := ⟨1, by omega⟩
  have h1_cast : idx1.castSucc = 1 := by
    ext
    simp only [Fin.val_castSucc, idx1]
    change 1 = 1 % (k + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
  have h1_succ : idx1.succ = ⟨2, by omega⟩ := by
    ext
    simp only [Fin.val_succ, idx1]
  have hsub_β₀ : γ.beta 0 ⊆ γ.beta idx1 := by
    intro z hz
    by_cases hzy : z = y
    · subst hzy
      have hss := (γ.next_ssubset idx1).subset
      rw [h1_succ] at hss
      exact hss hy_2
    · have hz_α₁ : z ∈ γ.alpha 1 := by
        rw [hα₁]
        exact Finset.mem_erase.mpr ⟨hzy, hz⟩
      rw [← h1_cast] at hz_α₁
      exact (V.ssubset_of_mem (γ.paired idx1)).subset hz_α₁
  have hβ_eq : γ.beta 0 = γ.beta idx1 :=
    Finset.eq_of_subset_of_card_le hsub_β₀ (by rw [γ.card_beta_eq 0, γ.card_beta_eq idx1])
  have hα_eq : γ.alpha 0 = γ.alpha idx1.castSucc := by
    have h1 := γ.paired 0
    have h2 := γ.paired idx1
    rw [← hβ_eq] at h2
    exact fst_unique h1 h2
  rw [h1_cast] at hα_eq
  have hy_not_α₁ : y ∉ γ.alpha 1 := by rw [hα₁]; exact Finset.notMem_erase y _
  exact hy_not_α₁ (hα_eq ▸ hy)

/-- First-return criterion for closed `V`-paths: if `γ : V.VPath k` is closed with `y ∈ α_0` and
`α_1 = (β_0).erase y`, then there is a least index `j` with `3 ≤ j ≤ k + 1` such that `y ∈ α_j`,
and at this index `β_{j-1} = insert y α_{j-1}`. -/
theorem exists_least_mem_of_isClosed [DecidableEq ι] (γ : V.VPath k)
    (hclosed : γ.IsClosed) {y : ι}
    (hy : y ∈ γ.alpha 0) (hα₁ : γ.alpha 1 = (γ.beta 0).erase y) :
    ∃ j : Fin (k + 2), 3 ≤ j.val ∧ j.val ≤ k + 1 ∧ y ∈ γ.alpha j ∧
      (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < j.val → y ∉ γ.alpha m) ∧
      ∀ hj : 1 ≤ j.val,
        γ.beta ⟨j.val - 1, by omega⟩ = insert y (γ.alpha ⟨j.val - 1, by omega⟩) := by
  have hk : 2 ≤ k := γ.two_le_of_isClosed hclosed
  have hy_not_1 : y ∉ γ.alpha 1 := by rw [hα₁]; exact Finset.notMem_erase y _
  have hy_not_2 : y ∉ γ.alpha ⟨2, by omega⟩ :=
    γ.notMem_alpha_two_of_isClosed hclosed hy hα₁
  have hy_last : y ∈ γ.alpha ⟨k + 1, by omega⟩ := by
    have hlast : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
    rw [hlast, hclosed]
    exact hy
  let P : ℕ → Prop := fun n ↦ ∃ hn : 3 ≤ n ∧ n ≤ k + 1, y ∈ γ.alpha ⟨n, by omega⟩
  have hP_ex : ∃ n, P n := ⟨k + 1, ⟨by omega, le_rfl⟩, hy_last⟩
  let j₀ : ℕ := Nat.find hP_ex
  have hj₀_spec : P j₀ := Nat.find_spec hP_ex
  obtain ⟨⟨hj₀_ge, hj₀_le⟩, hy_j₀⟩ := hj₀_spec
  let j : Fin (k + 2) := ⟨j₀, by omega⟩
  have hmin : ∀ m : Fin (k + 2), 1 ≤ m.val → m.val < j.val → y ∉ γ.alpha m := by
    intro m hm1 hmj
    by_cases hm3 : 3 ≤ m.val
    · intro hy_m
      exact Nat.find_min hP_ex hmj ⟨⟨hm3, by omega⟩, hy_m⟩
    · by_cases hm2 : m.val = 2
      · have hm_eq : m = ⟨2, by omega⟩ := Fin.ext hm2
        rw [hm_eq]
        exact hy_not_2
      · have hm_eq : m = 1 := by
          ext
          change m.val = 1 % (k + 2)
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hm_eq]
        exact hy_not_1
  refine ⟨j, hj₀_ge, hj₀_le, hy_j₀, hmin, fun hj ↦ ?_⟩
  let prev : Fin (k + 1) := ⟨j.val - 1, by omega⟩
  have hprev_succ : prev.succ = j := by
    ext
    simp only [Fin.val_succ, prev]
    omega
  have hy_not_prev : y ∉ γ.alpha prev.castSucc :=
    hmin prev.castSucc (by simp only [Fin.val_castSucc, prev, j]; omega)
      (by simp only [Fin.val_castSucc, prev, j]; omega)
  have hy_βprev : y ∈ γ.beta prev := by
    have hss := (γ.next_ssubset prev).subset
    rw [hprev_succ] at hss
    exact hss hy_j₀
  have hsub : insert y (γ.alpha prev.castSucc) ⊆ γ.beta prev :=
    Finset.insert_subset hy_βprev (V.ssubset_of_mem (γ.paired prev)).subset
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_insert_of_notMem hy_not_prev, V.card_eq_succ (γ.paired prev)]

end VPath

/-- First-exit acyclicity criterion: `V` is a gradient vector field if for every closed `V`-path
with `β_0 = insert x α_0` and `α_1 = (β_0).erase y`, the existence of the least index
`2 ≤ i ≤ k` with `x ∉ α_i` and `α_i = (β_{i-1}).erase x` leads to a contradiction. -/
theorem isGradient_of_first_exit [DecidableEq ι] {V : DiscreteVectorField K}
    (h : ∀ (k : ℕ) (γ : V.VPath k), γ.IsClosed →
      ∀ (x y : ι), x ∉ γ.alpha 0 → γ.beta 0 = insert x (γ.alpha 0) →
        y ∈ γ.alpha 0 → γ.alpha 1 = (γ.beta 0).erase y →
        ∀ (i : Fin (k + 2)), 2 ≤ i.val → i.val ≤ k → x ∉ γ.alpha i →
          (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < i.val → x ∈ γ.alpha m) →
          (∀ hi : 1 ≤ i.val, γ.alpha i = (γ.beta ⟨i.val - 1, by omega⟩).erase x) → False) :
    V.IsGradient := by
  intro k γ hclosed
  obtain ⟨x, ⟨hx, hβ₀⟩, _⟩ := γ.exists_unique_insert_beta 0
  obtain ⟨y, ⟨hy, hα₁⟩, _⟩ := γ.exists_unique_erase_alpha 0
  have h1 : (0 : Fin (k + 1)).succ = 1 := by
    ext
    simp only [Fin.val_succ, Fin.val_zero, zero_add]
    change 1 = 1 % (k + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1] at hα₁
  obtain ⟨i, hi2, hik, hx_not_i, hmin, herase⟩ :=
    γ.exists_least_notMem_of_isClosed hclosed hx hβ₀ hy hα₁
  exact h k γ hclosed x y hx hβ₀ hy hα₁ i hi2 hik hx_not_i hmin herase

/-- First-return acyclicity criterion: `V` is a gradient vector field if for every closed `V`-path
with `β_0 = insert x α_0` and `α_1 = (β_0).erase y`, the existence of the least index
`3 ≤ j ≤ k + 1` with `y ∈ α_j` and `β_{j-1} = insert y α_{j-1}` leads to a contradiction. -/
theorem isGradient_of_first_return [DecidableEq ι] {V : DiscreteVectorField K}
    (h : ∀ (k : ℕ) (γ : V.VPath k), γ.IsClosed →
      ∀ (x y : ι), x ∉ γ.alpha 0 → γ.beta 0 = insert x (γ.alpha 0) →
        y ∈ γ.alpha 0 → γ.alpha 1 = (γ.beta 0).erase y →
        ∀ (j : Fin (k + 2)), 3 ≤ j.val → j.val ≤ k + 1 → y ∈ γ.alpha j →
          (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < j.val → y ∉ γ.alpha m) →
          (∀ hj : 1 ≤ j.val,
            γ.beta ⟨j.val - 1, by omega⟩ = insert y (γ.alpha ⟨j.val - 1, by omega⟩)) → False) :
    V.IsGradient := by
  intro k γ hclosed
  obtain ⟨x, ⟨hx, hβ₀⟩, _⟩ := γ.exists_unique_insert_beta 0
  obtain ⟨y, ⟨hy, hα₁⟩, _⟩ := γ.exists_unique_erase_alpha 0
  have h1 : (0 : Fin (k + 1)).succ = 1 := by
    ext
    simp only [Fin.val_succ, Fin.val_zero, zero_add]
    change 1 = 1 % (k + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1] at hα₁
  obtain ⟨j, hj3, hjk, hy_j, hmin, hinsert⟩ :=
    γ.exists_least_mem_of_isClosed hclosed hy hα₁
  exact h k γ hclosed x y hx hβ₀ hy hα₁ j hj3 hjk hy_j hmin hinsert

end DiscreteVectorField
end DiscreteVectorField

/-! ### 5. Positive and negative witnesses on the boundary of the `2`-simplex -/

section TriangleWitnesses

/-- The boundary of the `2`-simplex on `Fin 3`, with vertices `{0}, {1}, {2}` and edges
`{0, 1}, {1, 2}, {0, 2}`. -/
def triangleBoundary : PreAbstractSimplicialComplex (Fin 3) :=
  simplexBoundary (Finset.univ : Finset (Fin 3))

/-- Membership characterization for `triangleBoundary`. -/
theorem mem_triangleBoundary_iff {σ : Finset (Fin 3)} :
    σ ∈ triangleBoundary ↔ σ.Nonempty ∧ σ ⊂ Finset.univ :=
  mem_simplexBoundary

/-- A gradient discrete vector field on `triangleBoundary` pairing `({1}, {0, 1})` and
`({2}, {1, 2})`, leaving `{0}` as the unique critical `0`-simplex and `{0, 2}` as the unique
critical `1`-simplex. -/
def DiscreteVectorField.triangleGradient : DiscreteVectorField triangleBoundary where
  pairs := {({1}, {0, 1}), ({2}, {1, 2})}
  fst_memAug := by
    rintro α β (h | h) <;> cases h <;> exact Or.inr (mem_triangleBoundary_iff.mpr (by decide))
  snd_memAug := by
    rintro α β (h | h) <;> cases h <;> exact Or.inr (mem_triangleBoundary_iff.mpr (by decide))
  ssubset_of_mem := by
    rintro α β (h | h) <;> cases h <;> decide
  card_eq_succ := by
    rintro α β (h | h) <;> cases h <;> decide
  unique_mem := by
    rintro α₁ β₁ α₂ β₂ (h₁ | h₁) (h₂ | h₂) hdisj <;>
      cases h₁ <;> cases h₂ <;> first | exact ⟨rfl, rfl⟩ | (exfalso; revert hdisj; decide)

/-- Membership characterization for `DiscreteVectorField.triangleGradient`. -/
@[simp]
theorem DiscreteVectorField.mem_triangleGradient_iff {p : Finset (Fin 3) × Finset (Fin 3)} :
    p ∈ DiscreteVectorField.triangleGradient ↔ p = ({1}, {0, 1}) ∨ p = ({2}, {1, 2}) := Iff.rfl

/-- `triangleGradient` is a gradient discrete vector field on `triangleBoundary`. -/
theorem DiscreteVectorField.isGradient_triangleGradient :
    DiscreteVectorField.triangleGradient.IsGradient := by
  intro k γ hclosed
  have hstep : ∀ i : Fin (k + 1),
      (γ.alpha i.castSucc = {1} ∧ γ.beta i = {0, 1} ∧ γ.alpha i.succ = {0}) ∨
      (γ.alpha i.castSucc = {2} ∧ γ.beta i = {1, 2} ∧ γ.alpha i.succ = {1}) := by
    intro i
    have hp := γ.paired i
    simp only [mem_triangleGradient_iff, Prod.mk.injEq] at hp
    rcases hp with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · left
      refine ⟨hα, hβ, ?_⟩
      have hsub := γ.next_ssubset i
      have hcard := γ.next_card i
      have hne := γ.next_ne i
      rw [hβ] at hsub
      rw [hα] at hcard hne
      have hcard1 : (γ.alpha i.succ).card = 1 := by simpa using hcard
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      have hv_mem : v ∈ ({0, 1} : Finset (Fin 3)) := hsub.subset (by rw [hv]; simp)
      fin_cases v
      · exact hv
      · exact absurd hv hne
      · simp at hv_mem
    · right
      refine ⟨hα, hβ, ?_⟩
      have hsub := γ.next_ssubset i
      have hcard := γ.next_card i
      have hne := γ.next_ne i
      rw [hβ] at hsub
      rw [hα] at hcard hne
      have hcard1 : (γ.alpha i.succ).card = 1 := by simpa using hcard
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      have hv_mem : v ∈ ({1, 2} : Finset (Fin 3)) := hsub.subset (by rw [hv]; simp)
      fin_cases v
      · simp at hv_mem
      · exact hv
      · exact absurd hv hne
  have hk : 2 ≤ k := γ.two_le_of_isClosed hclosed
  have h0 := hstep 0
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  have h1 := hstep i1
  have h01 : (0 : Fin (k + 1)).succ = i1.castSucc := by ext; simp [i1]
  rw [h01] at h0
  rcases h0 with ⟨_, _, hα1⟩ | ⟨_, _, hα1⟩
  · rcases h1 with ⟨hα1', _, _⟩ | ⟨hα1', _, _⟩ <;> rw [hα1] at hα1' <;>
      exact absurd hα1' (by decide)
  · rcases h1 with ⟨_, _, hα2⟩ | ⟨hα1', _, _⟩
    · let i2 : Fin (k + 1) := ⟨2, by omega⟩
      have h2 := hstep i2
      have h12 : i1.succ = i2.castSucc := by ext; simp [i1, i2]
      rw [h12] at hα2
      rcases h2 with ⟨hα2', _, _⟩ | ⟨hα2', _, _⟩ <;> rw [hα2] at hα2' <;>
        exact absurd hα2' (by decide)
    · rw [hα1] at hα1'
      exact absurd hα1' (by decide)

/-- The critical simplices of `triangleGradient` are precisely the `0`-simplex `{0}` and the
`1`-simplex `{0, 2}`. -/
theorem DiscreteVectorField.isCritical_triangleGradient_iff {σ : Finset (Fin 3)} :
    DiscreteVectorField.triangleGradient.IsCritical σ ↔ σ = {0} ∨ σ = {0, 2} := by
  simp only [isCritical_def, isPaired_def, isTail_def, isHead_def, mem_triangleGradient_iff,
    Prod.mk.injEq, mem_triangleBoundary_iff]
  constructor
  · rintro ⟨⟨hne, hss⟩, hcrit | ⟨_, h0 | h0⟩⟩
    · have hne1 : σ ≠ {1} := fun h ↦ hcrit (Or.inl ⟨{0, 1}, Or.inl ⟨h, rfl⟩⟩)
      have hne2 : σ ≠ {2} := fun h ↦ hcrit (Or.inl ⟨{1, 2}, Or.inr ⟨h, rfl⟩⟩)
      have hne01 : σ ≠ {0, 1} := fun h ↦ hcrit (Or.inr ⟨{1}, Or.inl ⟨rfl, h⟩⟩)
      have hne12 : σ ≠ {1, 2} := fun h ↦ hcrit (Or.inr ⟨{2}, Or.inr ⟨rfl, h⟩⟩)
      have hnot : ¬ (0 ∈ σ ∧ 1 ∈ σ ∧ 2 ∈ σ) := by
        rintro ⟨h0, h1, h2⟩
        apply hss.ne
        ext x
        fin_cases x <;> simp [h0, h1, h2]
      by_cases h0 : (0 : Fin 3) ∈ σ <;> by_cases h1 : (1 : Fin 3) ∈ σ <;>
        by_cases h2 : (2 : Fin 3) ∈ σ
      · exact (hnot ⟨h0, h1, h2⟩).elim
      · exact absurd (by ext x; fin_cases x <;> simp [h0, h1, h2]) hne01
      · right; ext x; fin_cases x <;> simp [h0, h1, h2]
      · left; ext x; fin_cases x <;> simp [h0, h1, h2]
      · exact absurd (by ext x; fin_cases x <;> simp [h0, h1, h2]) hne12
      · exact absurd (by ext x; fin_cases x <;> simp [h0, h1, h2]) hne1
      · exact absurd (by ext x; fin_cases x <;> simp [h0, h1, h2]) hne2
      · obtain ⟨v, hv⟩ := hne
        fin_cases v <;> contradiction
    · exact absurd h0.1 (by decide)
    · exact absurd h0.1 (by decide)
  · rintro (rfl | rfl)
    · refine ⟨by decide, Or.inl ?_⟩
      rintro (⟨β, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨α, ⟨_, h⟩ | ⟨_, h⟩⟩) <;> exact absurd h (by decide)
    · refine ⟨by decide, Or.inl ?_⟩
      rintro (⟨β, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨α, ⟨_, h⟩ | ⟨_, h⟩⟩) <;> exact absurd h (by decide)

/-- A cyclic discrete vector field on `triangleBoundary` pairing `({0}, {0, 1})`, `({1}, {1, 2})`,
and `({2}, {0, 2})`, which is not a gradient vector field. -/
def DiscreteVectorField.triangleCyclic : DiscreteVectorField triangleBoundary where
  pairs := {({0}, {0, 1}), ({1}, {1, 2}), ({2}, {0, 2})}
  fst_memAug := by
    rintro α β (h | h | h) <;> cases h <;> exact Or.inr (mem_triangleBoundary_iff.mpr (by decide))
  snd_memAug := by
    rintro α β (h | h | h) <;> cases h <;> exact Or.inr (mem_triangleBoundary_iff.mpr (by decide))
  ssubset_of_mem := by
    rintro α β (h | h | h) <;> cases h <;> decide
  card_eq_succ := by
    rintro α β (h | h | h) <;> cases h <;> decide
  unique_mem := by
    rintro α₁ β₁ α₂ β₂ (h₁ | h₁ | h₁) (h₂ | h₂ | h₂) hdisj <;>
      cases h₁ <;> cases h₂ <;> first | exact ⟨rfl, rfl⟩ | (exfalso; revert hdisj; decide)

/-- Membership characterization for `DiscreteVectorField.triangleCyclic`. -/
@[simp]
theorem DiscreteVectorField.mem_triangleCyclic_iff {p : Finset (Fin 3) × Finset (Fin 3)} :
    p ∈ DiscreteVectorField.triangleCyclic ↔
      p = ({0}, {0, 1}) ∨ p = ({1}, {1, 2}) ∨ p = ({2}, {0, 2}) := Iff.rfl

/-- `triangleCyclic` admits a closed `V`-path of length `3` and is therefore not a gradient
vector field. -/
theorem DiscreteVectorField.not_isGradient_triangleCyclic :
    ¬ DiscreteVectorField.triangleCyclic.IsGradient := by
  intro hgrad
  let α : Fin 4 → Finset (Fin 3) := fun i ↦
    match i with
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
    | ⟨2, _⟩ => {2}
    | ⟨3, _⟩ => {0}
  let β : Fin 3 → Finset (Fin 3) := fun i ↦
    match i with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {1, 2}
    | ⟨2, _⟩ => {0, 2}
  let γ : DiscreteVectorField.triangleCyclic.VPath 2 :=
    { alpha := α
      beta := β
      paired := by
        intro i
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      next_ssubset := by intro i; fin_cases i <;> decide
      next_card := by intro i; fin_cases i <;> decide
      next_ne := by intro i; fin_cases i <;> decide }
  exact hgrad 2 γ rfl

end TriangleWitnesses

end PreAbstractSimplicialComplex
