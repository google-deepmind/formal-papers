module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import TauCeti.InformationTheory.Hamming

/-!
# Adversarial Channels, Products, Powers, Concatenation, and One-Shot Capacity

This module develops the foundational theory of combinatorial (non-probabilistic) adversarial
channels on arbitrary universe-polymorphic input and output alphabets, following Kschischang and
Ravagnani (2018):

1. **Adversarial channels and operations**: `InformationTheory.AdversarialChannel X Y` models a
   channel `Ω : X → Set Y` (`X ⇢ Y`), together with binary product (`prod`), `i`-fold indexed
   product (`pi`), `i`-th channel power (`pow`), and channel concatenation (`concat`, scoped
   notation `▷`).
2. **Unambiguous codes and one-shot capacity**: `AdversarialChannel.IsUnambiguous`
   (`PairwiseDisjoint` output sets across distinct codewords), finite maximum unambiguous code
   cardinality `AdversarialChannel.maxCodeCard`, and base-`q` one-shot capacity
   `AdversarialChannel.oneShotCapacity Ω q`.
3. **Power-channel supermultiplicativity**: `AdversarialChannel.maxCodeCard_pow_ge` and
   `AdversarialChannel.oneShotCapacity_pow_ge` prove `M₁^i ≤ M(Ω^i)` and
   `i * C₁(Ω) ≤ C₁(Ω^i)` for all `i ≥ 1`.
4. **Hamming-ball adversarial channels**: `AdversarialChannel.hammingBall` links Hamming-radius-`t`
   adversarial channels to minimum Hamming distance `2 * t + 1 ≤ hammingDist x y`, with a
   concrete capacity-`1` witness on `Fin 3 → Bool`.

## Main declarations

* `InformationTheory.AdversarialChannel`, `InformationTheory.AdversarialChannel.IsProper`
* `InformationTheory.AdversarialChannel.prod`, `InformationTheory.AdversarialChannel.pi`,
  `InformationTheory.AdversarialChannel.pow`, `InformationTheory.AdversarialChannel.concat`
* `InformationTheory.AdversarialChannel.IsUnambiguous`,
  `InformationTheory.AdversarialChannel.maxCodeCard`,
  `InformationTheory.AdversarialChannel.oneShotCapacity`,
  `InformationTheory.AdversarialChannel.maxCodeCard_pow_ge`,
  `InformationTheory.AdversarialChannel.oneShotCapacity_pow_ge`
* `InformationTheory.AdversarialChannel.hammingBall`,
  `InformationTheory.AdversarialChannel.isUnambiguous_hammingBall_iff`

## References

* F. R. Kschischang and A. Ravagnani, "Adversarial Network Coding", IEEE Transactions on
  Information Theory, vol. 65, no. 1, pp. 198–219, 2018 (Definitions 1, 7, 10, 14; Proposition 12).
* Giuseppe Cotardo, Gretchen L. Matthews, Alberto Ravagnani, Julia Shapiro, *Multishot
  Adversarial Network Decoding*, arXiv:2307.08839 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace InformationTheory

/-- An **adversarial channel** from input alphabet `X` to output alphabet `Y`, assigning to each
input symbol `x : X` its set of possible output symbols `Ω x ⊆ Y`. -/
abbrev AdversarialChannel (X Y : Type*) : Type _ := X → Set Y

namespace AdversarialChannel

section Operations

/-- An adversarial channel is proper if every input has at least one possible output. -/
def IsProper {X Y : Type*} (Ω : AdversarialChannel X Y) : Prop :=
  ∀ x : X, (Ω x).Nonempty

/-- Definitional unfolding of `AdversarialChannel.IsProper`. -/
theorem isProper_def {X Y : Type*} (Ω : AdversarialChannel X Y) :
    Ω.IsProper ↔ ∀ x : X, (Ω x).Nonempty := by rfl

/-- Characterization of properness for adversarial channels. -/
@[simp, grind =]
theorem isProper_iff {X Y : Type*} (Ω : AdversarialChannel X Y) :
    Ω.IsProper ↔ ∀ x : X, (Ω x).Nonempty := by rfl

/-- Product of two adversarial channels `Ω₁ : AdversarialChannel X₁ Y₁` and
`Ω₂ : AdversarialChannel X₂ Y₂`. -/
def prod {X₁ Y₁ X₂ Y₂ : Type*}
    (Ω₁ : AdversarialChannel X₁ Y₁) (Ω₂ : AdversarialChannel X₂ Y₂) :
    AdversarialChannel (X₁ × X₂) (Y₁ × Y₂) :=
  fun x ↦ Ω₁ x.1 ×ˢ Ω₂ x.2

/-- Definitional unfolding of `AdversarialChannel.prod`. -/
theorem prod_def {X₁ Y₁ X₂ Y₂ : Type*}
    (Ω₁ : AdversarialChannel X₁ Y₁) (Ω₂ : AdversarialChannel X₂ Y₂) :
    Ω₁.prod Ω₂ = fun x ↦ Ω₁ x.1 ×ˢ Ω₂ x.2 := by rfl

/-- Evaluation of a product adversarial channel at `(x₁, x₂)`. -/
@[simp, grind =]
theorem prod_apply {X₁ Y₁ X₂ Y₂ : Type*}
    (Ω₁ : AdversarialChannel X₁ Y₁) (Ω₂ : AdversarialChannel X₂ Y₂) (x : X₁ × X₂) :
    (Ω₁.prod Ω₂) x = Ω₁ x.1 ×ˢ Ω₂ x.2 := by rfl

/-- Indexed product of a family of adversarial channels `Ω : ∀ i, AdversarialChannel (X i) (Y i)`
over an index type `ι`. -/
def pi {ι : Type*} {X Y : ι → Type*}
    (Ω : ∀ i, AdversarialChannel (X i) (Y i)) :
    AdversarialChannel (∀ i, X i) (∀ i, Y i) :=
  fun x ↦ Set.pi Set.univ fun i ↦ Ω i (x i)

/-- Definitional unfolding of `AdversarialChannel.pi`. -/
theorem pi_def {ι : Type*} {X Y : ι → Type*}
    (Ω : ∀ i, AdversarialChannel (X i) (Y i)) :
    pi Ω = fun x ↦ Set.pi Set.univ fun i ↦ Ω i (x i) := by rfl

/-- Evaluation of an indexed product adversarial channel. -/
@[simp, grind =]
theorem pi_apply {ι : Type*} {X Y : ι → Type*}
    (Ω : ∀ i, AdversarialChannel (X i) (Y i)) (x : ∀ i, X i) :
    pi Ω x = Set.pi Set.univ fun i ↦ Ω i (x i) := by rfl

/-- Membership characterization for an indexed product adversarial channel. -/
theorem mem_pi_apply {ι : Type*} {X Y : ι → Type*}
    (Ω : ∀ i, AdversarialChannel (X i) (Y i)) (x : ∀ i, X i) (y : ∀ i, Y i) :
    y ∈ pi Ω x ↔ ∀ i, y i ∈ Ω i (x i) := by
  simp [pi_apply]

/-- The `i`-th power of an adversarial channel `Ω : AdversarialChannel X Y`, modeling `i` parallel
independent uses `(Fin i → X) ⇢ (Fin i → Y)`. -/
def pow {X Y : Type*} (Ω : AdversarialChannel X Y) (i : ℕ) :
    AdversarialChannel (Fin i → X) (Fin i → Y) :=
  pi (fun _ ↦ Ω)

/-- Definitional unfolding of `AdversarialChannel.pow`. -/
theorem pow_def {X Y : Type*} (Ω : AdversarialChannel X Y) (i : ℕ) :
    Ω.pow i = pi (fun _ ↦ Ω) := by rfl

/-- Evaluation of the `i`-th power of an adversarial channel. -/
@[simp, grind =]
theorem pow_apply {X Y : Type*} (Ω : AdversarialChannel X Y) (i : ℕ) (x : Fin i → X) :
    Ω.pow i x = Set.pi Set.univ fun j ↦ Ω (x j) := by rfl

/-- Membership characterization for the `i`-th power of an adversarial channel. -/
theorem mem_pow_apply {X Y : Type*} (Ω : AdversarialChannel X Y) (i : ℕ)
    (x : Fin i → X) (y : Fin i → Y) :
    y ∈ Ω.pow i x ↔ ∀ j : Fin i, y j ∈ Ω (x j) := by
  simp [pow_apply]

/-- Concatenation (composition) `Ω₁ ▷ Ω₂` of two adversarial channels `Ω₁ : X ⇢ Y` and
`Ω₂ : Y ⇢ Z`, given by `⋃ y ∈ Ω₁ x, Ω₂ y`. -/
def concat {X Y Z : Type*}
    (Ω₁ : AdversarialChannel X Y) (Ω₂ : AdversarialChannel Y Z) :
    AdversarialChannel X Z :=
  fun x ↦ ⋃ y ∈ Ω₁ x, Ω₂ y

/-- Definitional unfolding of `AdversarialChannel.concat`. -/
theorem concat_def {X Y Z : Type*}
    (Ω₁ : AdversarialChannel X Y) (Ω₂ : AdversarialChannel Y Z) :
    Ω₁.concat Ω₂ = fun x ↦ ⋃ y ∈ Ω₁ x, Ω₂ y := by rfl

/-- Evaluation of concatenated adversarial channels. -/
@[simp, grind =]
theorem concat_apply {X Y Z : Type*}
    (Ω₁ : AdversarialChannel X Y) (Ω₂ : AdversarialChannel Y Z) (x : X) :
    (Ω₁.concat Ω₂) x = ⋃ y ∈ Ω₁ x, Ω₂ y := by rfl

/-- Membership characterization for concatenated adversarial channels. -/
theorem mem_concat_apply {X Y Z : Type*}
    (Ω₁ : AdversarialChannel X Y) (Ω₂ : AdversarialChannel Y Z) (x : X) (z : Z) :
    z ∈ (Ω₁.concat Ω₂) x ↔ ∃ y ∈ Ω₁ x, z ∈ Ω₂ y := by
  simp [concat_apply]

/-- Scoped notation `Ω₁ ▷ Ω₂` for adversarial channel concatenation. -/
scoped infixl:65 " ▷ " => AdversarialChannel.concat

/-- Concatenation of adversarial channels is associative. -/
theorem concat_assoc {W X Y Z : Type*}
    (Ω₁ : AdversarialChannel W X) (Ω₂ : AdversarialChannel X Y) (Ω₃ : AdversarialChannel Y Z) :
    (Ω₁.concat Ω₂).concat Ω₃ = Ω₁.concat (Ω₂.concat Ω₃) := by
  ext w z
  simp only [mem_concat_apply]
  exact ⟨fun ⟨y, ⟨x, hx, hy⟩, hz⟩ ↦ ⟨x, hx, y, hy, hz⟩,
    fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨y, ⟨x, hx, hy⟩, hz⟩⟩

/-- Product of two proper adversarial channels is proper. -/
theorem IsProper.prod {X₁ Y₁ X₂ Y₂ : Type*}
    {Ω₁ : AdversarialChannel X₁ Y₁} {Ω₂ : AdversarialChannel X₂ Y₂}
    (h₁ : Ω₁.IsProper) (h₂ : Ω₂.IsProper) : (Ω₁.prod Ω₂).IsProper :=
  fun x ↦ (h₁ x.1).prod (h₂ x.2)

/-- Indexed product of proper adversarial channels is proper. -/
theorem IsProper.pi {ι : Type*} {X Y : ι → Type*}
    {Ω : ∀ i, AdversarialChannel (X i) (Y i)} (h : ∀ i, (Ω i).IsProper) :
    (pi Ω).IsProper := fun x ↦ by
  classical
  choose f hf using fun i ↦ h i (x i)
  exact ⟨f, (mem_pi_apply Ω x f).mpr hf⟩

/-- Any power of a proper adversarial channel is proper. -/
theorem IsProper.pow {X Y : Type*} {Ω : AdversarialChannel X Y} (h : Ω.IsProper) (i : ℕ) :
    (Ω.pow i).IsProper :=
  IsProper.pi (fun _ ↦ h)

/-- Concatenation of two proper adversarial channels is proper. -/
theorem IsProper.concat {X Y Z : Type*}
    {Ω₁ : AdversarialChannel X Y} {Ω₂ : AdversarialChannel Y Z}
    (h₁ : Ω₁.IsProper) (h₂ : Ω₂.IsProper) : (Ω₁.concat Ω₂).IsProper := fun x ↦ by
  obtain ⟨y, hy⟩ := h₁ x
  obtain ⟨z, hz⟩ := h₂ y
  exact ⟨z, (mem_concat_apply Ω₁ Ω₂ x z).mpr ⟨y, hy, hz⟩⟩

end Operations

section UnambiguousAndCapacity

/-- A code `C : Set X` is **unambiguous** (or **good**) for `Ω : AdversarialChannel X Y` if
distinct codewords in `C` have pairwise disjoint output sets under `Ω`. -/
def IsUnambiguous {X Y : Type*} (Ω : AdversarialChannel X Y) (C : Set X) : Prop :=
  C.PairwiseDisjoint Ω

/-- Definitional unfolding of `AdversarialChannel.IsUnambiguous`. -/
theorem isUnambiguous_def {X Y : Type*} (Ω : AdversarialChannel X Y) (C : Set X) :
    Ω.IsUnambiguous C ↔ C.PairwiseDisjoint Ω := by rfl

/-- Characterization of unambiguous codes by pairwise disjointness of output sets. -/
@[simp, grind =]
theorem isUnambiguous_iff {X Y : Type*} (Ω : AdversarialChannel X Y) (C : Set X) :
    Ω.IsUnambiguous C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (Ω x) (Ω y) := by rfl

/-- The empty code is unambiguous for every adversarial channel. -/
theorem isUnambiguous_empty {X Y : Type*} (Ω : AdversarialChannel X Y) :
    Ω.IsUnambiguous ∅ :=
  Set.pairwiseDisjoint_empty

/-- Every singleton code is unambiguous for every adversarial channel. -/
theorem isUnambiguous_singleton {X Y : Type*} (Ω : AdversarialChannel X Y) (x : X) :
    Ω.IsUnambiguous {x} :=
  Set.pairwiseDisjoint_singleton x Ω

/-- Any subcode of an unambiguous code is unambiguous. -/
theorem IsUnambiguous.mono {X Y : Type*} {Ω : AdversarialChannel X Y} {C₁ C₂ : Set X}
    (hsub : C₁ ⊆ C₂) (h : Ω.IsUnambiguous C₂) : Ω.IsUnambiguous C₁ :=
  Set.PairwiseDisjoint.subset h hsub

/-- Shrinking channel output sets on codewords preserves unambiguity. -/
theorem IsUnambiguous.anti_channel {X Y : Type*} {Ω₁ Ω₂ : AdversarialChannel X Y} {C : Set X}
    (hsub : ∀ x ∈ C, Ω₁ x ⊆ Ω₂ x) (h : Ω₂.IsUnambiguous C) : Ω₁.IsUnambiguous C :=
  fun x hx y hy hxy ↦ (h hx hy hxy).mono (hsub x hx) (hsub y hy)

/-- The Cartesian product of unambiguous codes is unambiguous for the product channel. -/
theorem IsUnambiguous.prod {X₁ Y₁ X₂ Y₂ : Type*}
    {Ω₁ : AdversarialChannel X₁ Y₁} {Ω₂ : AdversarialChannel X₂ Y₂}
    {C₁ : Set X₁} {C₂ : Set X₂}
    (h₁ : Ω₁.IsUnambiguous C₁) (h₂ : Ω₂.IsUnambiguous C₂) :
    (Ω₁.prod Ω₂).IsUnambiguous (C₁ ×ˢ C₂) := by
  intro x hx y hy hxy
  change Disjoint ((Ω₁.prod Ω₂) x) ((Ω₁.prod Ω₂) y)
  rw [prod_apply, prod_apply, Set.disjoint_prod]
  by_cases h1 : x.1 = y.1
  · right
    exact h₂ hx.2 hy.2 fun h2 ↦ hxy (Prod.ext h1 h2)
  · left
    exact h₁ hx.1 hy.1 h1

/-- The indexed product of unambiguous codes is unambiguous for the indexed product channel. -/
theorem IsUnambiguous.pi {ι : Type*} {X Y : ι → Type*}
    {Ω : ∀ i, AdversarialChannel (X i) (Y i)} {C : ∀ i, Set (X i)}
    (h : ∀ i, (Ω i).IsUnambiguous (C i)) :
    (pi Ω).IsUnambiguous (Set.pi Set.univ C) := by
  intro x hx y hy hxy
  change Disjoint (AdversarialChannel.pi Ω x) (AdversarialChannel.pi Ω y)
  rw [Set.disjoint_iff_inter_eq_empty]
  ext z
  simp only [Set.mem_inter_iff, mem_pi_apply, Set.mem_empty_iff_false, iff_false, not_and]
  intro hzx hzy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  exact (Set.disjoint_left.mp (h i (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i)) hi) (hzx i))
    (hzy i)

/-- The `i`-th Cartesian power of an unambiguous code is unambiguous for the `i`-th power
channel. -/
theorem IsUnambiguous.pow {X Y : Type*} {Ω : AdversarialChannel X Y} {C : Set X}
    (h : Ω.IsUnambiguous C) (i : ℕ) :
    (Ω.pow i).IsUnambiguous (Set.pi Set.univ fun _ : Fin i ↦ C) :=
  IsUnambiguous.pi (fun _ ↦ h)

/-- Maximum cardinality of a finite unambiguous code for an adversarial channel `Ω` on a finite
input alphabet `X` (`0` if `X` is empty). -/
noncomputable def maxCodeCard {X Y : Type*} [Fintype X] (Ω : AdversarialChannel X Y) : ℕ :=
  sSup {n : ℕ | ∃ C ∈ (Finset.univ : Finset X).powerset,
    C.card = n ∧ Ω.IsUnambiguous (C : Set X)}

/-- Definitional unfolding of `AdversarialChannel.maxCodeCard`. -/
theorem maxCodeCard_def {X Y : Type*} [Fintype X] (Ω : AdversarialChannel X Y) :
    Ω.maxCodeCard = sSup {n : ℕ | ∃ C ∈ (Finset.univ : Finset X).powerset,
      C.card = n ∧ Ω.IsUnambiguous (C : Set X)} := by
  rfl

private lemma bddAbove_maxCodeCard {X Y : Type*} [Fintype X] (Ω : AdversarialChannel X Y) :
    BddAbove {n : ℕ | ∃ C ∈ (Finset.univ : Finset X).powerset,
      C.card = n ∧ Ω.IsUnambiguous (C : Set X)} := by
  refine ⟨Fintype.card X, ?_⟩
  rintro n ⟨C, -, rfl, -⟩
  exact Finset.card_le_univ C

/-- Every finite unambiguous code has cardinality at most `Ω.maxCodeCard`. -/
theorem card_le_maxCodeCard {X Y : Type*} [Fintype X] {Ω : AdversarialChannel X Y}
    {C : Finset X} (hC : Ω.IsUnambiguous (C : Set X)) :
    C.card ≤ Ω.maxCodeCard :=
  le_csSup (bddAbove_maxCodeCard Ω) ⟨C, Finset.mem_powerset.mpr (Finset.subset_univ C), rfl, hC⟩

/-- There exists a finite unambiguous code achieving cardinality `Ω.maxCodeCard`. -/
theorem exists_isUnambiguous_card_eq_maxCodeCard {X Y : Type*} [Fintype X]
    (Ω : AdversarialChannel X Y) :
    ∃ C : Finset X, C.card = Ω.maxCodeCard ∧ Ω.IsUnambiguous (C : Set X) := by
  have hne : {n : ℕ | ∃ C ∈ (Finset.univ : Finset X).powerset,
      C.card = n ∧ Ω.IsUnambiguous (C : Set X)}.Nonempty :=
    ⟨0, ∅, Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.card_empty, by simp⟩
  obtain ⟨C, -, hcard, hC⟩ := Nat.sSup_mem hne (bddAbove_maxCodeCard Ω)
  exact ⟨C, hcard, hC⟩

/-- Upper-bound characterization of `Ω.maxCodeCard` over all finite unambiguous codes. -/
theorem maxCodeCard_le_iff {X Y : Type*} [Fintype X] (Ω : AdversarialChannel X Y) (N : ℕ) :
    Ω.maxCodeCard ≤ N ↔ ∀ C : Finset X, Ω.IsUnambiguous (C : Set X) → C.card ≤ N := by
  refine ⟨fun h C hC ↦ (card_le_maxCodeCard hC).trans h, fun h ↦ ?_⟩
  obtain ⟨C, hcard, hC⟩ := exists_isUnambiguous_card_eq_maxCodeCard Ω
  exact hcard ▸ h C hC

/-- On a nonempty finite input alphabet, `1 ≤ Ω.maxCodeCard`. -/
theorem one_le_maxCodeCard {X Y : Type*} [Fintype X] [Nonempty X] (Ω : AdversarialChannel X Y) :
    1 ≤ Ω.maxCodeCard := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using card_le_maxCodeCard (Ω := Ω) (C := {x}) (by simp)

/-- On a nonempty finite input alphabet, `0 < Ω.maxCodeCard`. -/
theorem maxCodeCard_pos {X Y : Type*} [Fintype X] [Nonempty X] (Ω : AdversarialChannel X Y) :
    0 < Ω.maxCodeCard :=
  one_le_maxCodeCard Ω

/-- Maximum unambiguous code size is bounded by the input alphabet cardinality. -/
theorem maxCodeCard_le_card {X Y : Type*} [Fintype X] (Ω : AdversarialChannel X Y) :
    Ω.maxCodeCard ≤ Fintype.card X :=
  (maxCodeCard_le_iff Ω _).mpr fun C _ ↦ Finset.card_le_univ C

/-- Supermultiplicativity of maximum unambiguous code size under channel powers. -/
theorem maxCodeCard_pow_ge {X Y : Type*} [Fintype X]
    (Ω : AdversarialChannel X Y) (i : ℕ) :
    Ω.maxCodeCard ^ i ≤ (Ω.pow i).maxCodeCard := by
  classical
  obtain ⟨C, hcard, hC⟩ := exists_isUnambiguous_card_eq_maxCodeCard Ω
  let Ci : Finset (Fin i → X) := Fintype.piFinset (fun _ : Fin i ↦ C)
  have hCi_coe : (Ci : Set (Fin i → X)) = Set.pi Set.univ fun _ : Fin i ↦ (C : Set X) := by
    ext x
    simp [Ci]
  have hCi : (Ω.pow i).IsUnambiguous (Ci : Set (Fin i → X)) := by
    rw [hCi_coe]
    exact hC.pow i
  have hCi_card : Ci.card = C.card ^ i := by
    simp [Ci, Fintype.card_piFinset]
  calc Ω.maxCodeCard ^ i
      = C.card ^ i := by rw [hcard]
    _ = Ci.card := hCi_card.symm
    _ ≤ (Ω.pow i).maxCodeCard := card_le_maxCodeCard hCi

/-- The base-`q` **one-shot capacity** `log_q (maxCodeCard Ω)` of an adversarial channel `Ω` on a
finite input alphabet `X`. Meaningful for `2 ≤ q` and nonempty `X`. -/
noncomputable def oneShotCapacity {X Y : Type*} [Fintype X]
    (Ω : AdversarialChannel X Y) (q : ℕ) : ℝ :=
  Real.logb q Ω.maxCodeCard

/-- Definitional unfolding of `AdversarialChannel.oneShotCapacity`. -/
theorem oneShotCapacity_def {X Y : Type*} [Fintype X]
    (Ω : AdversarialChannel X Y) (q : ℕ) :
    Ω.oneShotCapacity q = Real.logb q Ω.maxCodeCard := by rfl

/-- Nonnegativity of one-shot capacity on nonempty finite alphabets for base `q ≥ 2`. -/
theorem oneShotCapacity_nonneg {X Y : Type*} [Fintype X] [Nonempty X]
    (Ω : AdversarialChannel X Y) {q : ℕ} (hq : 2 ≤ q) :
    0 ≤ Ω.oneShotCapacity q := by
  rw [oneShotCapacity_def]
  have h1q : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have h1m : (1 : ℝ) ≤ Ω.maxCodeCard := by exact_mod_cast one_le_maxCodeCard Ω
  exact Real.logb_nonneg h1q h1m

/-- **Power-channel capacity bound** (Kschischang–Ravagnani 2018, Proposition 12):
`i * C₁(Ω) ≤ C₁(Ω^i)` for all `i : ℕ` and alphabet size `q ≥ 2` on a nonempty finite input space. -/
theorem oneShotCapacity_pow_ge {X Y : Type*} [Fintype X] [Nonempty X]
    (Ω : AdversarialChannel X Y) (i : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    (i : ℝ) * Ω.oneShotCapacity q ≤ (Ω.pow i).oneShotCapacity q := by
  rw [oneShotCapacity_def, oneShotCapacity_def]
  have hq_pos : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hm_pos : (0 : ℝ) < Ω.maxCodeCard := by exact_mod_cast maxCodeCard_pos Ω
  have hpow : ((Ω.maxCodeCard : ℝ) ^ i) ≤ ((Ω.pow i).maxCodeCard : ℝ) := by
    exact_mod_cast maxCodeCard_pow_ge Ω i
  calc (i : ℝ) * Real.logb q Ω.maxCodeCard
      = Real.logb q ((Ω.maxCodeCard : ℝ) ^ i) := by
        rw [Real.logb_pow]
    _ ≤ Real.logb q ((Ω.pow i).maxCodeCard : ℝ) :=
        Real.logb_le_logb_of_le hq_pos (pow_pos hm_pos i) hpow

end UnambiguousAndCapacity

section HammingChannel

/-- The **Hamming-ball adversarial channel** of radius `t` on words `ι → α`: each input word `x`
can be received as any word `y` at Hamming distance at most `t` from `x`. -/
def hammingBall (ι α : Type*) [Fintype ι] [DecidableEq α] (t : ℕ) :
    AdversarialChannel (ι → α) (ι → α) :=
  fun x ↦ {y | hammingDist x y ≤ t}

/-- Definitional unfolding of `AdversarialChannel.hammingBall`. -/
theorem hammingBall_def (ι α : Type*) [Fintype ι] [DecidableEq α] (t : ℕ) :
    hammingBall ι α t = fun x ↦ {y | hammingDist x y ≤ t} := by rfl

/-- Membership characterization for the Hamming-ball adversarial channel. -/
@[simp, grind =]
theorem mem_hammingBall {ι α : Type*} [Fintype ι] [DecidableEq α] {t : ℕ} {x y : ι → α} :
    y ∈ hammingBall ι α t x ↔ hammingDist x y ≤ t := by rfl

/-- The Hamming-ball adversarial channel is proper. -/
theorem isProper_hammingBall (ι α : Type*) [Fintype ι] [DecidableEq α] (t : ℕ) :
    (hammingBall ι α t).IsProper :=
  fun x ↦ ⟨x, by simp⟩

/-- Two distinct words have disjoint Hamming balls of radius `t` if and only if their Hamming
distance is at least `2 * t + 1`. -/
theorem disjoint_hammingBall_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℕ) (x y : ι → α) :
    Disjoint (hammingBall ι α t x) (hammingBall ι α t y) ↔ 2 * t + 1 ≤ hammingDist x y := by
  classical
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra hlt
    have hle : hammingDist x y ≤ 2 * t := by omega
    let D := Finset.univ.filter fun i : ι ↦ x i ≠ y i
    have hD_card : D.card = hammingDist x y := rfl
    have hsplit : ∃ S : Finset ι, S ⊆ D ∧ S.card ≤ t ∧ D.card - S.card ≤ t := by
      have hmin : min D.card t ≤ D.card := min_le_left _ _
      obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hmin
      refine ⟨S, hSD, hScard.symm ▸ min_le_right _ _, ?_⟩
      omega
    obtain ⟨S, hSD, hS1, hS2⟩ := hsplit
    let z : ι → α := fun i ↦ if i ∈ S then y i else x i
    have hzx : hammingDist x z ≤ t := by
      refine (Finset.card_le_card ?_).trans hS1
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hi
      by_contra hiS
      simp [hiS] at hi
    have hzy : hammingDist y z ≤ t := by
      refine (Finset.card_le_card (t := D \ S) ?_).trans ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hi
        simp only [Finset.mem_sdiff, D, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hiS : i ∈ S
        · simp [hiS] at hi
        · exact ⟨fun hxy ↦ hi (by simp [hiS, hxy]), hiS⟩
      · rw [Finset.card_sdiff_of_subset hSD]
        exact hS2
    exact h hzx hzy
  · intro h z hxz hzy
    have htri := hammingDist_triangle x z y
    rw [hammingDist_comm z y] at htri
    simp only [mem_hammingBall] at hxz hzy
    omega

/-- A code is unambiguous for the radius-`t` Hamming-ball channel if and only if every two
distinct codewords have Hamming distance at least `2 * t + 1`. -/
theorem isUnambiguous_hammingBall_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℕ) (C : Set (ι → α)) :
    (hammingBall ι α t).IsUnambiguous C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t + 1 ≤ hammingDist x y := by
  simp only [isUnambiguous_iff, disjoint_hammingBall_iff]

/-- Concrete witness: the radius-`1` Hamming-ball channel on `Fin 3 → Bool` has maximum
unambiguous code size `2`. -/
theorem maxCodeCard_hammingBall_fin_three_bool :
    (hammingBall (Fin 3) Bool 1).maxCodeCard = 2 := by
  apply le_antisymm
  · rw [maxCodeCard_le_iff]
    intro C hC
    have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y := by
      rw [isUnambiguous_hammingBall_iff] at hC
      simpa using hC
    by_contra hlt
    have h3 : 3 ≤ C.card := by omega
    obtain ⟨x, hx, y, hy, hxy, z, hz, hxz, hyz⟩ :
        ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ z ∈ C, x ≠ z ∧ y ≠ z := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      have h1 : 2 ≤ (C.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase x).card)
      have h2 : 1 ≤ ((C.erase x).erase y).card := by
        rw [Finset.card_erase_of_mem hy]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp h2
      refine ⟨x, hx, y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1.symm, z,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1.symm,
        (Finset.mem_erase.mp hz).1.symm⟩
    have hxy3 : hammingDist x y = 3 :=
      le_antisymm (by simpa using hammingDist_le_card_fintype (x := x) (y := y))
        (hdist x hx y hy hxy)
    have hxz3 : hammingDist x z = 3 :=
      le_antisymm (by simpa using hammingDist_le_card_fintype (x := x) (y := z))
        (hdist x hx z hz hxz)
    have hyz3 : hammingDist y z = 3 :=
      le_antisymm (by simpa using hammingDist_le_card_fintype (x := y) (y := z))
        (hdist y hy z hz hyz)
    have hall_xy : ∀ i : Fin 3, x i ≠ y i := by
      have hcard : (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ y i).card =
          (Finset.univ : Finset (Fin 3)).card := by
        simpa [hammingDist] using hxy3
      have heq : (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ y i) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
      intro i
      have hi : i ∈ Finset.univ.filter (fun j : Fin 3 ↦ x j ≠ y j) := by
        rw [heq]
        exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hall_xz : ∀ i : Fin 3, x i ≠ z i := by
      have hcard : (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ z i).card =
          (Finset.univ : Finset (Fin 3)).card := by
        simpa [hammingDist] using hxz3
      have heq : (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ z i) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
      intro i
      have hi : i ∈ Finset.univ.filter (fun j : Fin 3 ↦ x j ≠ z j) := by
        rw [heq]
        exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hy0 := hall_xy 0
    have hz0 := hall_xz 0
    have hyzeq : y 0 = z 0 := by cases h0 : x 0 <;> cases h1 : y 0 <;> cases h2 : z 0 <;> simp_all
    have hyz_lt : hammingDist y z < 3 := by
      have hsub : (Finset.univ.filter fun i : Fin 3 ↦ y i ≠ z i) ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro hall
        have := Finset.mem_filter.mp (hall ▸ Finset.mem_univ (0 : Fin 3))
        exact this.2 hyzeq
      simpa [hammingDist] using Finset.card_lt_card hsub
    omega
  · let C : Finset (Fin 3 → Bool) := {fun _ ↦ false, fun _ ↦ true}
    have hne : (fun _ : Fin 3 ↦ false) ≠ (fun _ : Fin 3 ↦ true) := fun h ↦ by
      simpa using congrFun h 0
    have hC : (hammingBall (Fin 3) Bool 1).IsUnambiguous (C : Set (Fin 3 → Bool)) := by
      rw [isUnambiguous_hammingBall_iff]
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, C] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · decide
      · decide
      · exact (hxy rfl).elim
    simpa [C, Finset.card_pair hne] using card_le_maxCodeCard hC

/-- Concrete witness: the radius-`1` Hamming-ball channel on `Fin 3 → Bool` has base-`2` one-shot
capacity `1`. -/
theorem oneShotCapacity_hammingBall_fin_three_bool :
    (hammingBall (Fin 3) Bool 1).oneShotCapacity 2 = 1 := by
  rw [oneShotCapacity_def, maxCodeCard_hammingBall_fin_three_bool]
  norm_num

end HammingChannel

end AdversarialChannel

end InformationTheory
