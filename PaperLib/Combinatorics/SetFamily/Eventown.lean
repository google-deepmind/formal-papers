module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Pairwise
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Eventown and Oddtown Set Families, $\mathbb{F}_2$ Indicators, and O'Neill's Conjecture

This module develops the foundational combinatorial and $\mathbb{F}_2$-linear-algebraic theory of
eventown and oddtown set families, unordered odd-intersection pair counts $e(\mathcal{F})$,
extremal singleton and paired-block constructions, and Jason O'Neill's (2023) supersaturation
conjecture for eventown families:

1. **Eventown and oddtown set families**: `Finset.IsEventown` and `Finset.IsOddtown` on arbitrary
   ground types (without requiring `[DecidableEq α]` in the predicate signatures), the diagonal
   characterization `Finset.isEventown_iff_forall_even_inter`, hereditary closure under subfamilies,
   and functoriality along ground-set embeddings `α ↪ β`.
2. **Unordered odd-intersection pair count**: `Finset.oddInterPairs` counting $2$-element subsets
   $\{A, B\} \subseteq \mathcal{F}$ with $\#(A \cap B)$ odd, ordered off-diagonal double counting
   `Finset.two_mul_oddInterPairs_eq_card_offDiag`, monotonicity, $\binom{\#\mathcal{F}}{2}$ upper
   bound, embedding invariance `Finset.oddInterPairs_image_map`, and zero-defect eventown
   characterization `Finset.oddInterPairs_eq_zero_iff_isEventown`.
3. **Characteristic vectors over $\mathbb{F}_2$**: `Finset.zmodTwoIndicator` and the finite
   power-set equivalence `Finset.zmodTwoIndicatorEquiv`, dot-product intersection identities
   `Finset.dotProduct_zmodTwoIndicator` and `Finset.dotProduct_zmodTwoIndicator_one`, and parity
   characterizations.
4. **Classical oddtown theorem and extremal singletons**: $\mathbb{F}_2$-linear independence
   `Finset.IsOddtown.linearIndependent_zmodTwoIndicator`, the sharp bound
   `Finset.IsOddtown.card_le` ($\#\mathcal{F} \le \mathrm{card}\,\alpha$), and the attaining
   singleton family `Finset.finSingletons`.
5. **Extremal paired-block eventown construction and benchmarks**: `Finset.pairedEventownFamily`
   attaining cardinality $2^{\lfloor n/2 \rfloor}$ on `Fin n`, together with positive and negative
   four-element benchmarks.
6. **O'Neill's eventown supersaturation conjecture (2023)**: `Finset.ONeillEventownConjectureAt`
   and `Finset.ONeillEventownConjecture`, with unfolding characterizations and unconditional
   boundary verification `Finset.oNeillEventownConjectureAt_of_le_two` for $n \le 2$.

## Main declarations

* `Finset.IsEventown`, `Finset.isEventown_iff_forall_even_inter`, `Finset.IsEventown.subset`,
  `Finset.IsEventown.image_map`: eventown set families and structural properties.
* `Finset.IsOddtown`, `Finset.isOddtown_iff`, `Finset.IsOddtown.subset`,
  `Finset.IsOddtown.image_map`: oddtown set families and structural properties.
* `Finset.oddInterPairs`, `Finset.two_mul_oddInterPairs_eq_card_offDiag`,
  `Finset.oddInterPairs_mono`, `Finset.oddInterPairs_le_choose_two`,
  `Finset.oddInterPairs_image_map`, `Finset.oddInterPairs_eq_zero_iff_isEventown`: unordered
  odd-intersection pair counts and double counting.
* `Finset.zmodTwoIndicator`, `Finset.zmodTwoIndicatorEquiv`,
  `Finset.dotProduct_zmodTwoIndicator`, `Finset.dotProduct_zmodTwoIndicator_one`: modulo-$2$
  characteristic vectors and standard bilinear dot-product dictionary.
* `Finset.IsOddtown.linearIndependent_zmodTwoIndicator`, `Finset.IsOddtown.card_le`,
  `Finset.finSingletons`, `Finset.isOddtown_finSingletons`, `Finset.card_finSingletons`: classical
  oddtown bound and sharp singleton family.
* `Finset.pairedEventownFamily`, `Finset.isEventown_pairedEventownFamily`,
  `Finset.card_pairedEventownFamily`: extremal paired-block eventown family of size
  $2^{\lfloor n/2 \rfloor}$.
* `Finset.ONeillEventownConjectureAt`, `Finset.ONeillEventownConjecture`,
  `Finset.oNeillEventownConjectureAt_of_le_two`: O'Neill's (2023) eventown supersaturation
  conjecture and boundary verification for $n \le 2$.

## References

* Zicheng Han, Xiande Zhang, Yuhao Zhao, *Supersaturation for Eventown via Generator Switching*,
  arXiv:2608.16321 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Eventown Set Families -/

section IsEventown

/-- A finite family `ℱ` of finite subsets of `α` is an *eventown family* if every member of `ℱ`
has even cardinality and every pair of distinct members of `ℱ` has an even-sized intersection. -/
def IsEventown {α : Type*} (ℱ : Finset (Finset α)) : Prop := by
  classical
  exact (∀ A ∈ ℱ, Even #A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even #(A ∩ B)

/-- Definitional unfolding of `Finset.IsEventown` when `[DecidableEq α]` is available. -/
theorem isEventown_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ℱ.IsEventown = ((∀ A ∈ ℱ, Even #A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even #(A ∩ B)) := by
  unfold IsEventown
  congr!

/-- A family `ℱ` is eventown if and only if every (not necessarily distinct) pair `A, B ∈ ℱ` has
even-sized intersection. -/
@[simp, grind =]
theorem isEventown_iff_forall_even_inter {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} :
    ℱ.IsEventown ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, Even #(A ∩ B) := by
  rw [isEventown_def]
  refine ⟨fun ⟨hmem, hpair⟩ A hA B hB ↦ ?_, fun h ↦ ⟨fun A hA ↦ ?_, fun A hA B hB _ ↦ h A hA B hB⟩⟩
  · by_cases hAB : A = B
    · subst hAB
      simpa using hmem A hA
    · exact hpair A hA B hB hAB
  · simpa using h A hA A hA

/-- The empty family is vacuously an eventown family. -/
@[simp]
theorem isEventown_empty {α : Type*} : (∅ : Finset (Finset α)).IsEventown := by
  classical
  simp

/-- A singleton family `{A}` is eventown if and only if `A` has even cardinality. -/
@[simp]
theorem isEventown_singleton_iff {α : Type*} {A : Finset α} :
    ({A} : Finset (Finset α)).IsEventown ↔ Even #A := by
  classical
  simp

/-- Any subfamily of an eventown family is an eventown family. -/
theorem IsEventown.subset {α : Type*} {ℱ 𝒢 : Finset (Finset α)} (h𝒢 : 𝒢.IsEventown)
    (h : ℱ ⊆ 𝒢) : ℱ.IsEventown := by
  classical
  rw [isEventown_iff_forall_even_inter] at h𝒢 ⊢
  exact fun A hA B hB ↦ h𝒢 A (h hA) B (h hB)

/-- Every member of an eventown family has even cardinality. -/
theorem IsEventown.even_card {α : Type*} {ℱ : Finset (Finset α)} (hℱ : ℱ.IsEventown)
    {A : Finset α} (hA : A ∈ ℱ) : Even #A := by
  classical
  rw [isEventown_def] at hℱ
  exact hℱ.1 A hA

/-- Any two members (equal or distinct) of an eventown family have an even-sized intersection. -/
theorem IsEventown.even_card_inter {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsEventown) {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) : Even #(A ∩ B) :=
  isEventown_iff_forall_even_inter.mp hℱ A hA B hB

/-- Mapping an eventown family along an embedding of ground sets preserves `IsEventown`. -/
theorem IsEventown.image_map {α β : Type*} [DecidableEq β] {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsEventown) (f : α ↪ β) : (ℱ.image fun A ↦ A.map f).IsEventown := by
  classical
  rw [isEventown_iff_forall_even_inter]
  intro A' hA' B' hB'
  rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
  rw [← map_inter, card_map]
  exact hℱ.even_card_inter hA hB

end IsEventown

/-! ### 2. Oddtown Set Families -/

section IsOddtown

/-- A finite family `ℱ` of finite subsets of `α` is an *oddtown family* if every member of `ℱ`
has odd cardinality and every pair of distinct members of `ℱ` has an even-sized intersection. -/
def IsOddtown {α : Type*} (ℱ : Finset (Finset α)) : Prop := by
  classical
  exact (∀ A ∈ ℱ, Odd #A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even #(A ∩ B)

/-- Definitional unfolding of `Finset.IsOddtown` when `[DecidableEq α]` is available. -/
theorem isOddtown_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ℱ.IsOddtown = ((∀ A ∈ ℱ, Odd #A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even #(A ∩ B)) := by
  unfold IsOddtown
  congr!

/-- Explicit equivalence characterization of `Finset.IsOddtown`. -/
theorem isOddtown_iff {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} :
    ℱ.IsOddtown ↔ (∀ A ∈ ℱ, Odd #A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even #(A ∩ B) := by
  rw [isOddtown_def]

/-- The empty family is vacuously an oddtown family. -/
@[simp]
theorem isOddtown_empty {α : Type*} : (∅ : Finset (Finset α)).IsOddtown := by
  classical
  simp [isOddtown_iff]

/-- A singleton family `{A}` is oddtown if and only if `A` has odd cardinality. -/
@[simp]
theorem isOddtown_singleton_iff {α : Type*} {A : Finset α} :
    ({A} : Finset (Finset α)).IsOddtown ↔ Odd #A := by
  classical
  simp [isOddtown_iff]

/-- Any subfamily of an oddtown family is an oddtown family. -/
theorem IsOddtown.subset {α : Type*} {ℱ 𝒢 : Finset (Finset α)} (h𝒢 : 𝒢.IsOddtown)
    (h : ℱ ⊆ 𝒢) : ℱ.IsOddtown := by
  classical
  rw [isOddtown_iff] at h𝒢 ⊢
  exact ⟨fun A hA ↦ h𝒢.1 A (h hA), fun A hA B hB hAB ↦ h𝒢.2 A (h hA) B (h hB) hAB⟩

/-- Every member of an oddtown family has odd cardinality. -/
theorem IsOddtown.odd_card {α : Type*} {ℱ : Finset (Finset α)} (hℱ : ℱ.IsOddtown)
    {A : Finset α} (hA : A ∈ ℱ) : Odd #A := by
  classical
  exact (isOddtown_iff.mp hℱ).1 A hA

/-- Any two distinct members of an oddtown family have an even-sized intersection. -/
theorem IsOddtown.even_card_inter {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsOddtown) {A B : Finset α} (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hAB : A ≠ B) :
    Even #(A ∩ B) :=
  (isOddtown_iff.mp hℱ).2 A hA B hB hAB

/-- Mapping an oddtown family along an embedding of ground sets preserves `IsOddtown`. -/
theorem IsOddtown.image_map {α β : Type*} [DecidableEq β] {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsOddtown) (f : α ↪ β) : (ℱ.image fun A ↦ A.map f).IsOddtown := by
  classical
  rw [isOddtown_iff]
  refine ⟨fun A' hA' ↦ ?_, fun A' hA' B' hB' hne ↦ ?_⟩
  · rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    rw [card_map]
    exact hℱ.odd_card hA
  · rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
    rw [← map_inter, card_map]
    exact hℱ.even_card_inter hA hB fun hAB ↦ hne (congrArg (fun S : Finset α ↦ S.map f) hAB)

end IsOddtown

/-! ### 3. Unordered Odd-Intersection Pair Counts -/

section OddInterPairs

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The number `e(ℱ)` of unordered $2$-element subsets `{A, B} ⊆ ℱ` whose members have an
odd-sized intersection. -/
def oddInterPairs (ℱ : Finset (Finset α)) : ℕ :=
  #((ℱ.powersetCard 2).filter fun P ↦ ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Odd #(A ∩ B))

/-- Definitional unfolding of `Finset.oddInterPairs`. -/
theorem oddInterPairs_def (ℱ : Finset (Finset α)) :
    oddInterPairs ℱ =
      #((ℱ.powersetCard 2).filter fun P ↦ ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Odd #(A ∩ B)) :=
  rfl

/-- The empty family has zero odd-intersection pairs. -/
@[simp]
theorem oddInterPairs_empty : oddInterPairs (∅ : Finset (Finset α)) = 0 := by
  simp [oddInterPairs_def]

/-- Any singleton family has zero odd-intersection pairs. -/
@[simp]
theorem oddInterPairs_singleton (A : Finset α) :
    oddInterPairs ({A} : Finset (Finset α)) = 0 := by
  simp [oddInterPairs_def]

/-- Double counting ordered vs. unordered odd-intersection pairs: `2 * e(ℱ)` equals the number of
ordered distinct pairs `(A, B) ∈ ℱ.offDiag` with `Odd #(A ∩ B)`. -/
theorem two_mul_oddInterPairs_eq_card_offDiag (ℱ : Finset (Finset α)) :
    2 * oddInterPairs ℱ = #(ℱ.offDiag.filter fun p ↦ Odd #(p.1 ∩ p.2)) := by
  let S := (ℱ.powersetCard 2).filter fun P ↦ ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Odd #(A ∩ B)
  let D := ℱ.offDiag.filter fun p ↦ Odd #(p.1 ∩ p.2)
  change 2 * #S = #D
  have hmaps : ∀ p ∈ D, ({p.1, p.2} : Finset (Finset α)) ∈ S := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpoff, hpodd⟩
    rcases mem_offDiag.mp hpoff with ⟨hp1, hp2, hne⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩,
      p.1, by simp, p.2, by simp, hne, hpodd⟩
    intro X hX
    rcases mem_insert.mp hX with rfl | hX'
    · exact hp1
    · rw [mem_singleton.mp hX']
      exact hp2
  have hfiber : ∀ P ∈ S, #(D.filter fun p ↦ ({p.1, p.2} : Finset (Finset α)) = P) = 2 := by
    intro P hP
    rcases mem_filter.mp hP with ⟨hPpow, A, hAP, B, hBP, hAB, hodd⟩
    rcases mem_powersetCard.mp hPpow with ⟨hPsub, hPcard⟩
    have hPeq : ({A, B} : Finset (Finset α)) = P := by
      refine eq_of_subset_of_card_le ?_ (by rw [hPcard, card_pair hAB])
      intro X hX
      rcases mem_insert.mp hX with rfl | hX'
      · exact hAP
      · rwa [mem_singleton.mp hX']
    have hfeq : (D.filter fun p ↦ ({p.1, p.2} : Finset (Finset α)) = P) = {(A, B), (B, A)} := by
      ext ⟨X, Y⟩
      simp only [D, mem_filter, mem_offDiag, ← hPeq, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _, hXY⟩, _⟩, hpair⟩
        have hX : X ∈ ({A, B} : Finset (Finset α)) := hpair ▸ mem_insert_self X {Y}
        have hY : Y ∈ ({A, B} : Finset (Finset α)) :=
          hpair ▸ mem_insert_of_mem (mem_singleton_self Y)
        have hXmem : X = A ∨ X = B := by simpa using hX
        have hYmem : Y = A ∨ Y = B := by simpa using hY
        rcases hXmem with rfl | rfl <;> rcases hYmem with rfl | rfl
        · exact absurd rfl hXY
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hXY
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hPsub hAP, hPsub hBP, hAB⟩, hodd⟩, rfl⟩
        · exact ⟨⟨⟨hPsub hBP, hPsub hAP, hAB.symm⟩, by rwa [inter_comm]⟩, pair_comm X Y⟩
    rw [hfeq]
    exact card_pair fun h ↦ hAB (Prod.mk.inj h).1
  have hsum := card_eq_sum_card_fiberwise hmaps
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

/-- Monotonicity of `oddInterPairs` with respect to family inclusion. -/
theorem oddInterPairs_mono {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    oddInterPairs ℱ ≤ oddInterPairs 𝒢 :=
  card_le_card (filter_subset_filter _ (powersetCard_mono h))

/-- The number of odd-intersection pairs is at most `(#ℱ).choose 2`. -/
theorem oddInterPairs_le_choose_two (ℱ : Finset (Finset α)) :
    oddInterPairs ℱ ≤ (#ℱ).choose 2 :=
  (card_filter_le _ _).trans (by rw [card_powersetCard])

/-- Ground-set embeddings preserve the odd-intersection pair count `oddInterPairs`. -/
theorem oddInterPairs_image_map (f : α ↪ β) (ℱ : Finset (Finset α)) :
    oddInterPairs (ℱ.image fun A ↦ A.map f) = oddInterPairs ℱ := by
  have hmap_inj : Function.Injective (fun A : Finset α ↦ A.map f) := fun A B h ↦ by
    ext x
    simpa using congrArg (fun S : Finset β ↦ f x ∈ S) h
  suffices h2 : 2 * oddInterPairs (ℱ.image fun A ↦ A.map f) = 2 * oddInterPairs ℱ from
    Nat.mul_left_cancel zero_lt_two h2
  rw [two_mul_oddInterPairs_eq_card_offDiag, two_mul_oddInterPairs_eq_card_offDiag]
  symm
  refine card_bij (fun p _ ↦ (p.1.map f, p.2.map f)) ?_ ?_ ?_
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpoff, hpodd⟩
    rcases mem_offDiag.mp hpoff with ⟨hp1, hp2, hne⟩
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hp1, mem_image_of_mem _ hp2,
      fun h ↦ hne (hmap_inj h)⟩, ?_⟩
    rwa [← map_inter, card_map]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (hmap_inj (Prod.mk.inj h).1) (hmap_inj (Prod.mk.inj h).2)
  · intro q hq
    rcases mem_filter.mp hq with ⟨hqoff, hqodd⟩
    rcases mem_offDiag.mp hqoff with ⟨hq1, hq2, hne⟩
    rcases mem_image.mp hq1 with ⟨A, hA, hAq⟩
    rcases mem_image.mp hq2 with ⟨B, hB, hBq⟩
    refine ⟨(A, B), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hA, hB, fun hAB ↦ hne ?_⟩, ?_⟩,
      Prod.ext hAq hBq⟩
    · change A = B at hAB
      rw [← hAq, ← hBq, hAB]
    · rw [← hAq, ← hBq, ← map_inter, card_map] at hqodd
      exact hqodd

/-- For a family `ℱ` of even-sized subsets, `oddInterPairs ℱ = 0` holds if and only if `ℱ` is an
eventown family. -/
theorem oddInterPairs_eq_zero_iff_isEventown {ℱ : Finset (Finset α)}
    (hEven : ∀ A ∈ ℱ, Even #A) : oddInterPairs ℱ = 0 ↔ ℱ.IsEventown := by
  have h2 : oddInterPairs ℱ = 0 ↔ 2 * oddInterPairs ℱ = 0 := by omega
  rw [h2, two_mul_oddInterPairs_eq_card_offDiag, card_eq_zero, filter_eq_empty_iff, isEventown_def]
  refine ⟨fun h ↦ ⟨hEven, fun A hA B hB hAB ↦ ?_⟩, fun ⟨_, hpair⟩ p hp ↦ ?_⟩
  · have hp : (A, B) ∈ ℱ.offDiag := mem_offDiag.mpr ⟨hA, hB, hAB⟩
    exact Nat.not_odd_iff_even.mp (h hp)
  · rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
    exact Nat.not_odd_iff_even.mpr (hpair p.1 hp1 p.2 hp2 hne)

end OddInterPairs

/-! ### 4. Characteristic Vectors and Dot Products over `ZMod 2` -/

section ZModTwoIndicator

/-- The modulo-$2$ characteristic vector `α → ZMod 2` of a finite subset `A : Finset α`. -/
def zmodTwoIndicator {α : Type*} [DecidableEq α] (A : Finset α) : α → ZMod 2 :=
  fun i ↦ if i ∈ A then 1 else 0

/-- Definitional unfolding of `Finset.zmodTwoIndicator`. -/
theorem zmodTwoIndicator_def {α : Type*} [DecidableEq α] (A : Finset α) :
    zmodTwoIndicator A = fun i ↦ if i ∈ A then 1 else 0 :=
  rfl

/-- Coordinatewise evaluation of `Finset.zmodTwoIndicator`. -/
@[simp, grind =]
theorem zmodTwoIndicator_apply {α : Type*} [DecidableEq α] (A : Finset α) (i : α) :
    zmodTwoIndicator A i = if i ∈ A then 1 else 0 :=
  rfl

/-- The modulo-$2$ characteristic vector of the empty set is the zero vector. -/
@[simp]
theorem zmodTwoIndicator_empty {α : Type*} [DecidableEq α] :
    zmodTwoIndicator (∅ : Finset α) = 0 := by
  ext i
  simp

/-- The assignment `A ↦ zmodTwoIndicator A` is injective on `Finset α`. -/
theorem zmodTwoIndicator_injective {α : Type*} [DecidableEq α] :
    Function.Injective (zmodTwoIndicator (α := α)) := by
  intro A B h
  ext i
  have hi := congrFun h i
  simp only [zmodTwoIndicator_apply] at hi
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp_all

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

/-- Canonical bijection between `Finset α` and `α → ZMod 2` on a finite decidable type `α`. -/
def zmodTwoIndicatorEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    Finset α ≃ (α → ZMod 2) where
  toFun := zmodTwoIndicator
  invFun u := univ.filter fun i ↦ u i = 1
  left_inv A := by
    ext i
    simp
  right_inv u := by
    ext i
    simp only [zmodTwoIndicator_apply, mem_filter, mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (u i) with h0 | h1
    · simp [h0]
    · simp [h1]

@[simp]
theorem zmodTwoIndicatorEquiv_apply {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    zmodTwoIndicatorEquiv α A = zmodTwoIndicator A :=
  rfl

@[simp]
theorem zmodTwoIndicatorEquiv_symm_apply {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ZMod 2) :
    (zmodTwoIndicatorEquiv α).symm u = univ.filter (fun i ↦ u i = 1) :=
  rfl

/-- Over `ZMod 2`, the dot product of two characteristic vectors equals the modulo-$2$ cast of
their intersection cardinality. -/
theorem dotProduct_zmodTwoIndicator {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) :
    zmodTwoIndicator A ⬝ᵥ zmodTwoIndicator B = (#(A ∩ B) : ZMod 2) := by
  simp only [dotProduct]
  have hsum :
      (∑ i : α, zmodTwoIndicator A i * zmodTwoIndicator B i) =
        ∑ i : α, if i ∈ A ∩ B then (1 : ZMod 2) else 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]
  rw [hsum, sum_boole, filter_mem_eq_inter, univ_inter]

/-- Over `ZMod 2`, the dot product of `zmodTwoIndicator A` with the all-ones vector `1` equals the
modulo-$2$ cast of `#A`. -/
theorem dotProduct_zmodTwoIndicator_one {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    zmodTwoIndicator A ⬝ᵥ 1 = (#A : ZMod 2) := by
  have huniv : zmodTwoIndicator (univ : Finset α) = 1 := by
    ext i
    simp
  rw [← huniv, dotProduct_zmodTwoIndicator, inter_univ]

/-- `#(A ∩ B)` is even if and only if `zmodTwoIndicator A ⬝ᵥ zmodTwoIndicator B = 0`. -/
theorem even_card_inter_iff_dotProduct_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} :
    Even #(A ∩ B) ↔ zmodTwoIndicator A ⬝ᵥ zmodTwoIndicator B = 0 := by
  rw [dotProduct_zmodTwoIndicator, ZMod.natCast_eq_zero_iff_even]

/-- `#(A ∩ B)` is odd if and only if `zmodTwoIndicator A ⬝ᵥ zmodTwoIndicator B = 1`. -/
theorem odd_card_inter_iff_dotProduct_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} :
    Odd #(A ∩ B) ↔ zmodTwoIndicator A ⬝ᵥ zmodTwoIndicator B = 1 := by
  rw [dotProduct_zmodTwoIndicator, ← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
  rcases zmod2_eq_zero_or_one (#(A ∩ B) : ZMod 2) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- `#A` is even if and only if `zmodTwoIndicator A ⬝ᵥ 1 = 0`. -/
theorem even_card_iff_dotProduct_one_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset α} :
    Even #A ↔ zmodTwoIndicator A ⬝ᵥ 1 = 0 := by
  rw [dotProduct_zmodTwoIndicator_one, ZMod.natCast_eq_zero_iff_even]

end ZModTwoIndicator

/-! ### 5. Classical Oddtown Theorem and Extremal Singleton Family -/

section OddtownBound

/-- The modulo-$2$ characteristic vectors of the members of an oddtown family are linearly
independent over `ZMod 2`. -/
theorem IsOddtown.linearIndependent_zmodTwoIndicator {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsOddtown) :
    LinearIndependent (ZMod 2) (fun A : ℱ ↦ zmodTwoIndicator A.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg B
  let U : Finset α := ℱ.biUnion id
  have hsum_zero :
      ∑ i ∈ U, (∑ A : ℱ, g A • zmodTwoIndicator A.val) i * zmodTwoIndicator B.val i = 0 := by
    rw [hg]
    simp
  have hswap :
      (∑ i ∈ U, (∑ A : ℱ, g A • zmodTwoIndicator A.val) i * zmodTwoIndicator B.val i) =
        ∑ A : ℱ, g A * ∑ i ∈ U, zmodTwoIndicator A.val i * zmodTwoIndicator B.val i := by
    simp_rw [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun A _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hinterU : ∀ A : ℱ,
      (∑ i ∈ U, zmodTwoIndicator A.val i * zmodTwoIndicator B.val i) =
        (#(A.val ∩ B.val) : ZMod 2) := by
    intro A
    have hsub : A.val ∩ B.val ⊆ U :=
      inter_subset_left.trans (subset_biUnion_of_mem id A.property)
    have hboole :
        (∑ i ∈ U, zmodTwoIndicator A.val i * zmodTwoIndicator B.val i) =
          ∑ i ∈ U, if i ∈ A.val ∩ B.val then (1 : ZMod 2) else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [zmodTwoIndicator_apply, mem_inter]
      by_cases hAi : i ∈ A.val <;> by_cases hBi : i ∈ B.val <;> simp [hAi, hBi]
    rw [hboole, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  rw [hswap] at hsum_zero
  have hterm : ∀ A : ℱ,
      g A * (∑ i ∈ U, zmodTwoIndicator A.val i * zmodTwoIndicator B.val i) =
        if A = B then g B else 0 := by
    intro A
    rw [hinterU]
    by_cases hAB : A = B
    · subst hAB
      have hodd : ¬ Even #A.val := Nat.not_even_iff_odd.mpr (hℱ.odd_card A.property)
      have hne0 : (#A.val : ZMod 2) ≠ 0 := fun h0 ↦ hodd (ZMod.natCast_eq_zero_iff_even.mp h0)
      have h1 : (#A.val : ZMod 2) = 1 := (zmod2_eq_zero_or_one _).resolve_left hne0
      simp [h1]
    · have hev : (#(A.val ∩ B.val) : ZMod 2) = 0 :=
        ZMod.natCast_eq_zero_iff_even.mpr
          (hℱ.even_card_inter A.property B.property fun hval ↦ hAB (Subtype.ext hval))
      simp [hAB, hev]
  simp_rw [hterm] at hsum_zero
  simpa using hsum_zero

/-- **Classical Oddtown Theorem**: every oddtown family on a finite ground type `α` has cardinality
at most `Fintype.card α`. -/
theorem IsOddtown.card_le {α : Type*} [Fintype α] {ℱ : Finset (Finset α)} (hℱ : ℱ.IsOddtown) :
    #ℱ ≤ Fintype.card α := by
  classical
  have hli := hℱ.linearIndependent_zmodTwoIndicator.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hli

/-- The family of all singleton subsets `{i}` of `Fin n`, attaining the oddtown bound `n`. -/
def finSingletons (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.image fun i : Fin n ↦ {i}

/-- Definitional unfolding of `Finset.finSingletons`. -/
theorem finSingletons_def (n : ℕ) :
    finSingletons n = univ.image fun i : Fin n ↦ {i} :=
  rfl

/-- For every `n : ℕ`, `finSingletons n` is an oddtown family on `Fin n`. -/
theorem isOddtown_finSingletons (n : ℕ) : (finSingletons n).IsOddtown := by
  rw [isOddtown_iff]
  refine ⟨fun A hA ↦ ?_, fun A hA B hB hne ↦ ?_⟩
  · rcases mem_image.mp hA with ⟨i, _, rfl⟩
    simp
  · rcases mem_image.mp hA with ⟨i, _, rfl⟩
    rcases mem_image.mp hB with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg singleton h)
    have hinter : ({i} ∩ {j} : Finset (Fin n)) = ∅ := by
      ext x
      simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl
      exact hij
    simp [hinter]

/-- The singleton family `finSingletons n` has exact cardinality `n`. -/
@[simp]
theorem card_finSingletons (n : ℕ) : #(finSingletons n) = n := by
  rw [finSingletons_def, card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]

end OddtownBound

/-! ### 6. Extremal Paired-Blocks Eventown Construction and Four-Element Benchmarks -/

section PairedEventown

/-- The `j`-th disjoint $2$-element block `{2 * j, 2 * j + 1}` inside `Fin n` for
`j : Fin (n / 2)`. -/
def pairedEventownBlock {n : ℕ} (j : Fin (n / 2)) : Finset (Fin n) :=
  {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩}

private lemma card_pairedEventownBlock {n : ℕ} (j : Fin (n / 2)) :
    #(pairedEventownBlock j) = 2 := by
  refine card_pair ?_
  intro h
  have hv : 2 * j.val = 2 * j.val + 1 := congrArg Fin.val h
  omega

private lemma disjoint_pairedEventownBlock {n : ℕ} {j₁ j₂ : Fin (n / 2)} (hne : j₁ ≠ j₂) :
    Disjoint (pairedEventownBlock j₁) (pairedEventownBlock j₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  simp only [pairedEventownBlock, mem_insert, mem_singleton] at hx₁ hx₂
  have h1 : x.val = 2 * j₁.val ∨ x.val = 2 * j₁.val + 1 := by
    rcases hx₁ with rfl | rfl <;> simp
  have h2 : x.val = 2 * j₂.val ∨ x.val = 2 * j₂.val + 1 := by
    rcases hx₂ with rfl | rfl <;> simp
  exact hne (Fin.ext (by omega))

private lemma biUnion_pairedEventownBlock_inter {n : ℕ} (J₁ J₂ : Finset (Fin (n / 2))) :
    (J₁.biUnion pairedEventownBlock) ∩ (J₂.biUnion pairedEventownBlock) =
      (J₁ ∩ J₂).biUnion pairedEventownBlock := by
  ext x
  simp only [mem_inter, mem_biUnion]
  refine ⟨?_, fun ⟨j, ⟨hj₁, hj₂⟩, hxj⟩ ↦ ⟨⟨j, hj₁, hxj⟩, ⟨j, hj₂, hxj⟩⟩⟩
  rintro ⟨⟨j₁, hj₁, hxj₁⟩, ⟨j₂, hj₂, hxj₂⟩⟩
  by_cases h12 : j₁ = j₂
  · subst h12
    exact ⟨j₁, ⟨hj₁, hj₂⟩, hxj₁⟩
  · exact False.elim (disjoint_left.mp (disjoint_pairedEventownBlock h12) hxj₁ hxj₂)

/-- The extremal paired-block eventown family on `Fin n`, consisting of all unions of subsets of
the `n / 2` disjoint pairs `{2 * j, 2 * j + 1}`. -/
def pairedEventownFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin (n / 2))).powerset.image fun J ↦ J.biUnion pairedEventownBlock

/-- Definitional unfolding of `Finset.pairedEventownFamily`. -/
theorem pairedEventownFamily_def (n : ℕ) :
    pairedEventownFamily n =
      (univ : Finset (Fin (n / 2))).powerset.image fun J ↦ J.biUnion pairedEventownBlock :=
  rfl

/-- For every `n : ℕ`, `pairedEventownFamily n` is an eventown family on `Fin n`. -/
theorem isEventown_pairedEventownFamily (n : ℕ) : (pairedEventownFamily n).IsEventown := by
  rw [isEventown_iff_forall_even_inter]
  intro A hA B hB
  rcases mem_image.mp hA with ⟨J₁, _, rfl⟩
  rcases mem_image.mp hB with ⟨J₂, _, rfl⟩
  rw [biUnion_pairedEventownBlock_inter, card_biUnion]
  · simp only [card_pairedEventownBlock, sum_const, smul_eq_mul]
    exact ⟨#(J₁ ∩ J₂), by omega⟩
  · intro j₁ _ j₂ _ hne
    exact disjoint_pairedEventownBlock hne

/-- The paired-block eventown family `pairedEventownFamily n` has exact cardinality
`2 ^ (n / 2)`. -/
@[simp]
theorem card_pairedEventownFamily (n : ℕ) : #(pairedEventownFamily n) = 2 ^ (n / 2) := by
  rw [pairedEventownFamily_def, card_image_of_injective]
  · rw [card_powerset, card_univ, Fintype.card_fin]
  · intro J₁ J₂ h
    dsimp only at h
    ext j
    have hmem : ∀ J : Finset (Fin (n / 2)),
        (⟨2 * j.val, by omega⟩ : Fin n) ∈ J.biUnion pairedEventownBlock ↔ j ∈ J := by
      intro J
      rw [mem_biUnion]
      refine ⟨fun ⟨j', hj', hxj'⟩ ↦ ?_, fun hj ↦ ⟨j, hj, by simp [pairedEventownBlock]⟩⟩
      have hjeq : j = j' := by
        by_contra hne
        exact disjoint_left.mp (disjoint_pairedEventownBlock hne)
          (by simp [pairedEventownBlock]) hxj'
      rwa [hjeq]
    rw [← hmem J₁, ← hmem J₂, h]

/-- Positive benchmark on `Fin 4`: `pairedEventownFamily 4` is eventown of size `4` with `0`
odd-intersection pairs. -/
theorem isEventown_pairedEventownFamily_four :
    (pairedEventownFamily 4).IsEventown ∧
      #(pairedEventownFamily 4) = 4 ∧
      oddInterPairs (pairedEventownFamily 4) = 0 := by
  refine ⟨isEventown_pairedEventownFamily 4, by norm_num [card_pairedEventownFamily], ?_⟩
  exact (oddInterPairs_eq_zero_iff_isEventown
    (fun _ hA ↦ (isEventown_pairedEventownFamily 4).even_card hA)).mpr
    (isEventown_pairedEventownFamily 4)

/-- Negative benchmark on `Fin 4`: the overlapping pair family `{{0, 1}, {1, 2}}` consists of
even-sized subsets of `Fin 4`, is not eventown, and has `oddInterPairs = 1`. -/
theorem not_isEventown_overlapping_pairs_fin_four :
    (∀ A ∈ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))), Even #A) ∧
      ¬ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))).IsEventown ∧
      oddInterPairs ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))) = 1 := by
  rw [isEventown_iff_forall_even_inter]
  decide

/-- Negative benchmark on `Fin 4`: the odd-sized singleton family `{{0, 1, 2}}` satisfies
`oddInterPairs = 0` yet is not eventown, witnessing that the even-member hypothesis in
`oddInterPairs_eq_zero_iff_isEventown` cannot be dropped. -/
theorem oddInterPairs_singleton_three_fin_four_and_not_isEventown :
    oddInterPairs ({{0, 1, 2}} : Finset (Finset (Fin 4))) = 0 ∧
      ¬ ({{0, 1, 2}} : Finset (Finset (Fin 4))).IsEventown := by
  rw [isEventown_iff_forall_even_inter]
  decide

end PairedEventown

/-! ### 7. O'Neill's Eventown Supersaturation Conjecture (2023) -/

section ONeillConjecture

/-- Pointwise form of **O'Neill's Eventown Supersaturation Conjecture** at `(n, s)`
(Jason O'Neill, "A short note on supersaturation for oddtown and eventown",
*Discrete Applied Mathematics* 334 (2023), 63–67): whenever `1 ≤ s ≤ 2 ^ (n / 2) - 2 ^ (n / 4)`,
every family `ℱ` of `2 ^ (n / 2) + s` even-sized subsets of `Fin n` has at least
`s * 2 ^ (n / 2 - 1)` odd-intersection pairs. -/
def ONeillEventownConjectureAt (n s : ℕ) : Prop :=
  1 ≤ s → s ≤ 2 ^ (n / 2) - 2 ^ (n / 4) →
    ∀ ℱ : Finset (Finset (Fin n)), (∀ A ∈ ℱ, Even #A) → #ℱ = 2 ^ (n / 2) + s →
      s * 2 ^ (n / 2 - 1) ≤ oddInterPairs ℱ

/-- Definitional unfolding of `Finset.ONeillEventownConjectureAt`. -/
theorem oNeillEventownConjectureAt_def (n s : ℕ) :
    ONeillEventownConjectureAt n s =
      (1 ≤ s → s ≤ 2 ^ (n / 2) - 2 ^ (n / 4) →
        ∀ ℱ : Finset (Finset (Fin n)), (∀ A ∈ ℱ, Even #A) → #ℱ = 2 ^ (n / 2) + s →
          s * 2 ^ (n / 2 - 1) ≤ oddInterPairs ℱ) :=
  rfl

/-- Explicit equivalence characterization of `Finset.ONeillEventownConjectureAt`. -/
@[simp]
theorem oNeillEventownConjectureAt_iff {n s : ℕ} :
    ONeillEventownConjectureAt n s ↔
      (1 ≤ s → s ≤ 2 ^ (n / 2) - 2 ^ (n / 4) →
        ∀ ℱ : Finset (Finset (Fin n)), (∀ A ∈ ℱ, Even #A) → #ℱ = 2 ^ (n / 2) + s →
          s * 2 ^ (n / 2 - 1) ≤ oddInterPairs ℱ) :=
  Iff.rfl

/-- **O'Neill's Eventown Supersaturation Conjecture** (Jason O'Neill, "A short note on
supersaturation for oddtown and eventown", *Discrete Applied Mathematics* 334 (2023), 63–67):
`ONeillEventownConjectureAt n s` holds for all `n, s : ℕ`. -/
def ONeillEventownConjecture : Prop :=
  ∀ n s : ℕ, ONeillEventownConjectureAt n s

/-- Definitional unfolding of `Finset.ONeillEventownConjecture`. -/
theorem oNeillEventownConjecture_def :
    ONeillEventownConjecture = ∀ n s : ℕ, ONeillEventownConjectureAt n s :=
  rfl

/-- Explicit expanded equivalence characterization of `Finset.ONeillEventownConjecture`. -/
@[simp]
theorem oNeillEventownConjecture_iff :
    ONeillEventownConjecture ↔
      ∀ n s : ℕ, 1 ≤ s → s ≤ 2 ^ (n / 2) - 2 ^ (n / 4) →
        ∀ ℱ : Finset (Finset (Fin n)), (∀ A ∈ ℱ, Even #A) → #ℱ = 2 ^ (n / 2) + s →
          s * 2 ^ (n / 2 - 1) ≤ oddInterPairs ℱ :=
  Iff.rfl

/-- Unconditional boundary verification of O'Neill's conjecture for all `n ≤ 2`. -/
theorem oNeillEventownConjectureAt_of_le_two {n : ℕ} (hn : n ≤ 2) (s : ℕ) :
    ONeillEventownConjectureAt n s := by
  intro hs1 hs2 ℱ hEven hcard
  interval_cases n
  · omega
  · omega
  · have hs_eq : s = 1 := by omega
    have hsub : ℱ ⊆ (univ : Finset (Finset (Fin 2))).filter fun A ↦ Even #A :=
      fun A hA ↦ mem_filter.mpr ⟨mem_univ A, hEven A hA⟩
    have hle : #ℱ ≤ 2 :=
      (card_le_card hsub).trans_eq
        (show #((univ : Finset (Finset (Fin 2))).filter fun A ↦ Even #A) = 2 by decide)
    omega

end ONeillConjecture

end Finset
