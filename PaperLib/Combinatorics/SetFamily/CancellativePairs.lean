module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Positivity

/-!
# Cancellative Pairs, Recovering Pairs, Growth Rates, and the Sandglass Conjecture

This module develops cancellative and recovering pairs of finite set families, complementation
duality with union–intersection determining pairs (via `Finset.complFamily` from
`PaperLib.Combinatorics.Hypergraph.SpernerDuality`), direct products, supermultiplicativity,
Fekete growth rates, the disjoint-halves construction, the canonical open Sandglass Conjecture
(and its unconditional proof for `n ≤ 2`), and concrete separating and negative witnesses.

## Main declarations

* `Finset.IsCancellativePair`, `Finset.isCancellativePair_iff_sdiff`,
  `Finset.IsCancellativePair.card_le_pow_sub`, `Finset.IsCancellativePair.map_equiv`,
  `Finset.prodPairFin`, `Finset.IsCancellativePair.prodPairFin`: cancellative pairs and products.
* `Finset.IsRecoveringPair`, `Finset.IsRecoveringPair.isCancellativePair`,
  `Finset.IsRecoveringPair.map_equiv`, `Finset.IsRecoveringPair.prodPairFin`,
  `Finset.IsUnionInterDetPair`,
  `Finset.isRecoveringPair_iff_isUnionInterDetPair_complFamily`: recovering duality.
* `Finset.maxCancellativePairProd`, `Finset.maxRecoveringPairProd`,
  `Finset.symmetricCancellativeMax`, `Finset.cancellativeGrowthRate`,
  `Finset.recoveringGrowthRate`, `Finset.tendsto_cancellativeGrowthRate`,
  `Finset.tendsto_recoveringGrowthRate`: extremal products and Fekete growth rates.
* `Finset.disjointLeftFamily`, `Finset.disjointRightFamily`, `Finset.SandglassConjectureAt`,
  `Finset.SandglassConjecture`, `Finset.sandglassConjectureAt_of_le_two`,
  `Finset.recoveringGrowthRate_eq_two_of_sandglassConjecture`: Sandglass Conjecture and base cases.
* `Finset.singletonsFinThree`, `Finset.isCancellativePair_singletonsFinThree`,
  `Finset.not_isRecoveringPair_singletonsFinThree`,
  `Finset.three_rpow_two_thirds_le_cancellativeGrowthRate`,
  `Finset.not_isCancellativePair_witness`: separating and negative witnesses.

## References

* Yijia Fang, Hao Huang, *On cancellative pairs of families of subsets*, arXiv:2609.01483 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Finset

/-! ### 1. Cancellative pairs -/

section CancellativePair

variable {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}

/-- A pair `(𝒜, ℬ)` of finite set families is **cancellative** if every `B ∈ ℬ` acts injectively
on `𝒜` by union (`A₁ ∪ B = A₂ ∪ B → A₁ = A₂`) and every `A ∈ 𝒜` acts injectively on `ℬ` by
union (`A ∪ B₁ = A ∪ B₂ → B₁ = B₂`). -/
def IsCancellativePair (𝒜 ℬ : Finset (Finset α)) : Prop :=
  (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B : Finset α⦄, B ∈ ℬ →
    A₁ ∪ B = A₂ ∪ B → A₁ = A₂) ∧
  (∀ ⦃A : Finset α⦄, A ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
    A ∪ B₁ = A ∪ B₂ → B₁ = B₂)

/-- Definitional unfolding of `Finset.IsCancellativePair`. -/
theorem isCancellativePair_def (𝒜 ℬ : Finset (Finset α)) :
    IsCancellativePair 𝒜 ℬ = ((∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 →
      ∀ ⦃B : Finset α⦄, B ∈ ℬ → A₁ ∪ B = A₂ ∪ B → A₁ = A₂) ∧
      (∀ ⦃A : Finset α⦄, A ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
        A ∪ B₁ = A ∪ B₂ → B₁ = B₂)) := rfl

/-- Characterization of `Finset.IsCancellativePair`. -/
@[simp, grind =] theorem isCancellativePair_iff :
    IsCancellativePair 𝒜 ℬ ↔ (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 →
      ∀ ⦃B : Finset α⦄, B ∈ ℬ → A₁ ∪ B = A₂ ∪ B → A₁ = A₂) ∧
      (∀ ⦃A : Finset α⦄, A ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
        A ∪ B₁ = A ∪ B₂ → B₁ = B₂) := Iff.rfl

private lemma union_eq_union_iff_sdiff_eq_sdiff (X Y Z : Finset α) :
    X ∪ Z = Y ∪ Z ↔ X \ Z = Y \ Z :=
  ⟨fun h ↦ by simpa [union_sdiff_distrib] using congrArg (· \ Z) h,
   fun h ↦ by simpa [sdiff_union_self_eq_union] using congrArg (· ∪ Z) h⟩

/-- A pair `(𝒜, ℬ)` is cancellative if and only if cross-differences `A \ B` uniquely recover `A`
for fixed `B ∈ ℬ` and `B \ A` uniquely recover `B` for fixed `A ∈ 𝒜`. -/
theorem isCancellativePair_iff_sdiff :
    IsCancellativePair 𝒜 ℬ ↔
      (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B : Finset α⦄, B ∈ ℬ →
        A₁ \ B = A₂ \ B → A₁ = A₂) ∧
      (∀ ⦃A : Finset α⦄, A ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
        B₁ \ A = B₂ \ A → B₁ = B₂) := by
  simp only [isCancellativePair_iff]; refine and_congr ?_ ?_
  · constructor <;> intro h A₁ A₂ hA₁ hA₂ B hB hEq
    · exact h hA₁ hA₂ hB ((union_eq_union_iff_sdiff_eq_sdiff A₁ A₂ B).mpr hEq)
    · exact h hA₁ hA₂ hB ((union_eq_union_iff_sdiff_eq_sdiff A₁ A₂ B).mp hEq)
  · constructor <;> intro h A hA B₁ B₂ hB₁ hB₂ hEq
    · refine h hA hB₁ hB₂ ?_; rw [union_comm A B₁, union_comm A B₂]
      exact (union_eq_union_iff_sdiff_eq_sdiff B₁ B₂ A).mpr hEq
    · refine h hA hB₁ hB₂ ?_; rw [union_comm A B₁, union_comm A B₂] at hEq
      exact (union_eq_union_iff_sdiff_eq_sdiff B₁ B₂ A).mp hEq

/-- Swapping `𝒜` and `ℬ` preserves `Finset.IsCancellativePair`. -/
theorem IsCancellativePair.symm (h : IsCancellativePair 𝒜 ℬ) : IsCancellativePair ℬ 𝒜 := by
  refine ⟨?_, ?_⟩
  · intro B₁ B₂ hB₁ hB₂ A hA hEq
    rw [union_comm B₁ A, union_comm B₂ A] at hEq; exact h.2 hA hB₁ hB₂ hEq
  · intro B hB A₁ A₂ hA₁ hA₂ hEq
    rw [union_comm B A₁, union_comm B A₂] at hEq; exact h.1 hA₁ hA₂ hB hEq

/-- Passing to subfamilies preserves `Finset.IsCancellativePair`. -/
theorem IsCancellativePair.mono {𝒜' ℬ' : Finset (Finset α)} (h : IsCancellativePair 𝒜 ℬ)
    (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ' ⊆ ℬ) : IsCancellativePair 𝒜' ℬ' :=
  ⟨fun _ _ hA₁ hA₂ _ hB ↦ h.1 (h𝒜 hA₁) (h𝒜 hA₂) (hℬ hB),
   fun _ hA _ _ hB₁ hB₂ ↦ h.2 (h𝒜 hA) (hℬ hB₁) (hℬ hB₂)⟩

/-- Any pair with empty left family is vacuously cancellative. -/
theorem isCancellativePair_empty_left (ℬ : Finset (Finset α)) :
    IsCancellativePair (∅ : Finset (Finset α)) ℬ := by simp

/-- Any pair with empty right family is vacuously cancellative. -/
theorem isCancellativePair_empty_right (𝒜 : Finset (Finset α)) :
    IsCancellativePair 𝒜 (∅ : Finset (Finset α)) := by simp

/-- If `(𝒜, ℬ)` is cancellative on a finite ground type `α` and `A ∈ 𝒜`, then
`#ℬ ≤ 2 ^ (Fintype.card α - #A)`. -/
theorem IsCancellativePair.card_le_pow_sub [Fintype α] (h : IsCancellativePair 𝒜 ℬ)
    {A : Finset α} (hA : A ∈ 𝒜) : #ℬ ≤ 2 ^ (Fintype.card α - #A) := by
  have hinj : Set.InjOn (· \ A) ℬ := fun B₁ hB₁ B₂ hB₂ hEq ↦
    (isCancellativePair_iff_sdiff.mp h).2 hA hB₁ hB₂ hEq
  have hsub : ℬ.image (· \ A) ⊆ Aᶜ.powerset := fun S hS ↦ by
    obtain ⟨B, _, rfl⟩ := mem_image.mp hS
    rw [mem_powerset, subset_compl_iff_disjoint_right]; exact disjoint_sdiff_self_left
  calc #ℬ = #(ℬ.image (· \ A)) := (card_image_of_injOn hinj).symm
    _ ≤ #(Aᶜ.powerset) := card_le_card hsub
    _ = 2 ^ #Aᶜ := card_powerset Aᶜ
    _ = 2 ^ (Fintype.card α - #A) := by rw [card_compl]

/-- Symmetric slice bound: if `(𝒜, ℬ)` is cancellative on a finite ground type `α` and `B ∈ ℬ`,
then `#𝒜 ≤ 2 ^ (Fintype.card α - #B)`. -/
theorem IsCancellativePair.card_le_pow_sub_left [Fintype α] (h : IsCancellativePair 𝒜 ℬ)
    {B : Finset α} (hB : B ∈ ℬ) : #𝒜 ≤ 2 ^ (Fintype.card α - #B) :=
  h.symm.card_le_pow_sub hB

/-- Equivalence invariance of `Finset.IsCancellativePair`: transporting `(𝒜, ℬ)` along `e : α ≃ β`
preserves cancellativeness. -/
theorem IsCancellativePair.map_equiv {β : Type*} [DecidableEq β]
    (h : IsCancellativePair 𝒜 ℬ) (e : α ≃ β) :
    IsCancellativePair (𝒜.map e.finsetCongr.toEmbedding) (ℬ.map e.finsetCongr.toEmbedding) := by
  rw [isCancellativePair_iff]; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩ _ ⟨B, hB, rfl⟩ hEq
    rw [← map_union, ← map_union] at hEq
    exact congrArg (Finset.map e.toEmbedding) (h.1 hA₁ hA₂ hB (map_injective e.toEmbedding hEq))
  · rintro _ ⟨A, hA, rfl⟩ _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩ hEq
    rw [← map_union, ← map_union] at hEq
    exact congrArg (Finset.map e.toEmbedding) (h.2 hA hB₁ hB₂ (map_injective e.toEmbedding hEq))

end CancellativePair

/-! ### 2. Direct product construction on `Fin (m + n)` -/

section ProductPair

/-- Direct product of set families `𝒜₁` on `Fin m` and `𝒜₂` on `Fin n`, formed by pushing
`A₁.disjSum A₂` forward along `finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)`. -/
def prodPairFin (m n : ℕ) (𝒜₁ : Finset (Finset (Fin m))) (𝒜₂ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin (m + n))) :=
  (𝒜₁ ×ˢ 𝒜₂).image fun p ↦ (p.1.disjSum p.2).map finSumFinEquiv.toEmbedding

/-- Definitional unfolding of `Finset.prodPairFin`. -/
theorem prodPairFin_def (m n : ℕ) (𝒜₁ : Finset (Finset (Fin m)))
    (𝒜₂ : Finset (Finset (Fin n))) :
    prodPairFin m n 𝒜₁ 𝒜₂ =
      (𝒜₁ ×ˢ 𝒜₂).image fun p ↦ (p.1.disjSum p.2).map finSumFinEquiv.toEmbedding := rfl

/-- Membership characterization for `Finset.prodPairFin`. -/
@[simp, grind =]
theorem mem_prodPairFin {m n : ℕ} {𝒜₁ : Finset (Finset (Fin m))}
    {𝒜₂ : Finset (Finset (Fin n))} {S : Finset (Fin (m + n))} :
    S ∈ prodPairFin m n 𝒜₁ 𝒜₂ ↔
      ∃ A₁ ∈ 𝒜₁, ∃ A₂ ∈ 𝒜₂, (A₁.disjSum A₂).map finSumFinEquiv.toEmbedding = S := by
  simp only [prodPairFin_def, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

private lemma prodPairFinMap_injective (m n : ℕ) :
    Function.Injective (fun p : Finset (Fin m) × Finset (Fin n) ↦
      (p.1.disjSum p.2).map finSumFinEquiv.toEmbedding) := fun p q hpq ↦ by
  have hlr := disjSum_inj.mp (map_injective finSumFinEquiv.toEmbedding hpq)
  exact Prod.ext hlr.1 hlr.2

/-- Cardinality of `Finset.prodPairFin`: `#(prodPairFin m n 𝒜₁ 𝒜₂) = #𝒜₁ * #𝒜₂`. -/
@[simp]
theorem card_prodPairFin (m n : ℕ) (𝒜₁ : Finset (Finset (Fin m)))
    (𝒜₂ : Finset (Finset (Fin n))) : #(prodPairFin m n 𝒜₁ 𝒜₂) = #𝒜₁ * #𝒜₂ := by
  rw [prodPairFin_def, card_image_of_injective _ (prodPairFinMap_injective m n), card_product]

private lemma disjSum_union_disjSum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s₁ s₂ : Finset α) (t₁ t₂ : Finset β) :
    s₁.disjSum t₁ ∪ s₂.disjSum t₂ = (s₁ ∪ s₂).disjSum (t₁ ∪ t₂) := by ext x; cases x <;> simp

private lemma disjSum_sdiff_disjSum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s₁ s₂ : Finset α) (t₁ t₂ : Finset β) :
    s₁.disjSum t₁ \ s₂.disjSum t₂ = (s₁ \ s₂).disjSum (t₁ \ t₂) := by ext x; cases x <;> simp

private lemma map_finSumFinEquiv_disjSum_eq (m n : ℕ) (𝒜₁ : Finset (Finset (Fin m)))
    (𝒜₂ : Finset (Finset (Fin n))) :
    ((𝒜₁ ×ˢ 𝒜₂).image fun p ↦ p.1.disjSum p.2).map finSumFinEquiv.finsetCongr.toEmbedding =
      prodPairFin m n 𝒜₁ 𝒜₂ := by
  ext S; simp only [mem_map, mem_image, mem_product, Prod.exists, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply, mem_prodPairFin]
  exact ⟨fun ⟨_, ⟨A₁, A₂, ⟨h₁, h₂⟩, rfl⟩, hS⟩ ↦ ⟨A₁, h₁, A₂, h₂, hS⟩,
    fun ⟨A₁, h₁, A₂, h₂, hS⟩ ↦ ⟨A₁.disjSum A₂, ⟨A₁, A₂, ⟨h₁, h₂⟩, rfl⟩, hS⟩⟩

/-- The direct product `prodPairFin` of two cancellative pairs is a cancellative pair. -/
theorem IsCancellativePair.prodPairFin {m n : ℕ}
    {𝒜₁ ℬ₁ : Finset (Finset (Fin m))} {𝒜₂ ℬ₂ : Finset (Finset (Fin n))}
    (h₁ : IsCancellativePair 𝒜₁ ℬ₁) (h₂ : IsCancellativePair 𝒜₂ ℬ₂) :
    IsCancellativePair (prodPairFin m n 𝒜₁ 𝒜₂) (prodPairFin m n ℬ₁ ℬ₂) := by
  have hsum : IsCancellativePair ((𝒜₁ ×ˢ 𝒜₂).image fun p ↦ p.1.disjSum p.2)
      ((ℬ₁ ×ˢ ℬ₂).image fun p ↦ p.1.disjSum p.2) := by
    rw [isCancellativePair_iff]; simp only [mem_image, mem_product, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨A₁, A₂, ⟨hA₁, hA₂⟩, rfl⟩ ⟨A₁', A₂', ⟨hA₁', hA₂'⟩, rfl⟩
        _ ⟨B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩ hEq
      rw [disjSum_union_disjSum, disjSum_union_disjSum, disjSum_inj] at hEq
      rw [h₁.1 hA₁ hA₁' hB₁ hEq.1, h₂.1 hA₂ hA₂' hB₂ hEq.2]
    · rintro _ ⟨A₁, A₂, ⟨hA₁, hA₂⟩, rfl⟩ _ _
        ⟨B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩ ⟨B₁', B₂', ⟨hB₁', hB₂'⟩, rfl⟩ hEq
      rw [disjSum_union_disjSum, disjSum_union_disjSum, disjSum_inj] at hEq
      rw [h₁.2 hA₁ hB₁ hB₁' hEq.1, h₂.2 hA₂ hB₂ hB₂' hEq.2]
  simpa only [map_finSumFinEquiv_disjSum_eq] using hsum.map_equiv finSumFinEquiv

end ProductPair

/-! ### 3. Recovering pairs and complementation duality -/

section RecoveringPair

variable {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}

/-- A pair `(𝒜, ℬ)` of finite set families is **recovering** if the pairwise differences
`A \ B` uniquely determine `A ∈ 𝒜` (`A₁ \ B₁ = A₂ \ B₂ → A₁ = A₂`) and `B \ A` uniquely
determine `B ∈ ℬ` (`B₁ \ A₁ = B₂ \ A₂ → B₁ = B₂`). -/
def IsRecoveringPair (𝒜 ℬ : Finset (Finset α)) : Prop :=
  (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
    A₁ \ B₁ = A₂ \ B₂ → A₁ = A₂) ∧
  (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
    B₁ \ A₁ = B₂ \ A₂ → B₁ = B₂)

/-- Definitional unfolding of `Finset.IsRecoveringPair`. -/
theorem isRecoveringPair_def (𝒜 ℬ : Finset (Finset α)) :
    IsRecoveringPair 𝒜 ℬ = ((∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 →
      ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ → A₁ \ B₁ = A₂ \ B₂ → A₁ = A₂) ∧
      (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
        B₁ \ A₁ = B₂ \ A₂ → B₁ = B₂)) := rfl

/-- Characterization of `Finset.IsRecoveringPair`. -/
@[simp, grind =] theorem isRecoveringPair_iff :
    IsRecoveringPair 𝒜 ℬ ↔ (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 →
      ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ → A₁ \ B₁ = A₂ \ B₂ → A₁ = A₂) ∧
      (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
        B₁ \ A₁ = B₂ \ A₂ → B₁ = B₂) := Iff.rfl

/-- Every recovering pair is a cancellative pair. -/
theorem IsRecoveringPair.isCancellativePair (h : IsRecoveringPair 𝒜 ℬ) :
    IsCancellativePair 𝒜 ℬ :=
  isCancellativePair_iff_sdiff.mpr
    ⟨fun _ _ hA₁ hA₂ _ hB ↦ h.1 hA₁ hA₂ hB hB, fun _ hA _ _ hB₁ hB₂ ↦ h.2 hA hA hB₁ hB₂⟩

/-- Swapping `𝒜` and `ℬ` preserves `Finset.IsRecoveringPair`. -/
theorem IsRecoveringPair.symm (h : IsRecoveringPair 𝒜 ℬ) : IsRecoveringPair ℬ 𝒜 :=
  ⟨fun _ _ hB₁ hB₂ _ _ hA₁ hA₂ ↦ h.2 hA₁ hA₂ hB₁ hB₂,
   fun _ _ hB₁ hB₂ _ _ hA₁ hA₂ ↦ h.1 hA₁ hA₂ hB₁ hB₂⟩

/-- Passing to subfamilies preserves `Finset.IsRecoveringPair`. -/
theorem IsRecoveringPair.mono {𝒜' ℬ' : Finset (Finset α)} (h : IsRecoveringPair 𝒜 ℬ)
    (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ' ⊆ ℬ) : IsRecoveringPair 𝒜' ℬ' :=
  ⟨fun _ _ hA₁ hA₂ _ _ hB₁ hB₂ ↦ h.1 (h𝒜 hA₁) (h𝒜 hA₂) (hℬ hB₁) (hℬ hB₂),
   fun _ _ hA₁ hA₂ _ _ hB₁ hB₂ ↦ h.2 (h𝒜 hA₁) (h𝒜 hA₂) (hℬ hB₁) (hℬ hB₂)⟩

private lemma map_sdiff_equiv {β : Type*} [DecidableEq β] (e : α ≃ β) (A B : Finset α) :
    (A \ B).map e.toEmbedding = A.map e.toEmbedding \ B.map e.toEmbedding := by ext y; simp

/-- Equivalence invariance of `Finset.IsRecoveringPair`: transporting `(𝒜, ℬ)` along `e : α ≃ β`
preserves the recovering property. -/
theorem IsRecoveringPair.map_equiv {β : Type*} [DecidableEq β]
    (h : IsRecoveringPair 𝒜 ℬ) (e : α ≃ β) :
    IsRecoveringPair (𝒜.map e.finsetCongr.toEmbedding) (ℬ.map e.finsetCongr.toEmbedding) := by
  rw [isRecoveringPair_iff]; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩ _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩ hEq
    rw [← map_sdiff_equiv, ← map_sdiff_equiv] at hEq
    exact congrArg (Finset.map e.toEmbedding)
      (h.1 hA₁ hA₂ hB₁ hB₂ (map_injective e.toEmbedding hEq))
  · rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩ _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩ hEq
    rw [← map_sdiff_equiv, ← map_sdiff_equiv] at hEq
    exact congrArg (Finset.map e.toEmbedding)
      (h.2 hA₁ hA₂ hB₁ hB₂ (map_injective e.toEmbedding hEq))

/-- The direct product `prodPairFin` of two recovering pairs is a recovering pair. -/
theorem IsRecoveringPair.prodPairFin {m n : ℕ}
    {𝒜₁ ℬ₁ : Finset (Finset (Fin m))} {𝒜₂ ℬ₂ : Finset (Finset (Fin n))}
    (h₁ : IsRecoveringPair 𝒜₁ ℬ₁) (h₂ : IsRecoveringPair 𝒜₂ ℬ₂) :
    IsRecoveringPair (prodPairFin m n 𝒜₁ 𝒜₂) (prodPairFin m n ℬ₁ ℬ₂) := by
  have hsum : IsRecoveringPair ((𝒜₁ ×ˢ 𝒜₂).image fun p ↦ p.1.disjSum p.2)
      ((ℬ₁ ×ˢ ℬ₂).image fun p ↦ p.1.disjSum p.2) := by
    rw [isRecoveringPair_iff]; simp only [mem_image, mem_product, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨A₁, A₂, ⟨hA₁, hA₂⟩, rfl⟩ ⟨A₁', A₂', ⟨hA₁', hA₂'⟩, rfl⟩
        _ _ ⟨B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩ ⟨B₁', B₂', ⟨hB₁', hB₂'⟩, rfl⟩ hEq
      rw [disjSum_sdiff_disjSum, disjSum_sdiff_disjSum, disjSum_inj] at hEq
      rw [h₁.1 hA₁ hA₁' hB₁ hB₁' hEq.1, h₂.1 hA₂ hA₂' hB₂ hB₂' hEq.2]
    · rintro _ _ ⟨A₁, A₂, ⟨hA₁, hA₂⟩, rfl⟩ ⟨A₁', A₂', ⟨hA₁', hA₂'⟩, rfl⟩
        _ _ ⟨B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩ ⟨B₁', B₂', ⟨hB₁', hB₂'⟩, rfl⟩ hEq
      rw [disjSum_sdiff_disjSum, disjSum_sdiff_disjSum, disjSum_inj] at hEq
      rw [h₁.2 hA₁ hA₁' hB₁ hB₁' hEq.1, h₂.2 hA₂ hA₂' hB₂ hB₂' hEq.2]
  simpa only [map_finSumFinEquiv_disjSum_eq] using hsum.map_equiv finSumFinEquiv

end RecoveringPair

section ComplAndUnionInter

variable {α : Type*} [DecidableEq α]

/-- A pair `(𝒜, ℬ)` is **union–intersection determining** if `A₁ ∪ B₁ = A₂ ∪ B₂` uniquely
determines `A₁ = A₂` and `A₁ ∩ B₁ = A₂ ∩ B₂` uniquely determines `B₁ = B₂`. -/
def IsUnionInterDetPair (𝒜 ℬ : Finset (Finset α)) : Prop :=
  (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
    A₁ ∪ B₁ = A₂ ∪ B₂ → A₁ = A₂) ∧
  (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
    A₁ ∩ B₁ = A₂ ∩ B₂ → B₁ = B₂)

/-- Definitional unfolding of `Finset.IsUnionInterDetPair`. -/
theorem isUnionInterDetPair_def (𝒜 ℬ : Finset (Finset α)) :
    IsUnionInterDetPair 𝒜 ℬ = ((∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 →
      ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ → A₁ ∪ B₁ = A₂ ∪ B₂ → A₁ = A₂) ∧
      (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
        A₁ ∩ B₁ = A₂ ∩ B₂ → B₁ = B₂)) := rfl

/-- Characterization of `Finset.IsUnionInterDetPair`. -/
@[simp, grind =] theorem isUnionInterDetPair_iff {𝒜 ℬ : Finset (Finset α)} :
    IsUnionInterDetPair 𝒜 ℬ ↔ (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 →
      ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ → A₁ ∪ B₁ = A₂ ∪ B₂ → A₁ = A₂) ∧
      (∀ ⦃A₁ A₂ : Finset α⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∀ ⦃B₁ B₂ : Finset α⦄, B₁ ∈ ℬ → B₂ ∈ ℬ →
        A₁ ∩ B₁ = A₂ ∩ B₂ → B₁ = B₂) := Iff.rfl

/-- Complementation duality swaps the roles of union and intersection, sending a
union–intersection determining pair `(𝒜, ℬ)` to `(complFamily ℬ, complFamily 𝒜)`. -/
theorem IsUnionInterDetPair.symm [Fintype α] {𝒜 ℬ : Finset (Finset α)}
    (h : IsUnionInterDetPair 𝒜 ℬ) : IsUnionInterDetPair (complFamily ℬ) (complFamily 𝒜) := by
  refine ⟨?_, ?_⟩
  · intro B₁' B₂' hB₁' hB₂' A₁' A₂' hA₁' hA₂' hEq
    rw [mem_complFamily_iff] at hB₁' hB₂' hA₁' hA₂'
    have hcomp := congrArg compl hEq
    simp only [compl_union] at hcomp; rw [inter_comm B₁'ᶜ, inter_comm B₂'ᶜ] at hcomp
    exact compl_injective (h.2 hA₁' hA₂' hB₁' hB₂' hcomp)
  · intro B₁' B₂' hB₁' hB₂' A₁' A₂' hA₁' hA₂' hEq
    rw [mem_complFamily_iff] at hB₁' hB₂' hA₁' hA₂'
    have hcomp := congrArg compl hEq
    simp only [compl_inter] at hcomp; rw [union_comm B₁'ᶜ, union_comm B₂'ᶜ] at hcomp
    exact compl_injective (h.1 hA₁' hA₂' hB₁' hB₂' hcomp)

/-- Complementing the first family identifies recovering pairs with union–intersection
determining pairs: `IsRecoveringPair 𝒜 ℬ ↔ IsUnionInterDetPair (complFamily 𝒜) ℬ`. -/
theorem isRecoveringPair_iff_isUnionInterDetPair_complFamily [Fintype α]
    (𝒜 ℬ : Finset (Finset α)) :
    IsRecoveringPair 𝒜 ℬ ↔ IsUnionInterDetPair (complFamily 𝒜) ℬ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · intro A₁' A₂' hA₁' hA₂' B₁ B₂ hB₁ hB₂ hEq; rw [mem_complFamily_iff] at hA₁' hA₂'
    have hcomp := congrArg compl hEq; simp only [compl_union, ← sdiff_eq_inter_compl] at hcomp
    exact compl_injective (h.1 hA₁' hA₂' hB₁ hB₂ hcomp)
  · intro A₁' A₂' hA₁' hA₂' B₁ B₂ hB₁ hB₂ hEq; rw [mem_complFamily_iff] at hA₁' hA₂'
    rw [← compl_compl A₁', ← compl_compl A₂', inter_comm _ B₁, inter_comm _ B₂,
      ← sdiff_eq_inter_compl, ← sdiff_eq_inter_compl] at hEq
    exact h.2 hA₁' hA₂' hB₁ hB₂ hEq
  · intro A₁ A₂ hA₁ hA₂ B₁ B₂ hB₁ hB₂ hEq
    have hcomp := congrArg compl hEq
    simp only [sdiff_eq_inter_compl, compl_inter, compl_compl] at hcomp
    exact compl_injective (h.1 (by simp [hA₁]) (by simp [hA₂]) hB₁ hB₂ hcomp)
  · intro A₁ A₂ hA₁ hA₂ B₁ B₂ hB₁ hB₂ hEq
    simp only [sdiff_eq_inter_compl, inter_comm _ _ᶜ] at hEq
    exact h.2 (by simp [hA₁]) (by simp [hA₂]) hB₁ hB₂ hEq

end ComplAndUnionInter

/-! ### 4. Extremal products and supermultiplicativity -/

section ExtremalProducts

/-- Maximum product `#𝒜 * #ℬ` over all cancellative pairs `(𝒜, ℬ)` on `Fin n`. -/
noncomputable def maxCancellativePairProd (n : ℕ) : ℕ :=
  @Nat.findGreatest
    (fun m ↦ ∃ 𝒜 ℬ : Finset (Finset (Fin n)), IsCancellativePair 𝒜 ℬ ∧ #𝒜 * #ℬ = m)
    (Classical.decPred _) (4 ^ n)

/-- Definitional unfolding of `Finset.maxCancellativePairProd`. -/
theorem maxCancellativePairProd_def (n : ℕ) :
    maxCancellativePairProd n =
      @Nat.findGreatest
        (fun m ↦ ∃ 𝒜 ℬ : Finset (Finset (Fin n)), IsCancellativePair 𝒜 ℬ ∧ #𝒜 * #ℬ = m)
        (Classical.decPred _) (4 ^ n) := rfl

/-- Maximum product `#𝒜 * #ℬ` over all recovering pairs `(𝒜, ℬ)` on `Fin n`. -/
noncomputable def maxRecoveringPairProd (n : ℕ) : ℕ :=
  @Nat.findGreatest
    (fun m ↦ ∃ 𝒜 ℬ : Finset (Finset (Fin n)), IsRecoveringPair 𝒜 ℬ ∧ #𝒜 * #ℬ = m)
    (Classical.decPred _) (4 ^ n)

/-- Definitional unfolding of `Finset.maxRecoveringPairProd`. -/
theorem maxRecoveringPairProd_def (n : ℕ) :
    maxRecoveringPairProd n =
      @Nat.findGreatest
        (fun m ↦ ∃ 𝒜 ℬ : Finset (Finset (Fin n)), IsRecoveringPair 𝒜 ℬ ∧ #𝒜 * #ℬ = m)
        (Classical.decPred _) (4 ^ n) := rfl

/-- Maximum cardinality `#𝒜` of a symmetric cancellative family `(𝒜, 𝒜)` on `Fin n`. -/
noncomputable def symmetricCancellativeMax (n : ℕ) : ℕ :=
  @Nat.findGreatest
    (fun m ↦ ∃ 𝒜 : Finset (Finset (Fin n)), IsCancellativePair 𝒜 𝒜 ∧ #𝒜 = m)
    (Classical.decPred _) (2 ^ n)

/-- Definitional unfolding of `Finset.symmetricCancellativeMax`. -/
theorem symmetricCancellativeMax_def (n : ℕ) :
    symmetricCancellativeMax n =
      @Nat.findGreatest
        (fun m ↦ ∃ 𝒜 : Finset (Finset (Fin n)), IsCancellativePair 𝒜 𝒜 ∧ #𝒜 = m)
        (Classical.decPred _) (2 ^ n) := rfl

private lemma card_finset_fin_le_two_pow {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : #𝒜 ≤ 2 ^ n :=
  (card_le_univ 𝒜).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])

private lemma card_mul_finset_fin_le_four_pow {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    #𝒜 * #ℬ ≤ 4 ^ n :=
  (Nat.mul_le_mul (card_finset_fin_le_two_pow 𝒜) (card_finset_fin_le_two_pow ℬ)).trans_eq
    (by rw [← mul_pow]; norm_num)

/-- Existence of a cancellative pair on `Fin n` attaining `maxCancellativePairProd n`. -/
theorem exists_isCancellativePair_card_mul_eq (n : ℕ) :
    ∃ 𝒜 ℬ : Finset (Finset (Fin n)),
      IsCancellativePair 𝒜 ℬ ∧ #𝒜 * #ℬ = maxCancellativePairProd n :=
  @Nat.findGreatest_spec 0
    (fun m ↦ ∃ 𝒜 ℬ : Finset (Finset (Fin n)), IsCancellativePair 𝒜 ℬ ∧ #𝒜 * #ℬ = m)
    (Classical.decPred _) (4 ^ n) (Nat.zero_le _) ⟨∅, ∅, isCancellativePair_empty_left ∅, by simp⟩

/-- Every cancellative pair `(𝒜, ℬ)` on `Fin n` satisfies `#𝒜 * #ℬ ≤ maxCancellativePairProd n`. -/
theorem card_mul_le_maxCancellativePairProd {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : IsCancellativePair 𝒜 ℬ) : #𝒜 * #ℬ ≤ maxCancellativePairProd n :=
  @Nat.le_findGreatest (#𝒜 * #ℬ) _ (Classical.decPred _) (4 ^ n)
    (card_mul_finset_fin_le_four_pow 𝒜 ℬ) ⟨𝒜, ℬ, h, rfl⟩

/-- Existence of a recovering pair on `Fin n` attaining `maxRecoveringPairProd n`. -/
theorem exists_isRecoveringPair_card_mul_eq (n : ℕ) :
    ∃ 𝒜 ℬ : Finset (Finset (Fin n)),
      IsRecoveringPair 𝒜 ℬ ∧ #𝒜 * #ℬ = maxRecoveringPairProd n :=
  @Nat.findGreatest_spec 0
    (fun m ↦ ∃ 𝒜 ℬ : Finset (Finset (Fin n)), IsRecoveringPair 𝒜 ℬ ∧ #𝒜 * #ℬ = m)
    (Classical.decPred _) (4 ^ n) (Nat.zero_le _) ⟨∅, ∅, by simp, by simp⟩

/-- Every recovering pair `(𝒜, ℬ)` on `Fin n` satisfies `#𝒜 * #ℬ ≤ maxRecoveringPairProd n`. -/
theorem card_mul_le_maxRecoveringPairProd {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : IsRecoveringPair 𝒜 ℬ) : #𝒜 * #ℬ ≤ maxRecoveringPairProd n :=
  @Nat.le_findGreatest (#𝒜 * #ℬ) _ (Classical.decPred _) (4 ^ n)
    (card_mul_finset_fin_le_four_pow 𝒜 ℬ) ⟨𝒜, ℬ, h, rfl⟩

/-- Existence of a symmetric cancellative family on `Fin n` attaining
`symmetricCancellativeMax n`. -/
theorem exists_isCancellativePair_self_card_eq (n : ℕ) :
    ∃ 𝒜 : Finset (Finset (Fin n)), IsCancellativePair 𝒜 𝒜 ∧ #𝒜 = symmetricCancellativeMax n :=
  @Nat.findGreatest_spec 0
    (fun m ↦ ∃ 𝒜 : Finset (Finset (Fin n)), IsCancellativePair 𝒜 𝒜 ∧ #𝒜 = m)
    (Classical.decPred _) (2 ^ n) (Nat.zero_le _) ⟨∅, isCancellativePair_empty_left ∅, by simp⟩

/-- Every symmetric cancellative family `(𝒜, 𝒜)` on `Fin n` satisfies
`#𝒜 ≤ symmetricCancellativeMax n`. -/
theorem card_le_symmetricCancellativeMax {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h : IsCancellativePair 𝒜 𝒜) : #𝒜 ≤ symmetricCancellativeMax n :=
  @Nat.le_findGreatest (#𝒜) _ (Classical.decPred _) (2 ^ n)
    (card_finset_fin_le_two_pow 𝒜) ⟨𝒜, h, rfl⟩

/-- `symmetricCancellativeMax n ^ 2 ≤ maxCancellativePairProd n`. -/
theorem symmetricCancellativeMax_sq_le_maxCancellativePairProd (n : ℕ) :
    symmetricCancellativeMax n ^ 2 ≤ maxCancellativePairProd n := by
  obtain ⟨𝒜, h𝒜, hcard⟩ := exists_isCancellativePair_self_card_eq n
  rw [← hcard, sq]; exact card_mul_le_maxCancellativePairProd h𝒜

/-- For every `n : ℕ`, `1 ≤ maxRecoveringPairProd n` (witnessed by `({∅}, {∅})`). -/
theorem one_le_maxRecoveringPairProd (n : ℕ) : 1 ≤ maxRecoveringPairProd n := by
  simpa using card_mul_le_maxRecoveringPairProd
    (by simp : IsRecoveringPair ({∅} : Finset (Finset (Fin n))) ({∅} : Finset (Finset (Fin n))))

/-- `maxRecoveringPairProd n ≤ maxCancellativePairProd n` for every `n : ℕ`. -/
theorem maxRecoveringPairProd_le_maxCancellativePairProd (n : ℕ) :
    maxRecoveringPairProd n ≤ maxCancellativePairProd n := by
  obtain ⟨𝒜, ℬ, hrec, hcard⟩ := exists_isRecoveringPair_card_mul_eq n
  rw [← hcard]; exact card_mul_le_maxCancellativePairProd hrec.isCancellativePair

/-- `maxCancellativePairProd n ≤ 4 ^ n` for every `n : ℕ`. -/
theorem maxCancellativePairProd_le_four_pow (n : ℕ) : maxCancellativePairProd n ≤ 4 ^ n :=
  @Nat.findGreatest_le _ (Classical.decPred _) (4 ^ n)

/-- Supermultiplicativity of `Finset.maxCancellativePairProd`. -/
theorem maxCancellativePairProd_mul_le (m n : ℕ) :
    maxCancellativePairProd m * maxCancellativePairProd n ≤ maxCancellativePairProd (m + n) := by
  obtain ⟨𝒜₁, ℬ₁, h₁, hcard₁⟩ := exists_isCancellativePair_card_mul_eq m
  obtain ⟨𝒜₂, ℬ₂, h₂, hcard₂⟩ := exists_isCancellativePair_card_mul_eq n
  have hprod := card_mul_le_maxCancellativePairProd (h₁.prodPairFin h₂)
  rw [card_prodPairFin, card_prodPairFin] at hprod
  rw [← hcard₁, ← hcard₂]
  linarith [hprod, show (#𝒜₁ * #ℬ₁) * (#𝒜₂ * #ℬ₂) = (#𝒜₁ * #𝒜₂) * (#ℬ₁ * #ℬ₂) by ring]

/-- Supermultiplicativity of `Finset.maxRecoveringPairProd`. -/
theorem maxRecoveringPairProd_mul_le (m n : ℕ) :
    maxRecoveringPairProd m * maxRecoveringPairProd n ≤ maxRecoveringPairProd (m + n) := by
  obtain ⟨𝒜₁, ℬ₁, h₁, hcard₁⟩ := exists_isRecoveringPair_card_mul_eq m
  obtain ⟨𝒜₂, ℬ₂, h₂, hcard₂⟩ := exists_isRecoveringPair_card_mul_eq n
  have hprod := card_mul_le_maxRecoveringPairProd (h₁.prodPairFin h₂)
  rw [card_prodPairFin, card_prodPairFin] at hprod
  rw [← hcard₁, ← hcard₂]
  linarith [hprod, show (#𝒜₁ * #ℬ₁) * (#𝒜₂ * #ℬ₂) = (#𝒜₁ * #𝒜₂) * (#ℬ₁ * #ℬ₂) by ring]

end ExtremalProducts

/-! ### 5. Fekete convergence and growth rates -/

section GrowthRates

/-- Optimal exponential growth rate `μ_can` of cancellative pairs. -/
noncomputable def cancellativeGrowthRate : ℝ :=
  ⨆ n : ℕ+, (maxCancellativePairProd n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹)

/-- Definitional unfolding of `Finset.cancellativeGrowthRate`. -/
theorem cancellativeGrowthRate_def :
    cancellativeGrowthRate =
      ⨆ n : ℕ+, (maxCancellativePairProd n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) := rfl

/-- Optimal exponential growth rate `μ_rec` of recovering pairs. -/
noncomputable def recoveringGrowthRate : ℝ :=
  ⨆ n : ℕ+, (maxRecoveringPairProd n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹)

/-- Definitional unfolding of `Finset.recoveringGrowthRate`. -/
theorem recoveringGrowthRate_def :
    recoveringGrowthRate =
      ⨆ n : ℕ+, (maxRecoveringPairProd n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) := rfl

private lemma rpow_inv_le_of_le_pow {f : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n)
    (hle : (f n : ℝ) ≤ C ^ n) : (f n : ℝ) ^ ((n : ℝ)⁻¹) ≤ C := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : ((f n : ℝ) ^ ((n : ℝ)⁻¹)) ≤ (C ^ n) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hle (inv_nonneg.mpr hn_pos.le)
  rwa [← Real.rpow_natCast C n, ← Real.rpow_mul hC, mul_inv_cancel₀ hn_pos.ne',
    Real.rpow_one] at hpow

private lemma rpow_inv_bddAbove {f : ℕ → ℕ} (hf_four : ∀ n, f n ≤ 4 ^ n) :
    BddAbove (Set.range fun n : ℕ+ ↦ (f n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹)) := by
  refine ⟨4, ?_⟩; rintro _ ⟨n, rfl⟩
  exact rpow_inv_le_of_le_pow (by norm_num) n.pos (by exact_mod_cast hf_four n)

private lemma tendsto_rpow_inv_of_supermultiplicative {f : ℕ → ℕ}
    (hf_one : ∀ n, 1 ≤ f n) (hf_mul : ∀ m n, f m * f n ≤ f (m + n))
    (hf_four : ∀ n, f n ≤ 4 ^ n) :
    Tendsto (fun n : ℕ ↦ (f n : ℝ) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (⨆ n : ℕ+, (f n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹))) := by
  let L : ℝ := ⨆ n : ℕ+, (f n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹)
  have hbdd := rpow_inv_bddAbove hf_four
  have hL_ge_one : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (f 1 : ℝ) ^ (((1 : ℕ+) : ℕ) : ℝ)⁻¹ := by
      simpa using (show (1 : ℝ) ≤ (f 1 : ℝ) by exact_mod_cast hf_one 1)
    exact h1.trans (le_ciSup hbdd 1)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  let u : ℕ → ℝ := fun n ↦ (f n : ℝ)⁻¹
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hu_sub : Submultiplicative u := fun m n ↦ by
    have hm_pos : (0 : ℝ) < f m := Nat.cast_pos.mpr (hf_one m)
    have hn_pos : (0 : ℝ) < f n := Nat.cast_pos.mpr (hf_one n)
    have hmul_le : (f m : ℝ) * (f n : ℝ) ≤ (f (m + n) : ℝ) := by exact_mod_cast hf_mul m n
    calc u (m + n) ≤ ((f m : ℝ) * (f n : ℝ))⁻¹ := inv_anti₀ (mul_pos hm_pos hn_pos) hmul_le
      _ = u m * u n := (mul_inv_rev (f m : ℝ) (f n : ℝ)).trans (mul_comm _ _)
  have hu_tend := hu_sub.tendsto_lim hu_nonneg
  have hL_inv_le : L⁻¹ ≤ hu_sub.lim := by
    refine ge_of_tendsto hu_tend ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hle : (f n : ℝ) ^ ((n : ℝ)⁻¹) ≤ L := le_ciSup hbdd ⟨n, hn⟩
    have hf_pos : 0 < (f n : ℝ) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hf_one n)) _
    have hinv_le := inv_anti₀ hf_pos hle
    rwa [← Real.inv_rpow (Nat.cast_nonneg _)] at hinv_le
  have hlim_pos : 0 < hu_sub.lim := lt_of_lt_of_le (inv_pos.mpr hL_pos) hL_inv_le
  have hL_le : L ≤ (hu_sub.lim)⁻¹ := by
    refine ciSup_le fun n ↦ ?_
    have hlim_le := hu_sub.lim_le_rpow hu_nonneg n.pos.ne'
    rw [Real.inv_rpow (Nat.cast_nonneg _)] at hlim_le
    exact (le_inv_comm₀ hlim_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hf_one n)) _)).mp
      hlim_le
  have hinv_lim_eq : (hu_sub.lim)⁻¹ = L :=
    le_antisymm ((inv_le_comm₀ hL_pos hlim_pos).mp hL_inv_le) hL_le
  have htend_inv : Tendsto (fun n : ℕ ↦ (u n ^ ((n : ℝ)⁻¹))⁻¹) atTop (𝓝 (hu_sub.lim)⁻¹) :=
    hu_tend.inv₀ hlim_pos.ne'
  rw [hinv_lim_eq] at htend_inv
  exact htend_inv.congr fun n ↦ by rw [Real.inv_rpow (Nat.cast_nonneg _), inv_inv]

/-- Fekete convergence for cancellative pairs: `(maxCancellativePairProd n : ℝ) ^ ((n : ℝ)⁻¹)`
converges to `Finset.cancellativeGrowthRate` as `n → ∞`. -/
theorem tendsto_cancellativeGrowthRate :
    Tendsto (fun n : ℕ ↦ (maxCancellativePairProd n : ℝ) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 cancellativeGrowthRate) :=
  tendsto_rpow_inv_of_supermultiplicative
    (fun n ↦ (one_le_maxRecoveringPairProd n).trans
      (maxRecoveringPairProd_le_maxCancellativePairProd n))
    maxCancellativePairProd_mul_le maxCancellativePairProd_le_four_pow

/-- Fekete convergence for recovering pairs: `(maxRecoveringPairProd n : ℝ) ^ ((n : ℝ)⁻¹)`
converges to `Finset.recoveringGrowthRate` as `n → ∞`. -/
theorem tendsto_recoveringGrowthRate :
    Tendsto (fun n : ℕ ↦ (maxRecoveringPairProd n : ℝ) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 recoveringGrowthRate) :=
  tendsto_rpow_inv_of_supermultiplicative one_le_maxRecoveringPairProd
    maxRecoveringPairProd_mul_le
    fun n ↦ (maxRecoveringPairProd_le_maxCancellativePairProd n).trans
      (maxCancellativePairProd_le_four_pow n)

/-- Every positive-index `n`-th root `(maxCancellativePairProd n : ℝ) ^ ((n : ℝ)⁻¹)` is at most
`Finset.cancellativeGrowthRate`. -/
theorem le_cancellativeGrowthRate_of_pos {n : ℕ} (hn : 0 < n) :
    (maxCancellativePairProd n : ℝ) ^ ((n : ℝ)⁻¹) ≤ cancellativeGrowthRate :=
  le_ciSup (rpow_inv_bddAbove maxCancellativePairProd_le_four_pow) ⟨n, hn⟩

/-- Every positive-index `n`-th root `(maxRecoveringPairProd n : ℝ) ^ ((n : ℝ)⁻¹)` is at most
`Finset.recoveringGrowthRate`. -/
theorem le_recoveringGrowthRate_of_pos {n : ℕ} (hn : 0 < n) :
    (maxRecoveringPairProd n : ℝ) ^ ((n : ℝ)⁻¹) ≤ recoveringGrowthRate :=
  le_ciSup (rpow_inv_bddAbove fun m ↦
    (maxRecoveringPairProd_le_maxCancellativePairProd m).trans
      (maxCancellativePairProd_le_four_pow m)) ⟨n, hn⟩

/-- `recoveringGrowthRate ≤ cancellativeGrowthRate`. -/
theorem recoveringGrowthRate_le_cancellativeGrowthRate :
    recoveringGrowthRate ≤ cancellativeGrowthRate := by
  refine ciSup_le fun n ↦ ?_
  have hle : (maxRecoveringPairProd n : ℝ) ≤ (maxCancellativePairProd n : ℝ) := by
    exact_mod_cast maxRecoveringPairProd_le_maxCancellativePairProd n
  have hrpow : (maxRecoveringPairProd n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) ≤
      (maxCancellativePairProd n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hle (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact hrpow.trans (le_cancellativeGrowthRate_of_pos n.pos)

/-- Upper bound `cancellativeGrowthRate ≤ 4`. -/
theorem cancellativeGrowthRate_le_four : cancellativeGrowthRate ≤ 4 :=
  ciSup_le fun n ↦ rpow_inv_le_of_le_pow (by norm_num) n.pos
    (by exact_mod_cast maxCancellativePairProd_le_four_pow n)

/-- Lower bound `1 ≤ recoveringGrowthRate`. -/
theorem one_le_recoveringGrowthRate : 1 ≤ recoveringGrowthRate := by
  have hle := le_recoveringGrowthRate_of_pos zero_lt_one
  have h1 : (1 : ℝ) ≤ (maxRecoveringPairProd 1 : ℝ) := by
    exact_mod_cast one_le_maxRecoveringPairProd 1
  rw [Nat.cast_one, inv_one, Real.rpow_one] at hle; exact h1.trans hle

end GrowthRates

/-! ### 6. Disjoint-halves recovering family -/

section DisjointHalves

/-- Left half-cube family on `Fin n`: all subsets of `{i : Fin n | (i : ℕ) < k}`. -/
def disjointLeftFamily (k n : ℕ) : Finset (Finset (Fin n)) :=
  (univ.filter fun i : Fin n ↦ (i : ℕ) < k).powerset

/-- Definitional unfolding of `Finset.disjointLeftFamily`. -/
theorem disjointLeftFamily_def (k n : ℕ) :
    disjointLeftFamily k n = (univ.filter fun i : Fin n ↦ (i : ℕ) < k).powerset := rfl

/-- Membership characterization for `Finset.disjointLeftFamily`. -/
@[simp, grind =] theorem mem_disjointLeftFamily {k n : ℕ} {A : Finset (Fin n)} :
    A ∈ disjointLeftFamily k n ↔ ∀ i ∈ A, (i : ℕ) < k := by
  simp [disjointLeftFamily_def, subset_iff]

/-- Right half-cube family on `Fin n`: all subsets of `{i : Fin n | k ≤ (i : ℕ)}`. -/
def disjointRightFamily (k n : ℕ) : Finset (Finset (Fin n)) :=
  (univ.filter fun i : Fin n ↦ k ≤ (i : ℕ)).powerset

/-- Definitional unfolding of `Finset.disjointRightFamily`. -/
theorem disjointRightFamily_def (k n : ℕ) :
    disjointRightFamily k n = (univ.filter fun i : Fin n ↦ k ≤ (i : ℕ)).powerset := rfl

/-- Membership characterization for `Finset.disjointRightFamily`. -/
@[simp, grind =] theorem mem_disjointRightFamily {k n : ℕ} {B : Finset (Fin n)} :
    B ∈ disjointRightFamily k n ↔ ∀ i ∈ B, k ≤ (i : ℕ) := by
  simp [disjointRightFamily_def, subset_iff]

/-- The disjoint-halves families `(disjointLeftFamily k n, disjointRightFamily k n)` form a
recovering pair on `Fin n`. -/
theorem isRecoveringPair_disjointLeftFamily_disjointRightFamily (k n : ℕ) :
    IsRecoveringPair (disjointLeftFamily k n) (disjointRightFamily k n) := by
  have hdisj : ∀ A ∈ disjointLeftFamily k n, ∀ B ∈ disjointRightFamily k n, Disjoint A B := by
    intro A hA B hB; rw [disjoint_left]; intro i hiA hiB
    have hlt := mem_disjointLeftFamily.mp hA i hiA
    have hle := mem_disjointRightFamily.mp hB i hiB; omega
  refine ⟨?_, ?_⟩
  · intro A₁ A₂ hA₁ hA₂ B₁ B₂ hB₁ hB₂ hEq
    rwa [(hdisj A₁ hA₁ B₁ hB₁).sdiff_eq_left, (hdisj A₂ hA₂ B₂ hB₂).sdiff_eq_left] at hEq
  · intro A₁ A₂ hA₁ hA₂ B₁ B₂ hB₁ hB₂ hEq
    rwa [(hdisj A₁ hA₁ B₁ hB₁).symm.sdiff_eq_left,
      (hdisj A₂ hA₂ B₂ hB₂).symm.sdiff_eq_left] at hEq

/-- Product cardinality `#(disjointLeftFamily k n) * #(disjointRightFamily k n) = 2 ^ n`. -/
theorem card_mul_disjointLeftFamily_disjointRightFamily (k n : ℕ) :
    #(disjointLeftFamily k n) * #(disjointRightFamily k n) = 2 ^ n := by
  let L : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < k
  let R : Finset (Fin n) := univ.filter fun i : Fin n ↦ k ≤ (i : ℕ)
  have hdisj : Disjoint L R := disjoint_left.mpr fun i hiL hiR ↦ by
    simp only [L, R, mem_filter, mem_univ, true_and] at hiL hiR; omega
  have hunion : L ∪ R = univ := by
    ext i; simp only [L, R, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_ge (i : ℕ) k
  have hsum : #L + #R = n := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  rw [disjointLeftFamily_def, disjointRightFamily_def, card_powerset, card_powerset, ← pow_add,
    hsum]

/-- Lower bound `2 ^ n ≤ maxRecoveringPairProd n` for every `n : ℕ`. -/
theorem two_pow_le_maxRecoveringPairProd (n : ℕ) : 2 ^ n ≤ maxRecoveringPairProd n := by
  have h := card_mul_le_maxRecoveringPairProd
    (isRecoveringPair_disjointLeftFamily_disjointRightFamily 0 n)
  rwa [card_mul_disjointLeftFamily_disjointRightFamily] at h

/-- Lower bound `2 ≤ recoveringGrowthRate`. -/
theorem two_le_recoveringGrowthRate : 2 ≤ recoveringGrowthRate := by
  have hle := le_recoveringGrowthRate_of_pos zero_lt_one
  have h2 : (2 : ℝ) ≤ (maxRecoveringPairProd 1 : ℝ) := by
    exact_mod_cast (by simpa using two_pow_le_maxRecoveringPairProd 1)
  rw [Nat.cast_one, inv_one, Real.rpow_one] at hle; exact h2.trans hle

end DisjointHalves

/-! ### 7. The Sandglass Conjecture -/

section SandglassConjecture

/-- The pointwise **Sandglass Conjecture** (Ahlswede–Simonyi, 1994) at dimension `n`:
every recovering pair `(𝒜, ℬ)` on `Fin n` satisfies `#𝒜 * #ℬ ≤ 2 ^ n`. -/
def SandglassConjectureAt (n : ℕ) : Prop :=
  ∀ 𝒜 ℬ : Finset (Finset (Fin n)), IsRecoveringPair 𝒜 ℬ → #𝒜 * #ℬ ≤ 2 ^ n

/-- Definitional unfolding of `Finset.SandglassConjectureAt`. -/
theorem sandglassConjectureAt_def (n : ℕ) : SandglassConjectureAt n =
    (∀ 𝒜 ℬ : Finset (Finset (Fin n)), IsRecoveringPair 𝒜 ℬ → #𝒜 * #ℬ ≤ 2 ^ n) := rfl

/-- Characterization of `Finset.SandglassConjectureAt`. -/
theorem sandglassConjectureAt_iff (n : ℕ) : SandglassConjectureAt n ↔
    ∀ 𝒜 ℬ : Finset (Finset (Fin n)), IsRecoveringPair 𝒜 ℬ → #𝒜 * #ℬ ≤ 2 ^ n := Iff.rfl

/-- The **Sandglass Conjecture**: `SandglassConjectureAt n` holds for all `n : ℕ`. -/
def SandglassConjecture : Prop := ∀ n : ℕ, SandglassConjectureAt n

/-- Definitional unfolding of `Finset.SandglassConjecture`. -/
theorem sandglassConjecture_def : SandglassConjecture = (∀ n : ℕ, SandglassConjectureAt n) := rfl

/-- Characterization of `Finset.SandglassConjecture`. -/
theorem sandglassConjecture_iff : SandglassConjecture ↔
    ∀ n : ℕ, ∀ 𝒜 ℬ : Finset (Finset (Fin n)), IsRecoveringPair 𝒜 ℬ → #𝒜 * #ℬ ≤ 2 ^ n := Iff.rfl

/-- Equivalence between `SandglassConjectureAt n` on `Fin n` and any finite type `α` of card `n`. -/
theorem sandglassConjectureAt_iff_fintype {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : Fintype.card α = n) :
    SandglassConjectureAt n ↔
      ∀ 𝒜 ℬ : Finset (Finset α), IsRecoveringPair 𝒜 ℬ → #𝒜 * #ℬ ≤ 2 ^ Fintype.card α := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  refine ⟨fun h 𝒜 ℬ hrec ↦ ?_, fun h 𝒜 ℬ hrec ↦ ?_⟩
  · simpa [card_map, hn] using h _ _ (hrec.map_equiv e)
  · simpa [card_map, hn] using h _ _ (hrec.map_equiv e.symm)

/-- Equivalence between `SandglassConjectureAt n` and `IsUnionInterDetPair`. -/
theorem sandglassConjectureAt_iff_isUnionInterDetPair (n : ℕ) :
    SandglassConjectureAt n ↔
      ∀ 𝒜 ℬ : Finset (Finset (Fin n)), IsUnionInterDetPair 𝒜 ℬ → #𝒜 * #ℬ ≤ 2 ^ n := by
  refine ⟨fun h 𝒜 ℬ huit ↦ ?_, fun h 𝒜 ℬ hrec ↦ ?_⟩
  · have hrec : IsRecoveringPair (complFamily 𝒜) ℬ := by
      rw [isRecoveringPair_iff_isUnionInterDetPair_complFamily, complFamily_complFamily]; exact huit
    simpa [card_complFamily] using h (complFamily 𝒜) ℬ hrec
  · have huit : IsUnionInterDetPair (complFamily 𝒜) ℬ :=
      (isRecoveringPair_iff_isUnionInterDetPair_complFamily 𝒜 ℬ).mp hrec
    simpa [card_complFamily] using h (complFamily 𝒜) ℬ huit

private lemma cancellative_prod_le_two_pow_of_le_two {n : ℕ} (hn : n ≤ 2)
    {𝒜 ℬ : Finset (Finset (Fin n))} (h : IsCancellativePair 𝒜 ℬ) : #𝒜 * #ℬ ≤ 2 ^ n := by
  have h𝒜_le := card_finset_fin_le_two_pow 𝒜
  have hℬ_le := card_finset_fin_le_two_pow ℬ
  have hstep : ∀ {𝒜₀ ℬ₀ : Finset (Finset (Fin n))},
      IsCancellativePair 𝒜₀ ℬ₀ → 2 ≤ #ℬ₀ → #𝒜₀ ≤ 2 ^ (n - 1) := by
    intro 𝒜₀ ℬ₀ h₀ hcard
    have hnotSub : ¬ ℬ₀ ⊆ ({∅} : Finset (Finset (Fin n))) := fun hsub ↦ by
      have hle := (card_le_card hsub).trans (card_singleton (∅ : Finset (Fin n))).le; omega
    obtain ⟨B, hB, hBne⟩ := not_subset.mp hnotSub
    have hB_pos : 1 ≤ #B := card_pos.mpr (ne_empty_iff_nonempty.mp (by simpa using hBne))
    have hle := h₀.card_le_pow_sub_left hB; rw [Fintype.card_fin] at hle
    exact hle.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases n with _ | _ | _ | n
  · simp only [pow_zero] at h𝒜_le hℬ_le ⊢; exact Nat.mul_le_mul h𝒜_le hℬ_le
  · rcases le_or_gt #𝒜 1 with hA1 | hA1
    · exact (Nat.mul_le_mul hA1 hℬ_le).trans (by norm_num)
    · rcases le_or_gt #ℬ 1 with hB1 | hB1
      · exact (Nat.mul_le_mul h𝒜_le hB1).trans (by norm_num)
      · have hle := hstep h hB1; norm_num at hle; omega
  · rcases le_or_gt #𝒜 2 with hA2 | hA2
    · rcases le_or_gt #ℬ 2 with hB2 | hB2
      · exact (Nat.mul_le_mul hA2 hB2).trans (by norm_num)
      · rcases le_or_gt #𝒜 1 with hA1 | hA1
        · exact (Nat.mul_le_mul hA1 hℬ_le).trans (by norm_num)
        · have hle := hstep h.symm hA1; norm_num at hle; omega
    · rcases le_or_gt #ℬ 1 with hB1 | hB1
      · exact (Nat.mul_le_mul h𝒜_le hB1).trans (by norm_num)
      · have hle := hstep h hB1; norm_num at hle; omega
  · omega

/-- **Unconditional Base Cases (`n ≤ 2`)**: the Sandglass Conjecture (in fact, even for all
cancellative pairs) holds unconditionally for `n ≤ 2`. -/
theorem sandglassConjectureAt_of_le_two {n : ℕ} (hn : n ≤ 2) : SandglassConjectureAt n :=
  fun _ _ hrec ↦ cancellative_prod_le_two_pow_of_le_two hn hrec.isCancellativePair

/-- Conditional growth rate under the Sandglass Conjecture: if `SandglassConjecture` holds, then
`recoveringGrowthRate = 2`. -/
theorem recoveringGrowthRate_eq_two_of_sandglassConjecture (h : SandglassConjecture) :
    recoveringGrowthRate = 2 := by
  refine le_antisymm (ciSup_le fun n ↦ ?_) two_le_recoveringGrowthRate
  obtain ⟨𝒜, ℬ, hrec, hcard⟩ := exists_isRecoveringPair_card_mul_eq n
  have hle : maxRecoveringPairProd n ≤ 2 ^ (n : ℕ) := hcard ▸ h n 𝒜 ℬ hrec
  exact rpow_inv_le_of_le_pow (by norm_num) n.pos (by exact_mod_cast hle)

end SandglassConjecture

/-! ### 8. Separating and negative witnesses -/

section Witnesses

/-- Concrete symmetric family of singletons on `Fin 3`: `{{0}, {1}, {2}}`. -/
def singletonsFinThree : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}

/-- Definitional unfolding of `Finset.singletonsFinThree`. -/
theorem singletonsFinThree_def :
    singletonsFinThree = ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) := rfl

/-- Cardinality of `Finset.singletonsFinThree`: `#singletonsFinThree = 3`. -/
theorem card_singletonsFinThree : #singletonsFinThree = 3 := by
  rw [singletonsFinThree_def]; decide

private lemma eq_of_singleton_union_eq {α : Type*} [DecidableEq α] {a₁ a₂ b : α}
    (h : ({a₁} : Finset α) ∪ {b} = {a₂} ∪ {b}) : ({a₁} : Finset α) = {a₂} := by
  have h1 : a₁ ∈ ({a₂} : Finset α) ∪ {b} := h ▸ mem_union_left _ (mem_singleton_self a₁)
  have h2 : a₂ ∈ ({a₁} : Finset α) ∪ {b} := h.symm ▸ mem_union_left _ (mem_singleton_self a₂)
  simp only [mem_union, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl
  · rfl
  · rcases h2 with rfl | rfl <;> rfl

/-- Positive witness: `(singletonsFinThree, singletonsFinThree)` is a cancellative pair on
`Fin 3`. -/
theorem isCancellativePair_singletonsFinThree :
    IsCancellativePair singletonsFinThree singletonsFinThree := by
  have hsing : ∀ A ∈ singletonsFinThree, ∃ a : Fin 3, A = {a} := fun A hA ↦ by
    simp only [singletonsFinThree_def, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  refine ⟨?_, ?_⟩
  · intro A₁ A₂ hA₁ hA₂ B hB hEq
    obtain ⟨a₁, rfl⟩ := hsing A₁ hA₁; obtain ⟨a₂, rfl⟩ := hsing A₂ hA₂
    obtain ⟨b, rfl⟩ := hsing B hB; exact eq_of_singleton_union_eq hEq
  · intro A hA B₁ B₂ hB₁ hB₂ hEq
    obtain ⟨a, rfl⟩ := hsing A hA; obtain ⟨b₁, rfl⟩ := hsing B₁ hB₁
    obtain ⟨b₂, rfl⟩ := hsing B₂ hB₂
    rw [union_comm {a} {b₁}, union_comm {a} {b₂}] at hEq; exact eq_of_singleton_union_eq hEq

/-- Separating witness: `(singletonsFinThree, singletonsFinThree)` is not a recovering pair on
`Fin 3`, since `{0} \ {0} = ∅ = {1} \ {1}` while `{0} ≠ {1}`. -/
theorem not_isRecoveringPair_singletonsFinThree :
    ¬ IsRecoveringPair singletonsFinThree singletonsFinThree := fun h ↦ by
  have h0 : ({0} : Finset (Fin 3)) ∈ singletonsFinThree := by simp [singletonsFinThree_def]
  have h1 : ({1} : Finset (Fin 3)) ∈ singletonsFinThree := by simp [singletonsFinThree_def]
  exact (by decide : ({0} : Finset (Fin 3)) ≠ {1}) (h.1 h0 h1 h0 h1 (by simp))

/-- Product cardinality of `(singletonsFinThree, singletonsFinThree)`: `3 * 3 = 9 > 2 ^ 3`. -/
theorem card_mul_singletonsFinThree : #singletonsFinThree * #singletonsFinThree = 9 := by
  rw [card_singletonsFinThree]

/-- Lower bound `9 ≤ maxCancellativePairProd 3` witnessed by `singletonsFinThree`. -/
theorem nine_le_maxCancellativePairProd_three : 9 ≤ maxCancellativePairProd 3 := by
  have h := card_mul_le_maxCancellativePairProd isCancellativePair_singletonsFinThree
  rwa [card_mul_singletonsFinThree] at h

/-- Lower bound `(3 : ℝ) ^ (2 / 3 : ℝ) ≤ cancellativeGrowthRate` from `singletonsFinThree`. -/
theorem three_rpow_two_thirds_le_cancellativeGrowthRate :
    (3 : ℝ) ^ (2 / 3 : ℝ) ≤ cancellativeGrowthRate := by
  have h9 : (9 : ℝ) ≤ (maxCancellativePairProd 3 : ℝ) := by
    exact_mod_cast nine_le_maxCancellativePairProd_three
  have hrpow : (9 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ (maxCancellativePairProd 3 : ℝ) ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by norm_num) h9 (by norm_num)
  have h3 : (3 : ℝ) ^ (2 / 3 : ℝ) = (9 : ℝ) ^ ((3 : ℝ)⁻¹) := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h3]; exact hrpow.trans (le_cancellativeGrowthRate_of_pos (by positivity))

/-- Negative cancellative witness on `Fin 2`: `({{0}, ∅}, {{0}})` fails `IsCancellativePair`,
since `{0} ∪ {0} = ∅ ∪ {0}` while `{0} ≠ ∅`. -/
theorem not_isCancellativePair_witness :
    ¬ IsCancellativePair ({{0}, ∅} : Finset (Finset (Fin 2)))
      ({{0}} : Finset (Finset (Fin 2))) := fun h ↦ by
  have h0 : ({0} : Finset (Fin 2)) ∈ ({{0}, ∅} : Finset (Finset (Fin 2))) := by simp
  have he : (∅ : Finset (Fin 2)) ∈ ({{0}, ∅} : Finset (Finset (Fin 2))) := by simp
  have hB : ({0} : Finset (Fin 2)) ∈ ({{0}} : Finset (Finset (Fin 2))) := by simp
  exact (singleton_nonempty (0 : Fin 2)).ne_empty (h.1 h0 he hB (by simp))

end Witnesses

end Finset
