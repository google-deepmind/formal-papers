module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Frankl's Binary Sequence Intersection Construction, Open Conjecture, and Base Cases

This module formalizes Frankl's (1977) binary `(t₁, t₂)`-intersection construction on finite
coordinate alphabets, the associated canonical open extremal conjecture, and unconditional proofs
of the small-codimension (`q = 0`, `q = 1`) and `(t₁, t₂) = (1, 1)` regimes:

1. **Binary `(t₁, t₂)`-intersecting families and Frankl's construction**:
   `Finset.IsBinaryTIntersecting` and `Finset.franklBinaryFamily` (binary words `y : α → Fin 2`
   with at least `(|X₁| + t₁) / 2` zeros on `X₁` and `(|X₂| + t₂) / 2` ones on `X₂`), with
   `_def` / `@[simp, grind =]` membership APIs, the exact real-threshold equivalence
   `mem_franklBinaryFamily_real_iff`, verification of `(t₁, t₂)`-intersection, and exact
   cardinality `2 ^ (Fintype.card α - t₁ - t₂)` when `Disjoint X₁ X₂`, `#X₁ = t₁`, `#X₂ = t₂`.
2. **Extremal maximum over Frankl families**: `Finset.franklBinaryMax n t₁ t₂` as the supremum of
   `#(franklBinaryFamily X₁ X₂ t₁ t₂)` over disjoint pairs `(X₁, X₂)` on `Fin n`, with
   attainment `exists_franklBinaryFamily_eq_franklBinaryMax` and lower bound
   `2 ^ (n - t₁ - t₂) ≤ franklBinaryMax n t₁ t₂` whenever `t₁ + t₂ ≤ n`.
3. **Canonical open conjecture**: `Finset.FranklBinarySequenceConjectureAt` and
   `Finset.FranklBinarySequenceConjecture` as standard Lean axioms `Prop` predicates, with
   universe-polymorphic `Fintype` transfer.
4. **Unconditional base cases and sharpness witnesses**: exact determinations
   `franklBinaryMax (t₁ + t₂) t₁ t₂ = 1` and `franklBinaryMax (t₁ + t₂ + 1) t₁ t₂ = 2`, proofs of
   `FranklBinarySequenceConjectureAt (t₁ + t₂) t₁ t₂` and
   `FranklBinarySequenceConjectureAt (t₁ + t₂ + 1) t₁ t₂`, the general `(1, 1)` bound
   `4 * #ℱ ≤ 2 ^ Fintype.card α` via Kleitman's upward/downward-closure method and Harris's
   inequality (`franklBinaryMax n 1 1 = 2 ^ (n - 2)` and
   `FranklBinarySequenceConjectureAt n 1 1`), and concrete witnesses on `Fin 4` and `Fin 1`.

## Main declarations

* `Finset.IsBinaryTIntersecting`, `Finset.isBinaryTIntersecting_def`,
  `Finset.isBinaryTIntersecting_iff`, `Finset.isBinaryTIntersecting_empty`,
  `Finset.IsBinaryTIntersecting.mono_right`, `Finset.IsBinaryTIntersecting.anti_left`.
* `Finset.franklBinaryFamily`, `Finset.franklBinaryFamily_def`, `Finset.mem_franklBinaryFamily`,
  `Finset.mem_franklBinaryFamily_real_iff`, `Finset.isBinaryTIntersecting_franklBinaryFamily`,
  `Finset.franklBinaryFamily_isBinaryTIntersecting`,
  `Finset.card_franklBinaryFamily_eq_two_pow_sub`,
  `Finset.two_pow_sub_le_card_franklBinaryFamily`.
* `Finset.franklBinaryMax`, `Finset.franklBinaryMax_def`,
  `Finset.card_franklBinaryFamily_le_franklBinaryMax`,
  `Finset.card_franklBinaryFamily_le_franklBinaryMax_fintype`,
  `Finset.exists_franklBinaryFamily_eq_franklBinaryMax`, `Finset.two_pow_sub_le_franklBinaryMax`.
* `Finset.FranklBinarySequenceConjectureAt`, `Finset.franklBinarySequenceConjectureAt_def`,
  `Finset.franklBinarySequenceConjectureAt_iff`,
  `Finset.franklBinarySequenceConjectureAt_iff_isBinaryTIntersecting`,
  `Finset.franklBinarySequenceConjectureAt_iff_fintype`,
  `Finset.card_le_franklBinaryMax_of_conjectureAt`, `Finset.FranklBinarySequenceConjecture`,
  `Finset.franklBinarySequenceConjecture_def`, `Finset.franklBinarySequenceConjecture_iff`.
* `Finset.franklBinaryMax_add_zero`, `Finset.franklBinarySequenceConjectureAt_add_zero`,
  `Finset.franklBinaryMax_add_one`, `Finset.franklBinarySequenceConjectureAt_add_one`,
  `Finset.four_mul_card_le_two_pow_of_isBinaryOneIntersecting`, `Finset.franklBinaryMax_one_one`,
  `Finset.franklBinarySequenceConjectureAt_one_one`.
* `Finset.exists_franklBinary_witness_fin_four`,
  `Finset.exists_franklBinary_majority_witness_fin_four`,
  `Finset.exists_franklBinary_sharpness_fin_one`.

## References

* Peter Frankl, Andrey Kupavskii, *Intersection problems and a correlation inequality for
  integer sequences*, arXiv:2408.08221 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Binary `(t₁, t₂)`-Intersecting Families and Frankl's Construction -/

section BinaryTIntersecting

variable {α : Type*} [Fintype α]

/-- A finite family `ℱ` of binary sequences `α → Fin 2` is `(t₁, t₂)`-intersecting if every
pair `y, z ∈ ℱ` shares at least `t₁` coordinates with value `0` and at least `t₂` coordinates
with value `1`. -/
def IsBinaryTIntersecting (t₁ t₂ : ℕ) (ℱ : Finset (α → Fin 2)) : Prop :=
  ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
    t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
      t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)

/-- Definitional unfolding of `Finset.IsBinaryTIntersecting`. -/
theorem isBinaryTIntersecting_def (t₁ t₂ : ℕ) (ℱ : Finset (α → Fin 2)) :
    IsBinaryTIntersecting t₁ t₂ ℱ =
      (∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
        t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
          t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) :=
  rfl

/-- Characterization of `Finset.IsBinaryTIntersecting`. -/
@[simp, grind =]
theorem isBinaryTIntersecting_iff {t₁ t₂ : ℕ} {ℱ : Finset (α → Fin 2)} :
    IsBinaryTIntersecting t₁ t₂ ℱ ↔
      ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
        t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
          t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1) :=
  Iff.rfl

/-- The empty family of binary sequences is `(t₁, t₂)`-intersecting for all `t₁, t₂ : ℕ`. -/
theorem isBinaryTIntersecting_empty (t₁ t₂ : ℕ) :
    IsBinaryTIntersecting t₁ t₂ (∅ : Finset (α → Fin 2)) := by
  simp

/-- Downward monotonicity of `Finset.IsBinaryTIntersecting` in the sequence family. -/
theorem IsBinaryTIntersecting.mono_right {t₁ t₂ : ℕ} {ℱ 𝒢 : Finset (α → Fin 2)}
    (h𝒢ℱ : 𝒢 ⊆ ℱ) (hℱ : IsBinaryTIntersecting t₁ t₂ ℱ) :
    IsBinaryTIntersecting t₁ t₂ 𝒢 :=
  fun _ hy _ hz ↦ hℱ (h𝒢ℱ hy) (h𝒢ℱ hz)

/-- Antitonicity of `Finset.IsBinaryTIntersecting` in the intersection thresholds `(t₁, t₂)`. -/
theorem IsBinaryTIntersecting.anti_left {s₁ s₂ t₁ t₂ : ℕ} {ℱ : Finset (α → Fin 2)}
    (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hℱ : IsBinaryTIntersecting t₁ t₂ ℱ) :
    IsBinaryTIntersecting s₁ s₂ ℱ := fun _ hy _ hz ↦
  let h := hℱ hy hz
  ⟨h₁.trans h.1, h₂.trans h.2⟩

end BinaryTIntersecting

section FranklBinaryFamily

private lemma card_inter_ge_of_two_mul_ge {α : Type*} [DecidableEq α] {X A B : Finset α}
    {t : ℕ} (hAX : A ⊆ X) (hBX : B ⊆ X) (hA : X.card + t ≤ 2 * A.card)
    (hB : X.card + t ≤ 2 * B.card) : t ≤ #(A ∩ B) := by
  have hAB : #(A ∪ B) ≤ X.card := card_le_card (union_subset hAX hBX)
  have hcu := card_union_add_card_inter A B
  omega

variable {α : Type*} [Fintype α]

/-- Frankl's binary `(t₁, t₂)`-intersecting construction attached to coordinate subsets `X₁, X₂`:
all binary sequences `y : α → Fin 2` with `|X₁| + t₁ ≤ 2 * |{j ∈ X₁ | y j = 0}|` and
`|X₂| + t₂ ≤ 2 * |{j ∈ X₂ | y j = 1}|`. -/
noncomputable def franklBinaryFamily (X₁ X₂ : Finset α) (t₁ t₂ : ℕ) : Finset (α → Fin 2) :=
  by classical exact univ.filter fun y ↦
    X₁.card + t₁ ≤ 2 * #(X₁.filter fun j ↦ y j = 0) ∧
      X₂.card + t₂ ≤ 2 * #(X₂.filter fun j ↦ y j = 1)

/-- Definitional unfolding of `Finset.franklBinaryFamily`. -/
theorem franklBinaryFamily_def [DecidableEq α] (X₁ X₂ : Finset α) (t₁ t₂ : ℕ) :
    franklBinaryFamily X₁ X₂ t₁ t₂ =
      univ.filter fun y ↦
        X₁.card + t₁ ≤ 2 * #(X₁.filter fun j ↦ y j = 0) ∧
          X₂.card + t₂ ≤ 2 * #(X₂.filter fun j ↦ y j = 1) := by
  ext y
  classical
  simp [franklBinaryFamily]

/-- Membership characterization for `Finset.franklBinaryFamily`. -/
@[simp, grind =]
theorem mem_franklBinaryFamily {X₁ X₂ : Finset α} {t₁ t₂ : ℕ} {y : α → Fin 2} :
    y ∈ franklBinaryFamily X₁ X₂ t₁ t₂ ↔
      X₁.card + t₁ ≤ 2 * #(X₁.filter fun j ↦ y j = 0) ∧
        X₂.card + t₂ ≤ 2 * #(X₂.filter fun j ↦ y j = 1) := by
  classical
  simp [franklBinaryFamily]

/-- Exact real-threshold membership characterization for `Finset.franklBinaryFamily`, avoiding
natural-number floor division mismatch when `#X₁ + t₁` or `#X₂ + t₂` is odd. -/
theorem mem_franklBinaryFamily_real_iff {X₁ X₂ : Finset α} {t₁ t₂ : ℕ} {y : α → Fin 2} :
    y ∈ franklBinaryFamily X₁ X₂ t₁ t₂ ↔
      ((X₁.card : ℝ) + t₁) / 2 ≤ (#(X₁.filter fun j ↦ y j = 0) : ℝ) ∧
        ((X₂.card : ℝ) + t₂) / 2 ≤ (#(X₂.filter fun j ↦ y j = 1) : ℝ) := by
  rw [mem_franklBinaryFamily]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor
  · have h₁' : (X₁.card : ℝ) + t₁ ≤ 2 * (#(X₁.filter fun j ↦ y j = 0) : ℝ) := by
      exact_mod_cast h₁
    linarith
  · have h₂' : (X₂.card : ℝ) + t₂ ≤ 2 * (#(X₂.filter fun j ↦ y j = 1) : ℝ) := by
      exact_mod_cast h₂
    linarith
  · exact_mod_cast
      (by linarith : (X₁.card : ℝ) + t₁ ≤ 2 * (#(X₁.filter fun j ↦ y j = 0) : ℝ))
  · exact_mod_cast
      (by linarith : (X₂.card : ℝ) + t₂ ≤ 2 * (#(X₂.filter fun j ↦ y j = 1) : ℝ))

/-- Every Frankl binary family `franklBinaryFamily X₁ X₂ t₁ t₂` is `(t₁, t₂)`-intersecting. -/
theorem isBinaryTIntersecting_franklBinaryFamily (X₁ X₂ : Finset α) (t₁ t₂ : ℕ) :
    ∀ ⦃y⦄, y ∈ franklBinaryFamily X₁ X₂ t₁ t₂ →
      ∀ ⦃z⦄, z ∈ franklBinaryFamily X₁ X₂ t₁ t₂ →
        t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
          t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1) := by
  classical
  intro y hy z hz
  rw [mem_franklBinaryFamily] at hy hz
  refine ⟨?_, ?_⟩
  · have h₀ := card_inter_ge_of_two_mul_ge (filter_subset _ X₁) (filter_subset _ X₁) hy.1 hz.1
    refine h₀.trans (card_le_card fun i hi ↦ ?_)
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.2, hi.2.2⟩
  · have h₁ := card_inter_ge_of_two_mul_ge (filter_subset _ X₂) (filter_subset _ X₂) hy.2 hz.2
    refine h₁.trans (card_le_card fun i hi ↦ ?_)
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.2, hi.2.2⟩

/-- Bundled `IsBinaryTIntersecting` form of `Finset.isBinaryTIntersecting_franklBinaryFamily`. -/
theorem franklBinaryFamily_isBinaryTIntersecting (X₁ X₂ : Finset α) (t₁ t₂ : ℕ) :
    IsBinaryTIntersecting t₁ t₂ (franklBinaryFamily X₁ X₂ t₁ t₂) :=
  isBinaryTIntersecting_franklBinaryFamily X₁ X₂ t₁ t₂

/-- Exact cardinality formula for `Finset.franklBinaryFamily` when `X₁` and `X₂` are disjoint
subsets of cardinalities `t₁` and `t₂`: `#(franklBinaryFamily X₁ X₂ t₁ t₂) = 2 ^ (|α| - t₁ - t₂)`.
-/
theorem card_franklBinaryFamily_eq_two_pow_sub {X₁ X₂ : Finset α} {t₁ t₂ : ℕ}
    (hdisj : Disjoint X₁ X₂) (hX₁ : #X₁ = t₁) (hX₂ : #X₂ = t₂) :
    #(franklBinaryFamily X₁ X₂ t₁ t₂) = 2 ^ (Fintype.card α - t₁ - t₂) := by
  classical
  have hmem : ∀ y : α → Fin 2,
      y ∈ franklBinaryFamily X₁ X₂ t₁ t₂ ↔ (∀ j ∈ X₁, y j = 0) ∧ (∀ j ∈ X₂, y j = 1) := by
    intro y
    rw [mem_franklBinaryFamily]
    constructor
    · rintro ⟨h₁, h₂⟩
      have hf₁ : #(X₁.filter fun j ↦ y j = 0) = #X₁ :=
        le_antisymm (card_filter_le X₁ _) (by omega)
      have hf₂ : #(X₂.filter fun j ↦ y j = 1) = #X₂ :=
        le_antisymm (card_filter_le X₂ _) (by omega)
      exact ⟨card_filter_eq_iff.mp hf₁, card_filter_eq_iff.mp hf₂⟩
    · rintro ⟨h₁, h₂⟩
      rw [filter_true_of_mem h₁, filter_true_of_mem h₂, hX₁, hX₂]
      omega
  let e : {y : α → Fin 2 // y ∈ franklBinaryFamily X₁ X₂ t₁ t₂} ≃ (↥(X₁ ∪ X₂)ᶜ → Fin 2) :=
    { toFun := fun y j ↦ y.val j.val
      invFun := fun g ↦
        ⟨fun j ↦ if h₁ : j ∈ X₁ then 0 else if h₂ : j ∈ X₂ then 1 else
            g ⟨j, mem_compl.mpr (by simp [h₁, h₂])⟩,
          (hmem _).mpr ⟨fun j hj ↦ by simp [hj], fun j hj ↦ by
            have hj₁ : j ∉ X₁ := disjoint_right.mp hdisj hj
            simp [hj₁, hj]⟩⟩
      left_inv := fun y ↦ by
        obtain ⟨hy₁, hy₂⟩ := (hmem y.val).mp y.property
        ext j
        by_cases hj₁ : j ∈ X₁
        · simp [hj₁, hy₁ j hj₁]
        · by_cases hj₂ : j ∈ X₂
          · simp [hj₁, hj₂, hy₂ j hj₂]
          · simp [hj₁, hj₂]
      right_inv := fun g ↦ by
        ext ⟨j, hj⟩
        have hnot : j ∉ X₁ ∧ j ∉ X₂ := by simpa [mem_compl, mem_union] using hj
        simp [hnot.1, hnot.2] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, card_compl, card_union_of_disjoint hdisj, hX₁, hX₂, Nat.sub_add_eq]

/-- Lower bound `2 ^ (|α| - t₁ - t₂) ≤ #(franklBinaryFamily X₁ X₂ t₁ t₂)` when `Disjoint X₁ X₂`,
`#X₁ = t₁`, and `#X₂ = t₂`. -/
theorem two_pow_sub_le_card_franklBinaryFamily {X₁ X₂ : Finset α} {t₁ t₂ : ℕ}
    (hdisj : Disjoint X₁ X₂) (hX₁ : #X₁ = t₁) (hX₂ : #X₂ = t₂) :
    2 ^ (Fintype.card α - t₁ - t₂) ≤ #(franklBinaryFamily X₁ X₂ t₁ t₂) :=
  (card_franklBinaryFamily_eq_two_pow_sub hdisj hX₁ hX₂).ge

end FranklBinaryFamily

/-! ### 2. Extremal Maximum Over Frankl Binary Families -/

section FranklBinaryMax

/-- Maximum cardinality of `Finset.franklBinaryFamily X₁ X₂ t₁ t₂` over all disjoint pairs
`X₁, X₂ : Finset (Fin n)`. -/
noncomputable def franklBinaryMax (n t₁ t₂ : ℕ) : ℕ := by
  classical
  exact (univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦ Disjoint p.1 p.2).sup
    fun p ↦ #(franklBinaryFamily p.1 p.2 t₁ t₂)

/-- Definitional unfolding of `Finset.franklBinaryMax`. -/
theorem franklBinaryMax_def (n t₁ t₂ : ℕ) :
    franklBinaryMax n t₁ t₂ =
      (univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦ Disjoint p.1 p.2).sup
        fun p ↦ #(franklBinaryFamily p.1 p.2 t₁ t₂) := by
  classical
  simp only [franklBinaryMax]

/-- Any Frankl binary family associated with disjoint sets `X₁, X₂ : Finset (Fin n)` has
cardinality at most `franklBinaryMax n t₁ t₂`. -/
theorem card_franklBinaryFamily_le_franklBinaryMax {n t₁ t₂ : ℕ} {X₁ X₂ : Finset (Fin n)}
    (hdisj : Disjoint X₁ X₂) :
    #(franklBinaryFamily X₁ X₂ t₁ t₂) ≤ franklBinaryMax n t₁ t₂ := by
  rw [franklBinaryMax_def]
  exact le_sup (f := fun p : Finset (Fin n) × Finset (Fin n) ↦
    #(franklBinaryFamily p.1 p.2 t₁ t₂)) (mem_filter.mpr ⟨mem_univ (X₁, X₂), hdisj⟩)

private lemma card_filter_map_equiv {α β : Type*} (e : α ≃ β) (X : Finset α)
    (y : β → Fin 2) (c : Fin 2) :
    #((X.map e.toEmbedding).filter fun j ↦ y j = c) = #(X.filter fun j ↦ y (e j) = c) := by
  classical
  refine card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
  · intro j hj
    rw [mem_filter, mem_map] at hj
    obtain ⟨⟨i, hi, rfl⟩, hjc⟩ := hj
    exact mem_filter.mpr ⟨by simpa using hi, by simpa using hjc⟩
  · intro j₁ _ j₂ _ hEq
    exact e.symm.injective hEq
  · intro i hi
    rw [mem_filter] at hi
    exact ⟨e i, mem_filter.mpr ⟨mem_map_of_mem _ hi.1, hi.2⟩, e.symm_apply_apply i⟩

private theorem card_franklBinaryFamily_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X₁ X₂ : Finset α) (t₁ t₂ : ℕ) :
    #(franklBinaryFamily (X₁.map e.toEmbedding) (X₂.map e.toEmbedding) t₁ t₂) =
      #(franklBinaryFamily X₁ X₂ t₁ t₂) := by
  classical
  refine card_bij (fun y _ ↦ y ∘ e) ?_ ?_ ?_
  · intro y hy
    rw [mem_franklBinaryFamily] at hy ⊢
    rw [card_map, card_map, card_filter_map_equiv e X₁ y 0,
      card_filter_map_equiv e X₂ y 1] at hy
    exact hy
  · intro y₁ _ y₂ _ hEq
    funext k
    simpa using congrArg (fun f ↦ f (e.symm k)) hEq
  · intro z hz
    refine ⟨z ∘ e.symm, ?_, ?_⟩
    · rw [mem_franklBinaryFamily] at hz ⊢
      rw [card_map, card_map, card_filter_map_equiv e X₁ (z ∘ e.symm) 0,
        card_filter_map_equiv e X₂ (z ∘ e.symm) 1]
      simpa using hz
    · funext j
      simp

/-- Universe-polymorphic form of `Finset.card_franklBinaryFamily_le_franklBinaryMax` on any
finite ground type `α`. -/
theorem card_franklBinaryFamily_le_franklBinaryMax_fintype {α : Type*} [Fintype α] {t₁ t₂ : ℕ}
    {X₁ X₂ : Finset α} (hdisj : Disjoint X₁ X₂) :
    #(franklBinaryFamily X₁ X₂ t₁ t₂) ≤ franklBinaryMax (Fintype.card α) t₁ t₂ := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← card_franklBinaryFamily_map_equiv e X₁ X₂ t₁ t₂]
  refine card_franklBinaryFamily_le_franklBinaryMax ?_
  rw [disjoint_left]
  intro j hj₁ hj₂
  rw [mem_map] at hj₁ hj₂
  obtain ⟨i₁, hi₁, rfl⟩ := hj₁
  obtain ⟨i₂, hi₂, heq⟩ := hj₂
  have hi : i₁ = i₂ := e.injective heq.symm
  exact disjoint_left.mp hdisj hi₁ (hi ▸ hi₂)

/-- For all `n t₁ t₂ : ℕ`, there exists a disjoint pair `X₁, X₂ : Finset (Fin n)` attaining
`franklBinaryMax n t₁ t₂`. -/
theorem exists_franklBinaryFamily_eq_franklBinaryMax (n t₁ t₂ : ℕ) :
    ∃ X₁ X₂ : Finset (Fin n),
      Disjoint X₁ X₂ ∧ #(franklBinaryFamily X₁ X₂ t₁ t₂) = franklBinaryMax n t₁ t₂ := by
  let S : Finset (Finset (Fin n) × Finset (Fin n)) :=
    univ.filter fun p ↦ Disjoint p.1 p.2
  have hS : S.Nonempty := ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, disjoint_empty_left ∅⟩⟩
  obtain ⟨⟨X₁, X₂⟩, hmem, hsup⟩ := exists_mem_eq_sup S hS
    fun p ↦ #(franklBinaryFamily p.1 p.2 t₁ t₂)
  rw [franklBinaryMax_def]
  exact ⟨X₁, X₂, (mem_filter.mp hmem).2, hsup.symm⟩

/-- Whenever `t₁ + t₂ ≤ n`, `franklBinaryMax n t₁ t₂` is at least `2 ^ (n - t₁ - t₂)`. -/
theorem two_pow_sub_le_franklBinaryMax {n t₁ t₂ : ℕ} (h : t₁ + t₂ ≤ n) :
    2 ^ (n - t₁ - t₂) ≤ franklBinaryMax n t₁ t₂ := by
  let X₁ : Finset (Fin n) := univ.filter fun i ↦ i.val < t₁
  let X₂ : Finset (Fin n) := univ.filter fun i ↦ t₁ ≤ i.val ∧ i.val < t₁ + t₂
  have hdisj : Disjoint X₁ X₂ := by
    rw [disjoint_left]
    intro i hi₁ hi₂
    simp only [X₁, X₂, mem_filter, mem_univ, true_and] at hi₁ hi₂
    omega
  have hX₁ : #X₁ = t₁ := by
    have hbij : #X₁ = #(range t₁) := by
      refine card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [X₁, mem_filter, mem_univ, true_and] at hi
        exact mem_range.mpr hi
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext hEq
      · intro k hk
        rw [mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp [X₁, hk], rfl⟩
    rw [hbij, card_range]
  have hX₂ : #X₂ = t₂ := by
    have hbij : #X₂ = #(range t₂) := by
      refine card_bij (fun i _ ↦ i.val - t₁) ?_ ?_ ?_
      · intro i hi
        simp only [X₂, mem_filter, mem_univ, true_and] at hi
        rw [mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ hEq
        simp only [X₂, mem_filter, mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro k hk
        rw [mem_range] at hk
        refine ⟨⟨t₁ + k, by omega⟩, ?_, by dsimp; omega⟩
        simp only [X₂, mem_filter, mem_univ, true_and]
        omega
    rw [hbij, card_range]
  have hle := two_pow_sub_le_card_franklBinaryFamily hdisj hX₁ hX₂
  rw [Fintype.card_fin] at hle
  exact hle.trans (card_franklBinaryFamily_le_franklBinaryMax hdisj)

end FranklBinaryMax

/-! ### 3. Frankl's Binary Sequence Intersection Conjecture -/

section OpenConjecture

/-- The pointwise **Frankl Binary Sequence Conjecture** at `(n, t₁, t₂)` (Frankl, 1977):
whenever `1 ≤ t₁`, `1 ≤ t₂`, and `t₁ + t₂ ≤ n`, every `(t₁, t₂)`-intersecting binary family
`ℱ : Finset (Fin n → Fin 2)` satisfies `#ℱ ≤ franklBinaryMax n t₁ t₂`. -/
def FranklBinarySequenceConjectureAt (n t₁ t₂ : ℕ) : Prop :=
  1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ n →
    ∀ ℱ : Finset (Fin n → Fin 2),
      (∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
        t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
          t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) →
      #ℱ ≤ franklBinaryMax n t₁ t₂

/-- Definitional unfolding of `Finset.FranklBinarySequenceConjectureAt`. -/
theorem franklBinarySequenceConjectureAt_def (n t₁ t₂ : ℕ) :
    FranklBinarySequenceConjectureAt n t₁ t₂ =
      (1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ n →
        ∀ ℱ : Finset (Fin n → Fin 2),
          (∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
            t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
              t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) →
          #ℱ ≤ franklBinaryMax n t₁ t₂) :=
  rfl

/-- Logical characterization of `Finset.FranklBinarySequenceConjectureAt`. -/
theorem franklBinarySequenceConjectureAt_iff (n t₁ t₂ : ℕ) :
    FranklBinarySequenceConjectureAt n t₁ t₂ ↔
      1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ n →
        ∀ ℱ : Finset (Fin n → Fin 2),
          (∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
            t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
              t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) →
          #ℱ ≤ franklBinaryMax n t₁ t₂ :=
  Iff.rfl

/-- Characterization of `Finset.FranklBinarySequenceConjectureAt` in terms of
`Finset.IsBinaryTIntersecting`. -/
theorem franklBinarySequenceConjectureAt_iff_isBinaryTIntersecting (n t₁ t₂ : ℕ) :
    FranklBinarySequenceConjectureAt n t₁ t₂ ↔
      1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ n →
        ∀ ℱ : Finset (Fin n → Fin 2), IsBinaryTIntersecting t₁ t₂ ℱ →
          #ℱ ≤ franklBinaryMax n t₁ t₂ :=
  Iff.rfl

private lemma card_filter_eq_pair_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (y z : α → Fin 2) (c : Fin 2) :
    #(univ.filter fun i ↦ y i = c ∧ z i = c) =
      #(univ.filter fun j ↦ (y ∘ e.symm) j = c ∧ (z ∘ e.symm) j = c) := by
  refine card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨mem_univ _, by simpa using hi.2⟩
  · intro i₁ _ i₂ _ hEq
    exact e.injective hEq
  · intro j hj
    rw [mem_filter] at hj
    exact ⟨e.symm j, mem_filter.mpr ⟨mem_univ _, hj.2⟩, e.apply_symm_apply j⟩

private theorem isBinaryTIntersecting_image_comp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq (β → Fin 2)] (e : α ≃ β) {t₁ t₂ : ℕ} {ℱ : Finset (α → Fin 2)}
    (hℱ : ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
      t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
        t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) :
    ∀ ⦃y⦄, y ∈ ℱ.image (fun f ↦ f ∘ e.symm) → ∀ ⦃z⦄, z ∈ ℱ.image (fun f ↦ f ∘ e.symm) →
      t₁ ≤ #(univ.filter fun j ↦ y j = 0 ∧ z j = 0) ∧
        t₂ ≤ #(univ.filter fun j ↦ y j = 1 ∧ z j = 1) := by
  intro y' hy' z' hz'
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hz'
  have h := hℱ hy hz
  exact ⟨card_filter_eq_pair_equiv e y z 0 ▸ h.1, card_filter_eq_pair_equiv e y z 1 ▸ h.2⟩

/-- Equivalence between `Finset.FranklBinarySequenceConjectureAt n t₁ t₂` on `Fin n` and the
corresponding upper bound over any finite ground type `α` with `Fintype.card α = n`. -/
theorem franklBinarySequenceConjectureAt_iff_fintype {α : Type*} [Fintype α] {n t₁ t₂ : ℕ}
    (hn : Fintype.card α = n) :
    FranklBinarySequenceConjectureAt n t₁ t₂ ↔
      (1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ Fintype.card α →
        ∀ ℱ : Finset (α → Fin 2),
          (∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
            t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
              t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) →
          #ℱ ≤ franklBinaryMax (Fintype.card α) t₁ t₂) := by
  classical
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  refine ⟨fun h ht₁ ht₂ hsum ℱ hℱ ↦ ?_, fun h ht₁ ht₂ hsum ℱ hℱ ↦ ?_⟩
  · let ℱ' : Finset (Fin n → Fin 2) := ℱ.image (fun f ↦ f ∘ e.symm)
    have hcard : #ℱ' = #ℱ := card_image_of_injective ℱ fun f g hEq ↦ by
      funext i
      simpa using congrArg (fun φ ↦ φ (e i)) hEq
    have hle := h ht₁ ht₂ (hn ▸ hsum) ℱ' (isBinaryTIntersecting_image_comp e hℱ)
    simpa [hcard, hn] using hle
  · let ℱ' : Finset (α → Fin 2) := ℱ.image (fun f ↦ f ∘ e)
    have hcard : #ℱ' = #ℱ := card_image_of_injective ℱ fun f g hEq ↦ by
      funext j
      simpa using congrArg (fun φ ↦ φ (e.symm j)) hEq
    have hle := h ht₁ ht₂ (hn ▸ hsum) ℱ' (isBinaryTIntersecting_image_comp e.symm hℱ)
    simpa [hcard, hn] using hle

/-- Conditional transfer of `Finset.FranklBinarySequenceConjectureAt` to an arbitrary finite
ground type `α`. -/
theorem card_le_franklBinaryMax_of_conjectureAt {α : Type*} [Fintype α] {t₁ t₂ : ℕ}
    (hconj : FranklBinarySequenceConjectureAt (Fintype.card α) t₁ t₂)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ ≤ Fintype.card α)
    {ℱ : Finset (α → Fin 2)}
    (hℱ : ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
      t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
        t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) :
    #ℱ ≤ franklBinaryMax (Fintype.card α) t₁ t₂ :=
  (franklBinarySequenceConjectureAt_iff_fintype rfl).mp hconj ht₁ ht₂ hsum ℱ hℱ

/-- The full **Frankl Binary Sequence Intersection Conjecture** (Frankl, 1977):
`FranklBinarySequenceConjectureAt n t₁ t₂` holds for all `n t₁ t₂ : ℕ`. -/
def FranklBinarySequenceConjecture : Prop :=
  ∀ n t₁ t₂ : ℕ, FranklBinarySequenceConjectureAt n t₁ t₂

/-- Definitional unfolding of `Finset.FranklBinarySequenceConjecture`. -/
theorem franklBinarySequenceConjecture_def :
    FranklBinarySequenceConjecture =
      (∀ n t₁ t₂ : ℕ, FranklBinarySequenceConjectureAt n t₁ t₂) :=
  rfl

/-- Expanded characterization of `Finset.FranklBinarySequenceConjecture`. -/
theorem franklBinarySequenceConjecture_iff :
    FranklBinarySequenceConjecture ↔
      ∀ n t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ → t₁ + t₂ ≤ n →
        ∀ ℱ : Finset (Fin n → Fin 2),
          (∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
            t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
              t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) →
          #ℱ ≤ franklBinaryMax n t₁ t₂ :=
  Iff.rfl

end OpenConjecture

/-! ### 4. Unconditional Base Cases (`q = 0`, `q = 1`, and `(1, 1)`) -/

section BaseCases

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma card_le_one_of_isBinaryTIntersecting_add_zero {α : Type*} [Fintype α] {t₁ t₂ : ℕ}
    (hn : Fintype.card α = t₁ + t₂) {ℱ : Finset (α → Fin 2)}
    (hℱ : ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
      t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
        t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) :
    #ℱ ≤ 1 := by
  classical
  refine card_le_one.mpr fun y hy z hz ↦ ?_
  obtain ⟨h₀, h₁⟩ := hℱ hy hz
  let S₀ : Finset α := univ.filter fun i ↦ y i = 0 ∧ z i = 0
  let S₁ : Finset α := univ.filter fun i ↦ y i = 1 ∧ z i = 1
  have hS₀ : t₁ ≤ #S₀ := h₀
  have hS₁ : t₂ ≤ #S₁ := h₁
  have hdisj : Disjoint S₀ S₁ := by
    rw [disjoint_left]
    intro i hi₀ hi₁
    simp only [S₀, S₁, mem_filter, mem_univ, true_and] at hi₀ hi₁
    exact absurd (hi₀.1.symm.trans hi₁.1) (by decide)
  have hcard : #(S₀ ∪ S₁) = #(univ : Finset α) := by
    have hle : #(S₀ ∪ S₁) ≤ #(univ : Finset α) := card_le_univ _
    rw [card_union_of_disjoint hdisj] at hle ⊢
    rw [card_univ, hn] at hle ⊢
    omega
  have huniv : S₀ ∪ S₁ = (univ : Finset α) :=
    eq_univ_of_card (S₀ ∪ S₁) (hcard.trans (card_univ (α := α)).symm)
  funext i
  have hi : i ∈ S₀ ∪ S₁ := huniv ▸ mem_univ i
  rcases mem_union.mp hi with hi₀ | hi₁
  · simp only [S₀, mem_filter, mem_univ, true_and] at hi₀
    exact hi₀.1.trans hi₀.2.symm
  · simp only [S₁, mem_filter, mem_univ, true_and] at hi₁
    exact hi₁.1.trans hi₁.2.symm

/-- Exact extremal value at `q = 0`: `franklBinaryMax (t₁ + t₂) t₁ t₂ = 1`. -/
theorem franklBinaryMax_add_zero (t₁ t₂ : ℕ) : franklBinaryMax (t₁ + t₂) t₁ t₂ = 1 := by
  have hlo : 1 ≤ franklBinaryMax (t₁ + t₂) t₁ t₂ := by
    simpa using two_pow_sub_le_franklBinaryMax (n := t₁ + t₂) (t₁ := t₁) (t₂ := t₂) le_rfl
  obtain ⟨X₁, X₂, _, hmax⟩ := exists_franklBinaryFamily_eq_franklBinaryMax (t₁ + t₂) t₁ t₂
  have hhi : #(franklBinaryFamily X₁ X₂ t₁ t₂) ≤ 1 :=
    card_le_one_of_isBinaryTIntersecting_add_zero (Fintype.card_fin (t₁ + t₂))
      (isBinaryTIntersecting_franklBinaryFamily X₁ X₂ t₁ t₂)
  omega

/-- Unconditional `q = 0` case of Frankl's Binary Sequence Conjecture: when `n = t₁ + t₂`, every
`(t₁, t₂)`-intersecting binary family has cardinality at most
`1 = franklBinaryMax (t₁ + t₂) t₁ t₂`. -/
theorem franklBinarySequenceConjectureAt_add_zero (t₁ t₂ : ℕ) :
    FranklBinarySequenceConjectureAt (t₁ + t₂) t₁ t₂ := by
  intro _ _ _ ℱ hℱ
  rw [franklBinaryMax_add_zero]
  exact card_le_one_of_isBinaryTIntersecting_add_zero (Fintype.card_fin (t₁ + t₂)) hℱ

private lemma exists_unique_diff_of_ne_of_add_one {α : Type*} [Fintype α] {t₁ t₂ : ℕ}
    (hn : Fintype.card α = t₁ + t₂ + 1) {u v : α → Fin 2} (huv : u ≠ v)
    (h₀ : t₁ ≤ #(univ.filter fun i ↦ u i = 0 ∧ v i = 0))
    (h₁ : t₂ ≤ #(univ.filter fun i ↦ u i = 1 ∧ v i = 1)) :
    ∃ i₀ : α, u i₀ ≠ v i₀ ∧ ∀ i : α, i ≠ i₀ → u i = v i := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv
  let S₀ : Finset α := univ.filter fun i ↦ u i = 0 ∧ v i = 0
  let S₁ : Finset α := univ.filter fun i ↦ u i = 1 ∧ v i = 1
  let E : Finset α := univ.filter fun i ↦ u i = v i
  have hS₀ : t₁ ≤ #S₀ := h₀
  have hS₁ : t₂ ≤ #S₁ := h₁
  have hdisj : Disjoint S₀ S₁ := by
    rw [disjoint_left]
    intro i ha hb
    simp only [S₀, S₁, mem_filter, mem_univ, true_and] at ha hb
    exact absurd (ha.1.symm.trans hb.1) (by decide)
  have hsubE : S₀ ∪ S₁ ⊆ E := by
    intro i hi
    rcases mem_union.mp hi with ha | hb
    · simp only [S₀, mem_filter, mem_univ, true_and] at ha
      exact mem_filter.mpr ⟨mem_univ i, ha.1.trans ha.2.symm⟩
    · simp only [S₁, mem_filter, mem_univ, true_and] at hb
      exact mem_filter.mpr ⟨mem_univ i, hb.1.trans hb.2.symm⟩
  have hE_ge : t₁ + t₂ ≤ #E := by
    have hle := card_le_card hsubE
    rw [card_union_of_disjoint hdisj] at hle
    omega
  have hE_sub : E ⊆ univ.erase i₀ := by
    intro i hi
    rw [mem_filter] at hi
    exact mem_erase.mpr ⟨fun heq ↦ hi₀ (heq ▸ hi.2), mem_univ i⟩
  have hcard_erase : #(univ.erase i₀) = t₁ + t₂ := by
    rw [card_erase_of_mem (mem_univ i₀), card_univ, hn]
    omega
  have hEq : E = univ.erase i₀ := eq_of_subset_of_card_le hE_sub (hcard_erase ▸ hE_ge)
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  have himem : i ∈ E := hEq ▸ mem_erase.mpr ⟨hi, mem_univ i⟩
  exact (mem_filter.mp himem).2

private lemma card_le_two_of_isBinaryTIntersecting_add_one {α : Type*} [Fintype α] {t₁ t₂ : ℕ}
    (hn : Fintype.card α = t₁ + t₂ + 1) {ℱ : Finset (α → Fin 2)}
    (hℱ : ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
      t₁ ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
        t₂ ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) :
    #ℱ ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ #ℱ := by omega
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #ℱ)
  have h2 : 2 ≤ #(ℱ.erase y) := by rw [card_erase_of_mem hy]; omega
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #(ℱ.erase y))
  have hzy : z ≠ y := (mem_erase.mp hz).1
  have hzℱ : z ∈ ℱ := (mem_erase.mp hz).2
  have h1 : 1 ≤ #((ℱ.erase y).erase z) := by rw [card_erase_of_mem hz]; omega
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #((ℱ.erase y).erase z))
  have hwz : w ≠ z := (mem_erase.mp hw).1
  have hwy : w ≠ y := (mem_erase.mp (mem_erase.mp hw).2).1
  have hwℱ : w ∈ ℱ := (mem_erase.mp (mem_erase.mp hw).2).2
  obtain ⟨hyz_₀, hyz_₁⟩ := hℱ hy hzℱ
  obtain ⟨hyw_₀, hyw_₁⟩ := hℱ hy hwℱ
  obtain ⟨hzw_₀, hzw_₁⟩ := hℱ hzℱ hwℱ
  obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := exists_unique_diff_of_ne_of_add_one hn hzy.symm hyz_₀ hyz_₁
  obtain ⟨i₁, hi₁_ne, hi₁_eq⟩ := exists_unique_diff_of_ne_of_add_one hn hwy.symm hyw_₀ hyw_₁
  have hi_ne : i₀ ≠ i₁ := by
    rintro rfl
    apply hwz
    funext i
    by_cases hi : i = i₀
    · subst hi
      rcases fin_two_eq_zero_or_one (z i) with hz0 | hz1 <;>
        rcases fin_two_eq_zero_or_one (w i) with hw0 | hw1 <;>
        rcases fin_two_eq_zero_or_one (y i) with hy0 | hy1 <;>
        simp_all
    · exact (hi₁_eq i hi).symm.trans (hi₀_eq i hi)
  let S₀ : Finset α := univ.filter fun i ↦ z i = 0 ∧ w i = 0
  let S₁ : Finset α := univ.filter fun i ↦ z i = 1 ∧ w i = 1
  have hS₀ : t₁ ≤ #S₀ := hzw_₀
  have hS₁ : t₂ ≤ #S₁ := hzw_₁
  have hdisj : Disjoint S₀ S₁ := by
    rw [disjoint_left]
    intro i ha hb
    simp only [S₀, S₁, mem_filter, mem_univ, true_and] at ha hb
    exact absurd (ha.1.symm.trans hb.1) (by decide)
  have hzi₀ : z i₀ ≠ w i₀ := by rw [← hi₁_eq i₀ hi_ne]; exact hi₀_ne.symm
  have hzi₁ : z i₁ ≠ w i₁ := by rw [← hi₀_eq i₁ hi_ne.symm]; exact hi₁_ne
  have hsub : S₀ ∪ S₁ ⊆ (univ.erase i₀).erase i₁ := by
    intro i hi
    have hzw_eq : z i = w i := by
      rcases mem_union.mp hi with ha | hb
      · simp only [S₀, mem_filter, mem_univ, true_and] at ha
        exact ha.1.trans ha.2.symm
      · simp only [S₁, mem_filter, mem_univ, true_and] at hb
        exact hb.1.trans hb.2.symm
    refine mem_erase.mpr ⟨fun heq ↦ hzi₁ (heq ▸ hzw_eq),
      mem_erase.mpr ⟨fun heq ↦ hzi₀ (heq ▸ hzw_eq), mem_univ i⟩⟩
  have hcard_le : #(S₀ ∪ S₁) ≤ #((univ.erase i₀).erase i₁) := card_le_card hsub
  have hi₁_mem : i₁ ∈ univ.erase i₀ := mem_erase.mpr ⟨hi_ne.symm, mem_univ i₁⟩
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hi₁_mem, card_erase_of_mem (mem_univ i₀),
    card_univ, hn] at hcard_le
  have hge2 : 2 ≤ Fintype.card α := by
    have hsub2 : ({i₀, i₁} : Finset α) ⊆ univ := subset_univ _
    have hc := card_le_card hsub2
    rw [card_pair hi_ne, card_univ] at hc
    exact hc
  rw [hn] at hge2
  omega

/-- Exact extremal value at `q = 1`: `franklBinaryMax (t₁ + t₂ + 1) t₁ t₂ = 2` for all
`t₁, t₂ : ℕ`. -/
theorem franklBinaryMax_add_one (t₁ t₂ : ℕ) :
    franklBinaryMax (t₁ + t₂ + 1) t₁ t₂ = 2 := by
  have hlo : 2 ≤ franklBinaryMax (t₁ + t₂ + 1) t₁ t₂ := by
    have h :=
      two_pow_sub_le_franklBinaryMax (n := t₁ + t₂ + 1) (t₁ := t₁) (t₂ := t₂) (by omega)
    simpa [show t₁ + t₂ + 1 - t₁ - t₂ = 1 by omega] using h
  obtain ⟨X₁, X₂, _, hmax⟩ := exists_franklBinaryFamily_eq_franklBinaryMax (t₁ + t₂ + 1) t₁ t₂
  have hhi : #(franklBinaryFamily X₁ X₂ t₁ t₂) ≤ 2 :=
    card_le_two_of_isBinaryTIntersecting_add_one (Fintype.card_fin (t₁ + t₂ + 1))
      (isBinaryTIntersecting_franklBinaryFamily X₁ X₂ t₁ t₂)
  omega

/-- Unconditional `q = 1` case of Frankl's Binary Sequence Conjecture: when `n = t₁ + t₂ + 1`,
every `(t₁, t₂)`-intersecting binary family has cardinality at most
`2 = franklBinaryMax (t₁ + t₂ + 1) t₁ t₂`. -/
theorem franklBinarySequenceConjectureAt_add_one (t₁ t₂ : ℕ) :
    FranklBinarySequenceConjectureAt (t₁ + t₂ + 1) t₁ t₂ := by
  intro _ _ _ ℱ hℱ
  rw [franklBinaryMax_add_one]
  exact card_le_two_of_isBinaryTIntersecting_add_one (Fintype.card_fin (t₁ + t₂ + 1)) hℱ

private lemma pBiasedMeasure_half_le_of_intersecting {α : Type*} [Fintype α] [DecidableEq α]
    {𝒰 : Set (Finset α)} (h𝒰 : 𝒰.Intersecting) :
    BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒰 ≤ 1 / 2 := by
  classical
  let 𝒰fin : Finset (Finset α) := univ.filter (· ∈ 𝒰)
  have hcoe : (𝒰fin : Set (Finset α)) = 𝒰 := by
    ext S
    simp [𝒰fin]
  have hcard : 2 * #𝒰fin ≤ 2 ^ Fintype.card α := by
    have hle := Set.Intersecting.card_le (s := 𝒰fin) (hcoe.symm ▸ h𝒰)
    simpa [Fintype.card_finset] using hle
  rw [BooleanFunction.pBiasedMeasure_half]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast (by simpa [𝒰fin, mul_comm] using hcard :
    #𝒰fin * 2 ≤ 1 * 2 ^ Fintype.card α)

/-- **Kleitman–Harris `(1, 1)`-Intersection Bound**: every `(1, 1)`-intersecting family `ℱ` of
binary sequences on a finite type `α` satisfies `4 * #ℱ ≤ 2 ^ Fintype.card α`. -/
theorem four_mul_card_le_two_pow_of_isBinaryOneIntersecting {α : Type*} [Fintype α]
    {ℱ : Finset (α → Fin 2)}
    (hℱ : ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
      1 ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
        1 ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) :
    4 * #ℱ ≤ 2 ^ Fintype.card α := by
  classical
  let suppOne : (α → Fin 2) → Finset α := fun y ↦ univ.filter fun i ↦ y i = 1
  have hsupp_inj : Function.Injective suppOne := by
    intro y z hEq
    funext i
    have hi : i ∈ suppOne y ↔ i ∈ suppOne z := by rw [hEq]
    simp only [suppOne, mem_filter, mem_univ, true_and] at hi
    rcases fin_two_eq_zero_or_one (y i) with hy | hy <;>
      rcases fin_two_eq_zero_or_one (z i) with hz | hz <;> simp_all
  let 𝒜 : Finset (Finset α) := ℱ.image suppOne
  have h𝒜_card : #𝒜 = #ℱ := card_image_of_injective ℱ hsupp_inj
  let 𝒜up : Set (Finset α) := BooleanFunction.upperClosureFamily 𝒜
  let ℬ : Finset (Finset α) := 𝒜.image compl
  let ℬup : Set (Finset α) := BooleanFunction.upperClosureFamily ℬ
  let 𝒜down : Set (Finset α) := {S | ∃ A ∈ 𝒜, S ⊆ A}
  have h𝒜up_upper : IsUpperSet 𝒜up := BooleanFunction.isUpperSet_upperClosureFamily 𝒜
  have h𝒜down_compl_upper : IsUpperSet 𝒜downᶜ := by
    intro S₁ S₂ hsub hS₁ ⟨A, hA, hS₂A⟩
    exact hS₁ ⟨A, hA, hsub.trans hS₂A⟩
  have h𝒜up_inter : 𝒜up.Intersecting := by
    intro S₁ hS₁ S₂ hS₂
    obtain ⟨A₁, hA₁, hA₁S₁⟩ := hS₁
    obtain ⟨A₂, hA₂, hA₂S₂⟩ := hS₂
    obtain ⟨y₁, hy₁, rfl⟩ := mem_image.mp hA₁
    obtain ⟨y₂, hy₂, rfl⟩ := mem_image.mp hA₂
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hℱ hy₁ hy₂).2)
    simp only [mem_filter, mem_univ, true_and] at hi
    refine Finset.not_disjoint_iff.mpr ⟨i, hA₁S₁ ?_, hA₂S₂ ?_⟩ <;>
      simp [suppOne, hi]
  have hℬup_inter : ℬup.Intersecting := by
    intro S₁ hS₁ S₂ hS₂
    obtain ⟨B₁, hB₁, hB₁S₁⟩ := hS₁
    obtain ⟨B₂, hB₂, hB₂S₂⟩ := hS₂
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
    obtain ⟨y₁, hy₁, rfl⟩ := mem_image.mp hA₁
    obtain ⟨y₂, hy₂, rfl⟩ := mem_image.mp hA₂
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hℱ hy₁ hy₂).1)
    simp only [mem_filter, mem_univ, true_and] at hi
    refine Finset.not_disjoint_iff.mpr ⟨i, hB₁S₁ ?_, hB₂S₂ ?_⟩ <;>
      simp [suppOne, hi]
  have hμ_up : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒜up ≤ 1 / 2 :=
    pBiasedMeasure_half_le_of_intersecting h𝒜up_inter
  have hμ_down_eq :
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒜down =
        BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℬup := by
    rw [BooleanFunction.pBiasedMeasure_half, BooleanFunction.pBiasedMeasure_half]
    congr 1
    refine congrArg Nat.cast (card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_)
    · intro S hS
      rw [mem_filter] at hS ⊢
      obtain ⟨A, hA, hSA⟩ := hS.2
      exact ⟨mem_univ _, Aᶜ, mem_image_of_mem compl hA, compl_subset_compl.mpr hSA⟩
    · intro S₁ _ S₂ _ hEq
      exact compl_injective hEq
    · intro T hT
      rw [mem_filter] at hT
      obtain ⟨B, hB, hBT⟩ := hT.2
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      refine ⟨Tᶜ, mem_filter.mpr ⟨mem_univ _, A, hA, ?_⟩, compl_compl T⟩
      simpa using compl_subset_compl.mpr hBT
  have hμ_down : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒜down ≤ 1 / 2 :=
    hμ_down_eq ▸ pBiasedMeasure_half_le_of_intersecting hℬup_inter
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hharris :=
    BooleanFunction.pBiasedMeasure_mul_le_pBiasedMeasure_inter h𝒜up_upper h𝒜down_compl_upper hp
  have hsplit : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒜up =
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (𝒜up ∩ 𝒜down) +
        BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (𝒜up ∩ 𝒜downᶜ) := by
    rw [BooleanFunction.pBiasedMeasure_half, BooleanFunction.pBiasedMeasure_half,
      BooleanFunction.pBiasedMeasure_half, ← add_div]
    congr 1
    have hcard_eq : #(univ.filter (· ∈ 𝒜up)) =
        #(univ.filter (· ∈ 𝒜up ∩ 𝒜down)) + #(univ.filter (· ∈ 𝒜up ∩ 𝒜downᶜ)) := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext S
        simp only [mem_union, mem_filter, mem_univ, Set.mem_inter_iff, Set.mem_compl_iff,
          true_and]
        tauto
      · rw [disjoint_left]
        intro S hS₁ hS₂
        simp only [mem_filter, mem_univ, Set.mem_inter_iff, Set.mem_compl_iff,
          true_and] at hS₁ hS₂
        exact hS₂.2 hS₁.2
    exact_mod_cast hcard_eq
  rw [BooleanFunction.pBiasedMeasure_compl] at hharris
  have h0up : 0 ≤ BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒜up :=
    BooleanFunction.pBiasedMeasure_nonneg hp _
  have h0down : 0 ≤ BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) 𝒜down :=
    BooleanFunction.pBiasedMeasure_nonneg hp _
  have hinter_le : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (𝒜up ∩ 𝒜down) ≤ 1 / 4 := by
    nlinarith
  have hsub : (𝒜 : Set (Finset α)) ⊆ 𝒜up ∩ 𝒜down := fun A hA ↦
    ⟨⟨A, hA, Subset.rfl⟩, ⟨A, hA, Subset.rfl⟩⟩
  have h𝒜_le : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) (𝒜 : Set (Finset α)) ≤ 1 / 4 :=
    (BooleanFunction.pBiasedMeasure_mono hp hsub).trans hinter_le
  rw [BooleanFunction.pBiasedMeasure_half] at h𝒜_le
  have hflt : univ.filter (· ∈ (𝒜 : Set (Finset α))) = 𝒜 := by
    ext A
    simp
  rw [hflt] at h𝒜_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)] at h𝒜_le
  have hnat : #𝒜 * 4 ≤ 1 * 2 ^ Fintype.card α := by exact_mod_cast h𝒜_le
  rw [← h𝒜_card]
  omega

/-- Exact extremal value for `(t₁, t₂) = (1, 1)` whenever `2 ≤ n`:
`franklBinaryMax n 1 1 = 2 ^ (n - 2)`. -/
theorem franklBinaryMax_one_one {n : ℕ} (hn : 2 ≤ n) :
    franklBinaryMax n 1 1 = 2 ^ (n - 2) := by
  have hlo : 2 ^ (n - 2) ≤ franklBinaryMax n 1 1 := by
    simpa [show n - 1 - 1 = n - 2 by omega] using
      two_pow_sub_le_franklBinaryMax (n := n) (t₁ := 1) (t₂ := 1) (by omega)
  obtain ⟨X₁, X₂, _, hmax⟩ := exists_franklBinaryFamily_eq_franklBinaryMax n 1 1
  have h4 := four_mul_card_le_two_pow_of_isBinaryOneIntersecting
    (isBinaryTIntersecting_franklBinaryFamily X₁ X₂ 1 1)
  rw [Fintype.card_fin] at h4
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc 2 ^ n = 2 ^ (2 + (n - 2)) := by congr 1; omega
      _ = 2 ^ 2 * 2 ^ (n - 2) := pow_add 2 2 (n - 2)
      _ = 4 * 2 ^ (n - 2) := by norm_num
  have hhi : #(franklBinaryFamily X₁ X₂ 1 1) ≤ 2 ^ (n - 2) := by omega
  omega

/-- Unconditional `(1, 1)` case of Frankl's Binary Sequence Conjecture for every length `n : ℕ`:
`FranklBinarySequenceConjectureAt n 1 1`. -/
theorem franklBinarySequenceConjectureAt_one_one (n : ℕ) :
    FranklBinarySequenceConjectureAt n 1 1 := by
  intro _ _ hn ℱ hℱ
  rw [franklBinaryMax_one_one hn]
  have h4 := four_mul_card_le_two_pow_of_isBinaryOneIntersecting hℱ
  rw [Fintype.card_fin] at h4
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc 2 ^ n = 2 ^ (2 + (n - 2)) := by congr 1; omega
      _ = 2 ^ 2 * 2 ^ (n - 2) := pow_add 2 2 (n - 2)
      _ = 4 * 2 ^ (n - 2) := by norm_num
  omega

end BaseCases

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Threshold Sharpness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 4` at `(t₁, t₂) = (1, 1)`:
`franklBinaryFamily {0} {1} 1 1` is `(1, 1)`-intersecting of cardinality `4 = 2 ^ (4 - 1 - 1)`,
attaining `franklBinaryMax 4 1 1 = 4`, and `FranklBinarySequenceConjectureAt 4 1 1` holds. -/
theorem exists_franklBinary_witness_fin_four :
    Nontrivial (Fin 4) ∧
      2 ^ (4 - 1 - 1) ≤ #(franklBinaryFamily ({0} : Finset (Fin 4)) {1} 1 1) ∧
      #(franklBinaryFamily ({0} : Finset (Fin 4)) {1} 1 1) = 4 ∧
      (∀ ⦃y⦄, y ∈ franklBinaryFamily ({0} : Finset (Fin 4)) {1} 1 1 →
        ∀ ⦃z⦄, z ∈ franklBinaryFamily ({0} : Finset (Fin 4)) {1} 1 1 →
          1 ≤ #(univ.filter fun i ↦ y i = 0 ∧ z i = 0) ∧
            1 ≤ #(univ.filter fun i ↦ y i = 1 ∧ z i = 1)) ∧
      franklBinaryMax 4 1 1 = 4 ∧
      FranklBinarySequenceConjectureAt 4 1 1 := by
  have hdisj : Disjoint ({0} : Finset (Fin 4)) {1} := by decide
  have hX₁ : #({0} : Finset (Fin 4)) = 1 := by decide
  have hX₂ : #({1} : Finset (Fin 4)) = 1 := by decide
  have hcard : #(franklBinaryFamily ({0} : Finset (Fin 4)) {1} 1 1) = 4 := by
    simpa [Fintype.card_fin] using card_franklBinaryFamily_eq_two_pow_sub hdisj hX₁ hX₂
  refine ⟨inferInstance, ?_, hcard, isBinaryTIntersecting_franklBinaryFamily {0} {1} 1 1, ?_,
    franklBinarySequenceConjectureAt_one_one 4⟩
  · simpa [Fintype.card_fin] using two_pow_sub_le_card_franklBinaryFamily hdisj hX₁ hX₂
  · simpa using franklBinaryMax_one_one (n := 4) (by omega)

/-- Concrete majority-type attainment witness on `Fin 4` at `(t₁, t₂) = (1, 1)`:
taking `X₁ = {0, 1, 2}` and `X₂ = {3}` (`|X₁| = 3 > 1`) yields a non-dictator Frankl family
consisting of the `4` words with at least `2` zeros on `{0, 1, 2}` and `y 3 = 1`, attaining
`franklBinaryMax 4 1 1 = 4`. -/
theorem exists_franklBinary_majority_witness_fin_four :
    Disjoint ({0, 1, 2} : Finset (Fin 4)) {3} ∧
      #(franklBinaryFamily ({0, 1, 2} : Finset (Fin 4)) {3} 1 1) = 4 ∧
      #(franklBinaryFamily ({0, 1, 2} : Finset (Fin 4)) {3} 1 1) = franklBinaryMax 4 1 1 := by
  have hdisj : Disjoint ({0, 1, 2} : Finset (Fin 4)) {3} := by decide
  have hcard : #(franklBinaryFamily ({0, 1, 2} : Finset (Fin 4)) {3} 1 1) = 4 := by
    rw [franklBinaryFamily_def]
    decide
  have hmax : franklBinaryMax 4 1 1 = 4 := by
    simpa using franklBinaryMax_one_one (n := 4) (by omega)
  exact ⟨hdisj, hcard, hcard.trans hmax.symm⟩

/-- Sharpness witness for the bound `t₁ + t₂ ≤ n`: on `Fin 1` with `t₁ = 1` and `t₂ = 1`
(`t₁ + t₂ > 1`), every disjoint pair `(X₁, X₂)` yields an empty Frankl binary family, so
`franklBinaryMax 1 1 1 = 0 < 2 ^ (1 - 1 - 1)`. -/
theorem exists_franklBinary_sharpness_fin_one :
    franklBinaryMax 1 1 1 = 0 ∧ franklBinaryMax 1 1 1 < 2 ^ (1 - 1 - 1) := by
  obtain ⟨X₁, X₂, hdisj, hmax⟩ := exists_franklBinaryFamily_eq_franklBinaryMax 1 1 1
  have hempty : franklBinaryFamily X₁ X₂ 1 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_franklBinaryFamily] at hy
    have hunion : #X₁ + #X₂ ≤ 1 := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (Fintype.card_fin 1)
    have h₁le : #(X₁.filter fun j ↦ y j = 0) ≤ #X₁ := card_filter_le _ _
    have h₂le : #(X₂.filter fun j ↦ y j = 1) ≤ #X₂ := card_filter_le _ _
    omega
  have hzero : franklBinaryMax 1 1 1 = 0 := by rw [← hmax, hempty, card_empty]
  exact ⟨hzero, by simp [hzero]⟩

end Witnesses

end Finset
