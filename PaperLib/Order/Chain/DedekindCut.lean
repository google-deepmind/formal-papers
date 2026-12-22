/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic

import Mathlib.Order.Int.LeastGreatest
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order Cuts, Order-Type Characterization of `ℤ`, and Real Interval Embeddings

This module develops Dedekind cuts on linear orders and their subsets, Sierpiński's cut
characterization of linear orders isomorphic to `ℤ`, the descending-chain characterization of
well-founded preorders, and an explicit algebraic order embedding `ℝ ↪o Set.Ioo (0 : ℝ) 1`,
all proved under standard Lean axioms.

## Main definitions

* `Order.IsOrderCut`: a Dedekind cut `[S₁, S₂]` partitioning a linear order `α` into nonempty
  lower and upper sets with every element of `S₁` strictly below every element of `S₂`.
* `Set.IsOrderCut`: a Dedekind cut `[S₁, S₂]` of a subset `S` of a linear order.
* `Order.realToIooOrderEmbedding`: the explicit algebraic order embedding
  `y ↦ 1 / 2 + y / (2 * (1 + |y|))` from `ℝ` into `Set.Ioo (0 : ℝ) 1`.

## Main results

* `Order.IsOrderCut.disjoint`, `Order.IsOrderCut.not_mem_left_iff`,
  `Order.IsOrderCut.isLowerSet_left`, `Order.IsOrderCut.isUpperSet_right`,
  `Order.IsOrderCut.of_Iic`, `Order.IsOrderCut.of_Iio`, `Order.IsOrderCut.image_orderIso`:
  structural properties, principal cuts, and invariance under order isomorphisms.
* `Set.isOrderCut_iff_coe`: equivalence between subset cuts `Set.IsOrderCut S S₁ S₂` and ambient
  cuts `Order.IsOrderCut` on the subtype `↥S`.
* `Order.nonempty_orderIso_int_iff_isOrderCut`, `Set.nonempty_orderIso_int_iff_isOrderCut`:
  Sierpiński's characterization of linear orders (and subsets) of order type `ℤ` as those without
  least or greatest elements in which every cut has a greatest lower element and a least upper
  element.
* `Order.wellFoundedLT_iff_not_strictAnti`: characterization of well-founded preorders by the
  absence of infinite strictly decreasing sequences.
* `Order.realToIooOrderEmbedding_apply`: explicit evaluation formula for
  `Order.realToIooOrderEmbedding`.

## References

* W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, Warsaw, 1958.
* E. Harzheim, *Ordered Sets*, Advances in Mathematics 7, Springer, New York, 2005,
  doi:10.1007/b104891.
* H. B. Enderton, *Elements of Set Theory*, Academic Press, New York, 1977,
  ISBN 978-0-12-238440-0.
* Ram S. Dubey, Giorgio Laguzzi, *Equitable preference relations on infinite utility streams*,
  arXiv:2012.06481 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Order

section OrderCut

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A Dedekind cut `[S₁, S₂]` of a linear order `α` is a partition of `α` into two nonempty sets
`S₁` and `S₂` such that every element of `S₁` is strictly less than every element of `S₂`. -/
structure IsOrderCut (S₁ S₂ : Set α) : Prop where
  /-- The lower part `S₁` is nonempty. -/
  nonempty_left : S₁.Nonempty
  /-- The upper part `S₂` is nonempty. -/
  nonempty_right : S₂.Nonempty
  /-- `S₁` and `S₂` cover `α`. -/
  union_eq : S₁ ∪ S₂ = Set.univ
  /-- Every element of `S₁` lies strictly below every element of `S₂`. -/
  lt_of_mem : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b

/-- Definitional unfolding of `Order.IsOrderCut`. -/
theorem isOrderCut_def (S₁ S₂ : Set α) :
    IsOrderCut S₁ S₂ ↔
      S₁.Nonempty ∧ S₂.Nonempty ∧ S₁ ∪ S₂ = Set.univ ∧ ∀ a ∈ S₁, ∀ b ∈ S₂, a < b :=
  ⟨fun h ↦ ⟨h.nonempty_left, h.nonempty_right, h.union_eq, h.lt_of_mem⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsOrderCut

/-- The two parts `S₁` and `S₂` of a Dedekind cut are disjoint. -/
theorem disjoint {S₁ S₂ : Set α} (h : IsOrderCut S₁ S₂) : Disjoint S₁ S₂ :=
  Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ (h.lt_of_mem x hx₁ x hx₂).false

/-- Every element of `α` lies in either `S₁` or `S₂`. -/
theorem mem_left_or_right {S₁ S₂ : Set α} (h : IsOrderCut S₁ S₂) (x : α) :
    x ∈ S₁ ∨ x ∈ S₂ :=
  show x ∈ S₁ ∪ S₂ from h.union_eq ▸ Set.mem_univ x

/-- Membership in `S₂` is equivalent to non-membership in `S₁`. -/
theorem not_mem_left_iff {S₁ S₂ : Set α} (h : IsOrderCut S₁ S₂) {x : α} :
    x ∉ S₁ ↔ x ∈ S₂ :=
  ⟨fun hx ↦ (h.mem_left_or_right x).resolve_left hx,
    fun hx₂ hx₁ ↦ (h.lt_of_mem x hx₁ x hx₂).false⟩

/-- Membership in `S₁` is equivalent to non-membership in `S₂`. -/
theorem not_mem_right_iff {S₁ S₂ : Set α} (h : IsOrderCut S₁ S₂) {x : α} :
    x ∉ S₂ ↔ x ∈ S₁ :=
  ⟨fun hx ↦ (h.mem_left_or_right x).resolve_right hx,
    fun hx₁ hx₂ ↦ (h.lt_of_mem x hx₁ x hx₂).false⟩

/-- The lower part `S₁` of a Dedekind cut is a lower set. -/
theorem isLowerSet_left {S₁ S₂ : Set α} (h : IsOrderCut S₁ S₂) : IsLowerSet S₁ := by
  intro x y hyx hx
  by_contra hy
  exact (h.lt_of_mem x hx y (h.not_mem_left_iff.mp hy)).not_ge hyx

/-- The upper part `S₂` of a Dedekind cut is an upper set. -/
theorem isUpperSet_right {S₁ S₂ : Set α} (h : IsOrderCut S₁ S₂) : IsUpperSet S₂ := by
  intro x y hxy hx
  by_contra hy
  exact (h.lt_of_mem y (h.not_mem_right_iff.mp hy) x hx).not_ge hxy

/-- Principal lower-closed cut `[Iic x, Ioi x]` when `Ioi x` is nonempty. -/
theorem of_Iic {x : α} (h : (Set.Ioi x).Nonempty) :
    IsOrderCut (Set.Iic x) (Set.Ioi x) where
  nonempty_left := ⟨x, Set.mem_Iic.mpr le_rfl⟩
  nonempty_right := h
  union_eq := Set.Iic_union_Ioi
  lt_of_mem _ ha _ hb := lt_of_le_of_lt (Set.mem_Iic.mp ha) (Set.mem_Ioi.mp hb)

/-- Principal upper-closed cut `[Iio x, Ici x]` when `Iio x` is nonempty. -/
theorem of_Iio {x : α} (h : (Set.Iio x).Nonempty) :
    IsOrderCut (Set.Iio x) (Set.Ici x) where
  nonempty_left := h
  nonempty_right := ⟨x, Set.mem_Ici.mpr le_rfl⟩
  union_eq := Set.Iio_union_Ici
  lt_of_mem _ ha _ hb := lt_of_lt_of_le (Set.mem_Iio.mp ha) (Set.mem_Ici.mp hb)

/-- Order isomorphisms preserve `Order.IsOrderCut`. -/
theorem image_orderIso (e : α ≃o β) {S₁ S₂ : Set α} (h : IsOrderCut S₁ S₂) :
    IsOrderCut (e '' S₁) (e '' S₂) where
  nonempty_left := h.nonempty_left.image e
  nonempty_right := h.nonempty_right.image e
  union_eq := by
    rw [← Set.image_union, h.union_eq, Set.image_univ, e.surjective.range_eq]
  lt_of_mem := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact e.strictMono (h.lt_of_mem a ha b hb)

end IsOrderCut

end OrderCut

end Order

namespace Set

section SubsetCut

variable {α : Type*} [LinearOrder α]

/-- A Dedekind cut `[S₁, S₂]` of a subset `S : Set α` is a partition of `S` into two nonempty sets
`S₁` and `S₂` such that every element of `S₁` is strictly less than every element of `S₂`. -/
structure IsOrderCut (S S₁ S₂ : Set α) : Prop where
  /-- The lower part `S₁` is nonempty. -/
  nonempty_left : S₁.Nonempty
  /-- The upper part `S₂` is nonempty. -/
  nonempty_right : S₂.Nonempty
  /-- `S₁` and `S₂` cover `S`. -/
  union_eq : S₁ ∪ S₂ = S
  /-- Every element of `S₁` lies strictly below every element of `S₂`. -/
  lt_of_mem : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b

/-- Definitional unfolding of `Set.IsOrderCut`. -/
theorem isOrderCut_def (S S₁ S₂ : Set α) :
    IsOrderCut S S₁ S₂ ↔
      S₁.Nonempty ∧ S₂.Nonempty ∧ S₁ ∪ S₂ = S ∧ ∀ a ∈ S₁, ∀ b ∈ S₂, a < b :=
  ⟨fun h ↦ ⟨h.nonempty_left, h.nonempty_right, h.union_eq, h.lt_of_mem⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The lower part `S₁` of a subset cut is contained in `S`. -/
theorem IsOrderCut.left_subset {S S₁ S₂ : Set α} (h : IsOrderCut S S₁ S₂) : S₁ ⊆ S :=
  h.union_eq ▸ Set.subset_union_left

/-- The upper part `S₂` of a subset cut is contained in `S`. -/
theorem IsOrderCut.right_subset {S S₁ S₂ : Set α} (h : IsOrderCut S S₁ S₂) : S₂ ⊆ S :=
  h.union_eq ▸ Set.subset_union_right

/-- Equivalence between `Set.IsOrderCut S S₁ S₂` and `Order.IsOrderCut` on the subtype `↥S`. -/
theorem isOrderCut_iff_coe {S S₁ S₂ : Set α} (h₁ : S₁ ⊆ S) (h₂ : S₂ ⊆ S) :
    IsOrderCut S S₁ S₂ ↔
      Order.IsOrderCut ((Subtype.val : S → α) ⁻¹' S₁) ((Subtype.val : S → α) ⁻¹' S₂) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h.nonempty_left with ⟨a, ha⟩
      exact ⟨⟨a, h₁ ha⟩, ha⟩
    · rcases h.nonempty_right with ⟨b, hb⟩
      exact ⟨⟨b, h₂ hb⟩, hb⟩
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
      exact show x ∈ S₁ ∪ S₂ from h.union_eq ▸ hx
    · intro a ha b hb
      exact h.lt_of_mem a.val ha b.val hb
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h.nonempty_left with ⟨a, ha⟩
      exact ⟨a.val, ha⟩
    · rcases h.nonempty_right with ⟨b, hb⟩
      exact ⟨b.val, hb⟩
    · refine Set.Subset.antisymm (Set.union_subset h₁ h₂) fun x hx ↦ ?_
      exact show (⟨x, hx⟩ : S) ∈ ((Subtype.val : S → α) ⁻¹' S₁) ∪
          ((Subtype.val : S → α) ⁻¹' S₂) from h.union_eq ▸ Set.mem_univ _
    · intro a ha b hb
      exact h.lt_of_mem ⟨a, h₁ ha⟩ ha ⟨b, h₂ hb⟩ hb

end SubsetCut

end Set

namespace Order

section IntCharacterization

private lemma nonempty_orderIso_int_of_cut {α : Type*} [LinearOrder α] [Nonempty α]
    (hmin : NoMinOrder α) (hmax : NoMaxOrder α)
    (hcut : ∀ S₁ S₂ : Set α, IsOrderCut S₁ S₂ → (∃ m, IsGreatest S₁ m) ∧ (∃ M, IsLeast S₂ M)) :
    Nonempty (α ≃o ℤ) := by
  classical
  -- Step 1: Extract immediate successor and predecessor operations from principal cuts.
  have hsucc_ex : ∀ x : α, ∃ y, IsLeast (Set.Ioi x) y := fun x ↦
    (hcut (Set.Iic x) (Set.Ioi x) (IsOrderCut.of_Iic (exists_gt x))).2
  have hpred_ex : ∀ x : α, ∃ y, IsGreatest (Set.Iio x) y := fun x ↦
    (hcut (Set.Iio x) (Set.Ici x) (IsOrderCut.of_Iio (exists_lt x))).1
  let succFn : α → α := fun x ↦ (hsucc_ex x).choose
  let predFn : α → α := fun x ↦ (hpred_ex x).choose
  have hsucc_spec : ∀ x : α, IsLeast (Set.Ioi x) (succFn x) := fun x ↦ (hsucc_ex x).choose_spec
  have hpred_spec : ∀ x : α, IsGreatest (Set.Iio x) (predFn x) := fun x ↦ (hpred_ex x).choose_spec
  let instSucc : SuccOrder α :=
    { succ := succFn
      le_succ := fun x ↦ le_of_lt (Set.mem_Ioi.mp (hsucc_spec x).1)
      max_of_succ_le := fun {x} hle ↦
        (not_lt_of_ge hle (Set.mem_Ioi.mp (hsucc_spec x).1)).elim
      succ_le_of_lt := fun {x y} hxy ↦ (hsucc_spec x).2 (Set.mem_Ioi.mpr hxy) }
  let instPred : PredOrder α :=
    { pred := predFn
      pred_le := fun x ↦ le_of_lt (Set.mem_Iio.mp (hpred_spec x).1)
      min_of_le_pred := fun {x} hle ↦
        (not_lt_of_ge hle (Set.mem_Iio.mp (hpred_spec x).1)).elim
      le_pred_of_lt := fun {x y} hxy ↦ (hpred_spec y).2 (Set.mem_Iio.mpr hxy) }
  -- Step 2: Verify `IsSuccArchimedean` by cutting along the forward successor orbit.
  have harch : IsSuccArchimedean α := by
    refine ⟨fun {x y} hxy ↦ ?_⟩
    let S₁ : Set α := {z : α | ∃ n : ℕ, z ≤ instSucc.succ^[n] x}
    let S₂ : Set α := {z : α | ∀ n : ℕ, instSucc.succ^[n] x < z}
    have hyS₁ : y ∈ S₁ := by
      by_contra hy_not
      have hyS₂ : y ∈ S₂ := fun n ↦ lt_of_not_ge fun hle ↦ hy_not ⟨n, hle⟩
      have hS₁ne : S₁.Nonempty := ⟨x, 0, le_rfl⟩
      have hS₂ne : S₂.Nonempty := ⟨y, hyS₂⟩
      have hunion : S₁ ∪ S₂ = Set.univ := by
        ext z
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
        by_cases hz : ∃ n : ℕ, z ≤ instSucc.succ^[n] x
        · exact Or.inl hz
        · push Not at hz
          exact Or.inr hz
      have hlt : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b := by
        rintro a ⟨n, han⟩ b hb
        exact lt_of_le_of_lt han (hb n)
      obtain ⟨⟨m, hmS₁, hm_great⟩, _⟩ := hcut S₁ S₂ ⟨hS₁ne, hS₂ne, hunion, hlt⟩
      rcases hmS₁ with ⟨n, hmn⟩
      have hm_lt : m < instSucc.succ^[n + 1] x := by
        rw [Function.iterate_succ_apply']
        exact lt_of_le_of_lt hmn (Order.lt_succ_of_not_isMax (not_isMax _))
      exact (hm_great ⟨n + 1, le_rfl⟩).not_gt hm_lt
    rcases hyS₁ with ⟨n, hyn⟩
    have hsucc_reach : ∀ k : ℕ, ∀ z : α, x ≤ z → z ≤ instSucc.succ^[k] x →
        ∃ m : ℕ, instSucc.succ^[m] x = z := by
      intro k
      induction k with
      | zero =>
        intro z hxz hzx
        exact ⟨0, le_antisymm hxz hzx⟩
      | succ k ih =>
        intro z hxz hzk
        rw [Function.iterate_succ_apply'] at hzk
        rcases le_or_gt z (instSucc.succ^[k] x) with hle | hlt
        · exact ih z hxz hle
        · have hge : instSucc.succ (instSucc.succ^[k] x) ≤ z :=
            (hsucc_spec (instSucc.succ^[k] x)).2 (Set.mem_Ioi.mpr hlt)
          exact ⟨k + 1, by rw [Function.iterate_succ_apply']; exact le_antisymm hge hzk⟩
    exact hsucc_reach n y hxy hyn
  -- Step 3: Build the order isomorphism to `ℤ` from the Archimedean successor/predecessor order.
  exact ⟨@orderIsoIntOfLinearSuccPredArch α _ instSucc instPred harch hmax hmin _⟩

/-- **Sierpiński's characterization of order type `σ` (`ℤ`)**: a nonempty linear order `α` is
order-isomorphic to `ℤ` if and only if it has neither a first element nor a last element, and for
every Dedekind cut `[S₁, S₂]` of `α`, `S₁` has a greatest element and `S₂` has a least element. -/
theorem nonempty_orderIso_int_iff_isOrderCut {α : Type*} [LinearOrder α] [Nonempty α] :
    Nonempty (α ≃o ℤ) ↔
      NoMinOrder α ∧ NoMaxOrder α ∧
        ∀ S₁ S₂ : Set α, IsOrderCut S₁ S₂ → (∃ m, IsGreatest S₁ m) ∧ (∃ M, IsLeast S₂ M) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hmin, hmax, hcut⟩ ↦
    nonempty_orderIso_int_of_cut hmin hmax hcut⟩
  · refine ⟨fun x ↦ ⟨e.symm (e x - 1), ?_⟩⟩
    rw [← e.lt_iff_lt, e.apply_symm_apply]
    omega
  · refine ⟨fun x ↦ ⟨e.symm (e x + 1), ?_⟩⟩
    rw [← e.lt_iff_lt, e.apply_symm_apply]
    omega
  · intro S₁ S₂ hcut
    have hcutZ : IsOrderCut (e '' S₁) (e '' S₂) := hcut.image_orderIso e
    rcases hcutZ.nonempty_right with ⟨b₀, hb₀⟩
    have hbdd_above : ∃ b : ℤ, ∀ a ∈ e '' S₁, a ≤ b :=
      ⟨b₀, fun a ha ↦ le_of_lt (hcutZ.lt_of_mem a ha b₀ hb₀)⟩
    obtain ⟨mZ, hmZ, hmZ_great⟩ := Int.exists_greatest_of_bdd hbdd_above hcutZ.nonempty_left
    rcases hmZ with ⟨m, hmS₁, rfl⟩
    rcases hcutZ.nonempty_left with ⟨a₀, ha₀⟩
    have hbdd_below : ∃ a : ℤ, ∀ b ∈ e '' S₂, a ≤ b :=
      ⟨a₀, fun b hb ↦ le_of_lt (hcutZ.lt_of_mem a₀ ha₀ b hb)⟩
    obtain ⟨MZ, hMZ, hMZ_least⟩ := Int.exists_least_of_bdd hbdd_below hcutZ.nonempty_right
    rcases hMZ with ⟨M, hmS₂, rfl⟩
    refine ⟨⟨m, hmS₁, fun x hx ↦ ?_⟩, ⟨M, hmS₂, fun x hx ↦ ?_⟩⟩
    · exact e.le_iff_le.mp (hmZ_great (e x) ⟨x, hx, rfl⟩)
    · exact e.le_iff_le.mp (hMZ_least (e x) ⟨x, hx, rfl⟩)

end IntCharacterization

section DescendingChain

/-- Characterization of well-founded preorders via the absence of infinite strictly
decreasing sequences. -/
theorem wellFoundedLT_iff_not_strictAnti {α : Type*} [Preorder α] :
    WellFoundedLT α ↔ ¬ ∃ f : ℕ → α, StrictAnti f := by
  constructor
  · rintro h ⟨f, hf⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp h).false
      ⟨f, fun n ↦ hf (Nat.lt_succ_self n)⟩
  · intro hnot
    exact wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦
      hnot ⟨f, strictAnti_nat_of_succ_lt hf⟩⟩

end DescendingChain

section RealIntervalEmbedding

private lemma real_div_add_abs_le_iff (x y : ℝ) :
    x / (1 + |x|) ≤ y / (1 + |y|) ↔ x ≤ y := by
  have hxpos : (0 : ℝ) < 1 + |x| := by positivity
  have hypos : (0 : ℝ) < 1 + |y| := by positivity
  rw [div_le_div_iff₀ hxpos hypos]
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]; constructor <;> intro h <;> linarith
  · rw [abs_of_nonneg hx, abs_of_neg hy]; constructor <;> intro h <;> nlinarith
  · rw [abs_of_neg hx, abs_of_nonneg hy]; constructor <;> intro h <;> nlinarith
  · rw [abs_of_neg hx, abs_of_neg hy]; constructor <;> intro h <;> linarith

private lemma realToIoo_mem (y : ℝ) :
    1 / 2 + y / (2 * (1 + |y|)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 1 + |y| := by positivity
  have h1 : 0 < 1 + |y| + y := by linarith [neg_abs_le y]
  have h2 : 0 < 1 + |y| - y := by linarith [le_abs_self y]
  constructor
  · rw [show (1 / 2 : ℝ) + y / (2 * (1 + |y|)) = (1 + |y| + y) / (2 * (1 + |y|)) by field_simp]
    positivity
  · rw [← sub_pos, show (1 : ℝ) - (1 / 2 + y / (2 * (1 + |y|))) =
      (1 + |y| - y) / (2 * (1 + |y|)) by field_simp; ring]
    positivity

private lemma realToIoo_le_iff (x y : ℝ) :
    (1 / 2 : ℝ) + x / (2 * (1 + |x|)) ≤ 1 / 2 + y / (2 * (1 + |y|)) ↔ x ≤ y := by
  have hx_eq : x / (2 * (1 + |x|)) = (x / (1 + |x|)) / 2 := by
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
  have hy_eq : y / (2 * (1 + |y|)) = (y / (1 + |y|)) / 2 := by
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
  rw [hx_eq, hy_eq, ← real_div_add_abs_le_iff x y]
  constructor <;> intro h <;> linarith

/-- Explicit algebraic order embedding `ℝ ↪o Set.Ioo (0 : ℝ) 1` given by
`y ↦ 1 / 2 + y / (2 * (1 + |y|))`. -/
@[expose] noncomputable def realToIooOrderEmbedding : ℝ ↪o Set.Ioo (0 : ℝ) 1 :=
  OrderEmbedding.ofMapLEIff
    (fun y ↦ ⟨1 / 2 + y / (2 * (1 + |y|)), by exact realToIoo_mem y⟩)
    (by exact realToIoo_le_iff)

/-- Explicit formula for `Order.realToIooOrderEmbedding`. -/
@[simp, grind =]
theorem realToIooOrderEmbedding_apply (y : ℝ) :
    (realToIooOrderEmbedding y : ℝ) = 1 / 2 + y / (2 * (1 + |y|)) :=
  rfl

end RealIntervalEmbedding

end Order

namespace Set

/-- **Sierpiński's characterization of order type `σ` (`ℤ`) for subsets**: a nonempty subset `S`
of a linear order `α` is order-isomorphic to `ℤ` if and only if `S` has neither a least element nor
a greatest element, and for every Dedekind cut `[S₁, S₂]` of `S`, `S₁` has a greatest element and
`S₂` has a least element. -/
theorem nonempty_orderIso_int_iff_isOrderCut {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.Nonempty) :
    Nonempty (↥S ≃o ℤ) ↔
      (¬ ∃ m, IsLeast S m) ∧ (¬ ∃ M, IsGreatest S M) ∧
        ∀ S₁ S₂ : Set α, IsOrderCut S S₁ S₂ → (∃ m, IsGreatest S₁ m) ∧ (∃ M, IsLeast S₂ M) := by
  have : Nonempty ↥S := hS.to_subtype
  rw [Order.nonempty_orderIso_int_iff_isOrderCut]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · rintro ⟨hmin⟩ ⟨m, hmS, hmle⟩
      obtain ⟨⟨y, hyS⟩, hy_lt⟩ := hmin ⟨m, hmS⟩
      exact (hmle hyS).not_gt hy_lt
    · intro hnomin
      refine ⟨fun ⟨x, hxS⟩ ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      exact hnomin ⟨x, hxS, fun y hyS ↦ hnot ⟨y, hyS⟩⟩
  · constructor
    · rintro ⟨hmax⟩ ⟨M, hMS, hMge⟩
      obtain ⟨⟨y, hyS⟩, hy_gt⟩ := hmax ⟨M, hMS⟩
      exact (hMge hyS).not_gt hy_gt
    · intro hnomax
      refine ⟨fun ⟨x, hxS⟩ ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      exact hnomax ⟨x, hxS, fun y hyS ↦ hnot ⟨y, hyS⟩⟩
  · constructor
    · intro hcut S₁ S₂ hS₁₂
      have h1 : S₁ ⊆ S := hS₁₂.left_subset
      have h2 : S₂ ⊆ S := hS₁₂.right_subset
      obtain ⟨⟨⟨m, hmS⟩, hm₁, hm_great⟩, ⟨⟨M, hMS⟩, hM₂, hM_least⟩⟩ :=
        hcut ((Subtype.val : S → α) ⁻¹' S₁) ((Subtype.val : S → α) ⁻¹' S₂)
          ((isOrderCut_iff_coe h1 h2).mp hS₁₂)
      refine ⟨⟨m, hm₁, fun x hx ↦ hm_great (a := ⟨x, h1 hx⟩) hx⟩,
        ⟨M, hM₂, fun x hx ↦ hM_least (a := ⟨x, h2 hx⟩) hx⟩⟩
    · intro hcut T₁ T₂ hT₁₂
      let S₁ : Set α := Subtype.val '' T₁
      let S₂ : Set α := Subtype.val '' T₂
      have h1 : S₁ ⊆ S := Subtype.coe_image_subset S T₁
      have h2 : S₂ ⊆ S := Subtype.coe_image_subset S T₂
      have hpre1 : (Subtype.val : S → α) ⁻¹' S₁ = T₁ :=
        Set.preimage_image_eq T₁ Subtype.val_injective
      have hpre2 : (Subtype.val : S → α) ⁻¹' S₂ = T₂ :=
        Set.preimage_image_eq T₂ Subtype.val_injective
      have hS₁₂ : IsOrderCut S S₁ S₂ := (isOrderCut_iff_coe h1 h2).mpr (by rwa [hpre1, hpre2])
      obtain ⟨⟨m, ⟨⟨m', hmS⟩, hm'₁, rfl⟩, hm_great⟩,
        ⟨M, ⟨⟨M', hMS⟩, hM'₂, rfl⟩, hM_least⟩⟩ := hcut S₁ S₂ hS₁₂
      refine ⟨⟨⟨m', hmS⟩, hm'₁, fun x hx ↦ hm_great ⟨x, hx, rfl⟩⟩,
        ⟨⟨M', hMS⟩, hM'₂, fun x hx ↦ hM_least ⟨x, hx, rfl⟩⟩⟩

end Set
