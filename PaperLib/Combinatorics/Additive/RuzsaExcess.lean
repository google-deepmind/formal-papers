module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# Sum and Difference Representation Excess

For finite subsets `U, V` of an additive commutative group `G`, the sum-representation multiplicity
`Finset.sumRepCard U V s` counts pairs `(u, v) ∈ U ×ˢ V` with `u + v = s`, while the
difference-representation multiplicity `Finset.diffRepCard U V d` counts pairs `(u, v) ∈ U ×ˢ V`
with `v - u = d`. Summing the excess multiplicities `σ(s) - 1` over `s ∈ U + V` and `δ(d) - 1`
over `d ∈ V - U` yields the total sum excess `Finset.sumExcess U V = #U * #V - #(U + V)` and
difference excess `Finset.diffExcess U V = #U * #V - #(V - U)`.

This module develops:
1. **Representation multiplicities (`Finset.sumRepCard`, `Finset.diffRepCard`)**: `DecidableEq`-free
   definitions via `Set.ncard`, finite-filter characterizations under `[DecidableEq G]`, positivity
   criteria, symmetry laws, and fiberwise total-count identities `#U * #V`.
2. **Sum and difference excess (`Finset.sumExcess`, `Finset.diffExcess`)**: exact identities
   `sumExcess U V + #(U + V) = #U * #V` and `diffExcess U V + #(V - U) = #U * #V`, together with
   ambient-superset reductions summing `σ(s) - 1` (resp. `δ(d) - 1`) over elements of any ambient
   `Finset G` containing `U + V` (resp. `V - U`) where multiplicity exceeds `0` or `1`.
3. **Ruzsa's sum-difference excess inequality (`Finset.diffExcess_le_card_mul_sumExcess`,
   `Finset.div_card_diffExcess_le_sumExcess`)**: for all `U, V : Finset G`,
   `diffExcess U V ≤ #U * sumExcess U V` and `(diffExcess U V : ℝ) / (#U : ℝ) ≤ sumExcess U V`,
   proved via an explicit combinatorial injection from residual difference pairs into residual sum
   pairs crossed with `U`.
4. **Non-vacuity and sharpness witnesses**: concrete evaluations on `Finset ℤ` showing positive
   excess (`U = V = {0, 1}`), singleton vanishing (`U = {a}`), and strict inequality
   `sumExcess U V < diffExcess U V` (`U = {0, 1, 3}`, `V = {0, 2, 3}`), confirming that the `#U`
   factor in `diffExcess U V ≤ #U * sumExcess U V` cannot be omitted.

## Main declarations

* `Finset.sumRepCard`, `Finset.sumRepCard_def`, `Finset.sumRepCard_eq_card_filter`,
  `Finset.sumRepCard_empty_left`, `Finset.sumRepCard_empty_right`, `Finset.sumRepCard_comm`,
  `Finset.sumRepCard_pos_iff`, `Finset.sumRepCard_eq_zero_iff`, `Finset.sum_sumRepCard`:
  sum-representation multiplicity on `Finset G`.
* `Finset.diffRepCard`, `Finset.diffRepCard_def`, `Finset.diffRepCard_eq_card_filter`,
  `Finset.diffRepCard_empty_left`, `Finset.diffRepCard_empty_right`, `Finset.diffRepCard_neg`,
  `Finset.diffRepCard_pos_iff`, `Finset.diffRepCard_eq_zero_iff`, `Finset.sum_diffRepCard`:
  difference-representation multiplicity `|{(u, v) ∈ U × V : v - u = d}|` on `Finset G`.
* `Finset.sumExcess`, `Finset.diffExcess`, `Finset.sumExcess_eq_sum_add`,
  `Finset.diffExcess_eq_sum_sub`, `Finset.sumExcess_add_card_add`,
  `Finset.sumExcess_eq_mul_sub_card_add`, `Finset.diffExcess_add_card_sub`,
  `Finset.diffExcess_eq_mul_sub_card_sub`, `Finset.sumExcess_comm`, `Finset.diffExcess_comm`:
  total sum and difference representation excess and sumset/difference-set cardinality identities.
* `Finset.sum_filter_pos_sumRepCard_eq_sumExcess`,
  `Finset.sum_filter_gt_one_sumRepCard_eq_sumExcess`,
  `Finset.sum_filter_pos_diffRepCard_eq_diffExcess`,
  `Finset.sum_filter_gt_one_diffRepCard_eq_diffExcess`,
  `Finset.sum_filter_gt_one_sumRepCard_real_eq_sumExcess`,
  `Finset.sum_filter_gt_one_diffRepCard_real_eq_diffExcess`: ambient-superset filtered sum formulas.
* `Finset.diffExcess_le_card_mul_sumExcess`, `Finset.diffExcess_le_card_right_mul_sumExcess`,
  `Finset.div_card_diffExcess_le_sumExcess`, `Finset.div_card_right_diffExcess_le_sumExcess`,
  `Finset.sum_filter_diffRepCard_le_card_mul_sum_filter_sumRepCard`,
  `Finset.div_card_sum_filter_diffRepCard_le_sum_filter_sumRepCard`:
  Ruzsa's sum-difference excess inequality and ambient-superset corollaries.
* `Finset.sumExcess_pair_zero_one_int`,
  `Finset.diffExcess_singleton_left_and_sumExcess_singleton_left`,
  `Finset.sumExcess_lt_diffExcess_int`: non-vacuity and sharpness witnesses.

## References

* Jin-Hui Fang, Csaba Sándor, *Additive completition of thin sets*, arXiv:2209.08509 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### 1. Sum and difference representation multiplicities -/

section RepCard

variable {G : Type*} [AddCommGroup G]

/-- Number of ordered pairs `(u, v) ∈ U ×ˢ V` with `u + v = s` in an additive commutative group
`G`. -/
noncomputable def sumRepCard (U V : Finset G) (s : G) : ℕ :=
  {p : G × G | p ∈ U ×ˢ V ∧ p.1 + p.2 = s}.ncard

/-- Definitional unfolding of `Finset.sumRepCard` via `Set.ncard`. -/
theorem sumRepCard_def (U V : Finset G) (s : G) :
    sumRepCard U V s = {p : G × G | p ∈ U ×ˢ V ∧ p.1 + p.2 = s}.ncard :=
  rfl

/-- Under `[DecidableEq G]`, `Finset.sumRepCard U V s` equals the cardinality of the fiber
`{p ∈ U ×ˢ V | p.1 + p.2 = s}`. -/
theorem sumRepCard_eq_card_filter [DecidableEq G] (U V : Finset G) (s : G) :
    sumRepCard U V s = #{p ∈ U ×ˢ V | p.1 + p.2 = s} := by
  rw [sumRepCard_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

@[simp, grind =]
theorem sumRepCard_empty_left (V : Finset G) (s : G) : sumRepCard ∅ V s = 0 := by
  classical
  simp [sumRepCard_eq_card_filter]

@[simp, grind =]
theorem sumRepCard_empty_right (U : Finset G) (s : G) : sumRepCard U ∅ s = 0 := by
  classical
  simp [sumRepCard_eq_card_filter]

/-- Symmetry of `Finset.sumRepCard` in its two `Finset G` arguments. -/
theorem sumRepCard_comm (U V : Finset G) (s : G) :
    sumRepCard U V s = sumRepCard V U s := by
  classical
  rw [sumRepCard_eq_card_filter, sumRepCard_eq_card_filter]
  refine card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm, hp.2]⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · rintro ⟨v, u⟩ hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨(u, v), by simp [hp.1.2, hp.1.1, add_comm, hp.2], rfl⟩

/-- `Finset.sumRepCard U V s` is strictly positive if and only if `s = u + v` for some `u ∈ U` and
`v ∈ V`. -/
theorem sumRepCard_pos_iff {U V : Finset G} {s : G} :
    0 < sumRepCard U V s ↔ ∃ u ∈ U, ∃ v ∈ V, u + v = s := by
  classical
  rw [sumRepCard_eq_card_filter, card_pos]
  constructor
  · rintro ⟨⟨u, v⟩, hp⟩
    simp only [mem_filter, mem_product] at hp
    exact ⟨u, hp.1.1, v, hp.1.2, hp.2⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv⟩⟩

/-- `Finset.sumRepCard U V s` vanishes if and only if no `u ∈ U` and `v ∈ V` satisfy `u + v = s`. -/
theorem sumRepCard_eq_zero_iff {U V : Finset G} {s : G} :
    sumRepCard U V s = 0 ↔ ∀ u ∈ U, ∀ v ∈ V, u + v ≠ s := by
  rw [← not_iff_not]
  push Not
  simpa [Nat.pos_iff_ne_zero] using sumRepCard_pos_iff

/-- Summing `Finset.sumRepCard U V s` over the sumset `U + V` recovers `#U * #V`. -/
theorem sum_sumRepCard [DecidableEq G] (U V : Finset G) :
    ∑ s ∈ U + V, sumRepCard U V s = #U * #V := by
  simp_rw [sumRepCard_eq_card_filter]
  rw [← card_product]
  refine (card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 + p.2) (t := U + V) ?_).symm
  intro p hp
  rw [mem_coe, mem_product] at hp
  exact mem_coe.mpr (add_mem_add hp.1 hp.2)

/-- Number of ordered pairs `(u, v) ∈ U ×ˢ V` with `v - u = d` in an additive commutative group
`G`. -/
noncomputable def diffRepCard (U V : Finset G) (d : G) : ℕ :=
  {p : G × G | p ∈ U ×ˢ V ∧ p.2 - p.1 = d}.ncard

/-- Definitional unfolding of `Finset.diffRepCard` via `Set.ncard`. -/
theorem diffRepCard_def (U V : Finset G) (d : G) :
    diffRepCard U V d = {p : G × G | p ∈ U ×ˢ V ∧ p.2 - p.1 = d}.ncard :=
  rfl

/-- Under `[DecidableEq G]`, `Finset.diffRepCard U V d` equals the cardinality of the fiber
`{p ∈ U ×ˢ V | p.2 - p.1 = d}`. -/
theorem diffRepCard_eq_card_filter [DecidableEq G] (U V : Finset G) (d : G) :
    diffRepCard U V d = #{p ∈ U ×ˢ V | p.2 - p.1 = d} := by
  rw [diffRepCard_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

-- Swapping the coordinates and negating the original first coordinate
-- identifies the difference fiber with the sum fiber on V ×ˢ (-U).
private theorem diffRepCard_eq_sumRepCard_neg_right [DecidableEq G] (U V : Finset G) (d : G) :
    diffRepCard U V d = sumRepCard V (-U) d := by
  rw [diffRepCard_eq_card_filter, sumRepCard_eq_card_filter]
  refine card_bij' (fun p _ ↦ (p.2, -p.1)) (fun q _ ↦ (-q.2, q.1)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [mem_filter, mem_product, mem_neg', neg_neg] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa only [sub_eq_add_neg] using hp.2⟩
  · rintro ⟨v, w⟩ hq
    simp only [mem_filter, mem_product, mem_neg'] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, by simpa only [sub_eq_add_neg, neg_neg] using hq.2⟩
  · rintro ⟨u, v⟩ _
    simp
  · rintro ⟨v, w⟩ _
    simp

@[simp, grind =]
theorem diffRepCard_empty_left (V : Finset G) (d : G) : diffRepCard ∅ V d = 0 := by
  classical
  rw [diffRepCard_eq_sumRepCard_neg_right, neg_empty, sumRepCard_empty_right]

@[simp, grind =]
theorem diffRepCard_empty_right (U : Finset G) (d : G) : diffRepCard U ∅ d = 0 := by
  classical
  rw [diffRepCard_eq_sumRepCard_neg_right, sumRepCard_empty_left]

/-- Negating the target difference swaps the two `Finset G` arguments in `Finset.diffRepCard`. -/
theorem diffRepCard_neg (U V : Finset G) (d : G) :
    diffRepCard U V (-d) = diffRepCard V U d := by
  classical
  rw [diffRepCard_eq_card_filter, diffRepCard_eq_card_filter]
  refine card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    rw [← neg_sub, hp.2, neg_neg]
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · rintro ⟨v, u⟩ hp
    simp only [mem_filter, mem_product] at hp
    refine ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.1.1⟩, ?_⟩, rfl⟩
    rw [← neg_sub, hp.2]

/-- `Finset.diffRepCard U V d` is strictly positive if and only if `d = v - u` for some `u ∈ U`
and `v ∈ V`. -/
theorem diffRepCard_pos_iff {U V : Finset G} {d : G} :
    0 < diffRepCard U V d ↔ ∃ u ∈ U, ∃ v ∈ V, v - u = d := by
  classical
  rw [diffRepCard_eq_sumRepCard_neg_right, sumRepCard_pos_iff]
  constructor
  · rintro ⟨v, hv, w, hw, hvw⟩
    exact ⟨-w, mem_neg'.mp hw, v, hv, by simpa only [sub_eq_add_neg, neg_neg] using hvw⟩
  · rintro ⟨u, hu, v, hv, hvu⟩
    exact ⟨v, hv, -u, neg_mem_neg hu, by simpa only [sub_eq_add_neg] using hvu⟩

/-- `Finset.diffRepCard U V d` vanishes if and only if no `u ∈ U` and `v ∈ V` satisfy
`v - u = d`. -/
theorem diffRepCard_eq_zero_iff {U V : Finset G} {d : G} :
    diffRepCard U V d = 0 ↔ ∀ u ∈ U, ∀ v ∈ V, v - u ≠ d := by
  rw [← not_iff_not]
  push Not
  simpa [Nat.pos_iff_ne_zero] using diffRepCard_pos_iff

/-- Summing `Finset.diffRepCard U V d` over `V - U` recovers `#U * #V`. -/
theorem sum_diffRepCard [DecidableEq G] (U V : Finset G) :
    ∑ d ∈ V - U, diffRepCard U V d = #U * #V := by
  rw [sub_eq_add_neg]
  simp_rw [diffRepCard_eq_sumRepCard_neg_right]
  rw [sum_sumRepCard, card_neg, mul_comm]

end RepCard

/-! ### 2. Sum and difference excess and exact identities -/

section Excess

variable {G : Type*} [AddCommGroup G]

/-- Total sum-representation excess `∑ s ∈ U + V, (sumRepCard U V s - 1)` of two finite subsets
`U, V` of an additive commutative group `G`. -/
noncomputable def sumExcess (U V : Finset G) : ℕ := by
  classical
  exact ∑ s ∈ U + V, (sumRepCard U V s - 1)

/-- Total difference-representation excess `∑ d ∈ V - U, (diffRepCard U V d - 1)` of two finite
subsets `U, V` of an additive commutative group `G`. -/
noncomputable def diffExcess (U V : Finset G) : ℕ := by
  classical
  exact ∑ d ∈ V - U, (diffRepCard U V d - 1)

/-- Under `[DecidableEq G]`, `Finset.sumExcess U V` unfolds to
`∑ s ∈ U + V, (sumRepCard U V s - 1)`. -/
theorem sumExcess_eq_sum_add [DecidableEq G] (U V : Finset G) :
    sumExcess U V = ∑ s ∈ U + V, (sumRepCard U V s - 1) := by
  rw [sumExcess]
  congr!

/-- Under `[DecidableEq G]`, `Finset.diffExcess U V` unfolds to
`∑ d ∈ V - U, (diffRepCard U V d - 1)`. -/
theorem diffExcess_eq_sum_sub [DecidableEq G] (U V : Finset G) :
    diffExcess U V = ∑ d ∈ V - U, (diffRepCard U V d - 1) := by
  rw [diffExcess]
  congr!

private theorem diffExcess_eq_sumExcess_neg_right [DecidableEq G] (U V : Finset G) :
    diffExcess U V = sumExcess V (-U) := by
  rw [diffExcess_eq_sum_sub, sumExcess_eq_sum_add, sub_eq_add_neg]
  simp_rw [diffRepCard_eq_sumRepCard_neg_right]

/-- Exact partition identity `sumExcess U V + #(U + V) = #U * #V`. -/
theorem sumExcess_add_card_add [DecidableEq G] (U V : Finset G) :
    sumExcess U V + #(U + V) = #U * #V := by
  rw [sumExcess_eq_sum_add, card_eq_sum_ones, ← sum_add_distrib, ← sum_sumRepCard U V]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hs
  have hpos : 0 < sumRepCard U V (u + v) := sumRepCard_pos_iff.mpr ⟨u, hu, v, hv, rfl⟩
  omega

/-- Sum excess equals `#U * #V - #(U + V)`. -/
theorem sumExcess_eq_mul_sub_card_add [DecidableEq G] (U V : Finset G) :
    sumExcess U V = #U * #V - #(U + V) := by
  have h := sumExcess_add_card_add U V
  omega

/-- Exact partition identity `diffExcess U V + #(V - U) = #U * #V`. -/
theorem diffExcess_add_card_sub [DecidableEq G] (U V : Finset G) :
    diffExcess U V + #(V - U) = #U * #V := by
  rw [diffExcess_eq_sumExcess_neg_right, sub_eq_add_neg, sumExcess_add_card_add, card_neg, mul_comm]

/-- Difference excess equals `#U * #V - #(V - U)`. -/
theorem diffExcess_eq_mul_sub_card_sub [DecidableEq G] (U V : Finset G) :
    diffExcess U V = #U * #V - #(V - U) := by
  have h := diffExcess_add_card_sub U V
  omega

@[simp, grind =]
theorem sumExcess_empty_left (V : Finset G) : sumExcess ∅ V = 0 := by
  classical
  simp [sumExcess_eq_sum_add]

@[simp, grind =]
theorem sumExcess_empty_right (U : Finset G) : sumExcess U ∅ = 0 := by
  classical
  simp [sumExcess_eq_sum_add]

@[simp, grind =]
theorem diffExcess_empty_left (V : Finset G) : diffExcess ∅ V = 0 := by
  classical
  rw [diffExcess_eq_sumExcess_neg_right, neg_empty, sumExcess_empty_right]

@[simp, grind =]
theorem diffExcess_empty_right (U : Finset G) : diffExcess U ∅ = 0 := by
  classical
  rw [diffExcess_eq_sumExcess_neg_right, sumExcess_empty_left]

/-- Symmetry of `Finset.sumExcess` in `U` and `V`. -/
theorem sumExcess_comm (U V : Finset G) : sumExcess U V = sumExcess V U := by
  classical
  rw [sumExcess_eq_mul_sub_card_add, sumExcess_eq_mul_sub_card_add, mul_comm, add_comm U V]

/-- Symmetry of `Finset.diffExcess` in `U` and `V`. -/
theorem diffExcess_comm (U V : Finset G) : diffExcess U V = diffExcess V U := by
  classical
  have hcard : #(V - U) = #(U - V) := by
    rw [← card_neg (V - U), neg_sub]
  rw [diffExcess_eq_mul_sub_card_sub, diffExcess_eq_mul_sub_card_sub, mul_comm, hcard]

@[simp, grind =]
theorem sumExcess_singleton_left (a : G) (V : Finset G) : sumExcess {a} V = 0 := by
  classical
  simp [sumExcess_eq_mul_sub_card_add]

@[simp, grind =]
theorem sumExcess_singleton_right (U : Finset G) (b : G) : sumExcess U {b} = 0 := by
  rw [sumExcess_comm, sumExcess_singleton_left]

@[simp, grind =]
theorem diffExcess_singleton_left (a : G) (V : Finset G) : diffExcess {a} V = 0 := by
  classical
  rw [diffExcess_eq_sumExcess_neg_right, neg_singleton, sumExcess_singleton_right]

@[simp, grind =]
theorem diffExcess_singleton_right (U : Finset G) (b : G) : diffExcess U {b} = 0 := by
  rw [diffExcess_comm, diffExcess_singleton_left]

/-- Over any ambient `Finset G` containing all sums `u + v` (`u ∈ U`, `v ∈ V`), summing
`sumRepCard U V s - 1` over `{s ∈ S | 0 < sumRepCard U V s}` equals `Finset.sumExcess U V`. -/
theorem sum_filter_pos_sumRepCard_eq_sumExcess (U V S : Finset G)
    (hS : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ S) :
    ∑ s ∈ S with 0 < sumRepCard U V s, (sumRepCard U V s - 1) = sumExcess U V := by
  classical
  rw [sumExcess_eq_sum_add]
  have hset : {s ∈ S | 0 < sumRepCard U V s} = U + V := by
    ext s
    simp only [mem_filter, sumRepCard_pos_iff, mem_add]
    exact ⟨fun ⟨_, u, hu, v, hv, huv⟩ ↦ ⟨u, hu, v, hv, huv⟩,
      fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨huv ▸ hS u hu v hv, u, hu, v, hv, huv⟩⟩
  rw [hset]

/-- Over any ambient `Finset G` containing all sums `u + v` (`u ∈ U`, `v ∈ V`), summing
`sumRepCard U V s - 1` over `{s ∈ S | 1 < sumRepCard U V s}` equals `Finset.sumExcess U V`. -/
theorem sum_filter_gt_one_sumRepCard_eq_sumExcess (U V S : Finset G)
    (hS : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ S) :
    ∑ s ∈ S with 1 < sumRepCard U V s, (sumRepCard U V s - 1) = sumExcess U V := by
  rw [← sum_filter_pos_sumRepCard_eq_sumExcess U V S hS]
  refine sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)
  · simp only [mem_filter] at hs ⊢
    exact ⟨hs.1, by omega⟩
  · simp only [mem_filter] at hs hnot
    have hle : ¬ 1 < sumRepCard U V s := fun h ↦ hnot ⟨hs.1, h⟩
    have hpos : 0 < sumRepCard U V s := hs.2
    omega

/-- Real-cast form of `Finset.sum_filter_gt_one_sumRepCard_eq_sumExcess`. -/
theorem sum_filter_gt_one_sumRepCard_real_eq_sumExcess (U V S : Finset G)
    (hS : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ S) :
    ∑ s ∈ S with 1 < sumRepCard U V s, ((sumRepCard U V s : ℝ) - 1) = (sumExcess U V : ℝ) := by
  rw [← sum_filter_gt_one_sumRepCard_eq_sumExcess U V S hS]
  refine (sum_congr rfl fun s hs ↦ ?_).trans
    (map_sum (Nat.castAddMonoidHom ℝ) (fun s ↦ sumRepCard U V s - 1) _).symm
  simp only [mem_filter] at hs
  have hgt : 1 < sumRepCard U V s := hs.2
  simp [Nat.cast_sub hgt.le]

-- Translate the ambient difference-set hypothesis to the negated sum-set hypothesis.
private theorem sum_mem_of_diff_mem_neg_right [DecidableEq G] {U V D : Finset G}
    (hD : ∀ u ∈ U, ∀ v ∈ V, v - u ∈ D) :
    ∀ v ∈ V, ∀ w ∈ -U, v + w ∈ D := by
  intro v hv w hw
  simpa only [sub_eq_add_neg, neg_neg] using hD (-w) (mem_neg'.mp hw) v hv

/-- Over any ambient `Finset G` containing all differences `v - u` (`u ∈ U`, `v ∈ V`), summing
`diffRepCard U V d - 1` over `{d ∈ D | 0 < diffRepCard U V d}` equals `Finset.diffExcess U V`. -/
theorem sum_filter_pos_diffRepCard_eq_diffExcess (U V D : Finset G)
    (hD : ∀ u ∈ U, ∀ v ∈ V, v - u ∈ D) :
    ∑ d ∈ D with 0 < diffRepCard U V d, (diffRepCard U V d - 1) = diffExcess U V := by
  classical
  rw [diffExcess_eq_sumExcess_neg_right]
  simp_rw [diffRepCard_eq_sumRepCard_neg_right]
  exact sum_filter_pos_sumRepCard_eq_sumExcess V (-U) D (sum_mem_of_diff_mem_neg_right hD)

/-- Over any ambient `Finset G` containing all differences `v - u` (`u ∈ U`, `v ∈ V`), summing
`diffRepCard U V d - 1` over `{d ∈ D | 1 < diffRepCard U V d}` equals `Finset.diffExcess U V`. -/
theorem sum_filter_gt_one_diffRepCard_eq_diffExcess (U V D : Finset G)
    (hD : ∀ u ∈ U, ∀ v ∈ V, v - u ∈ D) :
    ∑ d ∈ D with 1 < diffRepCard U V d, (diffRepCard U V d - 1) = diffExcess U V := by
  classical
  rw [diffExcess_eq_sumExcess_neg_right]
  simp_rw [diffRepCard_eq_sumRepCard_neg_right]
  exact sum_filter_gt_one_sumRepCard_eq_sumExcess V (-U) D (sum_mem_of_diff_mem_neg_right hD)

/-- Real-cast form of `Finset.sum_filter_gt_one_diffRepCard_eq_diffExcess`. -/
theorem sum_filter_gt_one_diffRepCard_real_eq_diffExcess (U V D : Finset G)
    (hD : ∀ u ∈ U, ∀ v ∈ V, v - u ∈ D) :
    ∑ d ∈ D with 1 < diffRepCard U V d, ((diffRepCard U V d : ℝ) - 1) = (diffExcess U V : ℝ) := by
  classical
  rw [diffExcess_eq_sumExcess_neg_right]
  simp_rw [diffRepCard_eq_sumRepCard_neg_right]
  exact sum_filter_gt_one_sumRepCard_real_eq_sumExcess V (-U) D (sum_mem_of_diff_mem_neg_right hD)

end Excess

/-! ### 3. Ruzsa's sum-difference excess inequality -/

section RuzsaInequality

variable {G : Type*} [AddCommGroup G]

/-- Chosen sum representative in `U ×ˢ V` for `s : G` when one exists. -/
private noncomputable def chosenSumRep (U V : Finset G) (s : G) : G × G := by
  classical
  exact if h : ∃ q ∈ U ×ˢ V, q.1 + q.2 = s then h.choose else (0, 0)

private lemma chosenSumRep_spec {U V : Finset G} {s : G} (hs : ∃ q ∈ U ×ˢ V, q.1 + q.2 = s) :
    chosenSumRep U V s ∈ U ×ˢ V ∧ (chosenSumRep U V s).1 + (chosenSumRep U V s).2 = s := by
  classical
  simp only [chosenSumRep, hs, ↓reduceDIte]
  exact hs.choose_spec

/-- Chosen difference representative in `U ×ˢ V` for `d : G` when one exists. -/
private noncomputable def chosenDiffRep (U V : Finset G) (d : G) : G × G := by
  classical
  exact if h : ∃ p ∈ U ×ˢ V, p.2 - p.1 = d then h.choose else (0, 0)

private lemma chosenDiffRep_spec {U V : Finset G} {d : G} (hd : ∃ p ∈ U ×ˢ V, p.2 - p.1 = d) :
    chosenDiffRep U V d ∈ U ×ˢ V ∧ (chosenDiffRep U V d).2 - (chosenDiffRep U V d).1 = d := by
  classical
  simp only [chosenDiffRep, hd, ↓reduceDIte]
  exact hd.choose_spec

private lemma card_filter_ne_chosenSumRep [DecidableEq G] (U V : Finset G) :
    #{q ∈ U ×ˢ V | q ≠ chosenSumRep U V (q.1 + q.2)} = sumExcess U V := by
  have hpart := card_filter_add_card_filter_not
    (s := U ×ˢ V) (p := fun q ↦ q ≠ chosenSumRep U V (q.1 + q.2))
  have hfixed : #{q ∈ U ×ˢ V | ¬ q ≠ chosenSumRep U V (q.1 + q.2)} = #(U + V) := by
    refine card_bij (fun q _ ↦ q.1 + q.2) ?_ ?_ ?_
    · intro q hq
      simp only [mem_filter, mem_product] at hq
      exact add_mem_add hq.1.1 hq.1.2
    · intro q₁ hq₁ q₂ hq₂ hsum
      simp only [mem_filter, not_not] at hq₁ hq₂
      rw [hq₁.2, hq₂.2, hsum]
    · intro s hs
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hs
      have hex : ∃ q ∈ U ×ˢ V, q.1 + q.2 = u + v := ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
      obtain ⟨hmem, hadd⟩ := chosenSumRep_spec hex
      refine ⟨chosenSumRep U V (u + v), ?_, hadd⟩
      simp only [mem_filter, not_not]
      exact ⟨hmem, by rw [hadd]⟩
  have htot := sumExcess_add_card_add U V
  rw [hfixed, card_product] at hpart
  omega

private lemma card_filter_ne_chosenDiffRep [DecidableEq G] (U V : Finset G) :
    #{p ∈ U ×ˢ V | p ≠ chosenDiffRep U V (p.2 - p.1)} = diffExcess U V := by
  have hpart := card_filter_add_card_filter_not
    (s := U ×ˢ V) (p := fun p ↦ p ≠ chosenDiffRep U V (p.2 - p.1))
  have hfixed : #{p ∈ U ×ˢ V | ¬ p ≠ chosenDiffRep U V (p.2 - p.1)} = #(V - U) := by
    refine card_bij (fun p _ ↦ p.2 - p.1) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      exact sub_mem_sub hp.1.2 hp.1.1
    · intro p₁ hp₁ p₂ hp₂ hsub
      simp only [mem_filter, not_not] at hp₁ hp₂
      rw [hp₁.2, hp₂.2, hsub]
    · intro d hd
      obtain ⟨v, hv, u, hu, rfl⟩ := mem_sub.mp hd
      have hex : ∃ p ∈ U ×ˢ V, p.2 - p.1 = v - u := ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
      obtain ⟨hmem, hsub⟩ := chosenDiffRep_spec hex
      refine ⟨chosenDiffRep U V (v - u), ?_, hsub⟩
      simp only [mem_filter, not_not]
      exact ⟨hmem, by rw [hsub]⟩
  have htot := diffExcess_add_card_sub U V
  rw [hfixed, card_product] at hpart
  omega

/-- Injection from residual difference pairs into residual sum pairs crossed with `U`. -/
private noncomputable def ruzsaExcessMap (U V : Finset G) (p : G × G) : (G × G) × G := by
  classical
  let r := chosenDiffRep U V (p.2 - p.1)
  let q₁ : G × G := (p.1, r.2)
  let q₂ : G × G := (r.1, p.2)
  exact (if q₁ ≠ chosenSumRep U V (q₁.1 + q₁.2) then q₁ else q₂, r.1)

private lemma ruzsaExcessMap_fst_ne_of_mem {U V : Finset G} {p : G × G}
    (hp : p ∈ U ×ˢ V) (hne : p ≠ chosenDiffRep U V (p.2 - p.1)) :
    p.1 ≠ (chosenDiffRep U V (p.2 - p.1)).1 := by
  let r := chosenDiffRep U V (p.2 - p.1)
  obtain ⟨_, hsub⟩ : r ∈ U ×ˢ V ∧ r.2 - r.1 = p.2 - p.1 := chosenDiffRep_spec ⟨p, hp, rfl⟩
  intro h1
  apply hne
  refine Prod.ext h1 ?_
  have h2 : p.2 - p.1 + p.1 = r.2 - r.1 + r.1 := by
    rw [hsub, ← h1]
  simpa only [sub_add_cancel] using h2

private lemma ruzsaExcessMap_cross_sum {U V : Finset G} {p : G × G} (hp : p ∈ U ×ˢ V) :
    p.1 + (chosenDiffRep U V (p.2 - p.1)).2 = (chosenDiffRep U V (p.2 - p.1)).1 + p.2 := by
  obtain ⟨_, hsub⟩ := chosenDiffRep_spec ⟨p, hp, rfl⟩
  have h := sub_eq_sub_iff_add_eq_add.mp hsub
  rw [add_comm] at h
  exact h.trans (add_comm _ _)

/-- Ruzsa's sum-difference excess inequality: for finite subsets `U, V` of an additive commutative
group `G`, the difference excess `diffExcess U V` is bounded above by `#U * sumExcess U V`. -/
theorem diffExcess_le_card_mul_sumExcess (U V : Finset G) :
    diffExcess U V ≤ #U * sumExcess U V := by
  classical
  rw [← card_filter_ne_chosenDiffRep U V, ← card_filter_ne_chosenSumRep U V, mul_comm,
    ← card_product]
  refine card_le_card_of_injOn (ruzsaExcessMap U V) ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter] at hp
    obtain ⟨hrep_mem, _⟩ := chosenDiffRep_spec ⟨p, hp.1, rfl⟩
    have hp_prod := mem_product.mp hp.1
    have hr_prod := mem_product.mp hrep_mem
    have hp1_ne := ruzsaExcessMap_fst_ne_of_mem hp.1 hp.2
    have hsum := ruzsaExcessMap_cross_sum hp.1
    simp only [mem_coe, mem_product, mem_filter, ruzsaExcessMap]
    refine ⟨?_, hr_prod.1⟩
    split_ifs with hbranch
    · exact ⟨⟨hp_prod.1, hr_prod.2⟩, hbranch⟩
    · push Not at hbranch
      refine ⟨⟨hr_prod.1, hp_prod.2⟩, ?_⟩
      dsimp only
      rw [← hsum, ← hbranch]
      intro hq_eq
      exact hp1_ne (Prod.mk.inj hq_eq).1.symm
  · intro p hp p' hp' hEq
    simp only [mem_coe, mem_filter] at hp hp'
    have hp1_ne := ruzsaExcessMap_fst_ne_of_mem hp.1 hp.2
    have hp1'_ne := ruzsaExcessMap_fst_ne_of_mem hp'.1 hp'.2
    have hsum := ruzsaExcessMap_cross_sum hp.1
    have hsum' := ruzsaExcessMap_cross_sum hp'.1
    have hw : (chosenDiffRep U V (p.2 - p.1)).1 = (chosenDiffRep U V (p'.2 - p'.1)).1 :=
      (Prod.mk.inj hEq).2
    have hfst : (ruzsaExcessMap U V p).1 = (ruzsaExcessMap U V p').1 :=
      (Prod.mk.inj hEq).1
    simp only [ruzsaExcessMap] at hfst
    split_ifs at hfst with hb hb' hb'
    · have hp1 : p.1 = p'.1 := (Prod.mk.inj hfst).1
      have hr2 : (chosenDiffRep U V (p.2 - p.1)).2 = (chosenDiffRep U V (p'.2 - p'.1)).2 :=
        (Prod.mk.inj hfst).2
      obtain ⟨_, hsub⟩ := chosenDiffRep_spec ⟨p, hp.1, rfl⟩
      obtain ⟨_, hsub'⟩ := chosenDiffRep_spec ⟨p', hp'.1, rfl⟩
      have hd_eq : p.2 - p.1 = p'.2 - p'.1 := by rw [← hsub, ← hsub', hr2, hw]
      refine Prod.ext hp1 ?_
      have h2 : p.2 - p.1 + p.1 = p'.2 - p'.1 + p'.1 := by rw [hd_eq, hp1]
      simpa only [sub_add_cancel] using h2
    · exfalso
      exact hp1_ne ((Prod.mk.inj hfst).1.trans hw.symm)
    · exfalso
      exact hp1'_ne ((Prod.mk.inj hfst).1.symm.trans hw)
    · push Not at hb hb'
      have hp2 : p.2 = p'.2 := (Prod.mk.inj hfst).2
      have hsum_eq : p.1 + (chosenDiffRep U V (p.2 - p.1)).2 =
          p'.1 + (chosenDiffRep U V (p'.2 - p'.1)).2 := by
        rw [hsum, hsum', hw, hp2]
      have hq1_eq : (p.1, (chosenDiffRep U V (p.2 - p.1)).2) =
          (p'.1, (chosenDiffRep U V (p'.2 - p'.1)).2) := by
        rw [hb, hb', hsum_eq]
      exact Prod.ext (Prod.mk.inj hq1_eq).1 hp2

/-- Symmetric form of Ruzsa's sum-difference excess inequality bounding `diffExcess U V` by
`#V * sumExcess U V`. -/
theorem diffExcess_le_card_right_mul_sumExcess (U V : Finset G) :
    diffExcess U V ≤ #V * sumExcess U V := by
  rw [diffExcess_comm, sumExcess_comm]
  exact diffExcess_le_card_mul_sumExcess V U

/-- Real-division form of Ruzsa's sum-difference excess inequality: for all `U, V : Finset G`,
`(diffExcess U V : ℝ) / (#U : ℝ) ≤ (sumExcess U V : ℝ)` (when `U = ∅`, both `diffExcess U V` and
`#U` vanish so the left-hand side evaluates to `0`). -/
theorem div_card_diffExcess_le_sumExcess (U V : Finset G) :
    (diffExcess U V : ℝ) / (#U : ℝ) ≤ (sumExcess U V : ℝ) := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  · have hpos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hU.card_pos
    rw [div_le_iff₀ hpos, mul_comm]
    exact_mod_cast diffExcess_le_card_mul_sumExcess U V

/-- Symmetric real-division form `(diffExcess U V : ℝ) / (#V : ℝ) ≤ (sumExcess U V : ℝ)`. -/
theorem div_card_right_diffExcess_le_sumExcess (U V : Finset G) :
    (diffExcess U V : ℝ) / (#V : ℝ) ≤ (sumExcess U V : ℝ) := by
  rw [diffExcess_comm, sumExcess_comm]
  exact div_card_diffExcess_le_sumExcess V U

/-- Ambient-superset form of Ruzsa's sum-difference excess inequality in `ℕ` over supersets `D` of
`V - U` and `S` of `U + V`. -/
theorem sum_filter_diffRepCard_le_card_mul_sum_filter_sumRepCard (U V D S : Finset G)
    (hD : ∀ u ∈ U, ∀ v ∈ V, v - u ∈ D) (hS : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ S) :
    ∑ d ∈ D with 1 < diffRepCard U V d, (diffRepCard U V d - 1) ≤
      #U * ∑ s ∈ S with 1 < sumRepCard U V s, (sumRepCard U V s - 1) := by
  rw [sum_filter_gt_one_diffRepCard_eq_diffExcess U V D hD,
    sum_filter_gt_one_sumRepCard_eq_sumExcess U V S hS]
  exact diffExcess_le_card_mul_sumExcess U V

/-- Ambient-superset form of Ruzsa's sum-difference excess inequality over `ℝ` for finite subsets
`D` containing all `v - u` and `S` containing all `u + v` (`u ∈ U`, `v ∈ V`). -/
theorem div_card_sum_filter_diffRepCard_le_sum_filter_sumRepCard (U V D S : Finset G)
    (hD : ∀ u ∈ U, ∀ v ∈ V, v - u ∈ D) (hS : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ S) :
    (∑ d ∈ D with 1 < diffRepCard U V d, ((diffRepCard U V d : ℝ) - 1)) / (#U : ℝ) ≤
      ∑ s ∈ S with 1 < sumRepCard U V s, ((sumRepCard U V s : ℝ) - 1) := by
  rw [sum_filter_gt_one_diffRepCard_real_eq_diffExcess U V D hD,
    sum_filter_gt_one_sumRepCard_real_eq_sumExcess U V S hS]
  exact div_card_diffExcess_le_sumExcess U V

end RuzsaInequality

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Singleton left factor witness: both `diffExcess {a} V` and `sumExcess {a} V` vanish for every
`a : G` and `V : Finset G`, attaining equality in `diffExcess U V ≤ #U * sumExcess U V`. -/
theorem diffExcess_singleton_left_and_sumExcess_singleton_left {G : Type*} [AddCommGroup G]
    (a : G) (V : Finset G) :
    diffExcess {a} V = 0 ∧ sumExcess {a} V = 0 :=
  ⟨diffExcess_singleton_left a V, sumExcess_singleton_left a V⟩

/-- Non-vacuity witness on `ℤ`: for `U = V = {0, 1}`, both `sumExcess U V` and `diffExcess U V`
equal `1`. -/
theorem sumExcess_pair_zero_one_int :
    sumExcess ({0, 1} : Finset ℤ) {0, 1} = 1 ∧
      diffExcess ({0, 1} : Finset ℤ) {0, 1} = 1 := by
  rw [sumExcess_eq_mul_sub_card_add, diffExcess_eq_mul_sub_card_sub]
  decide

/-- Sharpness witness on `ℤ`: for `U = {0, 1, 3}` and `V = {0, 2, 3}`, `sumExcess U V = 2` while
`diffExcess U V = 3`, showing that `diffExcess U V ≤ sumExcess U V` fails without the `#U` factor
in `Finset.diffExcess_le_card_mul_sumExcess`. -/
theorem sumExcess_lt_diffExcess_int :
    sumExcess ({0, 1, 3} : Finset ℤ) {0, 2, 3} = 2 ∧
      diffExcess ({0, 1, 3} : Finset ℤ) {0, 2, 3} = 3 := by
  rw [sumExcess_eq_mul_sub_card_add, diffExcess_eq_mul_sub_card_sub]
  decide

end Witnesses

end Finset
