module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Combinatorics.Additive.ETransform
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pollard's Theorem and Iterated Modular Dense Convolutions

This module develops Pollard's theorem on popular sumsets in prime cyclic groups `ZMod p`, its
functional extension to `[0, 1]`-valued weights, and the resulting `s`-fold iterated Pollard
inequality and Salmensuu modular dense convolution lower bound.

## Main declarations

- `Finset.popularAdd`, `Finset.popularAdd_def`, `Finset.mem_popularAdd_iff`,
  `Finset.mem_popularAdd_of_pos`, `Finset.popularAdd_one`, `Finset.popularAdd_anti`,
  `Finset.popularAdd_eq_filter_univ`, `Finset.sum_card_popularAdd`,
  `Finset.sum_card_popularAdd_univ`, `Finset.sum_addConvolution_eq_mul`
- `Finset.addConvolution_dysonETransform_add`, `Finset.addConvolution_dysonETransform_le`
- `Finset.tupleAddConvolution`, `Finset.tupleAddConvolution_def`,
  `Finset.tupleAddConvolution_zero`, `Finset.tupleAddConvolution_one`,
  `Finset.tupleAddConvolution_two`, `Finset.tupleAddConvolution_succ`,
  `Finset.sum_tupleAddConvolution`
- `Finset.tupleFunAddConvolution`, `Finset.tupleFunAddConvolution_def`,
  `Finset.tupleFunAddConvolution_zero`, `Finset.tupleFunAddConvolution_one`,
  `Finset.tupleFunAddConvolution_succ`, `Finset.tupleFunAddConvolution_indicator`,
  `Finset.tupleFunAddConvolution_nonneg`, `Finset.sum_tupleFunAddConvolution`
- `ZMod.pollard_sum_min`, `ZMod.pollard`, `ZMod.pollard_filter_univ`
- `ZMod.pollard_fun_finset`, `ZMod.pollard_fun_fun`
- `ZMod.pollard_tuple`, `ZMod.pow_le_tupleAddConvolution`, `ZMod.dense_tupleAddConvolution`
- `ZMod.pollard_fun_tuple`, `ZMod.pow_le_tupleFunAddConvolution`,
  `ZMod.dense_tupleFunAddConvolution`
- `ZMod.exists_pollard_eq_zmod7`, `ZMod.exists_pollard_fails_composite_zmod6`,
  `ZMod.exists_dense_tupleAddConvolution_witness_zmod5`,
  `ZMod.exists_dense_tupleFunAddConvolution_witness_zmod7`

## References

* Marcelo Campos, Matthew Coulson, Oriol Serra, Maximilian Wötzel, *The Typical Approximate
  Structure of Sets with Bounded Sumset*, arXiv:2108.06253 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Finset

/-! ### Section 1: Popular sumsets and Dyson's `e`-transform convolution identity -/

section PopularAdd

variable {G : Type*} [AddGroup G] [DecidableEq G] {A B : Finset G} {r : ℕ} {x : G}

/-- The `r`-popular sumset of two finite subsets `A, B` of an additive group `G`, consisting of
all elements of `A + B` admitting at least `r` representations as `a + b` with `a ∈ A` and `b ∈ B`.
For `r ≥ 1`, membership is equivalent to `r ≤ A.addConvolution B x`. -/
def popularAdd (A B : Finset G) (r : ℕ) : Finset G :=
  (A + B).filter fun x ↦ r ≤ A.addConvolution B x

lemma popularAdd_def (A B : Finset G) (r : ℕ) :
    A.popularAdd B r = (A + B).filter fun x ↦ r ≤ A.addConvolution B x :=
  rfl

@[simp]
lemma mem_popularAdd_iff : x ∈ A.popularAdd B r ↔ x ∈ A + B ∧ r ≤ A.addConvolution B x :=
  mem_filter

lemma mem_popularAdd_of_pos (hr : 1 ≤ r) : x ∈ A.popularAdd B r ↔ r ≤ A.addConvolution B x := by
  rw [mem_popularAdd_iff, and_iff_right_iff_imp]
  exact fun h ↦ addConvolution_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) h)

@[simp]
lemma popularAdd_one (A B : Finset G) : A.popularAdd B 1 = A + B := by
  ext x; rw [mem_popularAdd_iff, and_iff_left_iff_imp]; exact addConvolution_pos.mpr

@[simp]
lemma popularAdd_empty_left (B : Finset G) (r : ℕ) : (∅ : Finset G).popularAdd B r = ∅ := by
  simp [popularAdd]

@[simp]
lemma popularAdd_empty_right (A : Finset G) (r : ℕ) : A.popularAdd ∅ r = ∅ := by
  simp [popularAdd]

lemma popularAdd_anti {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : A.popularAdd B r₂ ⊆ A.popularAdd B r₁ := by
  intro x hx; rw [mem_popularAdd_iff] at hx ⊢; exact ⟨hx.1, h.trans hx.2⟩

lemma popularAdd_eq_filter_univ [Fintype G] (A B : Finset G) {r : ℕ} (hr : 1 ≤ r) :
    A.popularAdd B r = Finset.univ.filter fun x ↦ r ≤ A.addConvolution B x := by
  ext x; simp [mem_popularAdd_of_pos hr]

/-- Summing cardinalities of the `i`-popular sumsets for `1 ≤ i ≤ r` equals the sum of
`min r (A.addConvolution B x)` over `x ∈ A + B`. -/
theorem sum_card_popularAdd (A B : Finset G) (r : ℕ) :
    ∑ i ∈ Icc 1 r, #(A.popularAdd B i) = ∑ x ∈ A + B, min r (A.addConvolution B x) := by
  have hcard : ∀ i ∈ Icc 1 r, #(A.popularAdd B i) =
      ∑ x ∈ A + B, if i ≤ A.addConvolution B x then 1 else 0 := fun i _ ↦ by
    rw [popularAdd_def, card_filter]
  rw [sum_congr rfl hcard, sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← card_filter]
  have hset : (Icc 1 r).filter (fun i ↦ i ≤ A.addConvolution B x) =
      Icc 1 (min r (A.addConvolution B x)) := by
    ext i; simp only [mem_filter, mem_Icc, le_min_iff]; tauto
  rw [hset, Nat.card_Icc]; omega

/-- Over a finite additive group, summing cardinalities of `A.popularAdd B i` for `1 ≤ i ≤ r`
equals `∑ x : G, min r (A.addConvolution B x)`. -/
theorem sum_card_popularAdd_univ [Fintype G] (A B : Finset G) (r : ℕ) :
    ∑ i ∈ Icc 1 r, #(A.popularAdd B i) = ∑ x : G, min r (A.addConvolution B x) := by
  rw [sum_card_popularAdd]
  refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
  rw [addConvolution_eq_zero.mpr hx]; exact Nat.min_zero r

/-- The total representation count `∑ x : G, A.addConvolution B x` equals `#A * #B`. -/
theorem sum_addConvolution_eq_mul [Fintype G] (A B : Finset G) :
    ∑ x : G, A.addConvolution B x = #A * #B := by
  have hsum : ∑ x : G, A.addConvolution B x =
      ∑ x : G, #{ab ∈ A ×ˢ B | ab.1 + ab.2 = x} := rfl
  rw [hsum, ← card_product]
  exact sum_card_fiberwise_eq_card_filter (A ×ˢ B) univ (fun ab ↦ ab.1 + ab.2)
    |>.trans (by simp)

end PopularAdd

section DysonDecomp

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma addConvolution_union_left {A₁ A₂ B : Finset G} (h : Disjoint A₁ A₂) (x : G) :
    (A₁ ∪ A₂).addConvolution B x = A₁.addConvolution B x + A₂.addConvolution B x := by
  simp only [← card_add_eq, union_product, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter (disjoint_product.mpr (Or.inl h)))

private lemma addConvolution_union_right {A B₁ B₂ : Finset G} (h : Disjoint B₁ B₂) (x : G) :
    A.addConvolution (B₁ ∪ B₂) x = A.addConvolution B₁ x + A.addConvolution B₂ x := by
  simp only [← card_add_eq, product_union, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter (disjoint_product.mpr (Or.inr h)))

private lemma addConvolution_comm (A B : Finset G) (x : G) :
    A.addConvolution B x = B.addConvolution A x := by
  simp only [← card_add_eq]
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
    · intro ab hab
      simp only [mem_coe, mem_filter, mem_product] at hab ⊢
      exact ⟨⟨hab.1.2, hab.1.1⟩, by rw [add_comm]; exact hab.2⟩

private lemma vadd_addConvolution_eq_addConvolution_vadd (A B : Finset G) (e x : G) :
    (e +ᵥ A).addConvolution B x = A.addConvolution (e +ᵥ B) x := by
  simp only [← card_add_eq]
  refine card_nbij' (fun ab ↦ (ab.1 - e, ab.2 + e)) (fun ab ↦ (ab.1 + e, ab.2 - e)) ?_ ?_
    (fun ab _ ↦ by ext <;> dsimp <;> abel) (fun ab _ ↦ by ext <;> dsimp <;> abel)
  · intro ab hab
    simp only [mem_coe, mem_filter, mem_product, mem_vadd_finset, vadd_eq_add] at hab ⊢
    rcases hab with ⟨⟨⟨a, ha, hae⟩, hb⟩, hsum⟩
    have h1 : ab.1 - e = a := by rw [← hae]; abel
    exact ⟨⟨h1 ▸ ha, ⟨ab.2, hb, add_comm _ _⟩⟩, by rw [← hsum]; abel⟩
  · intro ab hab
    simp only [mem_coe, mem_filter, mem_product, mem_vadd_finset, vadd_eq_add] at hab ⊢
    rcases hab with ⟨⟨ha, ⟨b, hb, hbe⟩⟩, hsum⟩
    have h2 : ab.2 - e = b := by rw [← hbe]; abel
    exact ⟨⟨⟨ab.1, ha, add_comm _ _⟩, h2 ▸ hb⟩, by rw [← hsum]; abel⟩

/-- Exact pointwise representation decomposition for Dyson's `e`-transform in an additive
commutative group: replacing `(A, B)` by `(A', B') = addDysonETransform e (A, B)` reduces the
representation count at every `x : G` by the representation count of the complementary pair
`(A \ (e +ᵥ B), B \ ((-e) +ᵥ A))`. -/
theorem addConvolution_dysonETransform_add (A B : Finset G) (e x : G) :
    A.addConvolution B x =
      (addDysonETransform e (A, B)).1.addConvolution (addDysonETransform e (A, B)).2 x +
        (A \ (e +ᵥ B)).addConvolution (B \ ((-e) +ᵥ A)) x := by
  set A₀ := A ∩ (e +ᵥ B); set A₁ := A \ (e +ᵥ B)
  set B₀ := B ∩ ((-e) +ᵥ A); set B₁ := B \ ((-e) +ᵥ A)
  have hA₀_eq : A₀ = e +ᵥ B₀ := by
    ext y; simp only [A₀, B₀, mem_inter, mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨hyA, b, hbB, rfl⟩; exact ⟨b, ⟨hbB, e + b, hyA, by abel⟩, rfl⟩
    · rintro ⟨b, ⟨hbB, a, haA, hba⟩, rfl⟩
      have heba : e + b = a := by rw [← hba]; abel
      exact ⟨heba ▸ haA, b, hbB, rfl⟩
  have hA_disj : Disjoint A₁ A₀ := disjoint_sdiff_inter A (e +ᵥ B)
  have hB_disj : Disjoint B₁ B₀ := disjoint_sdiff_inter B ((-e) +ᵥ A)
  have hA'_split : (addDysonETransform e (A, B)).1 = A₁ ∪ (A₀ ∪ (e +ᵥ B₁)) := by
    rw [addDysonETransform_fst]; ext y
    simp only [A₀, A₁, B₁, mem_union, mem_sdiff, mem_inter, mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro (hyA | ⟨b, hbB, rfl⟩)
      · by_cases hy : ∃ b ∈ B, e + b = y
        · exact Or.inr (Or.inl ⟨hyA, hy⟩)
        · exact Or.inl ⟨hyA, hy⟩
      · by_cases heb : e + b ∈ A
        · exact Or.inr (Or.inl ⟨heb, b, hbB, rfl⟩)
        · refine Or.inr (Or.inr ⟨b, ⟨hbB, ?_⟩, rfl⟩)
          rintro ⟨a, haA, hba⟩
          have : e + b = a := by rw [← hba]; abel
          exact heb (this ▸ haA)
    · rintro (⟨hyA, _⟩ | ⟨hyA, _⟩ | ⟨b, ⟨hbB, _⟩, rfl⟩)
      · exact Or.inl hyA
      · exact Or.inl hyA
      · exact Or.inr ⟨b, hbB, rfl⟩
  have hA'_disj1 : Disjoint A₁ (A₀ ∪ (e +ᵥ B₁)) := by
    rw [disjoint_left]; intro y hy₁ hy₂
    have hy_not : y ∉ e +ᵥ B := (mem_sdiff.mp hy₁).2
    rcases mem_union.mp hy₂ with hy₀ | hyB₁
    · exact hy_not (mem_inter.mp hy₀).2
    · obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.mp hyB₁
      exact hy_not (vadd_mem_vadd_finset (mem_sdiff.mp hb).1)
  have hA'_disj2 : Disjoint A₀ (e +ᵥ B₁) := by
    rw [hA₀_eq, disjoint_left]; intro y hy₀ hy₁
    obtain ⟨b₀, hb₀, rfl⟩ := mem_vadd_finset.mp hy₀
    obtain ⟨b₁, hb₁, hb_eq⟩ := mem_vadd_finset.mp hy₁
    exact (disjoint_left.mp hB_disj) (add_left_cancel hb_eq.symm ▸ hb₁) hb₀
  have hswap : (e +ᵥ B₁).addConvolution B₀ x = A₀.addConvolution B₁ x := by
    rw [vadd_addConvolution_eq_addConvolution_vadd, ← hA₀_eq, addConvolution_comm]
  have hLHS : A.addConvolution B x =
      A₁.addConvolution B₁ x + A₁.addConvolution B₀ x +
        (A₀.addConvolution B₁ x + A₀.addConvolution B₀ x) := by
    conv_lhs => rw [(sdiff_union_inter A (e +ᵥ B)).symm]
    rw [addConvolution_union_left hA_disj, (sdiff_union_inter B ((-e) +ᵥ A)).symm,
      addConvolution_union_right hB_disj, addConvolution_union_right hB_disj]
  have hRHS : (addDysonETransform e (A, B)).1.addConvolution (addDysonETransform e (A, B)).2 x =
      A₁.addConvolution B₀ x + (A₀.addConvolution B₀ x + A₀.addConvolution B₁ x) := by
    rw [hA'_split, addDysonETransform_snd, addConvolution_union_left hA'_disj1,
      addConvolution_union_left hA'_disj2, hswap]
  rw [hLHS, hRHS]; omega

/-- Dyson's `e`-transform is pointwise non-increasing on additive representation counts. -/
theorem addConvolution_dysonETransform_le (A B : Finset G) (e x : G) :
    (addDysonETransform e (A, B)).1.addConvolution (addDysonETransform e (A, B)).2 x ≤
      A.addConvolution B x := by
  rw [addConvolution_dysonETransform_add A B e x]; exact Nat.le_add_right _ _

end DysonDecomp

/-! ### Section 2: `s`-fold tuple convolutions of finsets and real-valued functions -/

section TupleAddConvolution

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- The `s`-fold additive convolution of a family of finite subsets `B : Fin s → Finset G` at
`x : G`, counting tuples `v : Fin s → G` with `v i ∈ B i` for every `i` and `∑ i, v i = x`. -/
def tupleAddConvolution {s : ℕ} (B : Fin s → Finset G) (x : G) : ℕ :=
  #((Fintype.piFinset B).filter fun v ↦ ∑ i, v i = x)

lemma tupleAddConvolution_def {s : ℕ} (B : Fin s → Finset G) (x : G) :
    tupleAddConvolution B x = #((Fintype.piFinset B).filter fun v ↦ ∑ i, v i = x) :=
  rfl

@[simp]
lemma tupleAddConvolution_zero (B : Fin 0 → Finset G) (x : G) :
    tupleAddConvolution B x = if x = 0 then 1 else 0 := by
  rw [tupleAddConvolution_def]
  split_ifs with hx
  · subst hx
    have hset : (Fintype.piFinset B).filter (fun v ↦ ∑ i : Fin 0, v i = 0) = {Fin.elim0} := by
      ext v
      simp only [mem_filter, Fintype.mem_piFinset, Fin.sum_univ_zero, mem_singleton, and_true]
      exact ⟨fun _ ↦ Subsingleton.elim v Fin.elim0, fun _ i ↦ Fin.elim0 i⟩
    rw [hset, card_singleton]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro v _
    simpa [eq_comm] using hx

@[simp]
lemma tupleAddConvolution_one (B : Fin 1 → Finset G) (x : G) :
    tupleAddConvolution B x = if x ∈ B 0 then 1 else 0 := by
  rw [tupleAddConvolution_def]
  split_ifs with hx
  · have hset : (Fintype.piFinset B).filter (fun v ↦ ∑ i : Fin 1, v i = x) = {fun _ ↦ x} := by
      ext v
      simp only [mem_filter, Fintype.mem_piFinset, Fin.sum_univ_one, mem_singleton]
      constructor
      · rintro ⟨_, hv⟩; ext i; rw [Fin.eq_zero i, hv]
      · rintro rfl; exact ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hx, rfl⟩
    rw [hset, card_singleton]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv
    simp only [Fintype.mem_piFinset] at hv
    simp only [Fin.sum_univ_one]
    intro h0
    exact hx (h0 ▸ hv 0)

/-- The total sum of `tupleAddConvolution B x` over a finite group equals `∏ i, #(B i)`. -/
theorem sum_tupleAddConvolution [Fintype G] {s : ℕ} (B : Fin s → Finset G) :
    ∑ x : G, tupleAddConvolution B x = ∏ i : Fin s, #(B i) := by
  simp only [tupleAddConvolution_def]
  rw [sum_card_fiberwise_eq_card_filter (Fintype.piFinset B) univ (fun v ↦ ∑ i, v i)]
  simp [Fintype.card_piFinset]

end TupleAddConvolution

section TupleAddConvolutionGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Inductive recurrence for `tupleAddConvolution`: peeling off the last factor `B (Fin.last s)`
yields `∑ b ∈ B (Fin.last s), tupleAddConvolution (Fin.init B) (x - b)`. -/
theorem tupleAddConvolution_succ {s : ℕ} (B : Fin (s + 1) → Finset G) (x : G) :
    tupleAddConvolution B x =
      ∑ b ∈ B (Fin.last s), tupleAddConvolution (Fin.init B) (x - b) := by
  simp only [tupleAddConvolution_def]
  have hmaps : ∀ v ∈ (Fintype.piFinset B).filter (fun v ↦ ∑ i, v i = x),
      v (Fin.last s) ∈ B (Fin.last s) := fun v hv ↦
    (Fintype.mem_piFinset.mp (mem_filter.mp hv).1) (Fin.last s)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun b hb ↦ ?_
  refine card_nbij' (fun v ↦ Fin.init v) (fun w ↦ Fin.snoc w b) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_coe, mem_filter] at hv
    rw [mem_coe, mem_filter, Fintype.mem_piFinset]
    have hv1 := (mem_filter.mp hv.1)
    have hvB := Fintype.mem_piFinset.mp hv1.1
    refine ⟨fun i ↦ hvB i.castSucc, ?_⟩
    have hvsum := hv1.2
    rw [Fin.sum_univ_castSucc, hv.2] at hvsum
    exact eq_sub_of_add_eq hvsum
  · intro w hw
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hw
    rw [mem_coe, mem_filter, mem_filter, Fintype.mem_piFinset]
    refine ⟨⟨?_, ?_⟩, Fin.snoc_last (α := fun _ ↦ G) b w⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hb
      · simpa [Fin.init] using hw.1 j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw.2, sub_add_cancel]
  · intro v hv
    rw [mem_coe, mem_filter] at hv
    rw [← hv.2]
    exact Fin.snoc_init_self v
  · intro w _
    exact Fin.init_snoc (α := fun _ ↦ G) b w

/-- For `s = 2`, `tupleAddConvolution B x` agrees with `Finset.addConvolution (B 0) (B 1) x`. -/
@[simp]
lemma tupleAddConvolution_two (B : Fin 2 → Finset G) (x : G) :
    tupleAddConvolution B x = (B 0).addConvolution (B 1) x := by
  rw [tupleAddConvolution_succ]
  have hinit : ∀ b, tupleAddConvolution (Fin.init B) (x - b) = if x - b ∈ B 0 then 1 else 0 :=
    fun b ↦ tupleAddConvolution_one (Fin.init B) (x - b)
  simp only [hinit, Fin.last, Fin.mk_one, sum_boole, Nat.cast_id]
  rw [← card_add_eq]
  exact card_nbij' (fun b ↦ (x - b, b)) (fun ab ↦ ab.2)
    (fun b hb ↦ by
      rw [mem_coe, mem_filter] at hb
      rw [mem_coe, mem_filter, mem_product]
      exact ⟨⟨hb.2, hb.1⟩, sub_add_cancel x b⟩)
    (fun ab hab ↦ by
      rw [mem_coe, mem_filter, mem_product] at hab
      rw [mem_coe, mem_filter]
      have h1 : x - ab.2 = ab.1 := sub_eq_of_eq_add hab.2.symm
      exact ⟨hab.1.2, h1 ▸ hab.1.1⟩)
    (fun _ _ ↦ rfl)
    (fun ab hab ↦ by
      rw [mem_coe, mem_filter] at hab
      ext
      · exact sub_eq_of_eq_add hab.2.symm
      · rfl)

end TupleAddConvolutionGroup

section TupleFunAddConvolution

variable {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]

/-- The `s`-fold discrete additive convolution of a family of real-valued functions
`g : Fin s → G → ℝ` on a finite additive commutative monoid `G`, given at `x : G` by
`∑ v : Fin s → G with ∑ i, v i = x, ∏ i, g i (v i)`. -/
def tupleFunAddConvolution {s : ℕ} (g : Fin s → G → ℝ) (x : G) : ℝ :=
  ∑ v ∈ univ.filter (fun v : Fin s → G ↦ ∑ i, v i = x), ∏ i, g i (v i)

lemma tupleFunAddConvolution_def {s : ℕ} (g : Fin s → G → ℝ) (x : G) :
    tupleFunAddConvolution g x =
      ∑ v ∈ univ.filter (fun v : Fin s → G ↦ ∑ i, v i = x), ∏ i, g i (v i) :=
  rfl

@[simp]
lemma tupleFunAddConvolution_zero (g : Fin 0 → G → ℝ) (x : G) :
    tupleFunAddConvolution g x = if x = 0 then 1 else 0 := by
  rw [tupleFunAddConvolution_def]
  split_ifs with hx
  · subst hx
    have hset : univ.filter (fun v : Fin 0 → G ↦ ∑ i : Fin 0, v i = 0) = {Fin.elim0} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_zero, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim v Fin.elim0, fun _ ↦ trivial⟩
    rw [hset, sum_singleton, Fin.prod_univ_zero]
  · have hset : univ.filter (fun v : Fin 0 → G ↦ ∑ i : Fin 0, v i = x) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v _
      simpa [eq_comm] using hx
    rw [hset, sum_empty]

@[simp]
lemma tupleFunAddConvolution_one (g : Fin 1 → G → ℝ) (x : G) :
    tupleFunAddConvolution g x = g 0 x := by
  rw [tupleFunAddConvolution_def]
  have hset : univ.filter (fun v : Fin 1 → G ↦ ∑ i : Fin 1, v i = x) = {fun _ ↦ x} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_one, mem_singleton]
    exact ⟨fun hv ↦ funext fun i ↦ by rw [Fin.eq_zero i, hv], fun h ↦ h ▸ rfl⟩
  rw [hset, sum_singleton, Fin.prod_univ_one]

/-- On indicator functions of finsets `B : Fin s → Finset G`, `tupleFunAddConvolution` coincides
with the natural-number cast of `tupleAddConvolution B x`. -/
theorem tupleFunAddConvolution_indicator {s : ℕ} (B : Fin s → Finset G) (x : G) :
    tupleFunAddConvolution (fun i y ↦ if y ∈ B i then (1 : ℝ) else 0) x =
      (tupleAddConvolution B x : ℝ) := by
  rw [tupleFunAddConvolution_def, tupleAddConvolution_def]
  have hterm : ∀ v : Fin s → G,
      (∏ i : Fin s, if v i ∈ B i then (1 : ℝ) else 0) =
        if v ∈ Fintype.piFinset B then (1 : ℝ) else 0 := fun v ↦ by
    by_cases hv : v ∈ Fintype.piFinset B
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
      exact prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Fintype.mem_piFinset.mp hv i) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
      rw [Fintype.mem_piFinset] at hv; push Not at hv
      obtain ⟨i, hi⟩ := hv
      exact prod_eq_zero (mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hi)
  simp_rw [hterm]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  congr 1; ext v; simp [and_comm]

/-- If every weight `g i` is pointwise nonnegative, then `tupleFunAddConvolution g` is
nonnegative. -/
lemma tupleFunAddConvolution_nonneg {s : ℕ} {g : Fin s → G → ℝ}
    (hg : ∀ i y, 0 ≤ g i y) (x : G) :
    0 ≤ tupleFunAddConvolution g x :=
  sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hg i _

/-- The total sum of `tupleFunAddConvolution g x` over `x : G` equals the product of the total
masses `∏ i, ∑ y, g i y`. -/
theorem sum_tupleFunAddConvolution {s : ℕ} (g : Fin s → G → ℝ) :
    ∑ x : G, tupleFunAddConvolution g x = ∏ i : Fin s, ∑ y : G, g i y := by
  simp only [tupleFunAddConvolution_def]
  have hfib := sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun v : Fin s → G ↦ ∑ i, v i) (f := fun v : Fin s → G ↦ ∏ i, g i (v i))
    (fun _ _ ↦ mem_univ _)
  have hcongr : ∑ x : G, ∑ v ∈ univ.filter (fun v : Fin s → G ↦ ∑ i, v i = x),
      ∏ i, g i (v i) = ∑ v : Fin s → G, ∏ i, g i (v i) := by
    rw [← hfib]
  rw [hcongr]
  exact (Fintype.prod_sum (fun i y ↦ g i y)).symm

end TupleFunAddConvolution

section TupleFunAddConvolutionGroup

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Inductive recurrence for `tupleFunAddConvolution`: peeling off the last weight `g (Fin.last s)`
yields `∑ y : G, tupleFunAddConvolution (Fin.init g) (x - y) * g (Fin.last s) y`. -/
theorem tupleFunAddConvolution_succ {s : ℕ} (g : Fin (s + 1) → G → ℝ) (x : G) :
    tupleFunAddConvolution g x =
      ∑ y : G, tupleFunAddConvolution (Fin.init g) (x - y) * g (Fin.last s) y := by
  simp only [tupleFunAddConvolution_def]
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun v : Fin (s + 1) → G ↦ v (Fin.last s))
    (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_mul]
  refine sum_nbij' (fun v ↦ Fin.init v) (fun w ↦ Fin.snoc w y) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [Fin.sum_univ_castSucc, hv.2] at hv
    exact eq_sub_of_add_eq hv.1
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    refine ⟨?_, Fin.snoc_last (α := fun _ ↦ G) y w⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hw, sub_add_cancel]
  · intro v hv
    simp only [mem_filter] at hv
    rw [← hv.2]
    exact Fin.snoc_init_self v
  · intro w _
    exact Fin.init_snoc (α := fun _ ↦ G) y w
  · intro v hv
    simp only [mem_filter] at hv
    rw [Fin.prod_univ_castSucc, hv.2]
    rfl

end TupleFunAddConvolutionGroup

end Finset

/-! ### Section 3: Pollard's theorem in `ZMod p` -/

namespace ZMod

open Finset

private lemma exists_mem_add_notMem {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA_ne : A.Nonempty) (hA_lt : #A < p) {d : ZMod p} (hd : d ≠ 0) :
    ∃ a ∈ A, a + d ∉ A := by
  by_contra h
  push Not at h
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hstep : ∀ k : ℕ, a₀ + (k : ZMod p) * d ∈ A := by
    intro k
    induction k with
    | zero => simpa using ha₀
    | succ k ih =>
      have : a₀ + ((k + 1 : ℕ) : ZMod p) * d = (a₀ + (k : ZMod p) * d) + d := by
        push_cast; ring
      rw [this]; exact h _ ih
  have huniv : A = univ := by
    rw [eq_univ_iff_forall]
    intro y
    let k : ℕ := ((y - a₀) * d⁻¹).val
    have hk : (k : ZMod p) = (y - a₀) * d⁻¹ := ZMod.natCast_zmod_val _
    have hy : a₀ + (k : ZMod p) * d = y := by
      calc a₀ + (k : ZMod p) * d
          = a₀ + (y - a₀) * (d⁻¹ * d) := by rw [hk, mul_assoc]
        _ = a₀ + (y - a₀) * 1 := by rw [inv_mul_cancel₀ hd]
        _ = y := by ring
    exact hy ▸ hstep k
  rw [huniv, card_univ, ZMod.card] at hA_lt
  exact lt_irrefl p hA_lt

/-- **Pollard's theorem in `ZMod p`** (capped-sum form): for prime `p`, finite subsets
`A, B : Finset (ZMod p)`, and `r ≤ min #A #B`,
`r * min p (#A + #B - r) ≤ ∑ x : ZMod p, min r (A.addConvolution B x)`. -/
theorem pollard_sum_min {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {r : ℕ}
    (hrA : r ≤ #A) (hrB : r ≤ #B) :
    r * min p (#A + #B - r) ≤ ∑ x : ZMod p, min r (A.addConvolution B x) := by
  have hmain : ∀ n : ℕ, ∀ (A B : Finset (ZMod p)) (r : ℕ),
      #B = n → r ≤ #A → r ≤ #B →
      r * min p (#A + #B - r) ≤ ∑ x : ZMod p, min r (A.addConvolution B x) := by
    intro n
    refine Nat.strong_induction_on n fun n ih A B r hBn hrA hrB ↦ ?_
    subst hBn
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    by_cases hBr : #B = r
    · have hmin : ∀ x : ZMod p, min r (A.addConvolution B x) = A.addConvolution B x := fun x ↦
        min_eq_right ((addConvolution_le_card_right).trans_eq hBr)
      simp_rw [hmin]
      rw [sum_addConvolution_eq_mul, hBr, Nat.add_sub_cancel, mul_comm #A r]
      exact Nat.mul_le_mul_left r (min_le_right p #A)
    by_cases hAp : #A = p
    · have hA_univ : A = univ := eq_univ_of_card A (by rw [ZMod.card, hAp])
      have hmin : ∀ x : ZMod p, min r (A.addConvolution B x) = r := fun x ↦ by
        rw [hA_univ, univ_addConvolution]; exact min_eq_left hrB
      simp_rw [hmin, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm p r]
      exact Nat.mul_le_mul_left r (min_le_left p _)
    have hB_gt : r < #B := lt_of_le_of_ne hrB (Ne.symm hBr)
    have hA_lt : #A < p := lt_of_le_of_ne ((card_le_univ A).trans_eq (ZMod.card p)) hAp
    have hA_ne : A.Nonempty := card_pos.mp (lt_of_lt_of_le hr_pos hrA)
    obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := one_lt_card.mp (lt_of_le_of_lt hr_pos hB_gt)
    obtain ⟨a, haA, had⟩ := exists_mem_add_notMem hA_ne hA_lt (sub_ne_zero.mpr hbne.symm)
    let e : ZMod p := a - b₁
    let A' : Finset (ZMod p) := (addDysonETransform e (A, B)).1
    let B' : Finset (ZMod p) := (addDysonETransform e (A, B)).2
    have hb₁' : b₁ ∈ B' := by
      simp only [B', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
      exact ⟨hb₁, a, haA, by simp [e]⟩
    have hb₂' : b₂ ∉ B' := by
      simp only [B', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
      rintro ⟨_, a', ha', hba⟩
      have ha'_eq : a' = a + (b₂ - b₁) := by
        have h1 : a' = b₂ + e := by rw [← hba]; abel
        rw [h1]; simp only [e]; abel
      exact had (ha'_eq ▸ ha')
    have hB'_lt : #B' < #B := card_lt_card ⟨inter_subset_left, fun hsub ↦ hb₂' (hsub hb₂)⟩
    have hcard_sum : #A' + #B' = #A + #B := addDysonETransform.card e (A, B)
    have hA_le_A' : #A ≤ #A' := card_le_card subset_union_left
    by_cases hrB' : r ≤ #B'
    · have hih := ih #B' hB'_lt A' B' r rfl (hrA.trans hA_le_A') hrB'
      rw [hcard_sum] at hih
      exact hih.trans (sum_le_sum fun x _ ↦
        min_le_min_left r (addConvolution_dysonETransform_le A B e x))
    · push Not at hrB'
      let r' : ℕ := #B'
      let A₁ : Finset (ZMod p) := A \ (e +ᵥ B)
      let B₁ : Finset (ZMod p) := B \ ((-e) +ᵥ A)
      have hA₀_card : #(A ∩ (e +ᵥ B)) = r' := by
        have hA₀_eq : A ∩ (e +ᵥ B) = e +ᵥ B' := by
          ext y
          simp only [B', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
          constructor
          · rintro ⟨hyA, b, hbB, rfl⟩; exact ⟨b, ⟨hbB, e + b, hyA, by abel⟩, rfl⟩
          · rintro ⟨b, ⟨hbB, a', ha'A, hba⟩, rfl⟩
            have : e + b = a' := by rw [← hba]; abel
            exact ⟨this ▸ ha'A, b, hbB, rfl⟩
        rw [hA₀_eq, card_vadd_finset]
      have hA₁_card : #A₁ + r' = #A := by
        rw [← hA₀_card, add_comm]; exact card_inter_add_card_sdiff A (e +ᵥ B)
      have hB₁_card : #B₁ + r' = #B := by
        rw [show r' = #(B ∩ ((-e) +ᵥ A)) from rfl, add_comm]
        exact card_inter_add_card_sdiff B ((-e) +ᵥ A)
      have hB₁_lt : #B₁ < #B := by
        have : 1 ≤ r' := card_pos.mpr ⟨b₁, hb₁'⟩
        omega
      have hih := ih #B₁ hB₁_lt A₁ B₁ (r - r') rfl (by omega) (by omega)
      have hA'_le_p : #A' ≤ p := (card_le_univ A').trans_eq (ZMod.card p)
      have hsum_eq : #A₁ + #B₁ - (r - r') = #A' - r := by omega
      rw [hsum_eq, min_eq_right (Nat.sub_le_of_le_add (hA'_le_p.trans (Nat.le_add_right p r)))]
        at hih
      have hpt : ∀ x : ZMod p,
          A'.addConvolution B' x + min (r - r') (A₁.addConvolution B₁ x) ≤
            min r (A.addConvolution B x) := fun x ↦ by
        rw [addConvolution_dysonETransform_add A B e x]
        have hle : A'.addConvolution B' x ≤ r' := addConvolution_le_card_right
        exact le_min (by omega) (Nat.add_le_add_left (min_le_right _ _) _)
      have hsum_step : #A' * r' + (r - r') * (#A' - r) ≤
          ∑ x : ZMod p, min r (A.addConvolution B x) := by
        calc #A' * r' + (r - r') * (#A' - r)
            = (∑ x : ZMod p, A'.addConvolution B' x) + (r - r') * (#A' - r) := by
              rw [sum_addConvolution_eq_mul]
          _ ≤ (∑ x : ZMod p, A'.addConvolution B' x) +
                ∑ x : ZMod p, min (r - r') (A₁.addConvolution B₁ x) := Nat.add_le_add_left hih _
          _ = ∑ x : ZMod p, (A'.addConvolution B' x + min (r - r') (A₁.addConvolution B₁ x)) := by
              rw [← sum_add_distrib]
          _ ≤ ∑ x : ZMod p, min r (A.addConvolution B x) := sum_le_sum fun x _ ↦ hpt x
      have halg : r * (#A + #B - r) = #A' * r' + (r - r') * (#A' - r) := by
        have hr_le_A' : r ≤ #A' := hrA.trans hA_le_A'
        have h1 : (#A' : ℤ) + (r' : ℤ) = (#A : ℤ) + (#B : ℤ) := by exact_mod_cast hcard_sum
        have h2 : (#A' : ℤ) - (r : ℤ) = ((#A' - r : ℕ) : ℤ) := (Nat.cast_sub hr_le_A').symm
        have h3 : (r : ℤ) - (r' : ℤ) = ((r - r' : ℕ) : ℤ) := (Nat.cast_sub hrB'.le).symm
        have h4 : (#A : ℤ) + (#B : ℤ) - (r : ℤ) = ((#A + #B - r : ℕ) : ℤ) :=
          (Nat.cast_sub (by omega)).symm
        zify; rw [← h2, ← h3, ← h4, ← h1]; ring
      calc r * min p (#A + #B - r)
          ≤ r * (#A + #B - r) := Nat.mul_le_mul_left r (min_le_right p _)
        _ = #A' * r' + (r - r') * (#A' - r) := halg
        _ ≤ ∑ x : ZMod p, min r (A.addConvolution B x) := hsum_step
  exact hmain #B A B r rfl hrA hrB

/-- **Pollard's theorem in `ZMod p`** (popular-sumset form): for prime `p`, finite subsets
`A, B : Finset (ZMod p)`, and `r ≤ min #A #B`,
`r * min p (#A + #B - r) ≤ ∑ i ∈ Finset.Icc 1 r, #(A.popularAdd B i)`. -/
theorem pollard {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {r : ℕ}
    (hrA : r ≤ #A) (hrB : r ≤ #B) :
    r * min p (#A + #B - r) ≤ ∑ i ∈ Icc 1 r, #(A.popularAdd B i) := by
  rw [sum_card_popularAdd_univ]
  exact pollard_sum_min hrA hrB

/-- **Pollard's theorem in `ZMod p`** (level-set filter form): for prime `p`, finite subsets
`A, B : Finset (ZMod p)`, and `r ≤ min #A #B`,
`r * min p (#A + #B - r) ≤ ∑ i ∈ Finset.Icc 1 r, #{x : ZMod p | i ≤ A.addConvolution B x}`. -/
theorem pollard_filter_univ {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {r : ℕ}
    (hrA : r ≤ #A) (hrB : r ≤ #B) :
    r * min p (#A + #B - r) ≤
      ∑ i ∈ Icc 1 r, #{x : ZMod p | i ≤ A.addConvolution B x} := by
  have hcongr : ∑ i ∈ Icc 1 r, #(A.popularAdd B i) =
      ∑ i ∈ Icc 1 r, #{x : ZMod p | i ≤ A.addConvolution B x} :=
    sum_congr rfl fun i hi ↦ by rw [popularAdd_eq_filter_univ A B (mem_Icc.mp hi).1]
  rw [← hcongr]
  exact pollard hrA hrB

/-! ### Section 4: Functional Pollard inequalities in `ZMod p` -/

private lemma concave_min_convex_comb {r θ u v : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * min r u + θ * min r v ≤ min r ((1 - θ) * u + θ * v) := by
  refine le_min ?_ ?_
  · have h1 : (1 - θ) * min r u ≤ (1 - θ) * r :=
      mul_le_mul_of_nonneg_left (min_le_left r u) (sub_nonneg.mpr hθ1)
    have h2 : θ * min r v ≤ θ * r := mul_le_mul_of_nonneg_left (min_le_left r v) hθ0
    linarith
  · have h1 : (1 - θ) * min r u ≤ (1 - θ) * u :=
      mul_le_mul_of_nonneg_left (min_le_right r u) (sub_nonneg.mpr hθ1)
    have h2 : θ * min r v ≤ θ * v := mul_le_mul_of_nonneg_left (min_le_right r v) hθ0
    linarith

private lemma sum_indicator_sub_eq_addConvolution {p : ℕ}
    (A B : Finset (ZMod p)) (x : ZMod p) :
    (∑ b ∈ B, if x - b ∈ A then (1 : ℝ) else 0) = (A.addConvolution B x : ℝ) := by
  rw [sum_boole, ← card_add_eq]
  congr 1
  exact card_nbij' (fun b ↦ (x - b, b)) (fun ab ↦ ab.2)
    (fun b hb ↦ by
      rw [mem_coe, mem_filter] at hb
      rw [mem_coe, mem_filter, mem_product]
      exact ⟨⟨hb.2, hb.1⟩, sub_add_cancel x b⟩)
    (fun ab hab ↦ by
      rw [mem_coe, mem_filter, mem_product] at hab
      rw [mem_coe, mem_filter]
      have h1 : x - ab.2 = ab.1 := sub_eq_of_eq_add hab.2.symm
      exact ⟨hab.1.2, h1 ▸ hab.1.1⟩)
    (fun _ _ ↦ rfl)
    (fun ab hab ↦ by
      rw [mem_coe, mem_filter] at hab
      ext
      · exact sub_eq_of_eq_add hab.2.symm
      · rfl)

private lemma sum_indicator_mem_sub {p : ℕ}
    (A B : Finset (ZMod p)) (x : ZMod p) :
    (∑ y ∈ A, if x - y ∈ B then (1 : ℝ) else 0) = (A.addConvolution B x : ℝ) := by
  have hcomm : ∑ y ∈ A, (if x - y ∈ B then (1 : ℝ) else 0) =
      ∑ b ∈ B, if x - b ∈ A then (1 : ℝ) else 0 := by
    have h1 : ∀ y, (if x - y ∈ B then (1 : ℝ) else 0) =
        ∑ b ∈ B, if x - y = b then (1 : ℝ) else 0 := fun y ↦ by simp [eq_comm]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    have hxy : ∀ y : ZMod p, (x - y = b ↔ y = x - b) := fun y ↦
      ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
    simp_rw [hxy, sum_ite_eq']
  rw [hcomm, sum_indicator_sub_eq_addConvolution]

private lemma sum_indicator_univ {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    (∑ x : ZMod p, if x ∈ A then (1 : ℝ) else 0) = (#A : ℝ) := by
  simp

private noncomputable def fracSet {p : ℕ} [NeZero p] (g : ZMod p → ℝ) : Finset (ZMod p) := by
  classical
  exact univ.filter fun x ↦ 0 < g x ∧ g x < 1

private lemma indicator_of_fracSet_empty {p : ℕ} [NeZero p] {g : ZMod p → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hm : #(fracSet g) = 0) :
    ∃ A : Finset (ZMod p), (∀ x, g x = if x ∈ A then (1 : ℝ) else 0) := by
  classical
  refine ⟨univ.filter fun x ↦ g x = 1, fun x ↦ ?_⟩
  have hnot : x ∉ fracSet g := by rw [card_eq_zero.mp hm]; exact notMem_empty x
  simp only [fracSet, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hnot
  by_cases h1 : g x = 1
  · simp [h1]
  · have h0 : g x = 0 := by
      rcases hnot with hle | hge
      · linarith [hg0 x]
      · exact absurd (le_antisymm (hg1 x) hge) h1
    simp [h0]

private lemma comb_of_fracSet_singleton {p : ℕ} [NeZero p] {g : ZMod p → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hm : #(fracSet g) = 1) :
    ∃ (x₀ : ZMod p) (A A' : Finset (ZMod p)),
      0 < g x₀ ∧ g x₀ < 1 ∧ x₀ ∉ A ∧ A' = insert x₀ A ∧ #A' = #A + 1 ∧
      ∀ x, g x = (1 - g x₀) * (if x ∈ A then (1 : ℝ) else 0) +
        g x₀ * (if x ∈ A' then (1 : ℝ) else 0) := by
  classical
  obtain ⟨x₀, hx₀⟩ := card_eq_one.mp hm
  have hx₀_mem : x₀ ∈ fracSet g := by rw [hx₀]; exact mem_singleton_self x₀
  have hx₀_bounds : 0 < g x₀ ∧ g x₀ < 1 := (mem_filter.mp hx₀_mem).2
  let A : Finset (ZMod p) := univ.filter fun x ↦ g x = 1
  have hx₀_notA : x₀ ∉ A := by
    simp only [A, mem_filter, mem_univ, true_and]; linarith [hx₀_bounds.2]
  let A' : Finset (ZMod p) := insert x₀ A
  refine ⟨x₀, A, A', hx₀_bounds.1, hx₀_bounds.2, hx₀_notA, rfl,
    card_insert_of_notMem hx₀_notA, fun x ↦ ?_⟩
  by_cases hxx₀ : x = x₀
  · subst hxx₀; simp [A', hx₀_notA]
  · have hnot : x ∉ fracSet g := by rw [hx₀, mem_singleton]; exact hxx₀
    simp only [fracSet, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hnot
    by_cases h1 : g x = 1
    · have hxA : x ∈ A := mem_filter.mpr ⟨mem_univ x, h1⟩
      simp only [hxA, mem_insert_of_mem hxA, ↓reduceIte, h1, A']; ring
    · have hx0 : g x = 0 := by
        rcases hnot with hle | hge
        · linarith [hg0 x]
        · exact absurd (le_antisymm (hg1 x) hge) h1
      have hxA : x ∉ A := by simp [A, h1]
      have hxA' : x ∉ A' := by simp [A', hxx₀, hxA]
      simp [hxA, hxA', hx0]

private lemma sum_two_point_split_eq {p : ℕ} [NeZero p] (h g : ZMod p → ℝ)
    {u v : ZMod p} (huv : u ≠ v) (t : ℝ)
    (hh : h = fun x ↦ if x = u then g u + t else if x = v then g v - t else g x) :
    ∑ x : ZMod p, h x = ∑ x : ZMod p, g x := by
  subst hh
  have hdiff : ∑ x : ZMod p,
      ((if x = u then g u + t else if x = v then g v - t else g x) - g x) = 0 := by
    have hsupp : ∀ x : ZMod p, x ∉ ({u, v} : Finset (ZMod p)) →
        (if x = u then g u + t else if x = v then g v - t else g x) - g x = 0 := fun x hx ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hx; simp [hx.1, hx.2]
    rw [← sum_subset (subset_univ {u, v}) (fun x _ hx ↦ hsupp x hx), sum_pair huv]
    simp only [↓reduceIte, huv.symm]; ring
  linarith [sum_sub_distrib (s := univ)
    (fun x ↦ if x = u then g u + t else if x = v then g v - t else g x) g]

private lemma two_point_convex_comb {p : ℕ} (g : ZMod p → ℝ) (u v : ZMod p) (t₁ t₂ : ℝ)
    (hsum_pos : 0 < t₁ + t₂) :
    let θ := t₁ / (t₁ + t₂)
    ∀ x : ZMod p,
      g x = (1 - θ) * (if x = u then g u + t₁ else if x = v then g v - t₁ else g x) +
        θ * (if x = u then g u - t₂ else if x = v then g v + t₂ else g x) := by
  intro θ x
  have h1θ : 1 - θ = t₂ / (t₁ + t₂) := by dsimp [θ]; field_simp [hsum_pos.ne']; ring
  rw [h1θ]; dsimp [θ]
  by_cases hxu : x = u
  · subst hxu; simp only [↓reduceIte]; field_simp [hsum_pos.ne']; ring
  · by_cases hxv : x = v
    · subst hxv; simp only [hxu, ↓reduceIte]; field_simp [hsum_pos.ne']; ring
    · simp only [hxu, hxv, ↓reduceIte]; field_simp [hsum_pos.ne']; ring

private lemma fracSet_lt_of_two_point_split {p : ℕ} [NeZero p] (g : ZMod p → ℝ) (u v : ZMod p)
    (huv : u ≠ v) (hu0 : 0 < g u) (hu1 : g u < 1) (hv0 : 0 < g v) (hv1 : g v < 1) :
    let t₁ := min (1 - g u) (g v)
    let t₂ := min (g u) (1 - g v)
    #(fracSet fun x ↦ if x = u then g u + t₁ else if x = v then g v - t₁ else g x) <
        #(fracSet g) ∧
      #(fracSet fun x ↦ if x = u then g u - t₂ else if x = v then g v + t₂ else g x) <
        #(fracSet g) := by
  classical
  intro t₁ t₂
  have hu : u ∈ fracSet g := mem_filter.mpr ⟨mem_univ u, hu0, hu1⟩
  have hv : v ∈ fracSet g := mem_filter.mpr ⟨mem_univ v, hv0, hv1⟩
  constructor <;> refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · by_cases hxu : x = u
    · exact hxu ▸ hu
    · by_cases hxv : x = v
      · exact hxv ▸ hv
      · simpa [fracSet, hxu, hxv] using hx
  · rcases min_cases (1 - g u) (g v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hu₁ := hsub hu
      simp only [fracSet, mem_filter, mem_univ, true_and, ↓reduceIte, t₁, hmin] at hu₁
      linarith [hu₁.2]
    · have hv₁ := hsub hv
      simp only [fracSet, mem_filter, mem_univ, true_and, huv.symm, ↓reduceIte, t₁, hmin] at hv₁
      linarith [hv₁.1]
  · by_cases hxu : x = u
    · exact hxu ▸ hu
    · by_cases hxv : x = v
      · exact hxv ▸ hv
      · simpa [fracSet, hxu, hxv] using hx
  · rcases min_cases (g u) (1 - g v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hu₂ := hsub hu
      simp only [fracSet, mem_filter, mem_univ, true_and, ↓reduceIte, t₂, hmin] at hu₂
      linarith [hu₂.1]
    · have hv₂ := hsub hv
      simp only [fracSet, mem_filter, mem_univ, true_and, huv.symm, ↓reduceIte, t₂, hmin] at hv₂
      linarith [hv₂.2]

private lemma two_point_split_bounds {p : ℕ} (g : ZMod p → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {u v : ZMod p} (hu0 : 0 < g u) (hu1 : g u < 1) (hv0 : 0 < g v) (hv1 : g v < 1) :
    let t₁ := min (1 - g u) (g v)
    let t₂ := min (g u) (1 - g v)
    (0 < t₁ ∧ 0 < t₂) ∧
      (∀ x, 0 ≤ if x = u then g u + t₁ else if x = v then g v - t₁ else g x) ∧
      (∀ x, (if x = u then g u + t₁ else if x = v then g v - t₁ else g x) ≤ 1) ∧
      (∀ x, 0 ≤ if x = u then g u - t₂ else if x = v then g v + t₂ else g x) ∧
      (∀ x, (if x = u then g u - t₂ else if x = v then g v + t₂ else g x) ≤ 1) := by
  intro t₁ t₂
  refine ⟨⟨lt_min (by linarith) hv0, lt_min hu0 (by linarith)⟩, ?_, ?_, ?_, ?_⟩
  · intro x; split_ifs
    · have : 0 ≤ t₁ := le_min (sub_nonneg.mpr hu1.le) hv0.le; linarith
    · linarith [min_le_right (1 - g u) (g v)]
    · exact hg0 x
  · intro x; split_ifs
    · linarith [min_le_left (1 - g u) (g v)]
    · have : 0 ≤ t₁ := le_min (sub_nonneg.mpr hu1.le) hv0.le; linarith
    · exact hg1 x
  · intro x; split_ifs
    · linarith [min_le_left (g u) (1 - g v)]
    · have : 0 ≤ t₂ := le_min hu0.le (sub_nonneg.mpr hv1.le); linarith
    · exact hg0 x
  · intro x; split_ifs
    · have : 0 ≤ t₂ := le_min hu0.le (sub_nonneg.mpr hv1.le); linarith
    · linarith [min_le_right (g u) (1 - g v)]
    · exact hg1 x

/-- Shared two-point convex-splitting induction for convolution inequalities capped at `r`. -/
private lemma pollard_concave_induction {p : ℕ} [NeZero p]
    (k : ZMod p → ℝ) {r : ℝ} (L : ℝ → ℝ)
    (h0 : ∀ (A : Finset (ZMod p)), r ≤ (#A : ℝ) →
      L (#A : ℝ) ≤ ∑ x : ZMod p, min r (∑ y ∈ A, k (x - y)))
    (h1 : ∀ (x₀ : ZMod p) (A A' : Finset (ZMod p)) (θ : ℝ),
      0 < θ → θ < 1 → x₀ ∉ A → A' = insert x₀ A → r ≤ (#A : ℝ) + θ →
      L ((#A : ℝ) + θ) ≤
        ∑ x : ZMod p, min r ((1 - θ) * (∑ y ∈ A, k (x - y)) + θ * (∑ y ∈ A', k (x - y))))
    {g : ZMod p → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hrg : r ≤ ∑ x : ZMod p, g x) :
    L (∑ x : ZMod p, g x) ≤ ∑ x : ZMod p, min r (∑ y : ZMod p, k (x - y) * g y) := by
  have hmain : ∀ m : ℕ, ∀ h : ZMod p → ℝ,
      #(fracSet h) = m → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ 1) →
      r ≤ ∑ x : ZMod p, h x →
      L (∑ x : ZMod p, h x) ≤ ∑ x : ZMod p, min r (∑ y : ZMod p, k (x - y) * h y) := by
    intro m
    refine Nat.strong_induction_on m fun m ih h hm hh0 hh1 hrh ↦ ?_
    rcases m with _ | m'
    · obtain ⟨A, hA⟩ := indicator_of_fracSet_empty hh0 hh1 hm
      have hsum_h : ∑ x : ZMod p, h x = (#A : ℝ) := by simp_rw [hA]; exact sum_indicator_univ A
      have hconv : ∀ x : ZMod p, (∑ y : ZMod p, k (x - y) * h y) = ∑ y ∈ A, k (x - y) := fun x ↦ by
        simp_rw [hA, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      simp_rw [hconv, hsum_h]; exact h0 A (hsum_h ▸ hrh)
    · rcases m' with _ | m''
      · obtain ⟨x₀, A, A', hx₀0, hx₀1, hx₀A, hA'eq, hA'_card, hh_comb⟩ :=
          comb_of_fracSet_singleton hh0 hh1 hm
        set θ : ℝ := h x₀
        have hsum_h : ∑ x : ZMod p, h x = (#A : ℝ) + θ := by
          simp_rw [hh_comb, sum_add_distrib, ← mul_sum, sum_indicator_univ, hA'_card]
          push_cast; ring
        have hconv : ∀ x : ZMod p, (∑ y : ZMod p, k (x - y) * h y) =
            (1 - θ) * (∑ y ∈ A, k (x - y)) + θ * (∑ y ∈ A', k (x - y)) := fun x ↦ by
          have hterm : ∀ y : ZMod p, k (x - y) * h y =
              (1 - θ) * (if y ∈ A then k (x - y) else 0) +
                θ * (if y ∈ A' then k (x - y) else 0) := fun y ↦ by
            rw [hh_comb y]; split_ifs <;> ring
          simp_rw [hterm, sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter]
        simp_rw [hconv, hsum_h]; exact h1 x₀ A A' θ hx₀0 hx₀1 hx₀A hA'eq (hsum_h ▸ hrh)
      · classical
        obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < #(fracSet h))
        have hu' : 0 < h u ∧ h u < 1 := (mem_filter.mp hu).2
        have hv' : 0 < h v ∧ h v < 1 := (mem_filter.mp hv).2
        set t₁ := min (1 - h u) (h v); set t₂ := min (h u) (1 - h v)
        obtain ⟨⟨ht₁, ht₂⟩, hh₁0, hh₁1, hh₂0, hh₂1⟩ :=
          two_point_split_bounds h hh0 hh1 hu'.1 hu'.2 hv'.1 hv'.2
        let h₁ : ZMod p → ℝ := fun x ↦ if x = u then h u + t₁ else if x = v then h v - t₁ else h x
        let h₂ : ZMod p → ℝ := fun x ↦ if x = u then h u - t₂ else if x = v then h v + t₂ else h x
        have hsum₁ : ∑ x : ZMod p, h₁ x = ∑ x : ZMod p, h x :=
          sum_two_point_split_eq h₁ h huv t₁ rfl
        have hsum₂ : ∑ x : ZMod p, h₂ x = ∑ x : ZMod p, h x :=
          sum_two_point_split_eq h₂ h huv (-t₂) (by ext x; simp [h₂, sub_eq_add_neg])
        have hfrac := fracSet_lt_of_two_point_split h u v huv hu'.1 hu'.2 hv'.1 hv'.2
        rw [hm] at hfrac
        have hih₁ := ih #(fracSet h₁) hfrac.1 h₁ rfl hh₁0 hh₁1 (hsum₁.symm ▸ hrh)
        have hih₂ := ih #(fracSet h₂) hfrac.2 h₂ rfl hh₂0 hh₂1 (hsum₂.symm ▸ hrh)
        rw [hsum₁] at hih₁; rw [hsum₂] at hih₂
        set θ := t₁ / (t₁ + t₂)
        have hsum_pos : 0 < t₁ + t₂ := by linarith
        have hθ0 : 0 ≤ θ := by positivity
        have hθ1 : θ ≤ 1 := by rw [div_le_one hsum_pos]; linarith
        have hcomb := two_point_convex_comb h u v t₁ t₂ hsum_pos
        have hconv : ∀ x : ZMod p, ∑ y : ZMod p, k (x - y) * h y =
            (1 - θ) * (∑ y : ZMod p, k (x - y) * h₁ y) +
              θ * (∑ y : ZMod p, k (x - y) * h₂ y) := fun x ↦ by
          have hterm : ∀ y : ZMod p, k (x - y) * h y =
              (1 - θ) * (k (x - y) * h₁ y) + θ * (k (x - y) * h₂ y) := fun y ↦ by
            rw [hcomb y]; ring
          simp_rw [hterm, sum_add_distrib, ← mul_sum]
        calc L (∑ x : ZMod p, h x)
            = (1 - θ) * L (∑ x : ZMod p, h x) + θ * L (∑ x : ZMod p, h x) := by ring
          _ ≤ (1 - θ) * (∑ x : ZMod p, min r (∑ y : ZMod p, k (x - y) * h₁ y)) +
              θ * (∑ x : ZMod p, min r (∑ y : ZMod p, k (x - y) * h₂ y)) := by
              have := sub_nonneg.mpr hθ1; gcongr
          _ = ∑ x : ZMod p, ((1 - θ) * min r (∑ y : ZMod p, k (x - y) * h₁ y) +
                θ * min r (∑ y : ZMod p, k (x - y) * h₂ y)) := by
              rw [mul_sum, mul_sum, ← sum_add_distrib]
          _ ≤ ∑ x : ZMod p, min r (∑ y : ZMod p, k (x - y) * h y) :=
              sum_le_sum fun x _ ↦ by rw [hconv x]; exact concave_min_convex_comb hθ0 hθ1
  exact hmain #(fracSet g) g rfl hg0 hg1 hrg

/-- **Functional Pollard inequality** for a `[0, 1]`-valued function `f : ZMod p → ℝ` convolved
with a finite subset `B : Finset (ZMod p)`. -/
theorem pollard_fun_finset {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {B : Finset (ZMod p)} {r : ℕ}
    (hrf : (r : ℝ) ≤ ∑ x : ZMod p, f x) (hrB : r ≤ #B) :
    (r : ℝ) * min (p : ℝ) ((∑ x : ZMod p, f x) + (#B : ℝ) - (r : ℝ)) ≤
      ∑ x : ZMod p, min (r : ℝ) (∑ b ∈ B, f (x - b)) := by
  let k : ZMod p → ℝ := fun z ↦ if z ∈ B then 1 else 0
  have hconv_k : ∀ x : ZMod p, ∑ b ∈ B, f (x - b) = ∑ y : ZMod p, k (x - y) * f y := fun x ↦ by
    have hbij : ∑ y : ZMod p, k (x - y) * f y = ∑ b : ZMod p, k b * f (x - b) :=
      Fintype.sum_equiv (Equiv.subLeft x) _ _ fun b ↦ by simp [Equiv.subLeft]
    rw [hbij]; simp only [k, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  simp_rw [hconv_k]
  refine pollard_concave_induction k (fun S ↦ (r : ℝ) * min (p : ℝ) (S + (#B : ℝ) - (r : ℝ)))
    ?_ ?_ hf0 hf1 hrf
  · intro A hrA'
    have hrA : r ≤ #A := by exact_mod_cast hrA'
    have hsum_k : ∀ x : ZMod p, (∑ y ∈ A, k (x - y)) = (A.addConvolution B x : ℝ) := fun x ↦
      sum_indicator_mem_sub A B x
    simp_rw [hsum_k]
    have hpoll : (r * min p (#A + #B - r) : ℝ) ≤
        ∑ x : ZMod p, (min r (A.addConvolution B x) : ℝ) := by
      exact_mod_cast pollard_sum_min hrA hrB
    have hsub : ((#A + #B - r : ℕ) : ℝ) = (#A : ℝ) + (#B : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    simpa only [Nat.cast_mul, Nat.cast_min, hsub] using hpoll
  · intro x₀ A A' θ hθ0 hθ1 hx₀A hA'eq hsum_ge
    have hrA : r ≤ #A := by
      have : (r : ℝ) < (#A : ℝ) + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hA'_card : #A' = #A + 1 := by rw [hA'eq, card_insert_of_notMem hx₀A]
    have hrA' : r ≤ #A' := by omega
    have hsum_k : ∀ (S : Finset (ZMod p)) (x : ZMod p),
        (∑ y ∈ S, k (x - y)) = (S.addConvolution B x : ℝ) := fun S x ↦
      sum_indicator_mem_sub S B x
    simp_rw [hsum_k]
    have hpollA : (r : ℝ) * min (p : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ)) ≤
        ∑ x : ZMod p, min (r : ℝ) (A.addConvolution B x : ℝ) := by
      have h1 : (r * min p (#A + #B - r) : ℝ) ≤
          ∑ x : ZMod p, (min r (A.addConvolution B x) : ℝ) := by
        exact_mod_cast pollard_sum_min hrA hrB
      have hsub : ((#A + #B - r : ℕ) : ℝ) = (#A : ℝ) + (#B : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      simpa only [Nat.cast_mul, Nat.cast_min, hsub] using h1
    have hpollA' : (r : ℝ) * min (p : ℝ) ((#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ)) ≤
        ∑ x : ZMod p, min (r : ℝ) (A'.addConvolution B x : ℝ) := by
      have h1 : (r * min p (#A' + #B - r) : ℝ) ≤
          ∑ x : ZMod p, (min r (A'.addConvolution B x) : ℝ) := by
        exact_mod_cast pollard_sum_min hrA' hrB
      have hsub : ((#A' + #B - r : ℕ) : ℝ) = (#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ) := by
        rw [hA'_card, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one]
      simpa only [Nat.cast_mul, Nat.cast_min, hsub] using h1
    have hmin_exact : min (p : ℝ) ((#A : ℝ) + θ + (#B : ℝ) - (r : ℝ)) =
        (1 - θ) * min (p : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ)) +
          θ * min (p : ℝ) ((#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ)) := by
      by_cases hlt : #A + #B - r < p
      · have hle1 : (#A : ℝ) + (#B : ℝ) - (r : ℝ) ≤ (p : ℝ) := by
          have : ((#A + #B - r : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt.le
          rwa [Nat.cast_sub (by omega), Nat.cast_add] at this
        have hle2 : (#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ) ≤ (p : ℝ) := by
          have : ((#A + #B - r + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this; linarith
        rw [min_eq_right (by linarith), min_eq_right hle1, min_eq_right hle2]; ring
      · push Not at hlt
        have hge1 : (p : ℝ) ≤ (#A : ℝ) + (#B : ℝ) - (r : ℝ) := by
          have : (p : ℝ) ≤ ((#A + #B - r : ℕ) : ℝ) := by exact_mod_cast hlt
          rwa [Nat.cast_sub (by omega), Nat.cast_add] at this
        rw [min_eq_left (by linarith), min_eq_left hge1, min_eq_left (by linarith)]; ring
    rw [hmin_exact]
    calc (r : ℝ) * ((1 - θ) * min (p : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ)) +
          θ * min (p : ℝ) ((#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ)))
        = (1 - θ) * ((r : ℝ) * min (p : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ))) +
          θ * ((r : ℝ) * min (p : ℝ) ((#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ))) := by ring
      _ ≤ (1 - θ) * (∑ x : ZMod p, min (r : ℝ) (A.addConvolution B x : ℝ)) +
          θ * (∑ x : ZMod p, min (r : ℝ) (A'.addConvolution B x : ℝ)) := by
          have := sub_nonneg.mpr hθ1.le; gcongr
      _ = ∑ x : ZMod p, ((1 - θ) * min (r : ℝ) (A.addConvolution B x : ℝ) +
            θ * min (r : ℝ) (A'.addConvolution B x : ℝ)) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
      _ ≤ ∑ x : ZMod p, min (r : ℝ) ((1 - θ) * (A.addConvolution B x : ℝ) +
            θ * (A'.addConvolution B x : ℝ)) :=
          sum_le_sum fun x _ ↦ concave_min_convex_comb hθ0.le hθ1.le

/-- **Two-function Pollard inequality in `ZMod p`**. -/
theorem pollard_fun_fun {p : ℕ} [Fact p.Prime] {f g : ZMod p → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {r : ℕ} (hrf : (r : ℝ) ≤ ∑ x : ZMod p, f x) (hrg : (r : ℝ) ≤ ∑ x : ZMod p, g x) :
    (r : ℝ) * min (p : ℝ) ((∑ x : ZMod p, f x) + (∑ x : ZMod p, g x) - (r : ℝ) - 1) ≤
      ∑ x : ZMod p, min (r : ℝ) (∑ y : ZMod p, f (x - y) * g y) := by
  refine pollard_concave_induction f
    (fun S ↦ (r : ℝ) * min (p : ℝ) ((∑ x : ZMod p, f x) + S - (r : ℝ) - 1))
    ?_ ?_ hg0 hg1 hrg
  · intro B hrB'
    have hrB : r ≤ #B := by exact_mod_cast hrB'
    refine le_trans ?_ (pollard_fun_finset hf0 hf1 hrf hrB)
    exact mul_le_mul_of_nonneg_left (min_le_min_left _ (by linarith)) (Nat.cast_nonneg r)
  · intro y₀ B B' θ hθ0 hθ1 hy₀B hB'eq hsum_ge
    have hB'_card : #B' = #B + 1 := by rw [hB'eq, card_insert_of_notMem hy₀B]
    have hrB : r ≤ #B := by
      have : (r : ℝ) < (#B : ℝ) + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hpollB := pollard_fun_finset hf0 hf1 hrf hrB
    have hpollB' := pollard_fun_finset hf0 hf1 hrf (by omega : r ≤ #B')
    set a : ℝ := (∑ x : ZMod p, f x) + (#B : ℝ) - (r : ℝ)
    have hB'_eq : (∑ x : ZMod p, f x) + (#B' : ℝ) - (r : ℝ) = a + 1 := by
      rw [hB'_card]; push_cast; dsimp [a]; ring
    rw [hB'_eq] at hpollB'
    have hmin_le : min (p : ℝ) (a + θ - 1) ≤
        (1 - θ) * min (p : ℝ) a + θ * min (p : ℝ) (a + 1) := by
      by_cases hpa : (p : ℝ) ≤ a
      · rw [min_eq_left hpa, min_eq_left (by linarith : (p : ℝ) ≤ a + 1)]
        have : (1 - θ) * (p : ℝ) + θ * (p : ℝ) = (p : ℝ) := by ring
        rw [this]; exact min_le_left _ _
      · push Not at hpa
        rw [min_eq_right hpa.le]
        have h2 : a ≤ min (p : ℝ) (a + 1) := le_min hpa.le (by linarith)
        have h3 : a ≤ (1 - θ) * a + θ * min (p : ℝ) (a + 1) := by nlinarith
        exact (min_le_right _ _).trans (by linarith)
    have hsum_eq : (∑ x : ZMod p, f x) + ((#B : ℝ) + θ) - (r : ℝ) - 1 = a + θ - 1 := by
      dsimp [a]; ring
    rw [hsum_eq]
    calc (r : ℝ) * min (p : ℝ) (a + θ - 1)
        ≤ (r : ℝ) * ((1 - θ) * min (p : ℝ) a + θ * min (p : ℝ) (a + 1)) := by gcongr
      _ = (1 - θ) * ((r : ℝ) * min (p : ℝ) a) + θ * ((r : ℝ) * min (p : ℝ) (a + 1)) := by ring
      _ ≤ (1 - θ) * (∑ x : ZMod p, min (r : ℝ) (∑ b ∈ B, f (x - b))) +
          θ * (∑ x : ZMod p, min (r : ℝ) (∑ b ∈ B', f (x - b))) := by
          have := sub_nonneg.mpr hθ1.le; gcongr
      _ = ∑ x : ZMod p, ((1 - θ) * min (r : ℝ) (∑ b ∈ B, f (x - b)) +
            θ * min (r : ℝ) (∑ b ∈ B', f (x - b))) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
      _ ≤ ∑ x : ZMod p,
            min (r : ℝ) ((1 - θ) * (∑ b ∈ B, f (x - b)) + θ * (∑ b ∈ B', f (x - b))) :=
          sum_le_sum fun x _ ↦ concave_min_convex_comb hθ0.le hθ1.le

/-! ### Section 5: Iterated `s`-fold Pollard and Salmensuu modular dense convolution -/

/-- **Iterated `s`-fold Pollard theorem in `ZMod p`**. -/
theorem pollard_tuple {p : ℕ} [Fact p.Prime] :
    ∀ {s : ℕ} (_hs : 1 ≤ s) (B : Fin s → Finset (ZMod p)) {r : ℕ} (_hr : ∀ i, r ≤ #(B i)),
      r ^ (s - 1) * min p ((∑ i : Fin s, #(B i)) - (s - 1) * r) ≤
        ∑ x : ZMod p, min (r ^ (s - 1)) (tupleAddConvolution B x) := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    intro B r hr
    rcases k with _ | k'
    · simp only [Nat.add_sub_cancel, pow_zero, one_mul, zero_mul, Nat.sub_zero]
      have hcard : ∀ x : ZMod p, min 1 (tupleAddConvolution B x) = if x ∈ B 0 then 1 else 0 := by
        intro x; rw [tupleAddConvolution_one]; split_ifs <;> simp
      simp_rw [hcard, sum_boole, Nat.cast_id]
      have hfilt : (univ.filter fun x ↦ x ∈ B 0) = B 0 := by ext x; simp
      rw [hfilt, Fin.sum_univ_one]; exact min_le_right p #(B 0)
    · rcases eq_or_ne r 0 with rfl | hr0
      · simp
      have hr_pow_pos : (0 : ℝ) < (r : ℝ) ^ k' := by positivity
      have hih := ih (by omega) (Fin.init B) (fun i ↦ hr i.castSucc)
      simp only [Nat.add_sub_cancel] at hih ⊢
      let f : ZMod p → ℝ := fun x ↦
        (min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℝ) / ((r : ℝ) ^ k')
      have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by dsimp [f]; positivity
      have hf1 : ∀ x, f x ≤ 1 := fun x ↦ by
        dsimp [f]; rw [div_le_one hr_pow_pos]
        exact_mod_cast min_le_left (r ^ k') (tupleAddConvolution (Fin.init B) x)
      have hsum_f : min (p : ℝ) (((∑ i : Fin (k' + 1), #(Fin.init B i)) - k' * r : ℕ) : ℝ) ≤
            ∑ x : ZMod p, f x := by
        have hih' : ((r : ℝ) ^ k') *
            min (p : ℝ) (((∑ i : Fin (k' + 1), #(Fin.init B i)) - k' * r : ℕ) : ℝ) ≤
            ∑ x : ZMod p, (min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_min, Nat.cast_sum] using
            (Nat.cast_le (α := ℝ)).mpr hih
        have hsum_div : ∑ x : ZMod p, f x =
            (∑ x : ZMod p, (min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℝ)) /
              ((r : ℝ) ^ k') := by dsimp [f]; rw [sum_div]
        rw [hsum_div, le_div_iff₀ hr_pow_pos, mul_comm]; exact hih'
      have hsum_init_ge : (k' + 1) * r ≤ ∑ i : Fin (k' + 1), #(Fin.init B i) :=
        calc (k' + 1) * r = ∑ _i : Fin (k' + 1), r := by simp
          _ ≤ ∑ i : Fin (k' + 1), #(Fin.init B i) := sum_le_sum fun i _ ↦ hr i.castSucc
      have hr_le_p : r ≤ p := (hr 0).trans ((card_le_univ (B 0)).trans_eq (ZMod.card p))
      have hrf : (r : ℝ) ≤ ∑ x : ZMod p, f x := by
        refine le_trans (le_min (by exact_mod_cast hr_le_p) ?_) hsum_f
        have hmul : k' * r + r = (k' + 1) * r := by ring
        exact_mod_cast (by omega : r ≤ (∑ i : Fin (k' + 1), #(Fin.init B i)) - k' * r)
      have hpoll := pollard_fun_finset hf0 hf1 hrf (hr (Fin.last (k' + 1)))
      have hstep_pt : ∀ x : ZMod p,
          (r : ℝ) ^ k' * min (r : ℝ) (∑ b ∈ B (Fin.last (k' + 1)), f (x - b)) ≤
            min ((r : ℝ) ^ (k' + 1)) (tupleAddConvolution B x : ℝ) := fun x ↦ by
        rw [mul_min_of_nonneg _ _ hr_pow_pos.le,
          show (r : ℝ) ^ k' * (r : ℝ) = (r : ℝ) ^ (k' + 1) by rw [pow_succ]]
        refine min_le_min_left _ ?_
        rw [mul_sum, tupleAddConvolution_succ, Nat.cast_sum]
        refine sum_le_sum fun b _ ↦ ?_
        dsimp [f]; rw [mul_div_cancel₀ _ hr_pow_pos.ne']
        exact_mod_cast min_le_right (r ^ k') (tupleAddConvolution (Fin.init B) (x - b))
      have hsum_total : ∑ i : Fin (k' + 2), #(B i) =
          (∑ i : Fin (k' + 1), #(Fin.init B i)) + #(B (Fin.last (k' + 1))) := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hkr_le_init : k' * r ≤ ∑ i : Fin (k' + 1), #(Fin.init B i) :=
        le_trans (Nat.mul_le_mul_right r (Nat.le_succ k')) hsum_init_ge
      have hlast : r ≤ #(B (Fin.last (k' + 1))) := hr (Fin.last (k' + 1))
      have hkr_le_total : (k' + 1) * r ≤ ∑ i : Fin (k' + 2), #(B i) := by
        rw [hsum_total]
        have hmul : (k' + 1) * r = k' * r + r := by ring
        omega
      have hsub_cast :
          (((∑ i : Fin (k' + 2), #(B i)) - (k' + 1) * r : ℕ) : ℝ) =
            (((∑ i : Fin (k' + 1), #(Fin.init B i)) - k' * r : ℕ) : ℝ) +
              (#(B (Fin.last (k' + 1))) : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub hkr_le_total, hsum_total, Nat.cast_sub hkr_le_init, Nat.cast_add]
        push_cast; ring
      have hmin_collapse :
          min (p : ℝ) ((((∑ i : Fin (k' + 2), #(B i)) - (k' + 1) * r : ℕ) : ℝ)) ≤
            min (p : ℝ) ((∑ x : ZMod p, f x) + (#(B (Fin.last (k' + 1))) : ℝ) - (r : ℝ)) := by
        refine le_min (min_le_left _ _) ?_
        have h1 : min (p : ℝ) (((∑ i : Fin (k' + 1), #(Fin.init B i)) - k' * r : ℕ) : ℝ) +
            (#(B (Fin.last (k' + 1))) : ℝ) - (r : ℝ) ≤
            (∑ x : ZMod p, f x) + (#(B (Fin.last (k' + 1))) : ℝ) - (r : ℝ) := by linarith
        refine le_trans ?_ h1
        have hlast_r : (r : ℝ) ≤ (#(B (Fin.last (k' + 1))) : ℝ) := by exact_mod_cast hlast
        rcases le_total (p : ℝ) (((∑ i : Fin (k' + 1), #(Fin.init B i)) - k' * r : ℕ) : ℝ) with
          hle | hle
        · rw [min_eq_left hle]; exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right hle, ← hsub_cast]; exact min_le_right _ _
      have hfinal :
          ((r ^ (k' + 1) * min p ((∑ i : Fin (k' + 2), #(B i)) - (k' + 1) * r) : ℕ) : ℝ) ≤
          ((∑ x : ZMod p, min (r ^ (k' + 1)) (tupleAddConvolution B x) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_min, Nat.cast_sum]
        simp_rw [Nat.cast_min, Nat.cast_pow]
        calc (r : ℝ) ^ (k' + 1) *
              min (p : ℝ) (((∑ i : Fin (k' + 2), #(B i)) - (k' + 1) * r : ℕ) : ℝ)
            = (r : ℝ) ^ k' * ((r : ℝ) *
                min (p : ℝ) (((∑ i : Fin (k' + 2), #(B i)) - (k' + 1) * r : ℕ) : ℝ)) := by
              rw [pow_succ]; ring
          _ ≤ (r : ℝ) ^ k' * ((r : ℝ) *
                min (p : ℝ) ((∑ x : ZMod p, f x) +
                  (#(B (Fin.last (k' + 1))) : ℝ) - (r : ℝ))) := by gcongr
          _ ≤ (r : ℝ) ^ k' *
                (∑ x : ZMod p, min (r : ℝ) (∑ b ∈ B (Fin.last (k' + 1)), f (x - b))) := by gcongr
          _ = ∑ x : ZMod p,
                (r : ℝ) ^ k' * min (r : ℝ) (∑ b ∈ B (Fin.last (k' + 1)), f (x - b)) := by
              rw [mul_sum]
          _ ≤ ∑ x : ZMod p, min ((r : ℝ) ^ (k' + 1)) (tupleAddConvolution B x : ℝ) :=
              sum_le_sum fun x _ ↦ hstep_pt x
      exact_mod_cast hfinal

/-- Exact integer dense-convolution lower bound from `s`-fold Pollard. -/
theorem pow_le_tupleAddConvolution {p : ℕ} [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    {B : Fin s → Finset (ZMod p)} {r : ℕ}
    (hr : ∀ i, r ≤ #(B i)) (hsum : p + (s - 1) * r ≤ ∑ i : Fin s, #(B i)) (x : ZMod p) :
    r ^ (s - 1) ≤ tupleAddConvolution B x := by
  have hpoll := pollard_tuple hs B hr
  rw [min_eq_left (by omega : p ≤ (∑ i : Fin s, #(B i)) - (s - 1) * r)] at hpoll
  have heq : ∑ y : ZMod p, min (r ^ (s - 1)) (tupleAddConvolution B y) =
      ∑ _y : ZMod p, r ^ (s - 1) :=
    le_antisymm (sum_le_sum fun y _ ↦ min_le_left _ _)
      ((by rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm] :
        ∑ _y : ZMod p, r ^ (s - 1) = r ^ (s - 1) * p) ▸ hpoll)
  exact min_eq_left_iff.mp
    ((sum_eq_sum_iff_of_le (fun y _ ↦ min_le_left _ _)).mp heq x (mem_univ x))

/-- **Salmensuu's modular dense convolution lemma** in `ZMod p`. -/
theorem dense_tupleAddConvolution {p : ℕ} [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    {B : Fin s → Finset (ZMod p)} {τ : ℝ}
    (hsum : (1 + τ) * (p : ℝ) ≤ ∑ i : Fin s, (#(B i) : ℝ))
    (hcard : ∀ i : Fin s, (τ / (s : ℝ)) * (p : ℝ) ≤ (#(B i) : ℝ))
    (hτ : (2 * (s : ℝ)) / (p : ℝ) ≤ τ) (x : ZMod p) :
    (τ / (2 * (s : ℝ))) ^ (s - 1) * (p : ℝ) ^ (s - 1) ≤
      (tupleAddConvolution B x : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h2_le : (2 : ℝ) ≤ (τ / (s : ℝ)) * (p : ℝ) := by
    rw [div_le_iff₀ hp_pos] at hτ; rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]; linarith
  set r : ℕ := Nat.floor ((τ / (s : ℝ)) * (p : ℝ))
  have hr_le_real : (r : ℝ) ≤ (τ / (s : ℝ)) * (p : ℝ) := Nat.floor_le (by linarith)
  have hr_ge_half : (τ / (2 * (s : ℝ))) * (p : ℝ) ≤ (r : ℝ) := by
    have hlt : (τ / (s : ℝ)) * (p : ℝ) - 1 < (r : ℝ) := by
      linarith [Nat.lt_floor_add_one ((τ / (s : ℝ)) * (p : ℝ))]
    have hhalf : (τ / (2 * (s : ℝ))) * (p : ℝ) = ((τ / (s : ℝ)) * (p : ℝ)) / 2 := by ring
    rw [hhalf]; linarith
  have hr_card : ∀ i : Fin s, r ≤ #(B i) := fun i ↦ by exact_mod_cast hr_le_real.trans (hcard i)
  have hr_sum : p + (s - 1) * r ≤ ∑ i : Fin s, #(B i) := by
    have hs1_le : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
    have hmul : ((s - 1 : ℕ) : ℝ) * (r : ℝ) ≤ τ * (p : ℝ) := by
      calc ((s - 1 : ℕ) : ℝ) * (r : ℝ)
          ≤ (s : ℝ) * ((τ / (s : ℝ)) * (p : ℝ)) := by gcongr
        _ = τ * (p : ℝ) := by field_simp [hs_pos.ne']
    have hreal : (p : ℝ) + ((s - 1 : ℕ) : ℝ) * (r : ℝ) ≤ ∑ i : Fin s, (#(B i) : ℝ) := by linarith
    exact_mod_cast (show ((p + (s - 1) * r : ℕ) : ℝ) ≤ ((∑ i : Fin s, #(B i) : ℕ) : ℝ) by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hreal)
  have hpow : (r : ℝ) ^ (s - 1) ≤ (tupleAddConvolution B x : ℝ) := by
    exact_mod_cast pow_le_tupleAddConvolution hs hr_card hr_sum x
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτ
  calc (τ / (2 * (s : ℝ))) ^ (s - 1) * (p : ℝ) ^ (s - 1)
      = ((τ / (2 * (s : ℝ))) * (p : ℝ)) ^ (s - 1) := by rw [mul_pow]
    _ ≤ (r : ℝ) ^ (s - 1) := by gcongr
    _ ≤ (tupleAddConvolution B x : ℝ) := hpow

/-- **Iterated `s`-fold functional Pollard theorem in `ZMod p`**. -/
theorem pollard_fun_tuple {p : ℕ} [Fact p.Prime] :
    ∀ {s : ℕ} (_hs : 1 ≤ s) (g : Fin s → ZMod p → ℝ)
      (_hg0 : ∀ i x, 0 ≤ g i x) (_hg1 : ∀ i x, g i x ≤ 1)
      {r : ℕ} (_hr : ∀ i, (r : ℝ) + 1 ≤ ∑ x : ZMod p, g i x),
      (r : ℝ) ^ (s - 1) *
          min (p : ℝ) ((∑ i : Fin s, ∑ x : ZMod p, g i x) - ((s - 1 : ℕ) : ℝ) * ((r : ℝ) + 1)) ≤
        ∑ x : ZMod p, min ((r : ℝ) ^ (s - 1)) (tupleFunAddConvolution g x) := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    intro g hg0 hg1 r hr
    rcases k with _ | k'
    · simp only [Nat.add_sub_cancel, pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero,
        tupleFunAddConvolution_one]
      have hmin : ∀ x : ZMod p, min (1 : ℝ) (g 0 x) = g 0 x := fun x ↦ min_eq_right (hg1 0 x)
      simp_rw [hmin]
      rw [Fin.sum_univ_one]
      exact min_le_right (p : ℝ) (∑ x : ZMod p, g 0 x)
    · rcases eq_or_ne r 0 with rfl | hr0
      · simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_pow (Nat.succ_ne_zero k'), zero_mul]
        exact sum_nonneg fun x _ ↦ le_min le_rfl (tupleFunAddConvolution_nonneg hg0 x)
      have hr_pow_pos : (0 : ℝ) < (r : ℝ) ^ k' := by positivity
      have hih := ih (by omega) (Fin.init g) (fun i x ↦ hg0 i.castSucc x)
        (fun i x ↦ hg1 i.castSucc x) (fun i ↦ hr i.castSucc)
      simp only [Nat.add_sub_cancel] at hih ⊢
      let f : ZMod p → ℝ := fun x ↦
        min ((r : ℝ) ^ k') (tupleFunAddConvolution (Fin.init g) x) / ((r : ℝ) ^ k')
      have hf0 : ∀ x, 0 ≤ f x := fun x ↦ div_nonneg
        (le_min hr_pow_pos.le (tupleFunAddConvolution_nonneg (fun i y ↦ hg0 i.castSucc y) x))
        hr_pow_pos.le
      have hf1 : ∀ x, f x ≤ 1 := fun x ↦ (div_le_one hr_pow_pos).mpr (min_le_left _ _)
      set S_init : ℝ := ∑ i : Fin (k' + 1), ∑ x : ZMod p, Fin.init g i x
      have hsum_f : min (p : ℝ) (S_init - (k' : ℝ) * ((r : ℝ) + 1)) ≤ ∑ x : ZMod p, f x := by
        have hsum_div : ∑ x : ZMod p, f x =
            (∑ x : ZMod p, min ((r : ℝ) ^ k') (tupleFunAddConvolution (Fin.init g) x)) /
              ((r : ℝ) ^ k') := by dsimp [f]; rw [sum_div]
        rw [hsum_div, le_div_iff₀ hr_pow_pos, mul_comm]; exact hih
      have hr_le_p : (r : ℝ) ≤ (p : ℝ) := by
        have h0 : ∑ x : ZMod p, g 0 x ≤ (p : ℝ) :=
          (sum_le_sum fun x _ ↦ hg1 0 x).trans_eq (by simp [ZMod.card])
        linarith [hr 0]
      have hS_init_ge : ((k' + 1 : ℕ) : ℝ) * ((r : ℝ) + 1) ≤ S_init := by
        calc ((k' + 1 : ℕ) : ℝ) * ((r : ℝ) + 1)
            = ∑ _i : Fin (k' + 1), ((r : ℝ) + 1) := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ i : Fin (k' + 1), ∑ x : ZMod p, Fin.init g i x :=
              sum_le_sum fun i _ ↦ hr i.castSucc
      have hrf : (r : ℝ) ≤ ∑ x : ZMod p, f x := by
        refine le_trans (le_min hr_le_p ?_) hsum_f
        have hmul : ((k' + 1 : ℕ) : ℝ) * ((r : ℝ) + 1) =
            (k' : ℝ) * ((r : ℝ) + 1) + (r : ℝ) + 1 := by
          push_cast; ring
        linarith
      have hrlast : (r : ℝ) ≤ ∑ x : ZMod p, g (Fin.last (k' + 1)) x := by
        linarith [hr (Fin.last (k' + 1))]
      have hpoll := pollard_fun_fun hf0 hf1 (hg0 (Fin.last (k' + 1))) (hg1 (Fin.last (k' + 1)))
        hrf hrlast
      have hstep_pt : ∀ x : ZMod p,
          (r : ℝ) ^ k' * min (r : ℝ) (∑ y : ZMod p, f (x - y) * g (Fin.last (k' + 1)) y) ≤
            min ((r : ℝ) ^ (k' + 1)) (tupleFunAddConvolution g x) := fun x ↦ by
        rw [mul_min_of_nonneg _ _ hr_pow_pos.le,
          show (r : ℝ) ^ k' * (r : ℝ) = (r : ℝ) ^ (k' + 1) by rw [pow_succ]]
        refine min_le_min_left _ ?_
        rw [mul_sum, tupleFunAddConvolution_succ]
        refine sum_le_sum fun y _ ↦ ?_
        dsimp [f]; rw [← mul_assoc, mul_div_cancel₀ _ hr_pow_pos.ne']
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hg0 (Fin.last (k' + 1)) y)
      have hsum_total : ∑ i : Fin (k' + 2), ∑ x : ZMod p, g i x =
          S_init + ∑ x : ZMod p, g (Fin.last (k' + 1)) x := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hmin_collapse :
          min (p : ℝ) ((∑ i : Fin (k' + 2), ∑ x : ZMod p, g i x) -
              ((k' + 1 : ℕ) : ℝ) * ((r : ℝ) + 1)) ≤
            min (p : ℝ) ((∑ x : ZMod p, f x) +
              (∑ x : ZMod p, g (Fin.last (k' + 1)) x) - (r : ℝ) - 1) := by
        refine le_min (min_le_left _ _) ?_
        have h1 : min (p : ℝ) (S_init - (k' : ℝ) * ((r : ℝ) + 1)) +
            (∑ x : ZMod p, g (Fin.last (k' + 1)) x) - (r : ℝ) - 1 ≤
            (∑ x : ZMod p, f x) + (∑ x : ZMod p, g (Fin.last (k' + 1)) x) - (r : ℝ) - 1 := by
          linarith
        refine le_trans ?_ h1
        rcases le_total (p : ℝ) (S_init - (k' : ℝ) * ((r : ℝ) + 1)) with hle | hle
        · rw [min_eq_left hle]
          exact (min_le_left _ _).trans (by linarith [hr (Fin.last (k' + 1))])
        · rw [min_eq_right hle]
          have heq : (∑ i : Fin (k' + 2), ∑ x : ZMod p, g i x) -
              ((k' + 1 : ℕ) : ℝ) * ((r : ℝ) + 1) =
              (S_init - (k' : ℝ) * ((r : ℝ) + 1)) +
                (∑ x : ZMod p, g (Fin.last (k' + 1)) x) - (r : ℝ) - 1 := by
            rw [hsum_total]; push_cast; ring
          rw [← heq]; exact min_le_right _ _
      calc (r : ℝ) ^ (k' + 1) *
            min (p : ℝ) ((∑ i : Fin (k' + 2), ∑ x : ZMod p, g i x) -
              ((k' + 1 : ℕ) : ℝ) * ((r : ℝ) + 1))
          = (r : ℝ) ^ k' * ((r : ℝ) *
              min (p : ℝ) ((∑ i : Fin (k' + 2), ∑ x : ZMod p, g i x) -
                ((k' + 1 : ℕ) : ℝ) * ((r : ℝ) + 1))) := by rw [pow_succ]; ring
        _ ≤ (r : ℝ) ^ k' * ((r : ℝ) *
              min (p : ℝ) ((∑ x : ZMod p, f x) +
                (∑ x : ZMod p, g (Fin.last (k' + 1)) x) - (r : ℝ) - 1)) := by gcongr
        _ ≤ (r : ℝ) ^ k' *
              (∑ x : ZMod p, min (r : ℝ) (∑ y : ZMod p, f (x - y) * g (Fin.last (k' + 1)) y)) := by
            gcongr
        _ = ∑ x : ZMod p,
              (r : ℝ) ^ k' * min (r : ℝ) (∑ y : ZMod p, f (x - y) * g (Fin.last (k' + 1)) y) := by
            rw [mul_sum]
        _ ≤ ∑ x : ZMod p, min ((r : ℝ) ^ (k' + 1)) (tupleFunAddConvolution g x) :=
            sum_le_sum fun x _ ↦ hstep_pt x

/-- Pointwise lower bound from `s`-fold functional Pollard. -/
theorem pow_le_tupleFunAddConvolution {p : ℕ} [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    {g : Fin s → ZMod p → ℝ} (hg0 : ∀ i x, 0 ≤ g i x) (hg1 : ∀ i x, g i x ≤ 1)
    {r : ℕ} (hr : ∀ i, (r : ℝ) + 1 ≤ ∑ x : ZMod p, g i x)
    (hsum : (p : ℝ) + ((s - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) ≤
      ∑ i : Fin s, ∑ x : ZMod p, g i x) (x : ZMod p) :
    (r : ℝ) ^ (s - 1) ≤ tupleFunAddConvolution g x := by
  have hpoll := pollard_fun_tuple hs g hg0 hg1 hr
  rw [min_eq_left (by linarith :
    (p : ℝ) ≤ (∑ i : Fin s, ∑ x : ZMod p, g i x) - ((s - 1 : ℕ) : ℝ) * ((r : ℝ) + 1))] at hpoll
  have heq : ∑ y : ZMod p, min ((r : ℝ) ^ (s - 1)) (tupleFunAddConvolution g y) =
      ∑ _y : ZMod p, (r : ℝ) ^ (s - 1) :=
    le_antisymm (sum_le_sum fun y _ ↦ min_le_left _ _)
      ((by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm] :
        ∑ _y : ZMod p, (r : ℝ) ^ (s - 1) = (r : ℝ) ^ (s - 1) * (p : ℝ)) ▸ hpoll)
  exact min_eq_left_iff.mp
    ((sum_eq_sum_iff_of_le (fun y _ ↦ min_le_left _ _)).mp heq x (mem_univ x))

/-- **Functional Salmensuu modular dense convolution lemma** in `ZMod p`. -/
theorem dense_tupleFunAddConvolution {p : ℕ} [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    {g : Fin s → ZMod p → ℝ} (hg0 : ∀ i x, 0 ≤ g i x) (hg1 : ∀ i x, g i x ≤ 1)
    {τ : ℝ}
    (hsum : (1 + τ) * (p : ℝ) ≤ ∑ i : Fin s, ∑ x : ZMod p, g i x)
    (hmass : ∀ i : Fin s, (τ / (s : ℝ)) * (p : ℝ) ≤ ∑ x : ZMod p, g i x)
    (hτ : (2 * (s : ℝ)) / (p : ℝ) ≤ τ) (x : ZMod p) :
    (τ / (3 * (s : ℝ))) ^ (s - 1) * (p : ℝ) ^ (s - 1) ≤ tupleFunAddConvolution g x := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  set M : ℝ := (τ / (s : ℝ)) * (p : ℝ)
  have h2_le : (2 : ℝ) ≤ M := by
    rw [div_le_iff₀ hp_pos] at hτ
    dsimp [M]; rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]; linarith
  set r : ℕ := Nat.floor (M - 1)
  have hr_le : (r : ℝ) ≤ M - 1 := Nat.floor_le (by linarith)
  have hr_ge : M / 3 ≤ (r : ℝ) := by
    by_cases hM3 : M < 3
    · have h1_le : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
      linarith
    · push Not at hM3
      linarith [Nat.lt_floor_add_one (M - 1)]
  have hr_mass : ∀ i : Fin s, (r : ℝ) + 1 ≤ ∑ x : ZMod p, g i x := fun i ↦ by linarith [hmass i]
  have hr_sum : (p : ℝ) + ((s - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) ≤
      ∑ i : Fin s, ∑ x : ZMod p, g i x := by
    have hs1_le : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
    have hmul : ((s - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) ≤ τ * (p : ℝ) := by
      calc ((s - 1 : ℕ) : ℝ) * ((r : ℝ) + 1)
          ≤ (s : ℝ) * M := by gcongr; linarith
        _ = τ * (p : ℝ) := by dsimp [M]; field_simp [hs_pos.ne']
    linarith
  have hpow := pow_le_tupleFunAddConvolution hs hg0 hg1 hr_mass hr_sum x
  have hthird : (τ / (3 * (s : ℝ))) * (p : ℝ) = M / 3 := by dsimp [M]; ring
  calc (τ / (3 * (s : ℝ))) ^ (s - 1) * (p : ℝ) ^ (s - 1)
      = ((τ / (3 * (s : ℝ))) * (p : ℝ)) ^ (s - 1) := by rw [mul_pow]
    _ = (M / 3) ^ (s - 1) := by rw [hthird]
    _ ≤ (r : ℝ) ^ (s - 1) := by gcongr
    _ ≤ tupleFunAddConvolution g x := hpow

/-! ### Section 6: Non-vacuity and sharpness witnesses -/

/-- Exact tightness witness for Pollard's theorem in `ZMod 7`. -/
theorem exists_pollard_eq_zmod7 :
    ∃ (A B : Finset (ZMod 7)) (r : ℕ),
      1 ≤ r ∧ r ≤ #A ∧ r ≤ #B ∧
        ∑ i ∈ Icc 1 r, #(A.popularAdd B i) = r * min 7 (#A + #B - r) :=
  ⟨{0, 1, 2}, {0, 1, 2, 3}, 2, by decide, by decide, by decide, by decide⟩

/-- Sharpness witness for the primality assumption in Pollard's theorem (`ZMod 6`). -/
theorem exists_pollard_fails_composite_zmod6 :
    ∃ (A B : Finset (ZMod 6)) (r : ℕ),
      1 ≤ r ∧ r ≤ #A ∧ r ≤ #B ∧
        ∑ i ∈ Icc 1 r, #(A.popularAdd B i) < r * min 6 (#A + #B - r) :=
  ⟨{0, 2, 4}, {0, 2, 4}, 2, by decide, by decide, by decide, by decide⟩

/-- Non-vacuity witness for `ZMod.dense_tupleAddConvolution` in `ZMod 5` with `s = 3`. -/
theorem exists_dense_tupleAddConvolution_witness_zmod5 :
    ∃ (B : Fin 3 → Finset (ZMod 5)) (τ : ℝ),
      (1 + τ) * (5 : ℝ) ≤ ∑ i : Fin 3, (#(B i) : ℝ) ∧
      (∀ i : Fin 3, (τ / (3 : ℝ)) * (5 : ℝ) ≤ (#(B i) : ℝ)) ∧
      (2 * (3 : ℝ)) / (5 : ℝ) ≤ τ ∧
      ∀ x : ZMod 5,
        (τ / (2 * (3 : ℝ))) ^ (3 - 1) * (5 : ℝ) ^ (3 - 1) ≤ (tupleAddConvolution B x : ℝ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let B : Fin 3 → Finset (ZMod 5) := fun _ ↦ {0, 1, 2, 3}
  have hcard : ∀ i : Fin 3, #(B i) = 4 := fun _ ↦ by
    change #({0, 1, 2, 3} : Finset (ZMod 5)) = 4
    decide +revert
  refine ⟨B, 6 / 5, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, hcard]; norm_num
  · intro i; rw [hcard i]; norm_num
  · norm_num
  · intro x
    refine dense_tupleAddConvolution (p := 5) (s := 3) (by decide) ?_ ?_ ?_ x
    · simp only [Fin.sum_univ_three, hcard]; norm_num
    · intro i; rw [hcard i]; norm_num
    · norm_num

/-- Non-vacuity witness for `ZMod.dense_tupleFunAddConvolution` in `ZMod 7` with `s = 3`. -/
theorem exists_dense_tupleFunAddConvolution_witness_zmod7 :
    ∃ (g : Fin 3 → ZMod 7 → ℝ) (τ : ℝ),
      (∀ i x, 0 ≤ g i x) ∧ (∀ i x, g i x ≤ 1) ∧
      (1 + τ) * (7 : ℝ) ≤ ∑ i : Fin 3, ∑ x : ZMod 7, g i x ∧
      (∀ i : Fin 3, (τ / (3 : ℝ)) * (7 : ℝ) ≤ ∑ x : ZMod 7, g i x) ∧
      (2 * (3 : ℝ)) / (7 : ℝ) ≤ τ ∧
      ∀ x : ZMod 7,
        (τ / (3 * (3 : ℝ))) ^ (3 - 1) * (7 : ℝ) ^ (3 - 1) ≤ tupleFunAddConvolution g x := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let g : Fin 3 → ZMod 7 → ℝ := fun _ _ ↦ 2 / 3
  have hg0 : ∀ i x, 0 ≤ g i x := fun _ _ ↦ by norm_num [g]
  have hg1 : ∀ i x, g i x ≤ 1 := fun _ _ ↦ by norm_num [g]
  have hsum_one : ∀ i : Fin 3, ∑ x : ZMod 7, g i x = 14 / 3 := fun _ ↦ by
    simp only [g, sum_const, card_univ, ZMod.card, nsmul_eq_mul]; norm_num
  have hsum : (1 + (6 / 7 : ℝ)) * (7 : ℝ) ≤ ∑ i : Fin 3, ∑ x : ZMod 7, g i x := by
    simp only [Fin.sum_univ_three, hsum_one]; norm_num
  have hmass : ∀ i : Fin 3, ((6 / 7 : ℝ) / (3 : ℝ)) * (7 : ℝ) ≤ ∑ x : ZMod 7, g i x := fun i ↦ by
    rw [hsum_one i]; norm_num
  have hτ : (2 * (3 : ℝ)) / (7 : ℝ) ≤ (6 / 7 : ℝ) := by norm_num
  exact ⟨g, 6 / 7, hg0, hg1, hsum, hmass, hτ, fun x ↦
    dense_tupleFunAddConvolution (p := 7) (s := 3) (by decide) hg0 hg1 hsum hmass hτ x⟩

end ZMod
