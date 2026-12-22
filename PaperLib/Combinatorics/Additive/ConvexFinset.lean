module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convex Finite Sets, Gap Monotonicity, and Additive Energy Exponents

This module develops reusable additive-combinatorics infrastructure for *additively convex finite
sets* in linearly ordered abelian groups and over `ℝ`: finite sets `A` whose sorted elements
`a_0 < a_1 < ⋯ < a_{n-1}` have strictly increasing consecutive differences
`a_{i+1} - a_i < a_{i+2} - a_{i+1}`.

## Main declarations

* `Finset.IsAddConvex`, `Finset.isAddConvex_def`, `Finset.isAddConvex_iff`,
  `Finset.isAddConvex_iff_lt`, `Finset.IsAddConvex.gap_lt_gap`, `Finset.IsAddConvex.gap_le_gap`,
  `Finset.isAddConvex_iff_two_nsmul_lt`: core predicate and gap/midpoint characterizations.
* `Finset.isAddConvex_map_univ_iff`, `Finset.isAddConvex_image_univ_iff`,
  `Finset.isAddConvex_image_univ_iff_strictMono_gap`, `Finset.isAddConvex_image_range_iff`,
  `Finset.isAddConvex_image_Icc_nat_iff`, `Finset.isAddConvex_image_Icc_int_iff`:
  characterizations via strictly monotone enumerations.
* `Finset.isAddConvex_of_card_le_two`, `Finset.isAddConvex_empty`,
  `Finset.isAddConvex_singleton`, `Finset.isAddConvex_pair`, `Finset.isAddConvex_triple_iff`,
  `Finset.isAddConvex_vadd_iff`, `Finset.isAddConvex_image_add_right_iff`,
  `Finset.isAddConvex_image_add_left_iff`, `Finset.isAddConvex_image_mul_left_iff`,
  `Finset.isAddConvex_image_mul_right_iff`: base cases and affine invariance.
* `Finset.IsAddConvex.union_of_lt_gaps`, `Finset.isAddConvex_biUnion_of_lt_gaps`,
  `Finset.isAddConvex_biUnion_Icc_int`: binary, multi-block, and integer-interval gluing lemmas.
* `Finset.isAddConvex_image_Icc_int_of_strictConvexOn`,
  `Finset.isAddConvex_image_Icc_nat_of_strictConvexOn`,
  `Finset.isAddConvex_image_range_of_strictConvexOn`,
  `Finset.isAddConvex_iff_exists_strictConvexOn_strictMono`: real strictly-convex characterization.
* `Finset.IsAddConvex.le_card_Ioo_of_nonincreasing_gaps`,
  `Finset.IsAddConvex.card_dividing_intervals_ge`, `Finset.IsAddConvex.ncard_inter_iUnion_Ioo_ge`,
  `Finset.IsAddConvex.card_ge_of_dividing_intervals`,
  `Finset.IsAddConvex.sq_le_two_mul_card_of_dividing_intervals`,
  `Finset.IsAddConvex.le_two_mul_rpow_half_of_dividing_intervals`,
  `Finset.IsAddConvex.card_sq_le_four_mul_card_of_const_gap`,
  `Finset.IsAddConvex.card_sq_le_four_mul_card_of_ap_subset`,
  `Finset.IsAddConvex.card_le_two_mul_rpow_half_of_ap_subset`: dividing-intervals and AP bounds.
* `Finset.HasConvexAddEnergyBound`, `Finset.ConvexEnergyConjecture`,
  `Finset.BloomConvexEnergyBound`, `Finset.HasConvexAddEnergyBound.mono`,
  `Finset.ConvexEnergyConjecture.bloomConvexEnergyBound`, `Finset.hasConvexAddEnergyBound_three`,
  `Finset.geomTwoFinset`, `Finset.isAddConvex_geomTwoFinset`, `Finset.geomTwoFinset_add_eq_iff`,
  `Finset.isAddConvex_image_sq_range`, `Finset.not_hasConvexAddEnergyBound_of_lt_two`:
  energy exponent hierarchy, concrete families, and sharpness.

## References

* Krishnendu Bhowmick, Miriam Patry, Oliver Roche-Newton, *Local Differences Determined by
  Convex sets*, arXiv:2304.00888 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### Core Predicate and Gap Characterizations -/

section Core

variable {α : Type*} [LinearOrder α]

/-- Helper transferring `orderEmbOfFin` between equal cardinalities. -/
private lemma orderEmbOfFin_cast {A : Finset α} {n : ℕ} (h : #A = n) (i : Fin n) :
    A.orderEmbOfFin rfl ⟨i.val, h.symm ▸ i.isLt⟩ = A.orderEmbOfFin h i := by
  subst h; rfl

/-- Helper: strict monotonicity of adjacent steps implies `StrictMono`. -/
private lemma strictMono_of_step {n : ℕ} {g : Fin n → α}
    (hstep : ∀ (i : ℕ) (h : i + 1 < n), g ⟨i, by omega⟩ < g ⟨i + 1, h⟩) :
    StrictMono g := by
  intro i j hij
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = i.val + 1 + m := ⟨j.val - i.val - 1, by omega⟩
  have aux : ∀ (m : ℕ) (hj : i.val + 1 + m < n), g i < g ⟨i.val + 1 + m, hj⟩ := fun m ↦ by
    induction m with
    | zero => intro hj; exact hstep i.val hj
    | succ m ih => intro hj; exact (ih (by omega)).trans (hstep (i.val + 1 + m) hj)
  have hfin : (⟨i.val + 1 + m, by omega⟩ : Fin n) = j := Fin.ext hm.symm
  rw [← hfin]; exact aux m (by omega)

variable [AddCommGroup α]

/-- A finite subset `A` of a linearly ordered additive abelian group is *additively convex* if its
sorted elements `a_0 < a_1 < ⋯ < a_{n-1}` have strictly increasing consecutive differences
`a_{i+1} - a_i < a_{i+2} - a_{i+1}`. -/
def IsAddConvex (A : Finset α) : Prop :=
  ∀ (i : ℕ) (h : i + 2 < #A),
    A.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i, by omega⟩ <
      A.orderEmbOfFin rfl ⟨i + 2, h⟩ - A.orderEmbOfFin rfl ⟨i + 1, by omega⟩

/-- Definitional equality unfolding `Finset.IsAddConvex`. -/
theorem isAddConvex_def (A : Finset α) :
    A.IsAddConvex =
      (∀ (i : ℕ) (h : i + 2 < #A),
        A.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i, by omega⟩ <
          A.orderEmbOfFin rfl ⟨i + 2, h⟩ - A.orderEmbOfFin rfl ⟨i + 1, by omega⟩) :=
  rfl

/-- Logical characterization of `Finset.IsAddConvex` by adjacent consecutive differences. -/
@[grind =]
theorem isAddConvex_iff {A : Finset α} :
    A.IsAddConvex ↔
      ∀ (i : ℕ) (h : i + 2 < #A),
        A.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i, by omega⟩ <
          A.orderEmbOfFin rfl ⟨i + 2, h⟩ - A.orderEmbOfFin rfl ⟨i + 1, by omega⟩ :=
  Iff.rfl

/-- A finite set is additively convex if and only if all consecutive differences are strictly
increasing as a function of their index. -/
theorem isAddConvex_iff_lt {A : Finset α} :
    A.IsAddConvex ↔
      ∀ (i j : Fin #A) (hi : i.val + 1 < #A) (hj : j.val + 1 < #A), i < j →
        A.orderEmbOfFin rfl ⟨i.val + 1, hi⟩ - A.orderEmbOfFin rfl i <
          A.orderEmbOfFin rfl ⟨j.val + 1, hj⟩ - A.orderEmbOfFin rfl j := by
  let g : Fin (#A - 1) → α := fun k ↦
    A.orderEmbOfFin rfl ⟨k.val + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨k.val, by omega⟩
  refine ⟨fun hA i j hi hj hij ↦ ?_, fun h i hi ↦
    h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by dsimp; omega) hi (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))⟩
  exact (strictMono_of_step (g := g) fun k hk ↦ hA k (by omega))
    (a := ⟨i.val, by omega⟩) (b := ⟨j.val, by omega⟩) (Fin.mk_lt_mk.mpr hij)

/-- In an additively convex finite set, earlier consecutive gaps are strictly smaller than later
consecutive gaps. -/
theorem IsAddConvex.gap_lt_gap {A : Finset α} (hA : A.IsAddConvex)
    {i j : Fin #A} (hi : i.val + 1 < #A) (hj : j.val + 1 < #A) (hij : i < j) :
    A.orderEmbOfFin rfl ⟨i.val + 1, hi⟩ - A.orderEmbOfFin rfl i <
      A.orderEmbOfFin rfl ⟨j.val + 1, hj⟩ - A.orderEmbOfFin rfl j :=
  isAddConvex_iff_lt.mp hA i j hi hj hij

/-- In an additively convex finite set, consecutive gaps are monotone in the index. -/
theorem IsAddConvex.gap_le_gap {A : Finset α} (hA : A.IsAddConvex)
    {i j : Fin #A} (hi : i.val + 1 < #A) (hj : j.val + 1 < #A) (hij : i ≤ j) :
    A.orderEmbOfFin rfl ⟨i.val + 1, hi⟩ - A.orderEmbOfFin rfl i ≤
      A.orderEmbOfFin rfl ⟨j.val + 1, hj⟩ - A.orderEmbOfFin rfl j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hA.gap_lt_gap hi hj hlt).le

/-- Characterization of `Finset.IsAddConvex` on the image of `Finset.univ` under an order
embedding `f : Fin n ↪o α`. -/
theorem isAddConvex_map_univ_iff {n : ℕ} (f : Fin n ↪o α) :
    (Finset.univ.map f.toEmbedding).IsAddConvex ↔
      ∀ (i : ℕ) (h : i + 2 < n),
        f ⟨i + 1, by omega⟩ - f ⟨i, by omega⟩ < f ⟨i + 2, h⟩ - f ⟨i + 1, by omega⟩ := by
  set A := Finset.univ.map f.toEmbedding
  have hcard : #A = n := by simp [A]
  have heq : A.orderEmbOfFin hcard = f :=
    (orderEmbOfFin_unique' hcard fun i ↦ by simp [A]).symm
  refine ⟨fun hA i hi ↦ ?_, fun hf i hi ↦ ?_⟩
  · have hstep := hA i (hcard.symm ▸ hi)
    rwa [orderEmbOfFin_cast hcard ⟨i + 1, by omega⟩, orderEmbOfFin_cast hcard ⟨i, by omega⟩,
      orderEmbOfFin_cast hcard ⟨i + 2, hi⟩, heq] at hstep
  · have hi' : i + 2 < n := hcard ▸ hi
    have hstep := hf i hi'
    rwa [← heq, ← orderEmbOfFin_cast hcard ⟨i + 1, by omega⟩,
      ← orderEmbOfFin_cast hcard ⟨i, by omega⟩,
      ← orderEmbOfFin_cast hcard ⟨i + 2, hi'⟩] at hstep

/-- Characterization of `Finset.IsAddConvex` on the image of `Finset.univ` under a strictly
monotone enumeration `f : Fin n → α`. -/
theorem isAddConvex_image_univ_iff [DecidableEq α] {n : ℕ} {f : Fin n → α} (hf : StrictMono f) :
    (Finset.univ.image f).IsAddConvex ↔
      ∀ (i : ℕ) (h : i + 2 < n),
        f ⟨i + 1, by omega⟩ - f ⟨i, by omega⟩ < f ⟨i + 2, h⟩ - f ⟨i + 1, by omega⟩ := by
  let g : Fin n ↪o α := OrderEmbedding.ofStrictMono f hf
  rw [show Finset.univ.image f = Finset.univ.map g.toEmbedding by ext x; simp [g]]
  exact isAddConvex_map_univ_iff g

/-- A finite set enumerated in strictly increasing order by `f : Fin n → α` is additively convex
if and only if its sequence of consecutive differences is strictly monotone. -/
theorem isAddConvex_image_univ_iff_strictMono_gap [DecidableEq α] {n : ℕ} {f : Fin n → α}
    (hf : StrictMono f) :
    (Finset.univ.image f).IsAddConvex ↔
      StrictMono (fun i : Fin (n - 1) ↦ f ⟨i.val + 1, by omega⟩ - f ⟨i.val, by omega⟩) := by
  rw [isAddConvex_image_univ_iff hf]
  exact ⟨fun h ↦ strictMono_of_step fun i hi ↦ h i (by omega),
    fun h i hi ↦ h (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))⟩

/-- Characterization of `Finset.IsAddConvex` on the image of `Finset.range n` under a function
strictly increasing on `{0, ..., n - 1}`. -/
theorem isAddConvex_image_range_iff [DecidableEq α] {n : ℕ} {f : ℕ → α}
    (hf : ∀ i j, i < j → j < n → f i < f j) :
    ((Finset.range n).image f).IsAddConvex ↔
      ∀ i : ℕ, i + 2 < n → f (i + 1) - f i < f (i + 2) - f (i + 1) := by
  let g : Fin n → α := fun i ↦ f i.val
  have himg : (Finset.range n).image f = Finset.univ.image g := by
    ext x; simp only [mem_image, mem_range, mem_univ, true_and, g]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩, fun ⟨k, h⟩ ↦ ⟨k.val, k.isLt, h⟩⟩
  rw [himg, isAddConvex_image_univ_iff (fun i j hij ↦ hf i.val j.val hij j.isLt)]

/-- Characterization of `Finset.IsAddConvex` on the image of a natural-number interval
`Finset.Icc a b` under a function strictly increasing on `Finset.Icc a b`. -/
theorem isAddConvex_image_Icc_nat_iff [DecidableEq α] {a b : ℕ} {f : ℕ → α}
    (hf : ∀ x ∈ Finset.Icc a b, ∀ y ∈ Finset.Icc a b, x < y → f x < f y) :
    ((Finset.Icc a b).image f).IsAddConvex ↔
      ∀ x : ℕ, a ≤ x → x + 2 ≤ b → f (x + 1) - f x < f (x + 2) - f (x + 1) := by
  by_cases hab : a ≤ b
  · let g : Fin (b + 1 - a) → α := fun i ↦ f (a + i.val)
    have hg : StrictMono g := fun i j hij ↦
      hf _ (mem_Icc.mpr ⟨by omega, by omega⟩) _ (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    have himg : (Finset.Icc a b).image f = Finset.univ.image g := by
      ext y; simp only [mem_image, mem_Icc, mem_univ, true_and, g]
      refine ⟨fun ⟨x, ⟨hax, hxb⟩, hxy⟩ ↦ ⟨⟨x - a, by omega⟩, ?_⟩,
        fun ⟨i, hiy⟩ ↦ ⟨a + i.val, ⟨by omega, by omega⟩, hiy⟩⟩
      rwa [show a + (x - a) = x by omega]
    rw [himg, isAddConvex_image_univ_iff hg]
    exact ⟨fun h x hax hxb ↦ by
      simpa only [g, show a + (x - a) = x by omega, show a + (x - a + 1) = x + 1 by omega,
        show a + (x - a + 2) = x + 2 by omega] using h (x - a) (by omega),
      fun h i hi ↦ by simpa only [g, Nat.add_assoc] using h (a + i) (by omega) (by omega)⟩
  · rw [Finset.Icc_eq_empty hab, image_empty]
    exact ⟨fun _ x hax hxb ↦ by omega, fun _ i hi ↦ by simp at hi⟩

/-- Characterization of `Finset.IsAddConvex` on the image of an integer interval `Finset.Icc a b`
under a function strictly increasing on `Finset.Icc a b`. -/
theorem isAddConvex_image_Icc_int_iff [DecidableEq α] {a b : ℤ} {f : ℤ → α}
    (hf : ∀ x ∈ Finset.Icc a b, ∀ y ∈ Finset.Icc a b, x < y → f x < f y) :
    ((Finset.Icc a b).image f).IsAddConvex ↔
      ∀ x : ℤ, a ≤ x → x + 2 ≤ b → f (x + 1) - f x < f (x + 2) - f (x + 1) := by
  by_cases hab : a ≤ b
  · let g : Fin (b + 1 - a).toNat → α := fun i ↦ f (a + i.val)
    have hg : StrictMono g := fun i j hij ↦
      hf _ (mem_Icc.mpr ⟨by omega, by omega⟩) _ (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    have himg : (Finset.Icc a b).image f = Finset.univ.image g := by
      ext y; simp only [mem_image, mem_Icc, mem_univ, true_and, g]
      refine ⟨fun ⟨x, ⟨hax, hxb⟩, hxy⟩ ↦ ⟨⟨(x - a).toNat, by omega⟩, ?_⟩,
        fun ⟨i, hiy⟩ ↦ ⟨a + i.val, ⟨by omega, by omega⟩, hiy⟩⟩
      rw [show a + ((x - a).toNat : ℤ) = x by omega]; exact hxy
    rw [himg, isAddConvex_image_univ_iff hg]
    exact ⟨fun h x hax hxb ↦ by
      simpa only [g, show a + ((x - a).toNat : ℤ) = x by omega,
        show a + (((x - a).toNat + 1 : ℕ) : ℤ) = x + 1 by omega,
        show a + (((x - a).toNat + 2 : ℕ) : ℤ) = x + 2 by omega] using h (x - a).toNat (by omega),
      fun h i hi ↦ by
        simpa only [g, show a + ((i + 1 : ℕ) : ℤ) = a + i + 1 by omega,
          show a + ((i + 2 : ℕ) : ℤ) = a + i + 2 by omega] using h (a + i) (by omega) (by omega)⟩
  · rw [Finset.Icc_eq_empty hab, image_empty]
    exact ⟨fun _ x hax hxb ↦ by omega, fun _ i hi ↦ by simp at hi⟩

/-- Any finite set of cardinality at most `2` is vacuously additively convex. -/
theorem isAddConvex_of_card_le_two {A : Finset α} (hA : #A ≤ 2) : A.IsAddConvex :=
  fun _ hi ↦ absurd hi (by omega)

/-- The empty finset is additively convex. -/
@[simp]
theorem isAddConvex_empty : (∅ : Finset α).IsAddConvex := isAddConvex_of_card_le_two (by simp)

/-- Every singleton finset is additively convex. -/
@[simp]
theorem isAddConvex_singleton (a : α) : ({a} : Finset α).IsAddConvex :=
  isAddConvex_of_card_le_two (by simp)

/-- Every finset of at most two elements `{a, b}` is additively convex. -/
@[simp]
theorem isAddConvex_pair [DecidableEq α] (a b : α) : ({a, b} : Finset α).IsAddConvex :=
  isAddConvex_of_card_le_two Finset.card_le_two

/-- A strictly ordered triple `{a, b, c}` with `a < b < c` is additively convex if and only if
`b - a < c - b`. -/
theorem isAddConvex_triple_iff [DecidableEq α] {a b c : α} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset α).IsAddConvex ↔ b - a < c - b := by
  let f : Fin 3 → α := ![a, b, c]
  have hf : StrictMono f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, hab.trans hbc]
  have himg : ({a, b, c} : Finset α) = Finset.univ.image f := by
    ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ,
      IsEmpty.exists_iff, or_false, f]; simp [eq_comm]
  rw [himg, isAddConvex_image_univ_iff hf]
  refine ⟨fun h ↦ by simpa [f] using h 0 (by omega), fun h i hi ↦ ?_⟩
  have hi0 : i = 0 := by omega
  subst hi0; simpa [f] using h

end Core

section OrderedAddCommGroup

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- A finite set is additively convex if and only if each interior element satisfies the strict
midpoint inequality `2 • a_{i+1} < a_i + a_{i+2}`. -/
theorem isAddConvex_iff_two_nsmul_lt {A : Finset α} :
    A.IsAddConvex ↔
      ∀ (i : ℕ) (h : i + 2 < #A),
        2 • A.orderEmbOfFin rfl ⟨i + 1, by omega⟩ <
          A.orderEmbOfFin rfl ⟨i, by omega⟩ + A.orderEmbOfFin rfl ⟨i + 2, h⟩ :=
  forall₂_congr fun i h ↦ by
    rw [two_nsmul, sub_lt_sub_iff, add_comm (A.orderEmbOfFin rfl ⟨i + 2, h⟩)]

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
/-- Helper rewriting `A.image g` via `A.orderEmbOfFin rfl`. -/
private lemma image_eq_image_orderEmbOfFin' [DecidableEq α] (A : Finset α) (g : α → α) :
    A.image g = Finset.univ.image (fun i : Fin #A ↦ g (A.orderEmbOfFin rfl i)) := by
  ext x; simp only [mem_image, mem_univ, true_and]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun ⟨i, hix⟩ ↦ ⟨_, orderEmbOfFin_mem A rfl i, hix⟩⟩
  have ha' : a ∈ Finset.univ.map (A.orderEmbOfFin rfl).toEmbedding := by
    rw [map_orderEmbOfFin_univ]; exact ha
  rcases mem_map.mp ha' with ⟨i, _, rfl⟩
  exact ⟨i, hax⟩

/-- Pointwise translation preserves additive convexity. -/
@[simp]
theorem isAddConvex_vadd_iff [DecidableEq α] (c : α) (A : Finset α) :
    (c +ᵥ A).IsAddConvex ↔ A.IsAddConvex := by
  have himg : c +ᵥ A = A.image (c + ·) := rfl
  rw [himg, image_eq_image_orderEmbOfFin', isAddConvex_image_univ_iff
    (fun i j hij ↦ add_lt_add_right ((A.orderEmbOfFin rfl).strictMono hij) c), isAddConvex_iff]
  simp only [add_sub_add_left_eq_sub]

/-- Translating a finite set on the right preserves additive convexity. -/
theorem isAddConvex_image_add_right_iff [DecidableEq α] (A : Finset α) (c : α) :
    (A.image (· + c)).IsAddConvex ↔ A.IsAddConvex := by
  have heq : A.image (· + c) = c +ᵥ A := by
    ext x; simp only [mem_image, mem_vadd_finset, vadd_eq_add, add_comm]
  rw [heq, isAddConvex_vadd_iff]

/-- Translating a finite set on the left preserves additive convexity. -/
theorem isAddConvex_image_add_left_iff [DecidableEq α] (A : Finset α) (c : α) :
    (A.image (c + ·)).IsAddConvex ↔ A.IsAddConvex := by
  rw [show A.image (c + ·) = c +ᵥ A by rfl, isAddConvex_vadd_iff]

end OrderedAddCommGroup

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Left multiplication by a positive scalar preserves additive convexity in an ordered ring. -/
theorem isAddConvex_image_mul_left_iff [DecidableEq R] {c : R} (hc : 0 < c) (A : Finset R) :
    (A.image (c * ·)).IsAddConvex ↔ A.IsAddConvex := by
  rw [image_eq_image_orderEmbOfFin', isAddConvex_image_univ_iff
    (fun i j hij ↦ mul_lt_mul_of_pos_left ((A.orderEmbOfFin rfl).strictMono hij) hc),
    isAddConvex_iff]
  exact forall₂_congr fun _ _ ↦ by simp only [← mul_sub, mul_lt_mul_iff_right₀ hc]

/-- Right multiplication by a positive scalar preserves additive convexity in an ordered ring. -/
theorem isAddConvex_image_mul_right_iff [DecidableEq R] {c : R} (hc : 0 < c) (A : Finset R) :
    (A.image (· * c)).IsAddConvex ↔ A.IsAddConvex := by
  rw [image_eq_image_orderEmbOfFin', isAddConvex_image_univ_iff
    (fun i j hij ↦ mul_lt_mul_of_pos_right ((A.orderEmbOfFin rfl).strictMono hij) hc),
    isAddConvex_iff]
  exact forall₂_congr fun _ _ ↦ by simp only [← sub_mul, mul_lt_mul_iff_left₀ hc]

end OrderedRing

/-! ### Block-Gluing Lemmas for Convex Finite Sets -/

section BlockGluing

variable {α : Type*} [LinearOrder α]

/-- Helper computing the sorted enumeration of a separated union `A ∪ B` with `max' A < min' B`. -/
private lemma union_orderEmb_eq [DecidableEq α] {A B : Finset α}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hsep : A.max' hAne < B.min' hBne)
    (hcard : #(A ∪ B) = #A + #B) (k : ℕ) (hk : k < #(A ∪ B)) :
    (A ∪ B).orderEmbOfFin rfl ⟨k, hk⟩ =
      if h : k < #A then A.orderEmbOfFin rfl ⟨k, h⟩
      else B.orderEmbOfFin rfl ⟨k - #A, by omega⟩ := by
  let f : Fin (#A + #B) → α := fun r ↦
    if h : r.val < #A then A.orderEmbOfFin rfl ⟨r.val, h⟩
    else B.orderEmbOfFin rfl ⟨r.val - #A, by omega⟩
  have hf : StrictMono f := fun i j hij ↦ by
    dsimp only [f]; split_ifs with hi hj hj
    · exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
    · exact (le_max' A _ (orderEmbOfFin_mem A rfl _)).trans_lt
        (hsep.trans_le (min'_le B _ (orderEmbOfFin_mem B rfl _)))
    · omega
    · exact (B.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have heq : (A ∪ B).orderEmbOfFin hcard = OrderEmbedding.ofStrictMono f hf :=
    (orderEmbOfFin_unique' hcard fun r ↦ by
      dsimp only [OrderEmbedding.coe_ofStrictMono, f]
      split_ifs with hr
      · exact mem_union_left B (orderEmbOfFin_mem A rfl _)
      · exact mem_union_right A (orderEmbOfFin_mem B rfl _)).symm
  rw [orderEmbOfFin_cast hcard ⟨k, hcard ▸ hk⟩, heq]; rfl

/-- Helper computing the maximum of a separated family of nonempty finsets. -/
private lemma biUnion_max'_eq [DecidableEq α] {m : ℕ} (B : Fin (m + 1) → Finset α)
    (hne : ∀ j, (B j).Nonempty)
    (hsep : ∀ (j : ℕ) (hj : j + 1 < m + 1),
      (B ⟨j, by omega⟩).max' (hne _) < (B ⟨j + 1, hj⟩).min' (hne _))
    (hUne : (Finset.univ.biUnion B).Nonempty) :
    (Finset.univ.biUnion B).max' hUne = (B (Fin.last m)).max' (hne _) := by
  have hmono : ∀ (r : ℕ) (hr : r ≤ m),
      (B ⟨r, by omega⟩).max' (hne _) ≤ (B (Fin.last m)).max' (hne _) := by
    intro r hr
    obtain ⟨d, hd⟩ : ∃ d, m = r + d := ⟨m - r, by omega⟩
    induction d generalizing r with
    | zero =>
      have : (⟨r, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [this]
    | succ d ih =>
      exact ((hsep r (by omega)).le.trans (min'_le _ _ (max'_mem _ _))).trans
        (ih (r + 1) (by omega) (by omega))
  refine le_antisymm (max'_le _ hUne _ fun x hx ↦ ?_)
    (le_max' _ _ (mem_biUnion.mpr ⟨Fin.last m, mem_univ _, max'_mem _ _⟩))
  rcases mem_biUnion.mp hx with ⟨j, _, hxj⟩
  exact (le_max' (B j) x hxj).trans (hmono j.val (by omega))

omit [LinearOrder α] in
/-- Helper splitting `Finset.univ.biUnion B` into its prefix and last block. -/
private lemma biUnion_fin_succ [DecidableEq α] {m : ℕ} (B : Fin (m + 1) → Finset α) :
    Finset.univ.biUnion B =
      (Finset.univ.biUnion fun j : Fin m ↦ B j.castSucc) ∪ B (Fin.last m) := by
  ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union, Fin.exists_fin_succ']

variable [AddCommGroup α]

/-- Concatenating two separated nonempty additively convex finite sets produces an additively
convex union whenever the bridge gap `min' B - max' A` strictly exceeds the last gap of `A`
(when `#A ≥ 2`) and is strictly less than the first gap of `B` (when `#B ≥ 2`). -/
theorem IsAddConvex.union_of_lt_gaps [DecidableEq α] {A B : Finset α}
    (hA : A.IsAddConvex) (hB : B.IsAddConvex)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hsep : A.max' hAne < B.min' hBne)
    (hleft : ∀ _ : 2 ≤ #A,
      A.orderEmbOfFin rfl ⟨#A - 1, by omega⟩ - A.orderEmbOfFin rfl ⟨#A - 2, by omega⟩ <
        B.min' hBne - A.max' hAne)
    (hright : ∀ _ : 2 ≤ #B,
      B.min' hBne - A.max' hAne <
        B.orderEmbOfFin rfl ⟨1, by omega⟩ - B.orderEmbOfFin rfl ⟨0, by omega⟩) :
    (A ∪ B).IsAddConvex := by
  have hcard : #(A ∪ B) = #A + #B := card_union_of_disjoint (disjoint_left.mpr fun x hxA hxB ↦
    (le_max' A x hxA).not_gt (hsep.trans_le (min'_le B x hxB)))
  have hval := union_orderEmb_eq hAne hBne hsep hcard
  have hApos : 0 < #A := hAne.card_pos
  have hBpos : 0 < #B := hBne.card_pos
  have hAmax : A.orderEmbOfFin rfl ⟨#A - 1, by omega⟩ = A.max' hAne := by
    simpa [Fin.last] using orderEmbOfFin_last (s := A) rfl hApos
  have hBmin : B.orderEmbOfFin rfl ⟨0, hBpos⟩ = B.min' hBne :=
    orderEmbOfFin_zero (s := B) rfl hBpos
  intro i hi
  rw [hval i (by omega), hval (i + 1) (by omega), hval (i + 2) hi]
  by_cases h1 : i + 2 < #A
  · simp only [show i < #A by omega, show i + 1 < #A by omega, h1, ↓reduceDIte]
    exact hA i h1
  · by_cases h2 : i + 2 = #A
    · simp only [show i < #A by omega, show i + 1 < #A by omega, h1, ↓reduceDIte]
      have ha0 : (⟨i, by omega⟩ : Fin #A) = ⟨#A - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have ha1 : (⟨i + 1, by omega⟩ : Fin #A) = ⟨#A - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb0 : (⟨i + 2 - #A, by omega⟩ : Fin #B) = ⟨0, hBpos⟩ := Fin.ext (by dsimp; omega)
      rw [ha0, ha1, hb0, hBmin]; simpa only [← hAmax] using hleft (by omega)
    · by_cases h3 : i + 1 = #A
      · simp only [show i < #A by omega, show ¬ (i + 1 < #A) by omega, h1, ↓reduceDIte]
        have ha1 : (⟨i, by omega⟩ : Fin #A) = ⟨#A - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hb0 : (⟨i + 1 - #A, by omega⟩ : Fin #B) = ⟨0, hBpos⟩ := Fin.ext (by dsimp; omega)
        have hb1 : (⟨i + 2 - #A, by omega⟩ : Fin #B) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ha1, hb0, hb1, hAmax]; simpa only [← hBmin] using hright (by omega)
      · simp only [show ¬ (i < #A) by omega, show ¬ (i + 1 < #A) by omega, h1, ↓reduceDIte]
        have hb1 : (⟨i + 1 - #A, by omega⟩ : Fin #B) = ⟨(i - #A) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hb2 : (⟨i + 2 - #A, by omega⟩ : Fin #B) = ⟨(i - #A) + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hb1, hb2]; exact hB (i - #A) (by omega)

/-- Helper transferring the last-gap inequality across a finset equality without unfolding
`orderEmbOfFin`. -/
private lemma last_gap_congr {A B : Finset α} (h : A = B) (c : α)
    (hB : ∀ _ : 2 ≤ #B,
      B.orderEmbOfFin rfl ⟨#B - 1, by omega⟩ - B.orderEmbOfFin rfl ⟨#B - 2, by omega⟩ < c) :
    ∀ _ : 2 ≤ #A,
      A.orderEmbOfFin rfl ⟨#A - 1, by omega⟩ - A.orderEmbOfFin rfl ⟨#A - 2, by omega⟩ < c := by
  subst h; exact hB

/-- Multi-block gluing theorem: the union of an ordered family `B : Fin m → Finset α` of nonempty
additively convex blocks is additively convex whenever consecutive blocks are strictly separated,
each bridge gap strictly exceeds the last gap of the preceding block (when of size `≥ 2`), is
strictly smaller than the first gap of the following block (when of size `≥ 2`), and consecutive
bridge gaps strictly increase across any singleton intermediate block. -/
theorem isAddConvex_biUnion_of_lt_gaps [DecidableEq α] {m : ℕ} (B : Fin m → Finset α)
    (hB : ∀ j, (B j).IsAddConvex) (hne : ∀ j, (B j).Nonempty)
    (hsep : ∀ (j : ℕ) (hj : j + 1 < m),
      (B ⟨j, by omega⟩).max' (hne _) < (B ⟨j + 1, hj⟩).min' (hne _))
    (hleft : ∀ (j : ℕ) (hj : j + 1 < m) (_ : 2 ≤ #(B ⟨j, by omega⟩)),
      (B ⟨j, by omega⟩).orderEmbOfFin rfl ⟨#(B ⟨j, by omega⟩) - 1, by omega⟩ -
        (B ⟨j, by omega⟩).orderEmbOfFin rfl ⟨#(B ⟨j, by omega⟩) - 2, by omega⟩ <
        (B ⟨j + 1, hj⟩).min' (hne _) - (B ⟨j, by omega⟩).max' (hne _))
    (hright : ∀ (j : ℕ) (hj : j + 1 < m) (_ : 2 ≤ #(B ⟨j + 1, hj⟩)),
      (B ⟨j + 1, hj⟩).min' (hne _) - (B ⟨j, by omega⟩).max' (hne _) <
        (B ⟨j + 1, hj⟩).orderEmbOfFin rfl ⟨1, by omega⟩ -
          (B ⟨j + 1, hj⟩).orderEmbOfFin rfl ⟨0, by omega⟩)
    (hbridge : ∀ (j : ℕ) (hj : j + 2 < m), #(B ⟨j + 1, by omega⟩) = 1 →
      (B ⟨j + 1, by omega⟩).min' (hne _) - (B ⟨j, by omega⟩).max' (hne _) <
        (B ⟨j + 2, hj⟩).min' (hne _) - (B ⟨j + 1, by omega⟩).max' (hne _)) :
    (Finset.univ.biUnion B).IsAddConvex := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => rw [biUnion_fin_succ]; simpa using hB (Fin.last 0)
    | succ m =>
      let B' : Fin (m + 1) → Finset α := fun j ↦ B j.castSucc
      let U := Finset.univ.biUnion B'
      have hUconv : U.IsAddConvex :=
        ih B' (fun j ↦ hB j.castSucc) (fun j ↦ hne j.castSucc)
          (fun j hj ↦ hsep j (by omega)) (fun j hj ↦ hleft j (by omega))
          (fun j hj ↦ hright j (by omega)) (fun j hj ↦ hbridge j (by omega))
      have hUne : U.Nonempty :=
        ⟨(B' 0).min' (hne _), mem_biUnion.mpr ⟨0, mem_univ _, min'_mem _ _⟩⟩
      have hUmax : U.max' hUne = (B ⟨m, by omega⟩).max' (hne _) :=
        biUnion_max'_eq B' (fun j ↦ hne j.castSucc) (fun j hj ↦ hsep j (by omega)) hUne
      rw [biUnion_fin_succ]
      refine hUconv.union_of_lt_gaps (hB (Fin.last (m + 1))) hUne (hne _)
        (by rw [hUmax]; exact hsep m (by omega)) ?_
        (fun hB2 ↦ by rw [hUmax]; exact hright m (by omega) hB2)
      rw [hUmax]
      cases m with
      | zero =>
        exact last_gap_congr (by dsimp only [U]; rw [biUnion_fin_succ]; simp [B']) _
          (hleft 0 (by omega))
      | succ m' =>
        let U₀ := Finset.univ.biUnion fun j : Fin (m' + 1) ↦ B' j.castSucc
        let Bm : Finset α := B' (Fin.last (m' + 1))
        have hU₀ne : U₀.Nonempty :=
          ⟨(B' 0).min' (hne _), mem_biUnion.mpr ⟨0, mem_univ _, min'_mem _ _⟩⟩
        have hU₀max : U₀.max' hU₀ne = (B ⟨m', by omega⟩).max' (hne _) :=
          biUnion_max'_eq (fun j : Fin (m' + 1) ↦ B' j.castSucc)
            (fun j ↦ hne _) (fun j hj ↦ hsep j (by omega)) hU₀ne
        have hU₀sep : U₀.max' hU₀ne < Bm.min' (hne _) := by
          rw [hU₀max]; exact hsep m' (by omega)
        refine last_gap_congr (biUnion_fin_succ B') _ fun h2 ↦ ?_
        have h2' : 2 ≤ #(U₀ ∪ Bm) := h2
        change (U₀ ∪ Bm).orderEmbOfFin rfl ⟨#(U₀ ∪ Bm) - 1, _⟩ -
          (U₀ ∪ Bm).orderEmbOfFin rfl ⟨#(U₀ ∪ Bm) - 2, _⟩ < _
        have hcard : #(U₀ ∪ Bm) = #U₀ + #Bm :=
          card_union_of_disjoint (disjoint_left.mpr fun x hx₁ hx₂ ↦
            (le_max' U₀ x hx₁).not_gt (hU₀sep.trans_le (min'_le _ x hx₂)))
        have hval := union_orderEmb_eq hU₀ne (hne _) hU₀sep hcard
        have h1 : #(U₀ ∪ Bm) - 1 < #(U₀ ∪ Bm) := by omega
        have h2'' : #(U₀ ∪ Bm) - 2 < #(U₀ ∪ Bm) := by omega
        rw [hval _ h1, hval _ h2'']
        have hposBm : 0 < #Bm := (hne _).card_pos
        have hnot1 : ¬ (#(U₀ ∪ Bm) - 1 < #U₀) := by omega
        by_cases hBm2 : 2 ≤ #Bm
        · simp only [hnot1, show ¬ (#(U₀ ∪ Bm) - 2 < #U₀) by omega, ↓reduceDIte]
          have hf1 : (⟨#(U₀ ∪ Bm) - 1 - #U₀, by omega⟩ : Fin #Bm) = ⟨#Bm - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hf2 : (⟨#(U₀ ∪ Bm) - 2 - #U₀, by omega⟩ : Fin #Bm) = ⟨#Bm - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hf1, hf2]; exact hleft (m' + 1) (by omega) hBm2
        · have hBm1 : #Bm = 1 := by omega
          have hy2 : #(U₀ ∪ Bm) - 2 < #U₀ := by have := hU₀ne.card_pos; omega
          simp only [hnot1, hy2, ↓reduceDIte]
          have hb0 : Bm.orderEmbOfFin rfl ⟨#(U₀ ∪ Bm) - 1 - #U₀, by omega⟩ =
              Bm.min' (hne _) := by
            have : (⟨#(U₀ ∪ Bm) - 1 - #U₀, by omega⟩ : Fin #Bm) = ⟨0, hposBm⟩ :=
              Fin.ext (by dsimp; omega)
            rw [this]; exact orderEmbOfFin_zero rfl hposBm
          have hu0 : U₀.orderEmbOfFin rfl ⟨#(U₀ ∪ Bm) - 2, hy2⟩ =
              (B ⟨m', by omega⟩).max' (hne _) := by
            have : (⟨#(U₀ ∪ Bm) - 2, hy2⟩ : Fin #U₀) =
                ⟨#U₀ - 1, by have := hU₀ne.card_pos; omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, ← hU₀max]; simpa [Fin.last] using orderEmbOfFin_last rfl hU₀ne.card_pos
          rw [hb0, hu0]; exact hbridge m' (by omega) hBm1

/-- Integer-interval block-gluing theorem: the union of images of integer intervals
`Finset.Icc (p j) (q j)` under strictly increasing, strictly convex maps `g j : ℤ → α` is
additively convex under matching endpoint and bridge-gap inequalities. -/
theorem isAddConvex_biUnion_Icc_int [DecidableEq α] {m : ℕ} (p q : Fin m → ℤ)
    (g : Fin m → ℤ → α) (hpq : ∀ j, p j ≤ q j)
    (hmono : ∀ j, ∀ x ∈ Finset.Icc (p j) (q j), ∀ y ∈ Finset.Icc (p j) (q j),
      x < y → g j x < g j y)
    (hconv : ∀ j, ∀ x : ℤ, p j ≤ x → x + 2 ≤ q j →
      g j (x + 1) - g j x < g j (x + 2) - g j (x + 1))
    (hsep : ∀ (j : ℕ) (hj : j + 1 < m),
      g ⟨j, by omega⟩ (q ⟨j, by omega⟩) < g ⟨j + 1, hj⟩ (p ⟨j + 1, hj⟩))
    (hleft : ∀ (j : ℕ) (hj : j + 1 < m), p ⟨j, by omega⟩ < q ⟨j, by omega⟩ →
      g ⟨j, by omega⟩ (q ⟨j, by omega⟩) - g ⟨j, by omega⟩ (q ⟨j, by omega⟩ - 1) <
        g ⟨j + 1, hj⟩ (p ⟨j + 1, hj⟩) - g ⟨j, by omega⟩ (q ⟨j, by omega⟩))
    (hright : ∀ (j : ℕ) (hj : j + 1 < m), p ⟨j + 1, hj⟩ < q ⟨j + 1, hj⟩ →
      g ⟨j + 1, hj⟩ (p ⟨j + 1, hj⟩) - g ⟨j, by omega⟩ (q ⟨j, by omega⟩) <
        g ⟨j + 1, hj⟩ (p ⟨j + 1, hj⟩ + 1) - g ⟨j + 1, hj⟩ (p ⟨j + 1, hj⟩))
    (hbridge : ∀ (j : ℕ) (hj : j + 2 < m), p ⟨j + 1, by omega⟩ = q ⟨j + 1, by omega⟩ →
      g ⟨j + 1, by omega⟩ (p ⟨j + 1, by omega⟩) - g ⟨j, by omega⟩ (q ⟨j, by omega⟩) <
        g ⟨j + 2, hj⟩ (p ⟨j + 2, hj⟩) - g ⟨j + 1, by omega⟩ (q ⟨j + 1, by omega⟩)) :
    (Finset.univ.biUnion fun j : Fin m ↦ (Finset.Icc (p j) (q j)).image (g j)).IsAddConvex := by
  let B : Fin m → Finset α := fun j ↦ (Finset.Icc (p j) (q j)).image (g j)
  have hne : ∀ j, (B j).Nonempty := fun j ↦
    ⟨g j (p j), mem_image.mpr ⟨p j, mem_Icc.mpr ⟨le_rfl, hpq j⟩, rfl⟩⟩
  have hcard : ∀ j, #(B j) = (q j + 1 - p j).toNat := fun j ↦ by
    rw [card_image_of_injOn fun x hx y hy hxy ↦ by
      rcases lt_trichotomy x y with h | rfl | h
      · exact absurd hxy (hmono j x hx y hy h).ne
      · rfl
      · exact absurd hxy.symm (hmono j y hy x hx h).ne, Int.card_Icc]
  have horder : ∀ (j : Fin m) (k : Fin #(B j)), (B j).orderEmbOfFin rfl k = g j (p j + k.val) := by
    intro j k
    have hcj := hcard j; have hpqj := hpq j
    let f : Fin #(B j) → α := fun r ↦ g j (p j + r.val)
    have hf : StrictMono f := fun r s hrs ↦
      hmono j _ (mem_Icc.mpr ⟨by omega, by have := r.isLt.trans_eq hcj; omega⟩) _
        (mem_Icc.mpr ⟨by omega, by have := s.isLt.trans_eq hcj; omega⟩) (by omega)
    have heq : (B j).orderEmbOfFin rfl = OrderEmbedding.ofStrictMono f hf :=
      (orderEmbOfFin_unique' rfl fun r ↦
        mem_image.mpr ⟨p j + r.val,
          mem_Icc.mpr ⟨by omega, by have := r.isLt.trans_eq hcj; omega⟩, rfl⟩).symm
    rw [heq]; rfl
  have hmin : ∀ j, (B j).min' (hne j) = g j (p j) := fun j ↦ by
    rw [← orderEmbOfFin_zero (s := B j) rfl (hne j).card_pos, horder j ⟨0, (hne j).card_pos⟩]; simp
  have hmax : ∀ j, (B j).max' (hne j) = g j (q j) := fun j ↦ by
    have hcj := hcard j; have hpqj := hpq j
    have hlast := orderEmbOfFin_last (s := B j) rfl (hne j).card_pos
    rw [← hlast, horder j ⟨#(B j) - 1, by omega⟩]
    exact congrArg (g j) (by dsimp; omega)
  refine isAddConvex_biUnion_of_lt_gaps B
    (fun j ↦ (isAddConvex_image_Icc_int_iff (hmono j)).mpr (hconv j)) hne
    (fun j hj ↦ by rw [hmax, hmin]; exact hsep j hj) ?_ ?_ ?_
  · intro j hj hc
    have hcj := hcard ⟨j, by omega⟩; have := hpq ⟨j, by omega⟩
    rw [horder, horder, hmin, hmax,
      show p ⟨j, by omega⟩ + (#(B ⟨j, by omega⟩) - 1 : ℕ) = q ⟨j, by omega⟩ by omega,
      show p ⟨j, by omega⟩ + (#(B ⟨j, by omega⟩) - 2 : ℕ) = q ⟨j, by omega⟩ - 1 by omega]
    exact hleft j hj (by omega)
  · intro j hj hc
    have hcj := hcard ⟨j + 1, hj⟩; have := hpq ⟨j + 1, hj⟩
    rw [horder, horder, hmin, hmax]
    simpa only [Nat.cast_one, Nat.cast_zero, add_zero] using hright j hj (by omega)
  · intro j hj h1
    have hcj := hcard ⟨j + 1, by omega⟩; have := hpq ⟨j + 1, by omega⟩
    rw [hmin, hmax, hmin, hmax]
    exact hbridge j hj (by omega)

end BlockGluing

/-! ### Real Strictly Convex Functions and Exact Characterization on `ℝ` -/

section RealConvex

/-- The image of an integer interval under a strictly increasing, strictly convex real function
is additively convex. -/
theorem isAddConvex_image_Icc_int_of_strictConvexOn {S : Set ℝ} {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f S) (hf_conv : StrictConvexOn ℝ S f)
    {a b : ℤ} (hS : ∀ k ∈ Finset.Icc a b, (k : ℝ) ∈ S) :
    ((Finset.Icc a b).image fun k : ℤ ↦ f k).IsAddConvex := by
  have hinc : ∀ x ∈ Finset.Icc a b, ∀ y ∈ Finset.Icc a b, x < y → f x < f y :=
    fun x hx y hy hxy ↦ hf_mono (hS x hx) (hS y hy) (Int.cast_lt.mpr hxy)
  rw [isAddConvex_image_Icc_int_iff hinc]
  intro x hax hxb
  have hmid := hf_conv.2 (hS x (mem_Icc.mpr ⟨hax, by omega⟩))
    (hS (x + 2) (mem_Icc.mpr ⟨by omega, hxb⟩))
    (fun heq ↦ by have : x = x + 2 := Int.cast_injective heq; omega)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (x : ℝ) + (1 / 2 : ℝ) • ((x + 2 : ℤ) : ℝ) = ((x + 1 : ℤ) : ℝ) := by
    push_cast; ring
  rw [hcomb] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- The image of a natural-number interval under a strictly increasing, strictly convex real
function is additively convex. -/
theorem isAddConvex_image_Icc_nat_of_strictConvexOn {S : Set ℝ} {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f S) (hf_conv : StrictConvexOn ℝ S f)
    {a b : ℕ} (hS : ∀ k ∈ Finset.Icc a b, (k : ℝ) ∈ S) :
    ((Finset.Icc a b).image fun k : ℕ ↦ f k).IsAddConvex := by
  have himg : ((Finset.Icc a b).image fun k : ℕ ↦ f k) =
      ((Finset.Icc (a : ℤ) (b : ℤ)).image fun k : ℤ ↦ f k) := by
    ext y; simp only [mem_image, mem_Icc]
    refine ⟨fun ⟨k, ⟨hak, hkb⟩, hky⟩ ↦ ⟨(k : ℤ), ⟨by omega, by omega⟩, by simpa using hky⟩,
      fun ⟨k, ⟨hak, hkb⟩, hky⟩ ↦ ⟨k.toNat, ⟨by omega, by omega⟩, ?_⟩⟩
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rwa [hcast]
  rw [himg]
  refine isAddConvex_image_Icc_int_of_strictConvexOn hf_mono hf_conv fun k hk ↦ ?_
  rw [mem_Icc] at hk
  have hcast : (k : ℝ) = (k.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  rw [hcast]; exact hS k.toNat (mem_Icc.mpr ⟨by omega, by omega⟩)

/-- The image of `Finset.range n` under a strictly increasing, strictly convex real function is
additively convex. -/
theorem isAddConvex_image_range_of_strictConvexOn {S : Set ℝ} {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f S) (hf_conv : StrictConvexOn ℝ S f)
    {n : ℕ} (hS : ∀ k < n, (k : ℝ) ∈ S) :
    ((Finset.range n).image fun k : ℕ ↦ f k).IsAddConvex := by
  cases n with
  | zero => simp
  | succ m =>
    rw [show Finset.range (m + 1) = Finset.Icc 0 m by ext k; simp]
    exact isAddConvex_image_Icc_nat_of_strictConvexOn hf_mono hf_conv fun k hk ↦
      hS k (by rw [mem_Icc] at hk; omega)

/-- Helper: a finite supremum of globally convex real functions is globally convex. -/
private lemma convexOn_univ_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ s.sup' hs fun i ↦ g i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hg i (mem_singleton_self i)
  | cons i t hit ht ih =>
    have hsup := (hg i (mem_cons_self i t)).sup (ih fun j hj ↦ hg j (mem_cons_of_mem hj))
    convert hsup using 1
    ext x; exact Finset.sup'_cons (f := fun j ↦ g j x) ht

/-- Helper: given `b : ℕ → ℝ` with strictly increasing positive gaps on `0..n-1`, the finite
supremum of its secant lines is convex, monotone, and interpolates `(j + 1, b j)`. -/
private lemma exists_convex_monotone_interp {n : ℕ} (hn : 2 ≤ n) (b : ℕ → ℝ)
    (hs0 : 0 < b 1 - b 0)
    (hstep : ∀ i, i + 2 < n → b (i + 1) - b i < b (i + 2) - b (i + 1)) :
    ∃ L : ℝ → ℝ, ConvexOn ℝ Set.univ L ∧ Monotone L ∧ ∀ j < n, L ((j + 1 : ℕ) : ℝ) = b j := by
  let s : ℕ → ℝ := fun i ↦ b (i + 1) - b i
  have hs_mono : ∀ i j, i ≤ j → j + 1 < n → s i ≤ s j := fun i j hij hj ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega) (by omega)).trans (hstep (i + k) (by omega)).le
  have hs_pos : ∀ i, i + 1 < n → 0 < s i := fun i hi ↦
    hs0.trans_le (hs_mono 0 i (Nat.zero_le _) hi)
  have hne : (Finset.range (n - 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  let seg : ℕ → ℝ → ℝ := fun i x ↦ b i + s i * (x - ((i + 1 : ℕ) : ℝ))
  let L : ℝ → ℝ := fun x ↦ (Finset.range (n - 1)).sup' hne fun i ↦ seg i x
  refine ⟨L, ?_, ?_, ?_⟩
  · refine convexOn_univ_sup' hne seg fun i _ ↦ ⟨convex_univ, fun x _ y _ t u _ _ htu ↦ ?_⟩
    simp only [seg, smul_eq_mul]
    have heq : b i + s i * (t * x + u * y - ((i + 1 : ℕ) : ℝ)) =
        t * (b i + s i * (x - ((i + 1 : ℕ) : ℝ))) +
          u * (b i + s i * (y - ((i + 1 : ℕ) : ℝ))) := by
      linear_combination (b i - s i * ((i + 1 : ℕ) : ℝ)) * htu.symm
    exact heq.le
  · intro x y hxy
    refine Finset.sup'_le hne _ fun i hi ↦ ?_
    have hsi : 0 < s i := hs_pos i (by rw [mem_range] at hi; omega)
    exact (show seg i x ≤ seg i y by dsimp only [seg]; nlinarith).trans
      (Finset.le_sup' (fun k ↦ seg k y) hi)
  · intro j hj
    refine le_antisymm (Finset.sup'_le hne _ fun i hi ↦ ?_) ?_
    · rw [mem_range] at hi; dsimp only [seg]
      by_cases hij : i ≤ j
      · have htel : ((j - i : ℕ) : ℝ) * s i ≤ b j - b i := by
          rw [← Finset.sum_Ico_sub b hij]
          calc
            ((j - i : ℕ) : ℝ) * s i = ∑ _r ∈ Finset.Ico i j, s i := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            _ ≤ ∑ r ∈ Finset.Ico i j, s r := Finset.sum_le_sum fun r hr ↦
              hs_mono i r (mem_Ico.mp hr).1 (by have := (mem_Ico.mp hr).2; omega)
        have hcast : (((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) = ((j - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub hij]; push_cast; ring
        rw [hcast]; linarith
      · have hji : j ≤ i := by omega
        have htel : b i - b j ≤ ((i - j : ℕ) : ℝ) * s i := by
          rw [← Finset.sum_Ico_sub b hji]
          calc
            ∑ r ∈ Finset.Ico j i, s r ≤ ∑ _r ∈ Finset.Ico j i, s i :=
              Finset.sum_le_sum fun r hr ↦ hs_mono r i (mem_Ico.mp hr).2.le (by omega)
            _ = ((i - j : ℕ) : ℝ) * s i := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hcast : (((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) = -((i - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub hji]; push_cast; ring
        rw [hcast]; linarith
    · by_cases hj' : j < n - 1
      · calc
          b j = seg j ((j + 1 : ℕ) : ℝ) := by simp [seg]
          _ ≤ L ((j + 1 : ℕ) : ℝ) :=
            Finset.le_sup' (fun i ↦ seg i ((j + 1 : ℕ) : ℝ)) (mem_range.mpr hj')
      · have h1 : n - 2 + 1 = j := by omega
        calc
          b j = seg (n - 2) ((j + 1 : ℕ) : ℝ) := by
            dsimp only [seg, s]
            have h2 : (((j + 1 : ℕ) : ℝ) - ((n - 2 + 1 : ℕ) : ℝ)) = 1 := by
              rw [h1]; push_cast; ring
            rw [h2, h1]; ring
          _ ≤ L ((j + 1 : ℕ) : ℝ) :=
            Finset.le_sup' (fun i ↦ seg i ((j + 1 : ℕ) : ℝ)) (mem_range.mpr (by omega))

/-- Exact characterization of additively convex finite subsets of `ℝ`: a finite set `A ⊆ ℝ` is
additively convex if and only if it equals `{f(1), ..., f(|A|)}` for some globally strictly convex
and strictly increasing function `f : ℝ → ℝ`. -/
theorem isAddConvex_iff_exists_strictConvexOn_strictMono {A : Finset ℝ} :
    A.IsAddConvex ↔
      ∃ f : ℝ → ℝ, StrictConvexOn ℝ Set.univ f ∧ StrictMono f ∧
        A = (Finset.Icc 1 #A).image (fun k : ℕ ↦ f k) := by
  constructor
  · intro hA
    by_cases h0 : #A = 0
    · exact ⟨Real.exp, strictConvexOn_exp, Real.exp_strictMono, by
        rw [h0]; simp [card_eq_zero.mp h0]⟩
    · by_cases h1 : #A = 1
      · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
        exact ⟨fun x ↦ Real.exp x + (a - Real.exp 1), strictConvexOn_exp.add_const _,
          Real.exp_strictMono.add_const _, by ext y; simp⟩
      · have hge2 : 2 ≤ #A := by omega
        set n := #A with hn
        let a : ℕ → ℝ := fun k ↦ if hk : k < n then A.orderEmbOfFin rfl ⟨k, hk⟩ else 0
        have ha_eq : ∀ k (hk : k < n), a k = A.orderEmbOfFin rfl ⟨k, hk⟩ := fun k hk ↦ by
          simp [a, hk]
        let d : ℕ → ℝ := fun i ↦ a (i + 1) - a i
        have hd0 : 0 < d 0 := by
          dsimp only [d]; rw [ha_eq 1 (by omega), ha_eq 0 (by omega)]
          exact sub_pos.mpr ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))
        let diffs : Finset ℝ :=
          insert (d 0) ((Finset.range (n - 2)).image fun i ↦ d (i + 1) - d i)
        have hdiffs_ne : diffs.Nonempty := insert_nonempty _ _
        let m : ℝ := diffs.min' hdiffs_ne
        have hm_pos : 0 < m := by
          rcases mem_insert.mp (min'_mem diffs hdiffs_ne) with h | h
          · dsimp only [m]; rw [h]; exact hd0
          · rcases mem_image.mp h with ⟨i, hi, heq⟩
            rw [mem_range] at hi; dsimp only [m]; rw [← heq]; dsimp only [d]
            rw [ha_eq i (by omega), ha_eq (i + 1) (by omega), ha_eq (i + 2) (by omega)]
            exact sub_pos.mpr (hA i (by omega))
        let δ : ℝ := m / (4 * Real.exp ((n + 1 : ℕ) : ℝ))
        have hδ_pos : 0 < δ := by positivity
        let b : ℕ → ℝ := fun j ↦ a j - δ * Real.exp ((j + 1 : ℕ) : ℝ)
        have hm_le0 : m ≤ d 0 := min'_le diffs _ (mem_insert_self _ _)
        have hs0 : 0 < b 1 - b 0 := by
          have hexp : Real.exp (2 : ℝ) ≤ Real.exp ((n + 1 : ℕ) : ℝ) :=
            Real.exp_le_exp.mpr (by exact_mod_cast (show 2 ≤ n + 1 by omega))
          have h1 : Real.exp (2 : ℝ) - Real.exp (1 : ℝ) < 4 * Real.exp ((n + 1 : ℕ) : ℝ) := by
            linarith [Real.exp_pos (1 : ℝ), Real.exp_pos ((n + 1 : ℕ) : ℝ)]
          have hbd : δ * (Real.exp (2 : ℝ) - Real.exp (1 : ℝ)) < m :=
            (mul_lt_mul_of_pos_left h1 hδ_pos).trans_eq (by dsimp only [δ]; field_simp)
          have hsub : b 1 - b 0 = d 0 - δ * (Real.exp (2 : ℝ) - Real.exp (1 : ℝ)) := by
            dsimp only [b, d]; norm_num; ring
          linarith
        have hstep : ∀ i, i + 2 < n → b (i + 1) - b i < b (i + 2) - b (i + 1) := by
          intro i hi
          have he1 : Real.exp ((i + 1 : ℕ) : ℝ) ≤ Real.exp ((n + 1 : ℕ) : ℝ) :=
            Real.exp_le_exp.mpr (by exact_mod_cast (show i + 1 ≤ n + 1 by omega))
          have he3 : Real.exp ((i + 3 : ℕ) : ℝ) ≤ Real.exp ((n + 1 : ℕ) : ℝ) :=
            Real.exp_le_exp.mpr (by exact_mod_cast (show i + 3 ≤ n + 1 by omega))
          have hdiff : (Real.exp ((i + 3 : ℕ) : ℝ) - Real.exp ((i + 2 : ℕ) : ℝ)) -
              (Real.exp ((i + 2 : ℕ) : ℝ) - Real.exp ((i + 1 : ℕ) : ℝ)) <
              4 * Real.exp ((n + 1 : ℕ) : ℝ) := by
            linarith [Real.exp_pos ((i + 2 : ℕ) : ℝ), Real.exp_pos ((n + 1 : ℕ) : ℝ)]
          have hbd : δ * ((Real.exp ((i + 3 : ℕ) : ℝ) - Real.exp ((i + 2 : ℕ) : ℝ)) -
              (Real.exp ((i + 2 : ℕ) : ℝ) - Real.exp ((i + 1 : ℕ) : ℝ))) < m :=
            (mul_lt_mul_of_pos_left hdiff hδ_pos).trans_eq (by dsimp only [δ]; field_simp)
          have hmi : m ≤ d (i + 1) - d i :=
            min'_le diffs _ (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega))))
          have hsub : (b (i + 2) - b (i + 1)) - (b (i + 1) - b i) =
              (d (i + 1) - d i) - δ * ((Real.exp ((i + 3 : ℕ) : ℝ) - Real.exp ((i + 2 : ℕ) : ℝ)) -
                (Real.exp ((i + 2 : ℕ) : ℝ) - Real.exp ((i + 1 : ℕ) : ℝ))) := by
            dsimp only [b, d]; ring
          linarith
        obtain ⟨L, hL_conv, hL_mono, hL_eval⟩ := exists_convex_monotone_interp hge2 b hs0 hstep
        have hexp_sc : StrictConvexOn ℝ Set.univ (fun x ↦ δ * Real.exp x) := by
          refine ⟨convex_univ, fun x _ y _ hxy t u ht hu htu ↦ ?_⟩
          have h := mul_lt_mul_of_pos_left
            (strictConvexOn_exp.2 trivial trivial hxy ht hu htu) hδ_pos
          simp only [smul_eq_mul] at h ⊢; linarith
        refine ⟨fun x ↦ δ * Real.exp x + L x, hexp_sc.add_convexOn hL_conv,
          fun x y hxy ↦ add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left (Real.exp_strictMono hxy) hδ_pos) (hL_mono hxy.le), ?_⟩
        ext y; simp only [mem_image, mem_Icc]
        constructor
        · intro hy
          have hy' : y ∈ Finset.univ.image (A.orderEmbOfFin rfl) :=
            (image_orderEmbOfFin_univ A rfl).symm ▸ hy
          rcases mem_image.mp hy' with ⟨j, _, rfl⟩
          refine ⟨j.val + 1, ⟨by omega, by omega⟩, ?_⟩
          rw [hL_eval j.val j.isLt]; dsimp only [b]; rw [ha_eq j.val j.isLt]; ring
        · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
          have hjk : (k - 1) + 1 = k := by omega
          rw [← hjk, hL_eval (k - 1) (by omega)]; dsimp only [b]; rw [ha_eq (k - 1) (by omega)]
          have : δ * Real.exp (((k - 1) + 1 : ℕ) : ℝ) +
              (A.orderEmbOfFin rfl ⟨k - 1, by omega⟩ - δ * Real.exp (((k - 1) + 1 : ℕ) : ℝ)) =
              A.orderEmbOfFin rfl ⟨k - 1, by omega⟩ := by ring
          rw [this]; exact orderEmbOfFin_mem A rfl _
  · rintro ⟨f, hf_conv, hf_mono, hA⟩
    rw [hA]
    exact isAddConvex_image_Icc_nat_of_strictConvexOn (hf_mono.strictMonoOn _) hf_conv
      (fun _ _ ↦ trivial)

end RealConvex

/-! ### Dividing-Intervals Lemma and Arithmetic Progression Upper Bound -/

section DividingIntervals

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Helper bounding `e q - e p` from below and above by multiples of the first and last interior
gaps of a convex finset `A`. -/
private lemma IsAddConvex.sub_bounds_nsmul {A : Finset α} (hA : A.IsAddConvex)
    {p q : ℕ} (hpq : p < q) (hq : q < #A) :
    ((q - p) • (A.orderEmbOfFin rfl ⟨p + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨p, by omega⟩) ≤
        A.orderEmbOfFin rfl ⟨q, hq⟩ - A.orderEmbOfFin rfl ⟨p, by omega⟩) ∧
    (A.orderEmbOfFin rfl ⟨q, hq⟩ - A.orderEmbOfFin rfl ⟨p, by omega⟩ ≤
        (q - p) • (A.orderEmbOfFin rfl ⟨q, hq⟩ - A.orderEmbOfFin rfl ⟨q - 1, by omega⟩)) := by
  let e : ℕ → α := fun k ↦ if hk : k < #A then A.orderEmbOfFin rfl ⟨k, hk⟩ else 0
  have he : ∀ k (hk : k < #A), e k = A.orderEmbOfFin rfl ⟨k, hk⟩ := fun k hk ↦ by simp [e, hk]
  rw [← he p (by omega), ← he (p + 1) (by omega), ← he q hq, ← he (q - 1) (by omega),
    ← Finset.sum_Ico_sub e hpq.le]
  constructor
  · calc
      (q - p) • (e (p + 1) - e p) = ∑ _r ∈ Finset.Ico p q, (e (p + 1) - e p) := by
        rw [Finset.sum_const, Nat.card_Ico]
      _ ≤ ∑ r ∈ Finset.Ico p q, (e (r + 1) - e r) := Finset.sum_le_sum fun r hr ↦ by
        rcases mem_Ico.mp hr with ⟨hpr, hrq⟩
        rw [he p (by omega), he (p + 1) (by omega), he r (by omega), he (r + 1) (by omega)]
        exact hA.gap_le_gap (i := ⟨p, by omega⟩) (j := ⟨r, by omega⟩) (by dsimp; omega)
          (by dsimp; omega) (Fin.mk_le_mk.mpr hpr)
  · calc
      ∑ r ∈ Finset.Ico p q, (e (r + 1) - e r) ≤ ∑ _r ∈ Finset.Ico p q, (e q - e (q - 1)) :=
        Finset.sum_le_sum fun r hr ↦ by
          rcases mem_Ico.mp hr with ⟨_, hrq⟩
          rw [he r (by omega), he (r + 1) (by omega), he (q - 1) (by omega), he q hq]
          have h := hA.gap_le_gap (i := ⟨r, by omega⟩) (j := ⟨q - 1, by omega⟩)
            (by dsimp; omega) (by dsimp; omega) (Fin.mk_le_mk.mpr (by omega))
          have hq1 : (⟨q - 1 + 1, by omega⟩ : Fin #A) = ⟨q, hq⟩ := Fin.ext (by dsimp; omega)
          simpa only [hq1] using h
      _ = (q - p) • (e q - e (q - 1)) := by rw [Finset.sum_const, Nat.card_Ico]

/-- In an additively convex finite set `A`, given separated non-increasing intervals `[a_i, b_i]`
with endpoints in `A`, the `i`-th open interval `(a_i, b_i)` contains at least `k - 1 - i`
elements of `A`. -/
theorem IsAddConvex.le_card_Ioo_of_nonincreasing_gaps {A : Finset α} (hA : A.IsAddConvex)
    {k : ℕ} {a b : Fin k → α} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i ≤ a j) (hdec : ∀ i j, i ≤ j → b j - a j ≤ b i - a i) (i : Fin k) :
    k - 1 - i.val ≤ #{x ∈ A | a i < x ∧ x < b i} := by
  let e := A.orderEmbOfFin rfl
  have hex : ∀ x ∈ A, ∃ r : Fin #A, e r = x := fun x hx ↦ by
    have hx' : x ∈ Finset.univ.map e.toEmbedding := by rw [map_orderEmbOfFin_univ]; exact hx
    rcases mem_map.mp hx' with ⟨r, _, hr⟩; exact ⟨r, hr⟩
  choose p hp using fun r : Fin k ↦ hex (a r) (ha r)
  choose q hq using fun r : Fin k ↦ hex (b r) (hb r)
  have hpq : ∀ r : Fin k, (p r).val < (q r).val := fun r ↦
    e.lt_iff_lt.mp (by rw [hp r, hq r]; exact hab r)
  have hcount : ∀ r : Fin k, #{x ∈ A | a r < x ∧ x < b r} = (q r).val - (p r).val - 1 := fun r ↦ by
    have hcard_eq : #{x ∈ A | a r < x ∧ x < b r} = #(Finset.Ioo (p r).val (q r).val) := by
      refine Finset.card_bij (fun x hx ↦
        (Classical.choose (hex x (mem_filter.mp hx).1)).val) ?_ ?_ ?_
      · intro x hx
        have hlt := (mem_filter.mp hx).2
        have hidx := Classical.choose_spec (hex x (mem_filter.mp hx).1)
        exact mem_Ioo.mpr ⟨e.lt_iff_lt.mp (by rw [hp r, hidx]; exact hlt.1),
          e.lt_iff_lt.mp (by rw [hidx, hq r]; exact hlt.2)⟩
      · intro x hx y hy hxy
        rw [← Classical.choose_spec (hex x (mem_filter.mp hx).1),
          ← Classical.choose_spec (hex y (mem_filter.mp hy).1), Fin.ext hxy]
      · intro m hm
        rw [mem_Ioo] at hm
        have hmA : m < #A := lt_trans hm.2 (q r).isLt
        refine ⟨e ⟨m, hmA⟩, mem_filter.mpr ⟨orderEmbOfFin_mem A rfl _,
          by rw [← hp r]; exact e.strictMono (Fin.mk_lt_mk.mpr hm.1),
          by rw [← hq r]; exact e.strictMono (Fin.mk_lt_mk.mpr hm.2)⟩,
          congrArg Fin.val (e.injective
            (Classical.choose_spec (hex (e ⟨m, hmA⟩) (orderEmbOfFin_mem A rfl _))))⟩
    rw [hcard_eq, Nat.card_Ioo]
  have hstrict : ∀ r s : Fin k, r < s →
      #{x ∈ A | a s < x ∧ x < b s} < #{x ∈ A | a r < x ∧ x < b r} := by
    intro r s hrs
    rw [hcount r, hcount s]
    have hqle : (q r).val ≤ (p s).val := e.le_iff_le.mp (by rw [hq r, hp s]; exact hsep r s hrs)
    have hpr_lt := hpq r; have hps_lt := hpq s
    have hbd_r := (hA.sub_bounds_nsmul hpr_lt (q r).isLt).2
    have hbd_s := (hA.sub_bounds_nsmul hps_lt (q s).isLt).1
    have hgap_lt :
        A.orderEmbOfFin rfl ⟨(q r).val, (q r).isLt⟩ - A.orderEmbOfFin rfl ⟨(q r).val -
          1, by omega⟩ <
          A.orderEmbOfFin rfl ⟨(p s).val +
            1, by omega⟩ - A.orderEmbOfFin rfl ⟨(p s).val, (p s).isLt⟩ := by
      have h := hA.gap_lt_gap (i := ⟨(q r).val - 1, by omega⟩) (j := ⟨(p s).val, (p s).isLt⟩)
        (by dsimp; omega) (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega))
      have hq1 : (⟨(q r).val - 1 + 1, by omega⟩ : Fin #A) = ⟨(q r).val, (q r).isLt⟩ :=
        Fin.ext (by dsimp; omega)
      simpa only [hq1] using h
    have hgap_pos :
        0 < A.orderEmbOfFin rfl ⟨(p s).val +
          1, by omega⟩ - A.orderEmbOfFin rfl ⟨(p s).val, (p s).isLt⟩ :=
      sub_pos.mpr ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))
    have hchain : ((q s).val - (p s).val) •
          (A.orderEmbOfFin rfl ⟨(p s).val +
            1, by omega⟩ - A.orderEmbOfFin rfl ⟨(p s).val, (p s).isLt⟩) ≤
        ((q r).val - (p r).val) •
          (A.orderEmbOfFin rfl ⟨(q r).val, (q r).isLt⟩ -
            A.orderEmbOfFin rfl ⟨(q r).val - 1, by omega⟩) := by
      have hqr : A.orderEmbOfFin rfl ⟨(q r).val, (q r).isLt⟩ = b r := hq r
      have hpr : A.orderEmbOfFin rfl ⟨(p r).val, (p r).isLt⟩ = a r := hp r
      have hqs : A.orderEmbOfFin rfl ⟨(q s).val, (q s).isLt⟩ = b s := hq s
      have hps : A.orderEmbOfFin rfl ⟨(p s).val, (p s).isLt⟩ = a s := hp s
      rw [hqs, hps] at hbd_s; rw [hqr, hpr] at hbd_r; rw [hps, hqr]
      exact hbd_s.trans ((hdec r s hrs.le).trans hbd_r)
    by_contra hle
    have h1 := nsmul_lt_nsmul_right (show (q r).val - (p r).val ≠ 0 by omega) hgap_lt
    have h2 := nsmul_le_nsmul_left hgap_pos.le (show (q r).val - (p r).val ≤
      (q s).val - (p s).val by omega)
    exact (h1.trans_le h2).not_ge hchain
  have aux : ∀ (m r : ℕ) (hr : r < k), k - 1 - r = m →
      m ≤ #{x ∈ A | a ⟨r, hr⟩ < x ∧ x < b ⟨r, hr⟩} := fun m ↦ by
    induction m with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ m ih =>
      intro r hr hm
      have hprev := ih (r + 1) (by omega) (by omega)
      have hlt := hstrict ⟨r, hr⟩ ⟨r + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      omega
  exact aux (k - 1 - i.val) i.val i.isLt rfl

/-- Dividing-intervals lemma: in an additively convex finite set `A`, any `k` separated
non-increasing intervals `[a_i, b_i]` with endpoints in `A` capture at least `k * (k - 1) / 2`
interior elements of `A`. -/
theorem IsAddConvex.card_dividing_intervals_ge {A : Finset α} (hA : A.IsAddConvex)
    {k : ℕ} {a b : Fin k → α} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i ≤ a j) (hdec : ∀ i j, i ≤ j → b j - a j ≤ b i - a i) :
    k * (k - 1) / 2 ≤ #{x ∈ A | ∃ i : Fin k, a i < x ∧ x < b i} := by
  classical
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k))
      (fun i : Fin k ↦ {x ∈ A | a i < x ∧ x < b i}) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [disjoint_left]; intro x hxi hxj; rw [mem_filter] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hxi.2.2.trans_le (hsep i j hlt)).not_gt hxj.2.1
    · exact (hxj.2.2.trans_le (hsep j i hgt)).not_gt hxi.2.1
  have hunion : {x ∈ A | ∃ i : Fin k, a i < x ∧ x < b i} =
      Finset.univ.biUnion (fun i : Fin k ↦ {x ∈ A | a i < x ∧ x < b i}) := by
    ext x; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨hx, i, hi⟩ ↦ ⟨i, hx, hi⟩, fun ⟨i, hx, hi⟩ ↦ ⟨hx, i, hi⟩⟩
  rw [hunion, card_biUnion hdisj]
  calc
    k * (k - 1) / 2 = ∑ i ∈ Finset.range k, i := (Finset.sum_range_id k).symm
    _ = ∑ i : Fin k, (k - 1 - i.val) := by
      rw [← Fin.sum_univ_eq_sum_range]
      let eRev : Fin k ≃ Fin k :=
        { toFun := fun i ↦ ⟨k - 1 - i.val, by omega⟩
          invFun := fun i ↦ ⟨k - 1 - i.val, by omega⟩
          left_inv := fun i ↦ Fin.ext (by dsimp; omega)
          right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
      exact Fintype.sum_equiv eRev _ _ fun i ↦ by dsimp [eRev]; omega
    _ ≤ ∑ i : Fin k, #{x ∈ A | a i < x ∧ x < b i} :=
      Finset.sum_le_sum fun i _ ↦ hA.le_card_Ioo_of_nonincreasing_gaps ha hb hab hsep hdec i

/-- Set-cardinality (`Set.ncard`) form of the dividing-intervals lemma. -/
theorem IsAddConvex.ncard_inter_iUnion_Ioo_ge {A : Finset α} (hA : A.IsAddConvex)
    {k : ℕ} {a b : Fin k → α} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i ≤ a j) (hdec : ∀ i j, i ≤ j → b j - a j ≤ b i - a i) :
    k * (k - 1) / 2 ≤ ((A : Set α) ∩ ⋃ i : Fin k, Set.Ioo (a i) (b i)).ncard := by
  have hset : ((A : Set α) ∩ ⋃ i : Fin k, Set.Ioo (a i) (b i)) =
      ↑{x ∈ A | ∃ i : Fin k, a i < x ∧ x < b i} := by ext x; simp [Set.mem_iUnion, Set.mem_Ioo]
  rw [hset, Set.ncard_coe_finset]
  exact hA.card_dividing_intervals_ge ha hb hab hsep hdec

/-- Counting both the interior points and the `k + 1` distinct endpoints `{a_0, b_0, ..., b_{k-1}}`
in the dividing-intervals configuration gives `k * (k - 1) / 2 + k + 1 ≤ #A` whenever `1 ≤ k`. -/
theorem IsAddConvex.card_ge_of_dividing_intervals {A : Finset α} (hA : A.IsAddConvex)
    {k : ℕ} (hk : 1 ≤ k) {a b : Fin k → α} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A)
    (hab : ∀ i, a i < b i) (hsep : ∀ i j, i < j → b i ≤ a j)
    (hdec : ∀ i j, i ≤ j → b j - a j ≤ b i - a i) :
    k * (k - 1) / 2 + k + 1 ≤ #A := by
  classical
  let interior := {x ∈ A | ∃ i : Fin k, a i < x ∧ x < b i}
  let ends : Finset α := insert (a ⟨0, hk⟩) (Finset.univ.image b)
  have hsub_ends : ends ⊆ A := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx
    · exact ha ⟨0, hk⟩
    · rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact hb i
  have ha0_le : ∀ i : Fin k, a ⟨0, hk⟩ ≤ a i := fun i ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
    · exact (congrArg a (Fin.ext h0)).le
    · exact (hab ⟨0, hk⟩).le.trans (hsep ⟨0, hk⟩ i (Fin.mk_lt_mk.mpr hpos))
  have hdisj : Disjoint interior ends := disjoint_left.mpr fun x hxi hxe ↦ by
    rcases (mem_filter.mp hxi).2 with ⟨i, hai, hbi⟩
    rcases mem_insert.mp hxe with rfl | hxe
    · exact hai.not_ge (ha0_le i)
    · rcases mem_image.mp hxe with ⟨r, _, rfl⟩
      rcases lt_trichotomy r i with hlt | rfl | hgt
      · exact hai.not_ge (hsep r i hlt)
      · exact hbi.false
      · exact hbi.not_ge ((hsep i r hgt).trans (hab r).le)
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij ((hsep i j hlt).trans_lt (hab j)).ne
    · rfl
    · exact absurd hij.symm ((hsep j i hgt).trans_lt (hab i)).ne
  have ha0_not : a ⟨0, hk⟩ ∉ Finset.univ.image b := fun hmem ↦ by
    rcases mem_image.mp hmem with ⟨i, _, hi⟩
    exact ((ha0_le i).trans_lt (hab i)).ne hi.symm
  have hunion_le : #(interior ∪ ends) ≤ #A :=
    card_le_card (union_subset (filter_subset _ A) hsub_ends)
  rw [card_union_of_disjoint hdisj, card_insert_of_notMem ha0_not,
    card_image_of_injective _ hb_inj, card_univ, Fintype.card_fin] at hunion_le
  have hint_card := hA.card_dividing_intervals_ge ha hb hab hsep hdec
  dsimp only [interior] at hunion_le
  omega

/-- Helper: `2 * (k * (k - 1) / 2) = k * (k - 1)` for all `k : ℕ`. -/
private lemma two_mul_choose_two (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (k - 1), by rw [ht]; ring⟩
  · refine ⟨k * t, ?_⟩; have h1 : k - 1 = 2 * t := by omega
    rw [h1]; ring

/-- Quadratic bound on the number of separated non-increasing intervals inside an additively
convex finite set: `k ^ 2 ≤ 2 * #A`. -/
theorem IsAddConvex.sq_le_two_mul_card_of_dividing_intervals {A : Finset α} (hA : A.IsAddConvex)
    {k : ℕ} {a b : Fin k → α} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i ≤ a j) (hdec : ∀ i j, i ≤ j → b j - a j ≤ b i - a i) :
    k ^ 2 ≤ 2 * #A := by
  cases k with
  | zero => simp
  | succ m =>
    have h := hA.card_ge_of_dividing_intervals (Nat.succ_pos m) ha hb hab hsep hdec
    have hmul := two_mul_choose_two (m + 1)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h hmul
    have h2A : (m + 1) * m + 2 * (m + 1) + 2 ≤ 2 * #A := by omega
    nlinarith

/-- Real square-root form of the dividing-intervals bound: `(k : ℝ) ≤ 2 * (#A : ℝ) ^ (1 / 2)`. -/
theorem IsAddConvex.le_two_mul_rpow_half_of_dividing_intervals {A : Finset α} (hA : A.IsAddConvex)
    {k : ℕ} {a b : Fin k → α} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ A) (hab : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i ≤ a j) (hdec : ∀ i j, i ≤ j → b j - a j ≤ b i - a i) :
    (k : ℝ) ≤ 2 * (#A : ℝ) ^ ((1 : ℝ) / 2) := by
  have hreal : (k : ℝ) ^ 2 ≤ 4 * (#A : ℝ) := by
    have := hA.sq_le_two_mul_card_of_dividing_intervals ha hb hab hsep hdec
    exact_mod_cast (show k ^ 2 ≤ 4 * #A by omega)
  have hrpow : ((#A : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (#A : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg #A)]; norm_num
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg #A) ((1 : ℝ) / 2)]

/-- Any subset `P ⊆ A` of an additively convex finite set whose consecutive sorted differences
are constant satisfies `(#P) ^ 2 ≤ 4 * #A`. -/
theorem IsAddConvex.card_sq_le_four_mul_card_of_const_gap {A P : Finset α}
    (hA : A.IsAddConvex) (hPA : P ⊆ A)
    (hconst : ∃ d : α, ∀ (i : ℕ) (hi : i + 1 < #P),
      P.orderEmbOfFin rfl ⟨i + 1, hi⟩ - P.orderEmbOfFin rfl ⟨i, by omega⟩ = d) :
    (#P) ^ 2 ≤ 4 * #A := by
  by_cases hP1 : #P ≤ 1
  · by_cases hP0 : #P = 0
    · simp [hP0]
    · have := card_le_card hPA; nlinarith
  · rcases hconst with ⟨d, hd⟩
    let k := #P - 1; let e := P.orderEmbOfFin rfl
    have hcard := hA.card_ge_of_dividing_intervals (k := k) (by omega)
      (a := fun i : Fin k ↦ e ⟨i.val, by omega⟩) (b := fun i : Fin k ↦ e ⟨i.val + 1, by omega⟩)
      (fun i ↦ hPA (orderEmbOfFin_mem P rfl _)) (fun i ↦ hPA (orderEmbOfFin_mem P rfl _))
      (fun i ↦ e.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      (fun i j hij ↦ e.monotone (Fin.mk_le_mk.mpr (by omega)))
      (fun i j _ ↦ by rw [hd j.val (by omega), hd i.val (by omega)])
    have hmul := two_mul_choose_two k
    have h2A : k * (k - 1) + 2 * k + 2 ≤ 2 * #A := by omega
    have hkk : k * k = k * (k - 1) + k := by
      cases hk0 : k with
      | zero => omega
      | succ m => simp [Nat.mul_add, Nat.mul_comm]
    rw [show #P = k + 1 by omega]; nlinarith

/-- Any finite arithmetic progression `P ⊆ A` inside an additively convex finite set `A`
satisfies `(#P) ^ 2 ≤ 4 * #A`. -/
theorem IsAddConvex.card_sq_le_four_mul_card_of_ap_subset [DecidableEq α] {A P : Finset α}
    (hA : A.IsAddConvex) (hPA : P ⊆ A)
    (hAP : ∃ (x₀ d : α) (m : ℕ), P = (Finset.range m).image (fun i : ℕ ↦ x₀ + i • d)) :
    (#P) ^ 2 ≤ 4 * #A := by
  rcases hAP with ⟨x₀, d, m, rfl⟩
  have hpos_case : ∀ (y₀ d' : α) (n : ℕ), 0 < d' →
      (Finset.range n).image (fun i : ℕ ↦ y₀ + i • d') ⊆ A →
      #((Finset.range n).image (fun i : ℕ ↦ y₀ + i • d')) ^ 2 ≤ 4 * #A := by
    intro y₀ d' n hd' hsub
    let f : Fin n → α := fun i ↦ y₀ + i.val • d'
    have hf : StrictMono f := fun i j hij ↦ add_lt_add_right (nsmul_lt_nsmul_left hd' hij) y₀
    have himg : (Finset.range n).image (fun i : ℕ ↦ y₀ + i • d') = Finset.univ.image f := by
      ext z; simp only [mem_image, mem_range, mem_univ, true_and, f]
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i.val, i.isLt, h⟩⟩
    have hcard : #((Finset.range n).image (fun i : ℕ ↦ y₀ + i • d')) = n := by
      rw [himg, card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
    have heq : ((Finset.range n).image (fun i : ℕ ↦ y₀ + i • d')).orderEmbOfFin hcard =
        OrderEmbedding.ofStrictMono f hf :=
      (orderEmbOfFin_unique' hcard fun i ↦ by rw [himg]; exact mem_image_of_mem f (mem_univ i)).symm
    refine hA.card_sq_le_four_mul_card_of_const_gap hsub ⟨d', fun i hi ↦ ?_⟩
    rw [orderEmbOfFin_cast hcard ⟨i + 1, hcard ▸ hi⟩, orderEmbOfFin_cast hcard ⟨i, by omega⟩, heq]
    change (y₀ + (i + 1) • d') - (y₀ + i • d') = d'
    rw [add_nsmul, one_nsmul]; abel
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · cases m with
    | zero => simp
    | succ m =>
      have hrev : (Finset.range (m + 1)).image (fun i : ℕ ↦ x₀ + i • d) =
          (Finset.range (m + 1)).image (fun i : ℕ ↦ (x₀ + m • d) + i • (-d)) := by
        ext z; simp only [mem_image, mem_range]
        refine ⟨fun ⟨i, hi, hiz⟩ ↦ ⟨m - i, by omega, ?_⟩,
          fun ⟨i, hi, hiz⟩ ↦ ⟨m - i, by omega, ?_⟩⟩
        · rw [← hiz, show m = i + (m - i) by omega, add_nsmul, add_assoc]; simp
        · rw [← hiz, show m = (m - i) + i by omega, add_nsmul, add_assoc]; simp
      rw [hrev] at hPA ⊢
      exact hpos_case (x₀ + m • d) (-d) (m + 1) (neg_pos.mpr hneg) hPA
  · refine hA.card_sq_le_four_mul_card_of_const_gap hPA ⟨0, fun _ hi ↦ ?_⟩
    have hle1 : #((Finset.range m).image (fun i : ℕ ↦ x₀ + i • (0 : α))) ≤ 1 := by
      refine (card_le_card (t := {x₀}) fun x hx ↦ ?_).trans (by simp)
      rcases mem_image.mp hx with ⟨_, _, rfl⟩; simp
    omega
  · exact hpos_case x₀ d m hpos hPA

/-- Real square-root upper bound for an arithmetic progression inside an additively convex finite
set: `(#P : ℝ) ≤ 2 * (#A : ℝ) ^ (1 / 2)`. -/
theorem IsAddConvex.card_le_two_mul_rpow_half_of_ap_subset [DecidableEq α] {A P : Finset α}
    (hA : A.IsAddConvex) (hPA : P ⊆ A)
    (hAP : ∃ (x₀ d : α) (m : ℕ), P = (Finset.range m).image (fun i : ℕ ↦ x₀ + i • d)) :
    (#P : ℝ) ≤ 2 * (#A : ℝ) ^ ((1 : ℝ) / 2) := by
  have hreal : (#P : ℝ) ^ 2 ≤ 4 * (#A : ℝ) := by
    exact_mod_cast hA.card_sq_le_four_mul_card_of_ap_subset hPA hAP
  have hrpow : ((#A : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (#A : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg #A)]; norm_num
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg #A) ((1 : ℝ) / 2)]

end DividingIntervals

/-! ### Additive Energy Exponents, Concrete Families, and Witnesses -/

section AdditiveEnergy

/-- `Finset.HasConvexAddEnergyBound θ` asserts that every additively convex finite set `A ⊆ ℝ`
satisfies `E[A] ≪_ε |A|^{θ + ε}` for every `ε > 0`. -/
def HasConvexAddEnergyBound (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ A : Finset ℝ, A.IsAddConvex → (E[A] : ℝ) ≤ C * (#A : ℝ) ^ (θ + ε)

/-- Definitional equality unfolding `Finset.HasConvexAddEnergyBound`. -/
theorem hasConvexAddEnergyBound_def (θ : ℝ) :
    HasConvexAddEnergyBound θ =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ A : Finset ℝ, A.IsAddConvex → (E[A] : ℝ) ≤ C * (#A : ℝ) ^ (θ + ε)) :=
  rfl

/-- Logical characterization of `Finset.HasConvexAddEnergyBound`. -/
@[grind =]
theorem hasConvexAddEnergyBound_iff {θ : ℝ} :
    HasConvexAddEnergyBound θ ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ A : Finset ℝ, A.IsAddConvex → (E[A] : ℝ) ≤ C * (#A : ℝ) ^ (θ + ε) :=
  Iff.rfl

/-- The Bloom–Führer–Roche-Newton convex additive energy conjecture: every additively convex
finite set `A ⊆ ℝ` satisfies `E[A] ≪_ε |A|^{2 + ε}` for all `ε > 0`. -/
def ConvexEnergyConjecture : Prop :=
  HasConvexAddEnergyBound 2

/-- Definitional equality unfolding `Finset.ConvexEnergyConjecture`. -/
theorem convexEnergyConjecture_def : ConvexEnergyConjecture = HasConvexAddEnergyBound 2 := rfl

/-- Logical characterization of `Finset.ConvexEnergyConjecture`. -/
@[simp, grind =]
theorem convexEnergyConjecture_iff : ConvexEnergyConjecture ↔ HasConvexAddEnergyBound 2 := Iff.rfl

/-- Bloom's convex additive energy exponent `123 / 50`: every additively convex finite set
`A ⊆ ℝ` satisfies `E[A] ≪_ε |A|^{123/50 + ε}` for all `ε > 0`. -/
def BloomConvexEnergyBound : Prop :=
  HasConvexAddEnergyBound (123 / 50 : ℝ)

/-- Definitional equality unfolding `Finset.BloomConvexEnergyBound`. -/
theorem bloomConvexEnergyBound_def :
    BloomConvexEnergyBound = HasConvexAddEnergyBound (123 / 50 : ℝ) := rfl

/-- Logical characterization of `Finset.BloomConvexEnergyBound`. -/
@[simp, grind =]
theorem bloomConvexEnergyBound_iff :
    BloomConvexEnergyBound ↔ HasConvexAddEnergyBound (123 / 50 : ℝ) := Iff.rfl

/-- Monotonicity of `Finset.HasConvexAddEnergyBound` in the exponent `θ`. -/
theorem HasConvexAddEnergyBound.mono {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (h : HasConvexAddEnergyBound θ₁) : HasConvexAddEnergyBound θ₂ := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C, hC, fun A hA ↦ ?_⟩
  by_cases hA0 : #A = 0
  · rw [card_eq_zero.mp hA0]; simp only [addEnergy_empty_left, Nat.cast_zero, card_empty]
    positivity
  · have h1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA0
    exact (hbound A hA).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hC.le)

/-- The convex additive energy conjecture implies Bloom's exponent `123 / 50`. -/
theorem ConvexEnergyConjecture.bloomConvexEnergyBound
    (h : ConvexEnergyConjecture) : BloomConvexEnergyBound :=
  h.mono (by norm_num)

/-- Trivial cubic upper bound `E[A] ≤ #A ^ 3` for any finite subset of `ℝ`. -/
private lemma addEnergy_le_card_cube (A : Finset ℝ) : E[A] ≤ #A ^ 3 := by
  rw [addEnergy]
  let Q : Finset ((ℝ × ℝ) × ℝ × ℝ) :=
    {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 + x.2.1 = x.1.2 + x.2.2}
  let f : ((ℝ × ℝ) × ℝ × ℝ) → ℝ × ℝ × ℝ := fun x ↦ (x.1.1, x.1.2, x.2.1)
  have hinj : Set.InjOn f (Q : Set _) := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ h₁ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ h₂ hfeq
    simp only [Q, mem_coe, mem_filter] at h₁ h₂
    simp only [f, Prod.mk.injEq] at hfeq
    rcases hfeq with ⟨rfl, rfl, rfl⟩
    have : b₂ = b₂' := by linarith [h₁.2, h₂.2]
    subst this; rfl
  have hmaps : Set.MapsTo f (Q : Set _) ((A ×ˢ A ×ˢ A : Finset (ℝ × ℝ × ℝ)) : Set _) := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ h
    simp only [Q, mem_coe, mem_filter, mem_product] at h
    exact mem_coe.mpr (mem_product.mpr ⟨h.1.1.1, mem_product.mpr ⟨h.1.1.2, h.1.2.1⟩⟩)
  calc
    #Q ≤ #(A ×ˢ A ×ˢ A) := card_le_card_of_injOn f hmaps hinj
    _ = #A ^ 3 := by simp [pow_succ, mul_assoc]

/-- Unconditional trivial additive energy exponent `θ = 3` for all additively convex finite sets. -/
theorem hasConvexAddEnergyBound_three : HasConvexAddEnergyBound 3 := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun A _ ↦ ?_⟩
  rw [one_mul]
  by_cases hA0 : #A = 0
  · rw [card_eq_zero.mp hA0]; simp only [addEnergy_empty_left, Nat.cast_zero, card_empty]
    positivity
  · have h1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA0
    have hcube : (E[A] : ℝ) ≤ (#A : ℝ) ^ (3 : ℕ) := by exact_mod_cast addEnergy_le_card_cube A
    rw [← Real.rpow_natCast] at hcube
    exact hcube.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; linarith))

/-- The finite geometric progression `{2^0, 2^1, ..., 2^{n-1}} ⊆ ℝ` of the first `n` powers of
`2`. -/
noncomputable def geomTwoFinset (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (fun i : ℕ ↦ (2 : ℝ) ^ i)

/-- Definitional equality unfolding `Finset.geomTwoFinset`. -/
theorem geomTwoFinset_def (n : ℕ) :
    geomTwoFinset n = (Finset.range n).image (fun i : ℕ ↦ (2 : ℝ) ^ i) :=
  rfl

/-- `Finset.geomTwoFinset 0` is empty. -/
@[simp]
theorem geomTwoFinset_zero : geomTwoFinset 0 = ∅ := by simp [geomTwoFinset]

/-- Membership characterization for `Finset.geomTwoFinset`. -/
@[simp]
theorem mem_geomTwoFinset_iff {n : ℕ} {x : ℝ} :
    x ∈ geomTwoFinset n ↔ ∃ i < n, (2 : ℝ) ^ i = x := by simp [geomTwoFinset]

/-- Cardinality of `Finset.geomTwoFinset n` is `n`. -/
@[simp]
theorem card_geomTwoFinset (n : ℕ) : #(geomTwoFinset n) = n := by
  rw [geomTwoFinset, card_image_of_injective _
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective, card_range]

/-- The powers-of-two finset `{1, 2, 4, ..., 2^{n-1}}` is additively convex. -/
theorem isAddConvex_geomTwoFinset (n : ℕ) : (geomTwoFinset n).IsAddConvex := by
  rw [geomTwoFinset, isAddConvex_image_range_iff]
  · intro i _
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    rw [pow_succ (2 : ℝ) (i + 1), pow_succ (2 : ℝ) i]; linarith
  · intro i j hij _; exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hij

/-- Powers of `2` form an additive Sidon set: any solution `a + b = c + d` in `geomTwoFinset n`
is a permutation of the summands. -/
theorem geomTwoFinset_add_eq_iff {n : ℕ} {a b c d : ℝ}
    (ha : a ∈ geomTwoFinset n) (hb : b ∈ geomTwoFinset n)
    (hc : c ∈ geomTwoFinset n) (hd : d ∈ geomTwoFinset n) :
    a + b = c + d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun heq ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring⟩
  rcases mem_geomTwoFinset_iff.mp ha with ⟨i, _, rfl⟩
  rcases mem_geomTwoFinset_iff.mp hb with ⟨j, _, rfl⟩
  rcases mem_geomTwoFinset_iff.mp hc with ⟨k, _, rfl⟩
  rcases mem_geomTwoFinset_iff.mp hd with ⟨l, _, rfl⟩
  have hnat : (2 : ℕ) ^ i + 2 ^ j = 2 ^ k + 2 ^ l := by exact_mod_cast heq
  have aux : ∀ p q r s : ℕ, p ≤ q → r ≤ s → 2 ^ p + 2 ^ q = 2 ^ r + 2 ^ s → p = r ∧ q = s := by
    intro p q r s hpq hrs hsum
    have hqs : q = s := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by omega : 0 < 2) hpq) (2 ^ q)
        have h2 : 2 ^ q + 2 ^ q = 2 ^ (q + 1) := by rw [pow_succ]; omega
        have h3 := Nat.pow_le_pow_right (by omega : 0 < 2) hlt
        have h4 : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
        omega
      · have h1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by omega : 0 < 2) hrs) (2 ^ s)
        have h2 : 2 ^ s + 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ]; omega
        have h3 := Nat.pow_le_pow_right (by omega : 0 < 2) hgt
        have h4 : 0 < 2 ^ p := Nat.pos_of_ne_zero (by positivity)
        omega
    subst hqs
    exact ⟨(pow_right_strictMono₀ (by omega : 1 < 2)).injective (by omega : 2 ^ p = 2 ^ r), rfl⟩
  rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
  · obtain ⟨rfl, rfl⟩ := aux i j k l hij hkl hnat; exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := aux i j l k hij hlk (by omega); exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := aux j i k l hji hkl (by omega); exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := aux j i l k hji hlk (by omega); exact Or.inl ⟨rfl, rfl⟩

/-- The set of the first `n` squares `{0^2, 1^2, ..., (n-1)^2} ⊆ ℝ` is additively convex. -/
theorem isAddConvex_image_sq_range (n : ℕ) :
    ((Finset.range n).image (fun i : ℕ ↦ (i : ℝ) ^ 2)).IsAddConvex := by
  rw [isAddConvex_image_range_iff]
  · intro i _; push_cast; nlinarith
  · intro i j hij _; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; nlinarith

/-- Sharpness of the conjectured exponent `2`: no exponent `θ < 2` satisfies
`Finset.HasConvexAddEnergyBound θ`, since `E[A] ≥ |A|^2` already holds for every convex
`Finset.geomTwoFinset n`. -/
theorem not_hasConvexAddEnergyBound_of_lt_two {θ : ℝ} (hθ : θ < 2) :
    ¬ HasConvexAddEnergyBound θ := by
  intro h
  let ε : ℝ := (2 - θ) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C, hC, hbound⟩ := h ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (C ^ (1 / ε)))
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith [(le_max_left 1 (C ^ (1 / ε))).trans_lt hn]
  have hnC : C ^ (1 / ε) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hA := hbound (geomTwoFinset n) (isAddConvex_geomTwoFinset n)
  rw [card_geomTwoFinset] at hA
  have hlow : (n : ℝ) ^ 2 ≤ (E[geomTwoFinset n] : ℝ) := by
    have := le_addEnergy_self (s := geomTwoFinset n)
    rw [card_geomTwoFinset] at this; exact_mod_cast this
  have hcomp : (n : ℝ) ^ (2 : ℝ) ≤ C * (n : ℝ) ^ (θ + ε) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hlow.trans hA
  have hexp : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ ε * (n : ℝ) ^ (θ + ε) := by
    rw [← Real.rpow_add hnpos]; congr 1; dsimp only [ε]; ring
  rw [hexp] at hcomp
  have hleC : (n : ℝ) ^ ε ≤ C := le_of_mul_le_mul_right hcomp (Real.rpow_pos_of_pos hnpos _)
  have hC_lt : C < (n : ℝ) ^ ε := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hnC hε
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
  exact hC_lt.not_ge hleC

/-! ### Nontrivial Positive, Negative, and Non-Hereditariness Witnesses -/

/-- `{1, 2, 4} ⊆ ℤ` is an explicit nontrivial additively convex finite set. -/
theorem isAddConvex_witness_int : ({1, 2, 4} : Finset ℤ).IsAddConvex := by
  rw [isAddConvex_triple_iff (by omega) (by omega)]; omega

/-- `{1, 2, 3} ⊆ ℤ` is an explicit nontrivial non-convex finite set. -/
theorem not_isAddConvex_witness_int : ¬ ({1, 2, 3} : Finset ℤ).IsAddConvex := by
  rw [isAddConvex_triple_iff (by omega) (by omega)]; omega

/-- Non-vacuity and non-tautology witnesses for `Finset.IsAddConvex` on `ℤ`. -/
theorem exists_isAddConvex_and_not_isAddConvex_int :
    (∃ A : Finset ℤ, A.IsAddConvex) ∧ (∃ A : Finset ℤ, ¬ A.IsAddConvex) :=
  ⟨⟨{1, 2, 4}, isAddConvex_witness_int⟩, ⟨{1, 2, 3}, not_isAddConvex_witness_int⟩⟩

/-- Additive convexity is not hereditary under taking subsets: `{1, 2, 4, 7, 11} ⊆ ℤ` is
additively convex while its subset `{1, 4, 7}` is not. -/
theorem isAddConvex_subset_not_isAddConvex_witness_int :
    ({1, 2, 4, 7, 11} : Finset ℤ).IsAddConvex ∧
      ({1, 4, 7} : Finset ℤ) ⊆ {1, 2, 4, 7, 11} ∧
      ¬ ({1, 4, 7} : Finset ℤ).IsAddConvex := by
  refine ⟨?_, by decide, ?_⟩
  · let f : Fin 5 → ℤ := ![1, 2, 4, 7, 11]
    have hf : StrictMono f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
    have himg : ({1, 2, 4, 7, 11} : Finset ℤ) = Finset.univ.image f := by
      ext x
      simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ,
        IsEmpty.exists_iff, or_false, f]
      simp [eq_comm]
    rw [himg, isAddConvex_image_univ_iff hf]
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [f]
  · rw [isAddConvex_triple_iff (by omega) (by omega)]; omega

end AdditiveEnergy

end Finset
