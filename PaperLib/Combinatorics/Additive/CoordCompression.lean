module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Function.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Coordinate Compression and Discrete Down-Sets

This module develops coordinate compression for finite subsets of `ι → R`, where `ι` is a finite
index type and `R` is a strictly ordered semiring (such as `ℤ`, `ℚ`, `ℝ`, or `ℕ`), following the
discrete additive-combinatorics framework of Kleitman, Bollobás–Leader, and Green–Tao:

1. **One-dimensional ordered additive lower bound**: `Finset.card_add_ge_card_add_card_sub_one`
   and `Finset.card_add_card_le_card_add_add_one` prove `#A + #B - 1 ≤ #(A + B)` for nonempty
   finite subsets `A, B` of any linearly ordered cancellative commutative additive monoid `G`,
   together with the sharpness witness `Finset.card_add_ge_card_add_card_sub_one_witness`.
2. **Coordinate down-sets and sumset closure**: `Finset.IsCoordDownSet i A` requires each fiber
   along coordinate `i` to form an initial segment `{0, ..., n}` inside `ℕ ⊆ R`, and
   `Finset.IsDownSet A` requires this in every coordinate. We characterize `IsDownSet A` as
   integrality (`ι → ℕ`) together with downward closure under the pointwise order
   (`Finset.isDownSet_iff_natCast`, `Finset.isDownSet_iff_exists_nat_and_le`), and prove that
   pointwise sumsets preserve both `IsCoordDownSet` and `IsDownSet` (`Finset.IsCoordDownSet.add`,
   `Finset.IsDownSet.add`).
3. **Coordinate fibers and one-coordinate compression**: `Finset.coordFiber i u A` extracts the
   values of `x i` for `x ∈ A` agreeing with `u` away from `i`, and `Finset.coordCompress i A`
   replaces each nonempty fiber by `{0, ..., k - 1}` of the same cardinality. We prove
   `Finset.isCoordDownSet_coordCompress`, `Finset.card_coordCompress`, preservation of
   `IsCoordDownSet j` for `j ≠ i` (`Finset.IsCoordDownSet.coordCompress`), preservation of the
   Boolean cube `{0, 1}^ι` (`Finset.subset_coordCompress_of_boolCube`), and non-increase of
   sumset cardinality (`Finset.card_add_coordCompress_le`).
4. **Iterated compression and natural-number bridge**: `Finset.compressAlong` and
   `Finset.fullCoordCompress` iterate coordinate compression across a list of coordinates (or
   `Fin d`), producing a down-set of the same cardinality, with no larger sumset, preserving the
   Boolean cube, and pulling back via `Finset.exists_natFinset_of_isDownSet` and
   `Finset.exists_natFinset_add_of_isDownSet` to downward-closed subsets of `ι → ℕ`.
5. **Concrete witnesses**: `Finset.fullCoordCompress_int2_witness`,
   `Finset.fullCoordCompress_boolCube_int2_witness`, and `Finset.fullCoordCompress_real2_witness`
   verify strict sumset compression drops, Boolean-cube preservation, and `ℝ`-valued inputs.

## Main declarations

* `Finset.card_add_ge_card_add_card_sub_one`, `Finset.card_add_card_le_card_add_add_one`,
  `Finset.card_add_ge_card_add_card_sub_one_witness`: 1D ordered sumset lower bound and witness.
* `Finset.IsCoordDownSet`, `Finset.isCoordDownSet_def`, `Finset.isCoordDownSet_iff`,
  `Finset.isCoordDownSet_empty`, `Finset.IsDownSet`, `Finset.isDownSet_def`,
  `Finset.isDownSet_iff`, `Finset.isDownSet_empty`, `Finset.isDownSet_iff_natCast`,
  `Finset.isDownSet_iff_exists_nat_and_le`, `Finset.IsCoordDownSet.add`, `Finset.IsDownSet.add`:
  coordinate down-sets and sumset closure.
* `Finset.coordFiber`, `Finset.coordFiber_def`, `Finset.mem_coordFiber`,
  `Finset.coordFiber_empty`, `Finset.coordFiber_congr`, `Finset.coordFiber_update`,
  `Finset.card_coordFiber`: coordinate fiber API.
* `Finset.coordCompress`, `Finset.coordCompress_def`, `Finset.mem_coordCompress`,
  `Finset.coordCompress_empty`, `Finset.coordFiber_coordCompress`,
  `Finset.card_coordFiber_coordCompress`, `Finset.isCoordDownSet_coordCompress`,
  `Finset.card_coordCompress`, `Finset.IsCoordDownSet.coordCompress`,
  `Finset.subset_coordCompress_of_boolCube`, `Finset.card_add_coordCompress_le`,
  `Finset.card_add_self_coordCompress_le`: single-coordinate compression and sumset inequality.
* `Finset.compressAlong`, `Finset.compressAlong_def`, `Finset.compressAlong_nil`,
  `Finset.compressAlong_cons`, `Finset.fullCoordCompress`, `Finset.fullCoordCompress_def`,
  `Finset.isCoordDownSet_compressAlong_of_mem`, `Finset.IsCoordDownSet.compressAlong`,
  `Finset.isDownSet_compressAlong`, `Finset.isDownSet_fullCoordCompress`,
  `Finset.card_compressAlong`, `Finset.card_fullCoordCompress`, `Finset.card_add_compressAlong_le`,
  `Finset.card_add_self_compressAlong_le`, `Finset.card_add_fullCoordCompress_le`,
  `Finset.card_add_self_fullCoordCompress_le`, `Finset.subset_compressAlong_of_boolCube`,
  `Finset.subset_fullCoordCompress_of_boolCube`, `Finset.exists_natFinset_of_isDownSet`,
  `Finset.exists_natFinset_add_of_isDownSet`: iterated compression and `ℕ`-down-set bridge.
* `Finset.fullCoordCompress_int2_witness`, `Finset.fullCoordCompress_boolCube_int2_witness`,
  `Finset.fullCoordCompress_real2_witness`: concrete non-vacuity and sharpness witnesses.

## References

* Jeck Lim, Akshat Mudgal, Cosmin Pohoata, Xuancheng Shao, *On exponential Freiman dimension*,
  arXiv:2512.14403 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

/-! ### 1. One-Dimensional Ordered Additive Lower Bound -/

section OrderedAdditiveBound

/-- For nonempty finite subsets `A` and `B` of a linearly ordered cancellative additive
commutative monoid `G`, `#A + #B - 1 ≤ #(A + B)`. -/
theorem card_add_ge_card_add_card_sub_one {G : Type*} [AddCommMonoid G] [LinearOrder G]
    [IsOrderedCancelAddMonoid G] {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B - 1 ≤ #(A + B) := by
  let a₀ := A.min' hA
  let b₁ := B.max' hB
  let S₁ := A.image (· + b₁)
  let S₂ := (B.erase b₁).image (a₀ + ·)
  have hS₁ : S₁ ⊆ A + B := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact add_mem_add ha (max'_mem B hB)
  have hS₂ : S₂ ⊆ A + B := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    exact add_mem_add (min'_mem A hA) (mem_of_mem_erase hb)
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz₁
    obtain ⟨b, hb, hab⟩ := mem_image.mp hz₂
    have ha₀ : a₀ ≤ a := min'_le A a ha
    have hb₁ : b < b₁ :=
      lt_of_le_of_ne (le_max' B b (mem_of_mem_erase hb)) (ne_of_mem_erase hb)
    have hlt : a₀ + b < a + b₁ := add_lt_add_of_le_of_lt ha₀ hb₁
    exact hlt.ne hab
  have hc₁ : #S₁ = #A := card_image_of_injective A (add_left_injective b₁)
  have hc₂ : #S₂ = #B - 1 := by
    rw [card_image_of_injective _ (add_right_injective a₀), card_erase_of_mem (max'_mem B hB)]
  have hle : #(S₁ ∪ S₂) ≤ #(A + B) := card_le_card (union_subset hS₁ hS₂)
  rw [card_union_of_disjoint hdisj, hc₁, hc₂] at hle
  have hBpos : 1 ≤ #B := hB.card_pos
  omega

/-- Equivalent sumset lower bound `#A + #B ≤ #(A + B) + 1` for nonempty finite subsets `A, B` of a
linearly ordered cancellative additive commutative monoid `G`. -/
theorem card_add_card_le_card_add_add_one {G : Type*} [AddCommMonoid G] [LinearOrder G]
    [IsOrderedCancelAddMonoid G] {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B ≤ #(A + B) + 1 := by
  have h := card_add_ge_card_add_card_sub_one hA hB
  omega

/-- Sharpness witness for `Finset.card_add_ge_card_add_card_sub_one` over `ℤ`:
`{0, 1} + {0, 1} = {0, 1, 2}` attains equality `2 + 2 - 1 = 3`. -/
theorem card_add_ge_card_add_card_sub_one_witness :
    let A : Finset ℤ := {0, 1}
    A.Nonempty ∧ #A + #A - 1 = #(A + A) ∧ A + A = {0, 1, 2} := by
  decide

end OrderedAdditiveBound

/-! ### 2. Coordinate Down-Sets and Sumset Closure -/

section DownSet

/-- A finite set `A ⊆ ι → R` is a coordinate down-set in coordinate `i` if every `x ∈ A` has
`x i = (n : R)` for some `n : ℕ` and `Function.update x i (m : R) ∈ A` for all `m ≤ n`. -/
def IsCoordDownSet {ι R : Type*} [DecidableEq ι] [NatCast R]
    (i : ι) (A : Finset (ι → R)) : Prop :=
  ∀ x ∈ A, ∃ n : ℕ, x i = (n : R) ∧ ∀ m ≤ n, Function.update x i (m : R) ∈ A

/-- Definitional unfolding of `Finset.IsCoordDownSet`. -/
theorem isCoordDownSet_def {ι R : Type*} [DecidableEq ι] [NatCast R]
    (i : ι) (A : Finset (ι → R)) :
    IsCoordDownSet i A =
      (∀ x ∈ A, ∃ n : ℕ, x i = (n : R) ∧ ∀ m ≤ n, Function.update x i (m : R) ∈ A) :=
  (rfl)

/-- Characterization of `Finset.IsCoordDownSet`. -/
@[simp, grind =]
theorem isCoordDownSet_iff {ι R : Type*} [DecidableEq ι] [NatCast R]
    {i : ι} {A : Finset (ι → R)} :
    IsCoordDownSet i A ↔
      ∀ x ∈ A, ∃ n : ℕ, x i = (n : R) ∧ ∀ m ≤ n, Function.update x i (m : R) ∈ A :=
  Iff.rfl

/-- The empty finset is a coordinate down-set in every coordinate. -/
theorem isCoordDownSet_empty {ι R : Type*} [DecidableEq ι] [NatCast R] (i : ι) :
    IsCoordDownSet i (∅ : Finset (ι → R)) := by
  simp

/-- A finite set `A ⊆ ι → R` is a down-set if it is a coordinate down-set in every coordinate. -/
def IsDownSet {ι R : Type*} [DecidableEq ι] [NatCast R] (A : Finset (ι → R)) : Prop :=
  ∀ i, IsCoordDownSet i A

/-- Definitional unfolding of `Finset.IsDownSet`. -/
theorem isDownSet_def {ι R : Type*} [DecidableEq ι] [NatCast R] (A : Finset (ι → R)) :
    IsDownSet A = ∀ i, IsCoordDownSet i A :=
  (rfl)

/-- Characterization of `Finset.IsDownSet`. -/
@[simp, grind =]
theorem isDownSet_iff {ι R : Type*} [DecidableEq ι] [NatCast R] {A : Finset (ι → R)} :
    IsDownSet A ↔ ∀ i, IsCoordDownSet i A :=
  Iff.rfl

/-- The empty finset is a down-set. -/
theorem isDownSet_empty {ι R : Type*} [DecidableEq ι] [NatCast R] :
    IsDownSet (∅ : Finset (ι → R)) := by
  simp

private lemma update_ite_mem {ι R : Type*} [DecidableEq ι] [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Finset (ι → R)} (hA : IsDownSet A) {x : ι → R} (hx : x ∈ A)
    {u v : ι → ℕ} (hxu : x = fun i ↦ (u i : R)) (hvu : ∀ i, v i ≤ u i) (s : Finset ι) :
    (fun i ↦ if i ∈ s then (v i : R) else x i) ∈ A := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hx
  | @insert a s has ih =>
    obtain ⟨n, hwa, hdown⟩ := (isDownSet_iff.mp hA a) _ ih
    have hwa' : (fun i ↦ if i ∈ s then (v i : R) else x i) a = (u a : R) := by
      simp [has, hxu]
    have hna : n = u a := Nat.cast_injective (hwa.symm.trans hwa')
    have hmem := hdown (v a) (hna ▸ hvu a)
    convert hmem using 1
    ext i
    by_cases hia : i = a
    · subst hia
      simp
    · simp [hia]

private lemma finite_support_of_isDownSet {ι R : Type*} [DecidableEq ι] [AddMonoidWithOne R]
    {A : Finset (ι → R)} (hA : IsDownSet A) {x : ι → R} (hx : x ∈ A) :
    {i : ι | x i ≠ 0}.Finite := by
  have hinj : Function.Injective fun i : {i : ι // x i ≠ 0} ↦
      (⟨Function.update x i.val (0 : R), by
        obtain ⟨n, _, hdown⟩ := (isDownSet_iff.mp hA i.val) x hx
        simpa using hdown 0 (Nat.zero_le n)⟩ : {y : ι → R // y ∈ A}) := by
    intro i₁ i₂ hEq
    by_contra hne
    have hne' : i₁.val ≠ i₂.val := fun h ↦ hne (Subtype.ext h)
    have hval := congr_fun (congr_arg Subtype.val hEq) i₁.val
    dsimp only at hval
    have hlhs : Function.update x i₁.val (0 : R) i₁.val = 0 := Function.update_self _ _ _
    have hrhs : Function.update x i₂.val (0 : R) i₁.val = x i₁.val :=
      Function.update_of_ne hne' (0 : R) x
    rw [hlhs, hrhs] at hval
    exact i₁.property hval.symm
  exact Finite.of_injective _ hinj

/-- A finite set `A ⊆ ι → R` is a down-set if and only if every element of `A` takes values in
`ℕ` and `A` is closed downward under `≤` among `ℕ`-valued tuples. -/
theorem isDownSet_iff_natCast {ι R : Type*} [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Finset (ι → R)} :
    IsDownSet A ↔
      (∀ x ∈ A, ∃ u : ι → ℕ, x = fun i ↦ (u i : R)) ∧
      (∀ x ∈ A, ∀ y : ι → R, (∃ v : ι → ℕ, y = fun i ↦ (v i : R)) → y ≤ x → y ∈ A) := by
  classical
  constructor
  · intro hA
    have hnat : ∀ x ∈ A, ∃ u : ι → ℕ, x = fun i ↦ (u i : R) := by
      intro x hx
      have hcoord : ∀ i, ∃ n : ℕ, x i = (n : R) := fun i ↦ by
        obtain ⟨n, hn, _⟩ := (isDownSet_iff.mp hA i) x hx
        exact ⟨n, hn⟩
      choose u hu using hcoord
      exact ⟨u, funext hu⟩
    refine ⟨hnat, ?_⟩
    rintro x hx y ⟨v, rfl⟩ hyx
    obtain ⟨u, rfl⟩ := hnat x hx
    have hvu : ∀ i, v i ≤ u i := fun i ↦ Nat.cast_le.mp (hyx i)
    have hfin := finite_support_of_isDownSet hA hx
    have hmem := update_ite_mem hA hx rfl hvu hfin.toFinset
    convert hmem using 1
    ext i
    split_ifs with his
    · rfl
    · have hi0 : (u i : R) = 0 := by
        by_contra hne
        exact his (hfin.mem_toFinset.mpr hne)
      have hu0 : u i = 0 := Nat.cast_eq_zero.mp hi0
      have hv0 : v i = 0 := Nat.eq_zero_of_le_zero (hu0 ▸ hvu i)
      rw [hu0, hv0]
  · rintro ⟨hnat, hdown⟩ i x hx
    obtain ⟨u, rfl⟩ := hnat x hx
    refine ⟨u i, rfl, fun m hm ↦ ?_⟩
    refine hdown (fun j ↦ (u j : R)) hx (Function.update (fun j ↦ (u j : R)) i (m : R))
      ⟨Function.update u i m, ?_⟩ ?_
    · ext j
      by_cases hj : j = i <;> simp [hj]
    · intro j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        exact Nat.cast_le.mpr hm
      · simp [hj]

/-- Equivalent `ℕ`-tuple characterization of `Finset.IsDownSet`: every element of `A` lies in the
image of `ι → ℕ`, and `A` is downward closed in `ι → ℕ`. -/
theorem isDownSet_iff_exists_nat_and_le {ι R : Type*} [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Finset (ι → R)} :
    IsDownSet A ↔
      (∀ x ∈ A, ∃ u : ι → ℕ, x = fun i ↦ (u i : R)) ∧
      (∀ u v : ι → ℕ, (fun i ↦ (u i : R)) ∈ A → v ≤ u → (fun i ↦ (v i : R)) ∈ A) := by
  rw [isDownSet_iff_natCast]
  constructor
  · rintro ⟨hnat, hdown⟩
    refine ⟨hnat, fun u v hu hvu ↦ ?_⟩
    exact hdown _ hu _ ⟨v, rfl⟩ fun i ↦ Nat.cast_le.mpr (hvu i)
  · rintro ⟨hnat, hdown⟩
    refine ⟨hnat, ?_⟩
    rintro x hx y ⟨v, rfl⟩ hyx
    obtain ⟨u, rfl⟩ := hnat x hx
    exact hdown u v hx fun i ↦ Nat.cast_le.mp (hyx i)

/-- The pointwise sumset of two coordinate down-sets in coordinate `i` is again a coordinate
down-set in coordinate `i`. -/
theorem IsCoordDownSet.add {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [DecidableEq R] {i : ι} {A B : Finset (ι → R)}
    (hA : IsCoordDownSet i A) (hB : IsCoordDownSet i B) :
    IsCoordDownSet i (A + B) := by
  rw [isCoordDownSet_iff] at hA hB ⊢
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
  obtain ⟨na, hna, hdownA⟩ := hA a ha
  obtain ⟨nb, hnb, hdownB⟩ := hB b hb
  refine ⟨na + nb, ?_, ?_⟩
  · simp [hna, hnb, Nat.cast_add]
  · intro m hm
    let c : ℕ := min m na
    let c' : ℕ := m - c
    have hcA : c ≤ na := min_le_right m na
    have hcB : c' ≤ nb := by omega
    have hsum : c + c' = m := by omega
    have ha' : Function.update a i (c : R) ∈ A := hdownA c hcA
    have hb' : Function.update b i (c' : R) ∈ B := hdownB c' hcB
    have heq : Function.update (a + b) i (m : R) =
        Function.update a i (c : R) + Function.update b i (c' : R) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [← Nat.cast_add, hsum]
      · simp [hj]
    rw [heq]
    exact add_mem_add ha' hb'

/-- The pointwise sumset of two down-sets is again a down-set. -/
theorem IsDownSet.add {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [DecidableEq R] {A B : Finset (ι → R)}
    (hA : IsDownSet A) (hB : IsDownSet B) :
    IsDownSet (A + B) :=
  fun i ↦ (hA i).add (hB i)

end DownSet

/-! ### 3. Coordinate Fibers and One-Coordinate Compression -/

section CoordCompress

/-- The coordinate fiber of `A ⊆ ι → R` along coordinate `i` through `u : ι → R`: the finite set
of values `x i` as `x` ranges over elements of `A` agreeing with `u` off coordinate `i`. -/
def coordFiber {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (i : ι) (u : ι → R) (A : Finset (ι → R)) : Finset R :=
  (A.filter fun x ↦ ∀ j ≠ i, x j = u j).image fun x ↦ x i

/-- Definitional unfolding of `Finset.coordFiber`. -/
theorem coordFiber_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (i : ι) (u : ι → R) (A : Finset (ι → R)) :
    coordFiber i u A = (A.filter fun x ↦ ∀ j ≠ i, x j = u j).image fun x ↦ x i :=
  (rfl)

/-- Membership in `Finset.coordFiber`. -/
@[simp, grind =]
theorem mem_coordFiber {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    {i : ι} {u : ι → R} {A : Finset (ι → R)} {t : R} :
    t ∈ coordFiber i u A ↔ Function.update u i t ∈ A := by
  rw [coordFiber_def, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_filter] at hx
    have hxu : Function.update u i (x i) = x := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj, hx.2 j hj]
    rw [hxu]
    exact hx.1
  · intro ht
    refine ⟨Function.update u i t, mem_filter.mpr ⟨ht, ?_⟩, Function.update_self i t u⟩
    intro j hj
    exact Function.update_of_ne hj t u

/-- Every coordinate fiber of the empty finset is empty. -/
@[simp]
theorem coordFiber_empty {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (i : ι) (u : ι → R) :
    coordFiber i u (∅ : Finset (ι → R)) = ∅ := by
  simp [coordFiber_def]

/-- Two base tuples agreeing off coordinate `i` define the same coordinate fiber. -/
theorem coordFiber_congr {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    {i : ι} {u v : ι → R} (h : ∀ j ≠ i, u j = v j) (A : Finset (ι → R)) :
    coordFiber i u A = coordFiber i v A := by
  ext t
  simp only [mem_coordFiber]
  have huv : Function.update u i t = Function.update v i t := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, h j hj]
  rw [huv]

/-- Updating `u` at coordinate `i` does not change its `i`-coordinate fiber. -/
@[simp]
theorem coordFiber_update {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (i : ι) (u : ι → R) (r : R) (A : Finset (ι → R)) :
    coordFiber i (Function.update u i r) A = coordFiber i u A :=
  coordFiber_congr (fun _ hj ↦ Function.update_of_ne hj r u) A

/-- The cardinality of `coordFiber i u A` equals the cardinality of the filtered fiber
`A.filter fun x ↦ ∀ j ≠ i, x j = u j`. -/
theorem card_coordFiber {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (i : ι) (u : ι → R) (A : Finset (ι → R)) :
    #(coordFiber i u A) = #(A.filter fun x ↦ ∀ j ≠ i, x j = u j) := by
  rw [coordFiber_def, card_image_of_injOn]
  intro x₁ hx₁ x₂ hx₂ hEq
  rw [coe_filter] at hx₁ hx₂
  ext j
  by_cases hj : j = i
  · subst hj
    exact hEq
  · exact (hx₁.2 j hj).trans (hx₂.2 j hj).symm

/-- Single-coordinate compression of `A ⊆ ι → R` along coordinate `i`, replacing each nonempty
`i`-fiber of size `k` by the initial segment `{0, ..., k - 1} ⊆ ℕ ⊆ R`. -/
def coordCompress {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (i : ι) (A : Finset (ι → R)) : Finset (ι → R) :=
  A.biUnion fun u ↦
    (Finset.range (coordFiber i u A).card).image fun t : ℕ ↦ Function.update u i (t : R)

/-- Definitional unfolding of `Finset.coordCompress`. -/
theorem coordCompress_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (i : ι) (A : Finset (ι → R)) :
    coordCompress i A =
      A.biUnion fun u ↦
        (Finset.range (coordFiber i u A).card).image fun t : ℕ ↦ Function.update u i (t : R) :=
  (rfl)

/-- Membership characterization for `Finset.coordCompress`. -/
@[simp, grind =]
theorem mem_coordCompress {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    {i : ι} {A : Finset (ι → R)} {x : ι → R} :
    x ∈ coordCompress i A ↔ ∃ t : ℕ, t < #(coordFiber i x A) ∧ x i = (t : R) := by
  rw [coordCompress_def, mem_biUnion]
  constructor
  · rintro ⟨u, hu, hx⟩
    rw [mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [mem_range] at ht
    refine ⟨t, ?_, Function.update_self i (t : R) u⟩
    simpa [coordFiber_update] using ht
  · rintro ⟨t, ht, hxi⟩
    have hpos : 0 < #(coordFiber i x A) := Nat.zero_lt_of_lt ht
    obtain ⟨r, hr⟩ := card_pos.mp hpos
    rw [mem_coordFiber] at hr
    refine ⟨Function.update x i r, hr, mem_image.mpr ⟨t, mem_range.mpr ?_, ?_⟩⟩
    · simpa [coordFiber_update] using ht
    · ext j
      by_cases hj : j = i
      · subst hj
        simp [hxi]
      · simp [hj]

/-- Compressing the empty finset yields the empty finset. -/
@[simp]
theorem coordCompress_empty {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (i : ι) :
    coordCompress i (∅ : Finset (ι → R)) = ∅ := by
  simp [coordCompress_def]

/-- Each `i`-fiber of `coordCompress i A` is `{0, ..., #(coordFiber i u A) - 1}` cast to `R`. -/
theorem coordFiber_coordCompress {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NatCast R] [DecidableEq R] (i : ι) (u : ι → R) (A : Finset (ι → R)) :
    coordFiber i u (coordCompress i A) =
      (Finset.range #(coordFiber i u A)).image (Nat.cast : ℕ → R) := by
  ext r
  simp only [mem_coordFiber, mem_coordCompress, coordFiber_update, Function.update_self,
    mem_image, mem_range]
  tauto

/-- Single-coordinate compression preserves every fiber cardinality. -/
theorem card_coordFiber_coordCompress {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (i : ι) (u : ι → R) (A : Finset (ι → R)) :
    #(coordFiber i u (coordCompress i A)) = #(coordFiber i u A) := by
  rw [coordFiber_coordCompress, card_image_of_injective _ Nat.cast_injective, card_range]

/-- Compressing along coordinate `i` produces a coordinate down-set in coordinate `i`. -/
theorem isCoordDownSet_coordCompress {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NatCast R] [DecidableEq R] (i : ι) (A : Finset (ι → R)) :
    IsCoordDownSet i (coordCompress i A) := by
  rw [isCoordDownSet_iff]
  intro x hx
  obtain ⟨t, ht, hxi⟩ := mem_coordCompress.mp hx
  refine ⟨t, hxi, fun m hm ↦ mem_coordCompress.mpr ?_⟩
  refine ⟨m, ?_, Function.update_self i (m : R) x⟩
  rw [coordFiber_update]
  exact lt_of_le_of_lt hm ht

private lemma card_eq_sum_card_coordFiber {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Zero R] [DecidableEq R] (i : ι) (C : Finset (ι → R)) :
    #C = ∑ w ∈ C.image (fun z ↦ Function.update z i 0), #(coordFiber i w C) := by
  let S := C.image (fun z ↦ Function.update z i 0)
  have hC : C = S.biUnion (fun w ↦ C.filter fun x ↦ ∀ j ≠ i, x j = w j) := by
    ext x
    simp only [mem_biUnion, mem_image, mem_filter, S]
    constructor
    · intro hx
      refine ⟨Function.update x i 0, ⟨x, hx, rfl⟩, hx, fun j hj ↦ ?_⟩
      exact (Function.update_of_ne hj 0 x).symm
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hdisj : (S : Set (ι → R)).PairwiseDisjoint
      (fun w ↦ C.filter fun x ↦ ∀ j ≠ i, x j = w j) := by
    intro w₁ hw₁ w₂ hw₂ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro x hx₁ hx₂
    rw [mem_filter] at hx₁ hx₂
    rw [coe_image] at hw₁ hw₂
    obtain ⟨z₁, _, rfl⟩ := hw₁
    obtain ⟨z₂, _, rfl⟩ := hw₂
    apply hne
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · exact (hx₁.2 j hj).symm.trans (hx₂.2 j hj)
  conv_lhs => rw [hC]
  rw [card_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ ↦ (card_coordFiber i w C).symm

/-- Single-coordinate compression preserves cardinality. -/
theorem card_coordCompress {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R] (i : ι) (A : Finset (ι → R)) :
    #(coordCompress i A) = #A := by
  let A' := coordCompress i A
  have himg : A'.image (fun z ↦ Function.update z i 0) =
      A.image (fun z ↦ Function.update z i 0) := by
    ext w
    simp only [mem_image, A']
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, ht, _⟩ := mem_coordCompress.mp hx
      obtain ⟨r, hr⟩ := card_pos.mp (Nat.zero_lt_of_lt ht)
      rw [mem_coordFiber] at hr
      refine ⟨Function.update x i r, hr, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    · rintro ⟨u, hu, rfl⟩
      have hpos : 0 < #(coordFiber i u A) :=
        card_pos.mpr ⟨u i, mem_coordFiber.mpr (by simpa using hu)⟩
      refine ⟨Function.update u i ((0 : ℕ) : R), mem_coordCompress.mpr ⟨0, ?_, ?_⟩, ?_⟩
      · simpa [coordFiber_update] using hpos
      · simp
      · ext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
  rw [card_eq_sum_card_coordFiber i A', card_eq_sum_card_coordFiber i A, himg]
  refine Finset.sum_congr rfl fun w _ ↦ card_coordFiber_coordCompress i w A

/-- Compressing along coordinate `i` preserves `IsCoordDownSet j` for every `j ≠ i`. -/
theorem IsCoordDownSet.coordCompress {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    {i j : ι} (hji : j ≠ i) {A : Finset (ι → R)} (hA : IsCoordDownSet j A) :
    IsCoordDownSet j (Finset.coordCompress i A) := by
  rw [isCoordDownSet_iff] at hA ⊢
  intro x hx
  obtain ⟨t, ht, hxi⟩ := mem_coordCompress.mp hx
  obtain ⟨r₀, hr₀⟩ := card_pos.mp (Nat.zero_lt_of_lt ht)
  rw [mem_coordFiber] at hr₀
  obtain ⟨n, hnj, _⟩ := hA (Function.update x i r₀) hr₀
  have hxj : x j = (n : R) := by
    simpa [Function.update_of_ne hji] using hnj
  refine ⟨n, hxj, fun m hm ↦ mem_coordCompress.mpr ?_⟩
  let y := Function.update x j (m : R)
  have hsub : coordFiber i x A ⊆ coordFiber i y A := by
    intro s hs
    rw [mem_coordFiber] at hs ⊢
    obtain ⟨ns, hns, hdowns⟩ := hA (Function.update x i s) hs
    have hns' : (ns : R) = (n : R) := by
      calc
        (ns : R) = (Function.update x i s) j := hns.symm
        _ = x j := Function.update_of_ne hji s x
        _ = (n : R) := hxj
    have hns_eq : ns = n := Nat.cast_injective hns'
    have hmem := hdowns m (hns_eq ▸ hm)
    rwa [Function.update_comm hji.symm] at hmem
  refine ⟨t, lt_of_lt_of_le ht (card_le_card hsub), ?_⟩
  simpa [y, Function.update_of_ne hji.symm] using hxi

/-- If `A` contains the Boolean cube `{0, 1}^ι`, then `coordCompress i A` still contains
`{0, 1}^ι`. -/
theorem subset_coordCompress_of_boolCube {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R] {i : ι} {A : Finset (ι → R)}
    (hA : ∀ x : ι → R, (∀ k, x k = 0 ∨ x k = 1) → x ∈ A) :
    ∀ x : ι → R, (∀ k, x k = 0 ∨ x k = 1) → x ∈ coordCompress i A := by
  intro x hx
  have h01 : ({0, 1} : Finset R) ⊆ coordFiber i x A := by
    intro r hr
    rw [mem_coordFiber]
    refine hA (Function.update x i r) fun k ↦ ?_
    by_cases hk : k = i
    · subst hk
      simpa using hr
    · simpa [hk] using hx k
  have hne : (0 : R) ≠ 1 := zero_ne_one
  have htwo : 2 ≤ #(coordFiber i x A) := by
    simpa [card_pair hne] using card_le_card h01
  rcases hx i with h0 | h1
  · exact mem_coordCompress.mpr ⟨0, by omega, by simpa using h0⟩
  · exact mem_coordCompress.mpr ⟨1, by omega, by simpa using h1⟩

private lemma card_coordFiber_add_coordCompress_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : ι) (w : ι → R) (A B : Finset (ι → R)) :
    #(coordFiber i w (coordCompress i A + coordCompress i B)) ≤ #(coordFiber i w (A + B)) := by
  let S := coordFiber i w (coordCompress i A + coordCompress i B)
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [S, hS]
  · let rmax := S.max' hS
    have hrmax : rmax ∈ coordFiber i w (coordCompress i A + coordCompress i B) := max'_mem S hS
    rw [mem_coordFiber] at hrmax
    obtain ⟨a', ha', b', hb', hab⟩ := mem_add.mp hrmax
    obtain ⟨ta, hta, hai⟩ := mem_coordCompress.mp ha'
    obtain ⟨tb, htb, hbi⟩ := mem_coordCompress.mp hb'
    have hrmax_nat : rmax = ((ta + tb : ℕ) : R) := by
      calc
        rmax = (Function.update w i rmax) i := (Function.update_self i rmax w).symm
        _ = (a' + b') i := by rw [hab]
        _ = a' i + b' i := rfl
        _ = ((ta + tb : ℕ) : R) := by simp [hai, hbi, Nat.cast_add]
    have hS_sub : S ⊆ (Finset.range (ta + tb + 1)).image (Nat.cast : ℕ → R) := by
      intro r hr
      have hr' : r ∈ coordFiber i w (coordCompress i A + coordCompress i B) := hr
      rw [mem_coordFiber] at hr'
      obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := mem_add.mp hr'
      obtain ⟨ka, _, ha₁i⟩ := mem_coordCompress.mp ha₁
      obtain ⟨kb, _, hb₁i⟩ := mem_coordCompress.mp hb₁
      have hr_nat : r = ((ka + kb : ℕ) : R) := by
        calc
          r = (Function.update w i r) i := (Function.update_self i r w).symm
          _ = (a₁ + b₁) i := by rw [hab₁]
          _ = a₁ i + b₁ i := rfl
          _ = ((ka + kb : ℕ) : R) := by simp [ha₁i, hb₁i, Nat.cast_add]
      have hle_r : r ≤ rmax := le_max' S r hr
      rw [hr_nat, hrmax_nat] at hle_r
      have hle_k : ka + kb ≤ ta + tb := Nat.cast_le.mp hle_r
      exact mem_image.mpr ⟨ka + kb, mem_range.mpr (by omega), hr_nat.symm⟩
    have hS_le : #S ≤ #(coordFiber i a' A) + #(coordFiber i b' B) - 1 := by
      have hc := card_le_card hS_sub
      have hc' : #((Finset.range (ta + tb + 1)).image (Nat.cast : ℕ → R)) ≤ ta + tb + 1 := by
        simpa [card_range] using card_image_le (f := (Nat.cast : ℕ → R))
          (s := Finset.range (ta + tb + 1))
      omega
    have ha_ne : (coordFiber i a' A).Nonempty := card_pos.mp (Nat.zero_lt_of_lt hta)
    have hb_ne : (coordFiber i b' B).Nonempty := card_pos.mp (Nat.zero_lt_of_lt htb)
    have h1d : #(coordFiber i a' A) + #(coordFiber i b' B) - 1 ≤
        #(coordFiber i a' A + coordFiber i b' B) :=
      card_add_ge_card_add_card_sub_one ha_ne hb_ne
    have hsub_add : coordFiber i a' A + coordFiber i b' B ⊆ coordFiber i w (A + B) := by
      intro z hz
      obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := mem_add.mp hz
      rw [mem_coordFiber] at hs₁ hs₂ ⊢
      have heq : Function.update w i (s₁ + s₂) =
          Function.update a' i s₁ + Function.update b' i s₂ := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp
        · have hjw : (a' + b') j = (Function.update w i rmax) j := congr_fun hab j
          have hjw' : a' j + b' j = w j := by simpa [hj] using hjw
          simp [hj, hjw']
      rw [heq]
      exact add_mem_add hs₁ hs₂
    exact hS_le.trans (h1d.trans (card_le_card hsub_add))

/-- Single-coordinate compression does not increase sumset cardinality:
`#(coordCompress i A + coordCompress i B) ≤ #(A + B)`. -/
theorem card_add_coordCompress_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : ι) (A B : Finset (ι → R)) :
    #(coordCompress i A + coordCompress i B) ≤ #(A + B) := by
  let A' := coordCompress i A
  let B' := coordCompress i B
  let T₁ := (A' + B').image fun z ↦ Function.update z i 0
  let T₂ := (A + B).image fun z ↦ Function.update z i 0
  have hT_sub : T₁ ⊆ T₂ := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    have hpos : 0 < #(coordFiber i (Function.update z i 0) (A' + B')) :=
      card_pos.mpr ⟨z i, mem_coordFiber.mpr (by simpa using hz)⟩
    have hpos₂ : 0 < #(coordFiber i (Function.update z i 0) (A + B)) :=
      lt_of_lt_of_le hpos (card_coordFiber_add_coordCompress_le i (Function.update z i 0) A B)
    obtain ⟨r, hr⟩ := card_pos.mp hpos₂
    rw [mem_coordFiber] at hr
    refine mem_image.mpr ⟨Function.update (Function.update z i 0) i r, hr, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [card_eq_sum_card_coordFiber i (A' + B'), card_eq_sum_card_coordFiber i (A + B)]
  calc
    ∑ w ∈ T₁, #(coordFiber i w (A' + B'))
      ≤ ∑ w ∈ T₂, #(coordFiber i w (A' + B')) :=
        Finset.sum_le_sum_of_subset hT_sub
    _ ≤ ∑ w ∈ T₂, #(coordFiber i w (A + B)) :=
        Finset.sum_le_sum fun w _ ↦ card_coordFiber_add_coordCompress_le i w A B

/-- Single-coordinate compression does not increase doubling sumset cardinality:
`#(coordCompress i A + coordCompress i A) ≤ #(A + A)`. -/
theorem card_add_self_coordCompress_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : ι) (A : Finset (ι → R)) :
    #(coordCompress i A + coordCompress i A) ≤ #(A + A) :=
  card_add_coordCompress_le i A A

end CoordCompress

/-! ### 4. Iterated Compression and Natural-Number Bridge -/

section IteratedCompression

/-- Iterated coordinate compression along a list `l : List ι` of coordinates. -/
def compressAlong {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (l : List ι) (A : Finset (ι → R)) : Finset (ι → R) :=
  l.foldr coordCompress A

/-- Definitional unfolding of `Finset.compressAlong`. -/
theorem compressAlong_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (l : List ι) (A : Finset (ι → R)) :
    compressAlong l A = l.foldr coordCompress A :=
  (rfl)

/-- Iterated compression along the empty list is the identity. -/
@[simp, grind =]
theorem compressAlong_nil {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (A : Finset (ι → R)) :
    compressAlong ([] : List ι) A = A :=
  (rfl)

/-- Iterated compression along `i :: l` compresses `compressAlong l A` along coordinate `i`. -/
@[simp, grind =]
theorem compressAlong_cons {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (i : ι) (l : List ι) (A : Finset (ι → R)) :
    compressAlong (i :: l) A = coordCompress i (compressAlong l A) :=
  (rfl)

/-- Full coordinate compression on `Fin d → R`, compressing along all coordinates in
`List.finRange d`. -/
def fullCoordCompress {R : Type*} [NatCast R] [DecidableEq R]
    (d : ℕ) (A : Finset (Fin d → R)) : Finset (Fin d → R) :=
  compressAlong (List.finRange d) A

/-- Definitional unfolding of `Finset.fullCoordCompress`. -/
theorem fullCoordCompress_def {R : Type*} [NatCast R] [DecidableEq R]
    (d : ℕ) (A : Finset (Fin d → R)) :
    fullCoordCompress d A = compressAlong (List.finRange d) A :=
  (rfl)

/-- Compressing along a list containing `i` yields a coordinate down-set in coordinate `i`. -/
theorem isCoordDownSet_compressAlong_of_mem {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (l : List ι) (A : Finset (ι → R)) {i : ι} (hi : i ∈ l) :
    IsCoordDownSet i (compressAlong l A) := by
  induction l with
  | nil => simp at hi
  | cons j rest ih =>
    rw [compressAlong_cons]
    by_cases hij : i = j
    · subst hij
      exact isCoordDownSet_coordCompress i (compressAlong rest A)
    · have hi' : i ∈ rest := by
        simpa [hij] using hi
      exact (ih hi').coordCompress hij

/-- Iterated coordinate compression preserves `IsCoordDownSet j` for any coordinate `j`. -/
theorem IsCoordDownSet.compressAlong {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (l : List ι) {j : ι} {A : Finset (ι → R)} (hA : IsCoordDownSet j A) :
    IsCoordDownSet j (Finset.compressAlong l A) := by
  induction l with
  | nil => simpa using hA
  | cons i rest ih =>
    rw [compressAlong_cons]
    by_cases hji : j = i
    · subst hji
      exact isCoordDownSet_coordCompress j (Finset.compressAlong rest A)
    · exact ih.coordCompress hji

/-- If `l` covers all coordinates of `ι`, then `compressAlong l A` is a down-set. -/
theorem isDownSet_compressAlong {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (l : List ι) (hl : ∀ i : ι, i ∈ l) (A : Finset (ι → R)) :
    IsDownSet (compressAlong l A) :=
  fun i ↦ isCoordDownSet_compressAlong_of_mem l A (hl i)

/-- Full coordinate compression on `Fin d → R` always produces a down-set. -/
theorem isDownSet_fullCoordCompress {R : Type*} [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (d : ℕ) (A : Finset (Fin d → R)) :
    IsDownSet (fullCoordCompress d A) :=
  isDownSet_compressAlong (List.finRange d) List.mem_finRange A

/-- Iterated coordinate compression preserves cardinality. -/
theorem card_compressAlong {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (l : List ι) (A : Finset (ι → R)) :
    #(compressAlong l A) = #A := by
  induction l with
  | nil => simp
  | cons i rest ih =>
    rw [compressAlong_cons, card_coordCompress, ih]

/-- Full coordinate compression preserves cardinality. -/
theorem card_fullCoordCompress {R : Type*} [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (d : ℕ) (A : Finset (Fin d → R)) :
    #(fullCoordCompress d A) = #A :=
  card_compressAlong (List.finRange d) A

/-- Iterated coordinate compression does not increase sumset cardinality. -/
theorem card_add_compressAlong_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (l : List ι) (A B : Finset (ι → R)) :
    #(compressAlong l A + compressAlong l B) ≤ #(A + B) := by
  induction l with
  | nil => simp
  | cons i rest ih =>
    rw [compressAlong_cons, compressAlong_cons]
    exact (card_add_coordCompress_le i _ _).trans ih

/-- Iterated coordinate compression does not increase doubling sumset cardinality. -/
theorem card_add_self_compressAlong_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (l : List ι) (A : Finset (ι → R)) :
    #(compressAlong l A + compressAlong l A) ≤ #(A + A) :=
  card_add_compressAlong_le l A A

/-- Full coordinate compression does not increase sumset cardinality. -/
theorem card_add_fullCoordCompress_le {R : Type*}
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : ℕ) (A B : Finset (Fin d → R)) :
    #(fullCoordCompress d A + fullCoordCompress d B) ≤ #(A + B) :=
  card_add_compressAlong_le (List.finRange d) A B

/-- Full coordinate compression does not increase doubling sumset cardinality. -/
theorem card_add_self_fullCoordCompress_le {R : Type*}
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : ℕ) (A : Finset (Fin d → R)) :
    #(fullCoordCompress d A + fullCoordCompress d A) ≤ #(A + A) :=
  card_add_fullCoordCompress_le d A A

/-- Iterated coordinate compression preserves containment of the Boolean cube `{0, 1}^ι`. -/
theorem subset_compressAlong_of_boolCube {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (l : List ι) {A : Finset (ι → R)}
    (hA : ∀ x : ι → R, (∀ k, x k = 0 ∨ x k = 1) → x ∈ A) :
    ∀ x : ι → R, (∀ k, x k = 0 ∨ x k = 1) → x ∈ compressAlong l A := by
  induction l with
  | nil => simpa using hA
  | cons i rest ih =>
    rw [compressAlong_cons]
    exact subset_coordCompress_of_boolCube ih

/-- Full coordinate compression preserves containment of the Boolean cube `{0, 1}^d`. -/
theorem subset_fullCoordCompress_of_boolCube {R : Type*}
    [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (d : ℕ) {A : Finset (Fin d → R)}
    (hA : ∀ x : Fin d → R, (∀ k, x k = 0 ∨ x k = 1) → x ∈ A) :
    ∀ x : Fin d → R, (∀ k, x k = 0 ∨ x k = 1) → x ∈ fullCoordCompress d A :=
  subset_compressAlong_of_boolCube (List.finRange d) hA

private lemma cast_pi_injective {ι R : Type*} [AddMonoidWithOne R] [CharZero R] :
    Function.Injective (fun (u : ι → ℕ) (i : ι) ↦ (u i : R)) := by
  intro u v huv
  ext i
  exact Nat.cast_injective (congr_fun huv i)

private lemma image_cast_pi_add {ι R : Type*} [Fintype ι] [Semiring R] [DecidableEq R]
    (A' B' : Finset (ι → ℕ)) :
    (A' + B').image (fun u i ↦ (u i : R)) =
      A'.image (fun u i ↦ (u i : R)) + B'.image (fun u i ↦ (u i : R)) := by
  ext z
  simp only [mem_image, mem_add]
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    refine ⟨fun i ↦ (u i : R), ⟨u, hu, rfl⟩, fun i ↦ (v i : R), ⟨v, hv, rfl⟩, ?_⟩
    ext i
    simp [Nat.cast_add]
  · rintro ⟨x, ⟨u, hu, rfl⟩, y, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨u + v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
    ext i
    simp [Nat.cast_add]

/-- Bridge lemma extracting a downward-closed `A' : Finset (ι → ℕ)` from any down-set
`A : Finset (ι → R)`, preserving cardinality and sumset cardinality. -/
theorem exists_natFinset_of_isDownSet {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Finset (ι → R)}
    (hA : IsDownSet A) :
    ∃ A' : Finset (ι → ℕ),
      A = A'.image (fun u i ↦ (u i : R)) ∧
      #A' = #A ∧
      #(A' + A') = #(A + A) ∧
      ∀ u ∈ A', ∀ v : ι → ℕ, v ≤ u → v ∈ A' := by
  classical
  have hchar := isDownSet_iff_exists_nat_and_le.mp hA
  let A' : Finset (ι → ℕ) :=
    A.attach.image fun x ↦ Classical.choose (hchar.1 x.val x.property)
  have himg : A = A'.image (fun u i ↦ (u i : R)) := by
    ext z
    simp only [mem_image, mem_attach, true_and, Subtype.exists, A']
    constructor
    · intro hz
      refine ⟨Classical.choose (hchar.1 z hz), ⟨z, hz, rfl⟩, ?_⟩
      exact (Classical.choose_spec (hchar.1 z hz)).symm
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      simpa [← Classical.choose_spec (hchar.1 w hw)] using hw
  have hcard : #A' = #A := by
    have hinj := card_image_of_injective A' (cast_pi_injective (ι := ι) (R := R))
    simpa [← himg] using hinj.symm
  have hcard_add : #(A' + A') = #(A + A) := by
    have hinj := card_image_of_injective (A' + A') (cast_pi_injective (ι := ι) (R := R))
    rw [image_cast_pi_add, ← himg] at hinj
    exact hinj.symm
  have hdown : ∀ u ∈ A', ∀ v : ι → ℕ, v ≤ u → v ∈ A' := by
    intro u hu v hvu
    have hcast_u : (fun i ↦ (u i : R)) ∈ A := by
      rw [himg]
      exact mem_image_of_mem _ hu
    have hcast_v : (fun i ↦ (v i : R)) ∈ A := hchar.2 u v hcast_u hvu
    rw [himg] at hcast_v
    obtain ⟨w, hw, hw_eq⟩ := mem_image.mp hcast_v
    have hweq : w = v := cast_pi_injective hw_eq
    exact hweq ▸ hw
  exact ⟨A', himg, hcard, hcard_add, hdown⟩

/-- Two-set bridge lemma extracting downward-closed `A', B' : Finset (ι → ℕ)` from down-sets
`A, B : Finset (ι → R)`, preserving cardinalities and `#(A' + B') = #(A + B)`. -/
theorem exists_natFinset_add_of_isDownSet {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {A B : Finset (ι → R)}
    (hA : IsDownSet A) (hB : IsDownSet B) :
    ∃ A' B' : Finset (ι → ℕ),
      A = A'.image (fun u i ↦ (u i : R)) ∧
      B = B'.image (fun u i ↦ (u i : R)) ∧
      #A' = #A ∧
      #B' = #B ∧
      #(A' + B') = #(A + B) ∧
      (∀ u ∈ A', ∀ v : ι → ℕ, v ≤ u → v ∈ A') ∧
      (∀ u ∈ B', ∀ v : ι → ℕ, v ≤ u → v ∈ B') := by
  obtain ⟨A', hAimg, hAcard, _, hAdown⟩ := exists_natFinset_of_isDownSet hA
  obtain ⟨B', hBimg, hBcard, _, hBdown⟩ := exists_natFinset_of_isDownSet hB
  have hadd : #(A' + B') = #(A + B) := by
    have hinj := card_image_of_injective (A' + B') (cast_pi_injective (ι := ι) (R := R))
    rw [image_cast_pi_add, ← hAimg, ← hBimg] at hinj
    exact hinj.symm
  exact ⟨A', B', hAimg, hBimg, hAcard, hBcard, hadd, hAdown, hBdown⟩

end IteratedCompression

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma fin2_toProd_inj : Function.Injective (fun x : Fin 2 → ℤ ↦ (x 0, x 1)) := by
  intro x y h
  ext i
  fin_cases i
  · exact congr_arg Prod.fst h
  · exact congr_arg Prod.snd h

private lemma eq_vec_fin2 (x : Fin 2 → ℤ) : x = ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

private lemma card_add_fin2_eq_card_prod (S : Finset (Fin 2 → ℤ)) :
    #(S + S) = #(S.image (fun x ↦ (x 0, x 1)) + S.image (fun x ↦ (x 0, x 1))) := by
  let f : (Fin 2 → ℤ) → ℤ × ℤ := fun x ↦ (x 0, x 1)
  have himg : (S + S).image f = S.image f + S.image f := by
    ext p
    simp only [mem_image, mem_add]
    constructor
    · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨pa, ⟨a, ha, rfl⟩, pb, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  rw [← himg, card_image_of_injective _ fin2_toProd_inj]

private lemma update_fin2_0 (a b c : ℤ) :
    Function.update (![a, b] : Fin 2 → ℤ) 0 c = ![c, b] := by
  ext i
  fin_cases i <;> simp

private lemma update_fin2_1 (a b c : ℤ) :
    Function.update (![a, b] : Fin 2 → ℤ) 1 c = ![a, c] := by
  ext i
  fin_cases i <;> simp

private lemma exists_lt_two_natCast {b : ℤ} :
    (∃ t : ℕ, t < 2 ∧ b = (t : ℤ)) ↔ b = 0 ∨ b = 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

private lemma exists_lt_three_natCast {b : ℤ} :
    (∃ t : ℕ, t < 3 ∧ b = (t : ℤ)) ↔ b = 0 ∨ b = 1 ∨ b = 2 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

private lemma fullCoordCompress_fin2_eq (A : Finset (Fin 2 → ℤ)) :
    fullCoordCompress 2 A = coordCompress 0 (coordCompress 1 A) := by
  rw [fullCoordCompress_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, Fin.isValue, Fin.succ_zero_eq_one,
    compressAlong_cons, compressAlong_nil]

/-- Concrete strict sumset compression witness on `Fin 2 → ℤ`: full coordinate compression turns a
non-down-set of cardinality `4` with `#(A + A) = 10` into a down-set of cardinality `4` with
`#(fullCoordCompress 2 A + fullCoordCompress 2 A) = 9 < 10`. -/
theorem fullCoordCompress_int2_witness :
    let A : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![2, 2]}
    ¬ IsDownSet A ∧
      IsDownSet (fullCoordCompress 2 A) ∧
      #(fullCoordCompress 2 A) = 4 ∧
      #(fullCoordCompress 2 A + fullCoordCompress 2 A) = 9 ∧
      #(A + A) = 10 := by
  intro A
  let A₁ : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![2, 0]}
  let B : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![2, 0], ![0, 1]}
  have hA1 : coordCompress 1 A = A₁ := by
    ext x
    rw [eq_vec_fin2 x, mem_coordCompress]
    generalize x 0 = a
    generalize x 1 = b
    have hmem : ∀ r, r ∈ coordFiber 1 ![a, b] A ↔
        (a = 0 ∧ r = 0) ∨ (a = 1 ∧ r = 0) ∨ (a = 0 ∧ r = 1) ∨ (a = 2 ∧ r = 2) := by
      intro r
      rw [mem_coordFiber, update_fin2_1]
      simp [A]
    by_cases ha0 : a = 0
    · subst ha0
      have hfib : coordFiber 1 ![0, b] A = {0, 1} := Finset.ext fun r ↦ by simp [hmem r]
      rw [hfib, show #({0, 1} : Finset ℤ) = 2 by decide]
      simp [exists_lt_two_natCast, A₁]
    · by_cases ha1 : a = 1
      · subst ha1
        have hfib : coordFiber 1 ![1, b] A = {0} := Finset.ext fun r ↦ by simp [hmem r]
        rw [hfib, show #({0} : Finset ℤ) = 1 by rfl]
        simp [A₁]
      · by_cases ha2 : a = 2
        · subst ha2
          have hfib : coordFiber 1 ![2, b] A = {2} := Finset.ext fun r ↦ by simp [hmem r]
          rw [hfib, show #({2} : Finset ℤ) = 1 by rfl]
          simp [A₁]
        · have hfib : coordFiber 1 ![a, b] A = ∅ :=
            Finset.ext fun r ↦ by simp [hmem r, ha0, ha1, ha2]
          rw [hfib, card_empty]
          simp [A₁, ha0, ha1, ha2]
  have hfc : fullCoordCompress 2 A = B := by
    rw [fullCoordCompress_fin2_eq, hA1]
    ext x
    rw [eq_vec_fin2 x, mem_coordCompress]
    generalize x 0 = a
    generalize x 1 = b
    have hmem : ∀ r, r ∈ coordFiber 0 ![a, b] A₁ ↔
        (r = 0 ∧ b = 0) ∨ (r = 1 ∧ b = 0) ∨ (r = 0 ∧ b = 1) ∨ (r = 2 ∧ b = 0) := by
      intro r
      rw [mem_coordFiber, update_fin2_0]
      simp [A₁]
    by_cases hb0 : b = 0
    · subst hb0
      have hfib : coordFiber 0 ![a, 0] A₁ = {0, 1, 2} :=
        Finset.ext fun r ↦ by simp [hmem r]
      rw [hfib, show #({0, 1, 2} : Finset ℤ) = 3 by decide]
      simp [exists_lt_three_natCast, B]
    · by_cases hb1 : b = 1
      · subst hb1
        have hfib : coordFiber 0 ![a, 1] A₁ = {0} := Finset.ext fun r ↦ by simp [hmem r]
        rw [hfib, show #({0} : Finset ℤ) = 1 by rfl]
        simp [B]
      · have hfib : coordFiber 0 ![a, b] A₁ = ∅ :=
          Finset.ext fun r ↦ by simp [hmem r, hb0, hb1]
        rw [hfib, card_empty]
        simp [B, hb0, hb1]
  have hnot : ¬ IsDownSet A := by
    intro h
    obtain ⟨n, hn0, hdown⟩ := (isDownSet_iff.mp h 0) ![2, 2] (by simp [A])
    have hn2 : n = 2 := by
      have : (n : ℤ) = 2 := by simpa using hn0.symm
      omega
    have h12 : Function.update (![2, 2] : Fin 2 → ℤ) 0 (1 : ℤ) ∈ A := hdown 1 (by omega)
    rw [update_fin2_0] at h12
    simp only [A, mem_insert, mem_singleton, Matrix.vecCons_inj] at h12
    omega
  have hAimg : A.image (fun x ↦ (x 0, x 1)) = {(0, 0), (1, 0), (0, 1), (2, 2)} := by
    simp [A]
  have hBimg : B.image (fun x ↦ (x 0, x 1)) = {(0, 0), (1, 0), (2, 0), (0, 1)} := by
    simp [B]
  have hBsum : ({(0, 0), (1, 0), (2, 0), (0, 1)} : Finset (ℤ × ℤ)) +
      {(0, 0), (1, 0), (2, 0), (0, 1)} =
      {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (0, 1), (1, 1), (2, 1), (0, 2)} := by
    ext ⟨p, q⟩
    simp only [mem_add, mem_insert, mem_singleton, Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ha, c, d, hd, rfl, rfl⟩
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        decide
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, 0, by decide, 0, 0, by decide⟩
      · exact ⟨1, 0, by decide, 0, 0, by decide⟩
      · exact ⟨2, 0, by decide, 0, 0, by decide⟩
      · exact ⟨1, 0, by decide, 2, 0, by decide⟩
      · exact ⟨2, 0, by decide, 2, 0, by decide⟩
      · exact ⟨0, 1, by decide, 0, 0, by decide⟩
      · exact ⟨1, 0, by decide, 0, 1, by decide⟩
      · exact ⟨2, 0, by decide, 0, 1, by decide⟩
      · exact ⟨0, 1, by decide, 0, 1, by decide⟩
  have hAsum : ({(0, 0), (1, 0), (0, 1), (2, 2)} : Finset (ℤ × ℤ)) +
      {(0, 0), (1, 0), (0, 1), (2, 2)} =
      {(0, 0), (1, 0), (0, 1), (2, 2), (2, 0), (1, 1), (3, 2), (0, 2), (2, 3), (4, 4)} := by
    ext ⟨p, q⟩
    simp only [mem_add, mem_insert, mem_singleton, Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ha, c, d, hd, rfl, rfl⟩
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        decide
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, 0, by decide, 0, 0, by decide⟩
      · exact ⟨1, 0, by decide, 0, 0, by decide⟩
      · exact ⟨0, 1, by decide, 0, 0, by decide⟩
      · exact ⟨2, 2, by decide, 0, 0, by decide⟩
      · exact ⟨1, 0, by decide, 1, 0, by decide⟩
      · exact ⟨1, 0, by decide, 0, 1, by decide⟩
      · exact ⟨1, 0, by decide, 2, 2, by decide⟩
      · exact ⟨0, 1, by decide, 0, 1, by decide⟩
      · exact ⟨0, 1, by decide, 2, 2, by decide⟩
      · exact ⟨2, 2, by decide, 2, 2, by decide⟩
  have hcardfc : #(fullCoordCompress 2 A) = 4 := by
    rw [hfc, ← card_image_of_injective B fin2_toProd_inj, hBimg]
    decide
  have hBB : #(fullCoordCompress 2 A + fullCoordCompress 2 A) = 9 := by
    rw [hfc, card_add_fin2_eq_card_prod, hBimg, hBsum]
    decide
  have hAA : #(A + A) = 10 := by
    rw [card_add_fin2_eq_card_prod, hAimg, hAsum]
    decide
  exact ⟨hnot, isDownSet_fullCoordCompress 2 A, hcardfc, hBB, hAA⟩

private lemma boolCube_int2_step1 :
    coordCompress 1 ({![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 2]} : Finset (Fin 2 → ℤ)) =
      {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 0]} := by
  let A : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 2]}
  let A₁ : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 0]}
  change coordCompress 1 A = A₁
  ext x
  rw [eq_vec_fin2 x, mem_coordCompress]
  generalize x 0 = a
  generalize x 1 = b
  have hmem : ∀ r, r ∈ coordFiber 1 ![a, b] A ↔
      (a = 0 ∧ r = 0) ∨ (a = 1 ∧ r = 0) ∨ (a = 0 ∧ r = 1) ∨
      (a = 1 ∧ r = 1) ∨ (a = 2 ∧ r = 2) := by
    intro r
    rw [mem_coordFiber, update_fin2_1]
    simp [A]
  by_cases ha0 : a = 0
  · subst ha0
    have hfib : coordFiber 1 ![0, b] A = {0, 1} := Finset.ext fun r ↦ by simp [hmem r]
    rw [hfib, show #({0, 1} : Finset ℤ) = 2 by decide]
    simp [exists_lt_two_natCast, A₁]
  · by_cases ha1 : a = 1
    · subst ha1
      have hfib : coordFiber 1 ![1, b] A = {0, 1} := Finset.ext fun r ↦ by simp [hmem r]
      rw [hfib, show #({0, 1} : Finset ℤ) = 2 by decide]
      simp [exists_lt_two_natCast, A₁]
    · by_cases ha2 : a = 2
      · subst ha2
        have hfib : coordFiber 1 ![2, b] A = {2} := Finset.ext fun r ↦ by simp [hmem r]
        rw [hfib, show #({2} : Finset ℤ) = 1 by rfl]
        simp [A₁]
      · have hfib : coordFiber 1 ![a, b] A = ∅ :=
          Finset.ext fun r ↦ by simp [hmem r, ha0, ha1, ha2]
        rw [hfib, card_empty]
        simp [A₁, ha0, ha1, ha2]

private lemma boolCube_int2_compress :
    fullCoordCompress 2 ({![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 2]} : Finset (Fin 2 → ℤ)) =
      {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1]} := by
  let A₁ : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 0]}
  let B : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1]}
  rw [fullCoordCompress_fin2_eq, boolCube_int2_step1]
  change coordCompress 0 A₁ = B
  ext x
  rw [eq_vec_fin2 x, mem_coordCompress]
  generalize x 0 = a
  generalize x 1 = b
  have hmem : ∀ r, r ∈ coordFiber 0 ![a, b] A₁ ↔
      (r = 0 ∧ b = 0) ∨ (r = 1 ∧ b = 0) ∨ (r = 0 ∧ b = 1) ∨
      (r = 1 ∧ b = 1) ∨ (r = 2 ∧ b = 0) := by
    intro r
    rw [mem_coordFiber, update_fin2_0]
    simp [A₁]
  by_cases hb0 : b = 0
  · subst hb0
    have hfib : coordFiber 0 ![a, 0] A₁ = {0, 1, 2} :=
      Finset.ext fun r ↦ by simp [hmem r]
    rw [hfib, show #({0, 1, 2} : Finset ℤ) = 3 by decide]
    simp [exists_lt_three_natCast, B]
  · by_cases hb1 : b = 1
    · subst hb1
      have hfib : coordFiber 0 ![a, 1] A₁ = {0, 1} :=
        Finset.ext fun r ↦ by simp [hmem r]
      rw [hfib, show #({0, 1} : Finset ℤ) = 2 by decide]
      simp [exists_lt_two_natCast, B]
    · have hfib : coordFiber 0 ![a, b] A₁ = ∅ :=
        Finset.ext fun r ↦ by simp [hmem r, hb0, hb1]
      rw [hfib, card_empty]
      simp [B, hb0, hb1]

private lemma boolCube_int2_compressed_sum :
    ({(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) +
      {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} =
      {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0),
        (0, 1), (1, 1), (2, 1), (3, 1),
        (0, 2), (1, 2), (2, 2)} := by
  ext ⟨p, q⟩
  simp only [mem_add, mem_insert, mem_singleton, Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ha, c, d, hd, rfl, rfl⟩
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, by decide, 0, 0, by decide⟩
    · exact ⟨1, 0, by decide, 0, 0, by decide⟩
    · exact ⟨2, 0, by decide, 0, 0, by decide⟩
    · exact ⟨1, 0, by decide, 2, 0, by decide⟩
    · exact ⟨2, 0, by decide, 2, 0, by decide⟩
    · exact ⟨0, 1, by decide, 0, 0, by decide⟩
    · exact ⟨1, 1, by decide, 0, 0, by decide⟩
    · exact ⟨2, 0, by decide, 0, 1, by decide⟩
    · exact ⟨2, 0, by decide, 1, 1, by decide⟩
    · exact ⟨0, 1, by decide, 0, 1, by decide⟩
    · exact ⟨0, 1, by decide, 1, 1, by decide⟩
    · exact ⟨1, 1, by decide, 1, 1, by decide⟩

private lemma boolCube_int2_orig_sum :
    ({(0, 0), (1, 0), (0, 1), (1, 1), (2, 2)} : Finset (ℤ × ℤ)) +
      {(0, 0), (1, 0), (0, 1), (1, 1), (2, 2)} =
      {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1),
        (0, 2), (1, 2), (2, 2), (3, 2), (2, 3), (3, 3), (4, 4)} := by
  ext ⟨p, q⟩
  simp only [mem_add, mem_insert, mem_singleton, Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ha, c, d, hd, rfl, rfl⟩
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, by decide, 0, 0, by decide⟩
    · exact ⟨1, 0, by decide, 0, 0, by decide⟩
    · exact ⟨1, 0, by decide, 1, 0, by decide⟩
    · exact ⟨0, 1, by decide, 0, 0, by decide⟩
    · exact ⟨1, 1, by decide, 0, 0, by decide⟩
    · exact ⟨1, 0, by decide, 1, 1, by decide⟩
    · exact ⟨0, 1, by decide, 0, 1, by decide⟩
    · exact ⟨0, 1, by decide, 1, 1, by decide⟩
    · exact ⟨2, 2, by decide, 0, 0, by decide⟩
    · exact ⟨1, 0, by decide, 2, 2, by decide⟩
    · exact ⟨0, 1, by decide, 2, 2, by decide⟩
    · exact ⟨1, 1, by decide, 2, 2, by decide⟩
    · exact ⟨2, 2, by decide, 2, 2, by decide⟩

/-- Concrete Boolean-cube and strict sumset compression witness on `Fin 2 → ℤ`: adding `(2, 2)` to
`{0, 1}^2` gives `#A = 5`, `#(A + A) = 13`, while `fullCoordCompress 2 A` preserves `{0, 1}^2`,
keeps cardinality `5`, and drops the doubling sumset size to `12 < 13`. -/
theorem fullCoordCompress_boolCube_int2_witness :
    let A : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 2]}
    (∀ x : Fin 2 → ℤ, (∀ k, x k = 0 ∨ x k = 1) → x ∈ fullCoordCompress 2 A) ∧
      IsDownSet (fullCoordCompress 2 A) ∧
      #(fullCoordCompress 2 A) = 5 ∧
      #(fullCoordCompress 2 A + fullCoordCompress 2 A) = 12 ∧
      #(A + A) = 13 := by
  intro A
  let B : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1]}
  have hfc : fullCoordCompress 2 A = B := boolCube_int2_compress
  have hcube : ∀ x : Fin 2 → ℤ, (∀ k, x k = 0 ∨ x k = 1) → x ∈ A := by
    intro x hx
    rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
      · rw [eq_vec_fin2 x, h0, h1]
        simp [A]
  have hAimg : A.image (fun x ↦ (x 0, x 1)) =
      {(0, 0), (1, 0), (0, 1), (1, 1), (2, 2)} := by
    simp [A]
  have hBimg : B.image (fun x ↦ (x 0, x 1)) =
      {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} := by
    simp [B]
  have hcardfc : #(fullCoordCompress 2 A) = 5 := by
    rw [hfc, ← card_image_of_injective B fin2_toProd_inj, hBimg]
    decide
  have hBB : #(fullCoordCompress 2 A + fullCoordCompress 2 A) = 12 := by
    rw [hfc, card_add_fin2_eq_card_prod, hBimg, boolCube_int2_compressed_sum]
    decide
  have hAA : #(A + A) = 13 := by
    rw [card_add_fin2_eq_card_prod, hAimg, boolCube_int2_orig_sum]
    decide
  refine ⟨?_, isDownSet_fullCoordCompress 2 A, hcardfc, hBB, hAA⟩
  convert subset_fullCoordCompress_of_boolCube 2 hcube

/-- Concrete real-valued compression witness on `Fin 2 → ℝ`: compressing a non-integral finite
subset `{![0, 0], ![1 / 2, 0], ![0, 1]}` yields a down-set of cardinality `3` whose sumset
cardinality is at most `#(A + A)`. -/
theorem fullCoordCompress_real2_witness :
    let A : Finset (Fin 2 → ℝ) := {![0, 0], ![(1 / 2 : ℝ), 0], ![0, 1]}
    ¬ IsDownSet A ∧
      IsDownSet (fullCoordCompress 2 A) ∧
      #(fullCoordCompress 2 A) = 3 ∧
      #(fullCoordCompress 2 A + fullCoordCompress 2 A) ≤ #(A + A) := by
  intro A
  have hnot : ¬ IsDownSet A := by
    intro h
    obtain ⟨n, hn, _⟩ := (isDownSet_iff.mp h 0) ![(1 / 2 : ℝ), 0] (by simp [A])
    have hn' : (n : ℝ) = 1 / 2 := by simpa using hn.symm
    have hlt0 : (0 : ℕ) < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      rw [hn0, Nat.cast_zero] at hn'
      norm_num at hn'
    have h1le : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hlt0
    rw [hn'] at h1le
    norm_num at h1le
  have hcardA : #A = 3 := by
    have h02 : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦ by
      have := congr_fun h 1
      norm_num at this
    simp [A, h02]
  refine ⟨hnot, isDownSet_fullCoordCompress 2 A, ?_, card_add_self_fullCoordCompress_le 2 A⟩
  rw [card_fullCoordCompress]
  exact hcardA

end Witnesses

end Finset
