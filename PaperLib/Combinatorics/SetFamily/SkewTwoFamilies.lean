module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Symmetric Skew Two-Families Theorem

This module formalizes the symmetric skew two-families predicate
`Finset.IsSkewCrossDisjointPairs`, the recursive symmetric skew two-families upper bound
`Finset.skewTwoFamiliesBound`, the inductive proof of the set-pair inequality
`Finset.card_le_skewTwoFamiliesBound` (for Tuza-type unordered cross-intersecting set pairs,
distinct from the directed Frankl–Kalai $\binom{a + b}{a}$ skew Bollobás bound), its `a = b = 2`
specialization (`25`), and `[Nontrivial]` sharpness and counterexample witnesses:

1. **Skew cross-disjoint set-pair families**: `Finset.IsSkewCrossDisjointPairs A B` requires
   `Disjoint (A i) (B i)` for every `i` and
   `¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)` for all distinct `i ≠ j`, together with
   `_def`, `@[simp, grind =] _iff`, `.disjoint`, `.not_disjoint_or`, `.symm`, `.comp_injective`,
   and empty/subsingleton properties.
2. **Recursive bound**: `Finset.skewTwoFamiliesBound a b` defined by `f 0 _ = 1`, `f _ 0 = 1`, and
   `f (a + 1) (b + 1) = 1 + (a + 1) * f (a + 1) b + (b + 1) * f a (b + 1)`, with positivity,
   symmetry, and `Finset.skewTwoFamiliesTwoBound = 25`.
3. **Symmetric skew two-families inequality**: any finite skew cross-disjoint family `(A, B)` on
   `α` with `#(A i) ≤ a` and `#(B i) ≤ b` satisfies `Fintype.card ι ≤ skewTwoFamiliesBound a b`.
4. **Specializations and `[Nontrivial]` witnesses**: `Fintype.card ι ≤ 25` and `Fin k` form
   `k ≤ 25` for `a = b = 2`, a cyclic sharpness witness on `Fin 3` attaining
   `skewTwoFamiliesBound 1 1 = 3` (and strictly exceeding `Nat.choose (1 + 1) 1 = 2`, separating
   the symmetric condition from the directed Frankl–Kalai bound), and negative witnesses refuting
   both diagonal disjointness and skew intersection.

## Main declarations

- `Finset.IsSkewCrossDisjointPairs`, `Finset.isSkewCrossDisjointPairs_def`,
  `Finset.isSkewCrossDisjointPairs_iff`, `Finset.IsSkewCrossDisjointPairs.disjoint`,
  `Finset.IsSkewCrossDisjointPairs.not_disjoint_or`,
  `Finset.IsSkewCrossDisjointPairs.eq_of_disjoint`, `Finset.IsSkewCrossDisjointPairs.symm`,
  `Finset.IsSkewCrossDisjointPairs.comp_injective`,
  `Finset.isSkewCrossDisjointPairs_of_isEmpty`,
  `Finset.isSkewCrossDisjointPairs_of_subsingleton`: skew cross-disjoint pair families and API.
- `Finset.skewTwoFamiliesBound`, `Finset.skewTwoFamiliesBound_zero_left`,
  `Finset.skewTwoFamiliesBound_zero_right`, `Finset.skewTwoFamiliesBound_succ_succ`,
  `Finset.skewTwoFamiliesTwoBound`, `Finset.skewTwoFamiliesTwoBound_def`,
  `Finset.skewTwoFamiliesTwoBound_eq`, `Finset.zero_lt_skewTwoFamiliesBound`,
  `Finset.skewTwoFamiliesBound_comm`: recursive skew two-families bound and `25` constant.
- `Finset.card_le_skewTwoFamiliesBound`: general symmetric skew two-families upper bound.
- `Finset.card_le_of_isSkewCrossDisjointPairs_two`,
  `Finset.le_twentyFive_of_isSkewCrossDisjointPairs_two`: specializations for sets of size at most
  `2` (`Fintype.card ι ≤ 25` and `k ≤ 25`).
- `Finset.exists_isSkewCrossDisjointPairs_fin_three`,
  `Finset.exists_isSkewCrossDisjointPairs_card_gt_choose`,
  `Finset.exists_not_isSkewCrossDisjointPairs_diag`,
  `Finset.exists_disjoint_not_isSkewCrossDisjointPairs_fin_three`: `[Nontrivial]` sharpness,
  separation from `Nat.choose (a + b) a`, and negative witnesses.

## References

* Benjamin Bedert, *On unique sums in Abelian groups*, arXiv:2303.15134 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section SkewCrossDisjoint

variable {α ι : Type*}

/-- An indexed family of pairs `(A i, B i)` of finite subsets of `α` is *skew cross-disjoint*
if `Disjoint (A i) (B i)` for all `i`, and for all distinct `i ≠ j`, at least one of `(A i, B j)`
or `(A j, B i)` is not disjoint. -/
def IsSkewCrossDisjointPairs (A B : ι → Finset α) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)

/-- Definitional unfolding of `Finset.IsSkewCrossDisjointPairs`. -/
lemma isSkewCrossDisjointPairs_def (A B : ι → Finset α) :
    IsSkewCrossDisjointPairs A B =
      ((∀ i, Disjoint (A i) (B i)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)) :=
  rfl

/-- Characterization of `Finset.IsSkewCrossDisjointPairs` by diagonal disjointness and skew
off-diagonal non-disjointness. -/
@[simp, grind =]
lemma isSkewCrossDisjointPairs_iff {A B : ι → Finset α} :
    IsSkewCrossDisjointPairs A B ↔
      (∀ i, Disjoint (A i) (B i)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i) :=
  Iff.rfl

/-- In a skew cross-disjoint pair family `(A, B)`, each pair `(A i, B i)` is disjoint. -/
lemma IsSkewCrossDisjointPairs.disjoint {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) (i : ι) : Disjoint (A i) (B i) :=
  h.1 i

/-- In a skew cross-disjoint pair family `(A, B)`, distinct indices `i ≠ j` satisfy
`¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i)`. -/
lemma IsSkewCrossDisjointPairs.not_disjoint_or {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) {i j : ι} (hij : i ≠ j) :
    ¬ Disjoint (A i) (B j) ∨ ¬ Disjoint (A j) (B i) :=
  h.2 hij

/-- In a skew cross-disjoint pair family `(A, B)`, if both `(A i, B j)` and `(A j, B i)` are
disjoint, then `i = j`. -/
lemma IsSkewCrossDisjointPairs.eq_of_disjoint {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) {i j : ι}
    (hij : Disjoint (A i) (B j)) (hji : Disjoint (A j) (B i)) : i = j := by
  by_contra hne
  rcases h.not_disjoint_or hne with h1 | h2
  · exact h1 hij
  · exact h2 hji

/-- Swapping `A` and `B` preserves `Finset.IsSkewCrossDisjointPairs`. -/
lemma IsSkewCrossDisjointPairs.symm {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) : IsSkewCrossDisjointPairs B A := by
  refine ⟨fun i ↦ (h.1 i).symm, fun i j hij ↦ ?_⟩
  rcases h.2 hij with h1 | h2
  · exact Or.inr fun hdisj ↦ h1 hdisj.symm
  · exact Or.inl fun hdisj ↦ h2 hdisj.symm

/-- Pulling back a skew cross-disjoint pair family along an injective index map preserves
`Finset.IsSkewCrossDisjointPairs`. -/
lemma IsSkewCrossDisjointPairs.comp_injective {ι' : Type*} {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) {e : ι' → ι} (he : Function.Injective e) :
    IsSkewCrossDisjointPairs (A ∘ e) (B ∘ e) :=
  ⟨fun i ↦ h.1 (e i), fun _ _ hij ↦ h.2 (he.ne hij)⟩

/-- Any pair family indexed by an empty type is vacuously skew cross-disjoint. -/
lemma isSkewCrossDisjointPairs_of_isEmpty [IsEmpty ι] (A B : ι → Finset α) :
    IsSkewCrossDisjointPairs A B :=
  ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩

/-- Any pair family indexed by a subsingleton type is skew cross-disjoint whenever each diagonal
pair is disjoint. -/
lemma isSkewCrossDisjointPairs_of_subsingleton [Subsingleton ι] {A B : ι → Finset α}
    (h : ∀ i, Disjoint (A i) (B i)) : IsSkewCrossDisjointPairs A B :=
  ⟨h, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩

/-- If every `A i` in a skew cross-disjoint family is empty, the index type is a subsingleton. -/
lemma subsingleton_of_isSkewCrossDisjointPairs_empty_left {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) (hA : ∀ i, A i = ∅) : Subsingleton ι :=
  ⟨fun i j ↦ h.eq_of_disjoint (by rw [hA]; exact disjoint_empty_left _)
    (by rw [hA]; exact disjoint_empty_left _)⟩

/-- If every `B i` in a skew cross-disjoint family is empty, the index type is a subsingleton. -/
lemma subsingleton_of_isSkewCrossDisjointPairs_empty_right {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) (hB : ∀ i, B i = ∅) : Subsingleton ι :=
  subsingleton_of_isSkewCrossDisjointPairs_empty_left h.symm hB

end SkewCrossDisjoint

section SkewTwoFamiliesBound

/-- The recursive symmetric skew two-families upper bound `f(a, b)` for the size of a skew
cross-disjoint two-family with `#(A i) ≤ a` and `#(B i) ≤ b`. -/
def skewTwoFamiliesBound : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ ↦ 1) fun a prev ↦
    Nat.rec 1 fun b ih ↦ 1 + (a + 1) * ih + (b + 1) * prev (b + 1)

/-- Base value of `Finset.skewTwoFamiliesBound` when the first size bound is `0`. -/
@[simp]
lemma skewTwoFamiliesBound_zero_left (b : ℕ) : skewTwoFamiliesBound 0 b = 1 :=
  rfl

/-- Base value of `Finset.skewTwoFamiliesBound` when the second size bound is `0`. -/
@[simp]
lemma skewTwoFamiliesBound_zero_right (a : ℕ) : skewTwoFamiliesBound a 0 = 1 := by
  cases a <;> rfl

/-- Recurrence equation for `Finset.skewTwoFamiliesBound` at positive size bounds. -/
lemma skewTwoFamiliesBound_succ_succ (a b : ℕ) :
    skewTwoFamiliesBound (a + 1) (b + 1) =
      1 + (a + 1) * skewTwoFamiliesBound (a + 1) b + (b + 1) * skewTwoFamiliesBound a (b + 1) :=
  rfl

/-- Explicit constant `Finset.skewTwoFamiliesBound 2 2 = 25` for skew cross-disjoint pairs of
sets of size at most `2`. -/
def skewTwoFamiliesTwoBound : ℕ :=
  skewTwoFamiliesBound 2 2

/-- Definitional unfolding of `Finset.skewTwoFamiliesTwoBound`. -/
lemma skewTwoFamiliesTwoBound_def : skewTwoFamiliesTwoBound = skewTwoFamiliesBound 2 2 :=
  rfl

/-- Exact evaluation `Finset.skewTwoFamiliesTwoBound = 25`. -/
@[simp]
lemma skewTwoFamiliesTwoBound_eq : skewTwoFamiliesTwoBound = 25 :=
  rfl

/-- Every value of `Finset.skewTwoFamiliesBound` is strictly positive. -/
theorem zero_lt_skewTwoFamiliesBound (a b : ℕ) : 0 < skewTwoFamiliesBound a b := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b => rw [skewTwoFamiliesBound_succ_succ]; omega

/-- Symmetry of `Finset.skewTwoFamiliesBound` in its two arguments. -/
theorem skewTwoFamiliesBound_comm (a b : ℕ) :
    skewTwoFamiliesBound a b = skewTwoFamiliesBound b a := by
  suffices h : ∀ n a b, a + b ≤ n → skewTwoFamiliesBound a b = skewTwoFamiliesBound b a from
    h (a + b) a b le_rfl
  intro n
  induction n with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rfl
  | succ n ih =>
    intro a b hab
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        rw [skewTwoFamiliesBound_succ_succ, skewTwoFamiliesBound_succ_succ,
          ih (a + 1) b (by omega), ih a (b + 1) (by omega)]
        omega

end SkewTwoFamiliesBound

section SkewTwoFamiliesTheorem

private lemma isSkewCrossDisjointPairs_erase_right
    {α ι : Type*} [DecidableEq α] {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) {x : α}
    {J : Finset ι} (hJ : ∀ j ∈ J, x ∈ B j) :
    IsSkewCrossDisjointPairs (fun j : J ↦ A j.val) (fun j : J ↦ (B j.val).erase x) := by
  refine ⟨fun j ↦ (h.disjoint j.val).mono_right (erase_subset x _), fun j k hjk ↦ ?_⟩
  rcases h.not_disjoint_or (Subtype.coe_ne_coe.mpr hjk) with h1 | h2
  · obtain ⟨z, hzA, hzB⟩ := not_disjoint_iff.mp h1
    have hxA : x ∉ A j.val := disjoint_right.mp (h.disjoint j.val) (hJ j.val j.property)
    exact Or.inl <| not_disjoint_iff.mpr
      ⟨z, hzA, mem_erase.mpr ⟨fun hzx ↦ hxA (hzx ▸ hzA), hzB⟩⟩
  · obtain ⟨z, hzA, hzB⟩ := not_disjoint_iff.mp h2
    have hxA : x ∉ A k.val := disjoint_right.mp (h.disjoint k.val) (hJ k.val k.property)
    exact Or.inr <| not_disjoint_iff.mpr
      ⟨z, hzA, mem_erase.mpr ⟨fun hzx ↦ hxA (hzx ▸ hzA), hzB⟩⟩

private lemma card_le_skewTwoFamiliesBound_aux {α : Type*} (n : ℕ) :
    ∀ {ι : Type*} [Fintype ι] {A B : ι → Finset α},
      IsSkewCrossDisjointPairs A B →
      ∀ {a b : ℕ}, a + b ≤ n →
        (∀ i, #(A i) ≤ a) → (∀ i, #(B i) ≤ b) →
        Fintype.card ι ≤ skewTwoFamiliesBound a b := by
  classical
  induction n with
  | zero =>
    intro ι _ A B h a b hab ha _
    have ha0 : a = 0 := by omega
    subst ha0
    have : Subsingleton ι :=
      subsingleton_of_isSkewCrossDisjointPairs_empty_left h fun i ↦
        card_eq_zero.mp (Nat.le_zero.mp (ha i))
    exact (card_le_one_of_subsingleton (univ : Finset ι)).trans (by simp)
  | succ n ih =>
    intro ι _ A B h a b hab ha hb
    by_cases hι : IsEmpty ι
    · rw [Fintype.card_eq_zero]
      exact Nat.zero_le _
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
      cases a with
      | zero =>
        have : Subsingleton ι :=
          subsingleton_of_isSkewCrossDisjointPairs_empty_left h fun i ↦
            card_eq_zero.mp (Nat.le_zero.mp (ha i))
        exact (card_le_one_of_subsingleton (univ : Finset ι)).trans (by simp)
      | succ a =>
        cases b with
        | zero =>
          have : Subsingleton ι :=
            subsingleton_of_isSkewCrossDisjointPairs_empty_right h fun i ↦
              card_eq_zero.mp (Nat.le_zero.mp (hb i))
          exact (card_le_one_of_subsingleton (univ : Finset ι)).trans (by simp)
        | succ b =>
          let U : Finset ι := Finset.univ.erase i₀
          have hfilter_left : ∀ x ∈ A i₀,
              #(U.filter (fun j ↦ x ∈ B j)) ≤ skewTwoFamiliesBound (a + 1) b := fun x _ ↦ by
            let J := U.filter (fun j ↦ x ∈ B j)
            have hskew : IsSkewCrossDisjointPairs
                (fun j : J ↦ A j.val) (fun j : J ↦ (B j.val).erase x) :=
              isSkewCrossDisjointPairs_erase_right h fun j hj ↦ (mem_filter.mp hj).2
            have hB' : ∀ j : J, #((B j.val).erase x) ≤ b := fun j ↦ by
              have hxB : x ∈ B j.val := (mem_filter.mp j.property).2
              rw [card_erase_of_mem hxB]
              have := hb j.val
              omega
            have hle := ih hskew (by omega) (fun j ↦ ha j.val) hB'
            rwa [Fintype.card_coe] at hle
          have hfilter_right : ∀ y ∈ B i₀,
              #(U.filter (fun j ↦ y ∈ A j)) ≤ skewTwoFamiliesBound a (b + 1) := fun y _ ↦ by
            let K := U.filter (fun j ↦ y ∈ A j)
            have hskew : IsSkewCrossDisjointPairs
                (fun j : K ↦ B j.val) (fun j : K ↦ (A j.val).erase y) :=
              isSkewCrossDisjointPairs_erase_right h.symm fun j hj ↦ (mem_filter.mp hj).2
            have hA' : ∀ j : K, #((A j.val).erase y) ≤ a := fun j ↦ by
              have hyA : y ∈ A j.val := (mem_filter.mp j.property).2
              rw [card_erase_of_mem hyA]
              have := ha j.val
              omega
            have hle := ih hskew (by omega) (fun j ↦ hb j.val) hA'
            rw [skewTwoFamiliesBound_comm (b + 1) a, Fintype.card_coe] at hle
            exact hle
          have hU_sub : U ⊆ (A i₀).biUnion (fun x ↦ U.filter (fun j ↦ x ∈ B j)) ∪
              (B i₀).biUnion (fun y ↦ U.filter (fun j ↦ y ∈ A j)) := by
            intro j hj
            have hne : i₀ ≠ j := (ne_of_mem_erase hj).symm
            rcases h.not_disjoint_or hne with h1 | h2
            · obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp h1
              exact mem_union_left _ <| mem_biUnion.mpr ⟨x, hxA, mem_filter.mpr ⟨hj, hxB⟩⟩
            · obtain ⟨y, hyA, hyB⟩ := not_disjoint_iff.mp h2
              exact mem_union_right _ <| mem_biUnion.mpr ⟨y, hyB, mem_filter.mpr ⟨hj, hyA⟩⟩
          have h1 : #((A i₀).biUnion (fun x ↦ U.filter (fun j ↦ x ∈ B j))) ≤
              (a + 1) * skewTwoFamiliesBound (a + 1) b := by
            calc #((A i₀).biUnion (fun x ↦ U.filter (fun j ↦ x ∈ B j)))
              _ ≤ ∑ x ∈ A i₀, #(U.filter (fun j ↦ x ∈ B j)) := card_biUnion_le
              _ ≤ ∑ _x ∈ A i₀, skewTwoFamiliesBound (a + 1) b := sum_le_sum hfilter_left
              _ = #(A i₀) * skewTwoFamiliesBound (a + 1) b := by simp
              _ ≤ (a + 1) * skewTwoFamiliesBound (a + 1) b := Nat.mul_le_mul_right _ (ha i₀)
          have h2 : #((B i₀).biUnion (fun y ↦ U.filter (fun j ↦ y ∈ A j))) ≤
              (b + 1) * skewTwoFamiliesBound a (b + 1) := by
            calc #((B i₀).biUnion (fun y ↦ U.filter (fun j ↦ y ∈ A j)))
              _ ≤ ∑ y ∈ B i₀, #(U.filter (fun j ↦ y ∈ A j)) := card_biUnion_le
              _ ≤ ∑ _y ∈ B i₀, skewTwoFamiliesBound a (b + 1) := sum_le_sum hfilter_right
              _ = #(B i₀) * skewTwoFamiliesBound a (b + 1) := by simp
              _ ≤ (b + 1) * skewTwoFamiliesBound a (b + 1) := Nat.mul_le_mul_right _ (hb i₀)
          have hU_card : #U ≤ (a + 1) * skewTwoFamiliesBound (a + 1) b +
              (b + 1) * skewTwoFamiliesBound a (b + 1) :=
            (card_le_card hU_sub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
          have hcard : Fintype.card ι = #U + 1 := by
            rw [← card_univ, ← insert_erase (mem_univ i₀),
              card_insert_of_notMem (notMem_erase i₀ univ)]
          rw [hcard, skewTwoFamiliesBound_succ_succ]
          omega

/-- **Symmetric Skew Two-Families Theorem**: if `(A i, B i)` is a skew cross-disjoint family
of finite subsets of `α` indexed by a finite type `ι`, with `#(A i) ≤ a` and `#(B i) ≤ b` for
all `i : ι`, then `Fintype.card ι ≤ skewTwoFamiliesBound a b`. -/
theorem card_le_skewTwoFamiliesBound
    {α ι : Type*} [Fintype ι] {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B) {a b : ℕ}
    (ha : ∀ i, #(A i) ≤ a) (hb : ∀ i, #(B i) ≤ b) :
    Fintype.card ι ≤ skewTwoFamiliesBound a b :=
  card_le_skewTwoFamiliesBound_aux (a + b) h le_rfl ha hb

end SkewTwoFamiliesTheorem

section SkewTwoFamiliesCorollaries

/-- Specialization of `Finset.card_le_skewTwoFamiliesBound` to sets of size at most `2`:
any finite skew cross-disjoint pair family `(A, B)` with `#(A i) ≤ 2` and `#(B i) ≤ 2` has at
most `25` pairs. -/
theorem card_le_of_isSkewCrossDisjointPairs_two
    {α ι : Type*} [Fintype ι] {A B : ι → Finset α}
    (h : IsSkewCrossDisjointPairs A B)
    (ha : ∀ i, #(A i) ≤ 2) (hb : ∀ i, #(B i) ≤ 2) :
    Fintype.card ι ≤ 25 :=
  (card_le_skewTwoFamiliesBound h ha hb).trans_eq skewTwoFamiliesTwoBound_eq

/-- `Fin k` version of `Finset.card_le_of_isSkewCrossDisjointPairs_two`: any skew cross-disjoint
family of `k` pairs of subsets of size at most `2` satisfies `k ≤ 25`. -/
theorem le_twentyFive_of_isSkewCrossDisjointPairs_two
    {α : Type*} {k : ℕ} {A B : Fin k → Finset α}
    (h : IsSkewCrossDisjointPairs A B)
    (ha : ∀ i, #(A i) ≤ 2) (hb : ∀ i, #(B i) ≤ 2) :
    k ≤ 25 := by
  simpa using card_le_of_isSkewCrossDisjointPairs_two h ha hb

end SkewTwoFamiliesCorollaries

section Witnesses

/-- Nontrivial positive witness for `Finset.IsSkewCrossDisjointPairs` on `Fin 3`: the cyclic
pairs `({0}, {1})`, `({1}, {2})`, `({2}, {0})` are skew cross-disjoint with `#(A i) ≤ 1` and
`#(B i) ≤ 1`, witnessing `Fintype.card (Fin 3) = skewTwoFamiliesBound 1 1 = 3`. -/
theorem exists_isSkewCrossDisjointPairs_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ A B : Fin 3 → Finset (Fin 3),
        IsSkewCrossDisjointPairs A B ∧
        (∀ i, #(A i) ≤ 1 ∧ #(B i) ≤ 1) ∧
        Fintype.card (Fin 3) = skewTwoFamiliesBound 1 1 := by
  refine ⟨inferInstance, fun i ↦ {i}, fun i ↦ {i + 1}, ?_, by decide, rfl⟩
  refine ⟨by decide, fun i j hij ↦ ?_⟩
  revert i j hij
  decide

/-- Separation from the directed Frankl–Kalai skew Bollobás bound `(a + b).choose a`: under the
symmetric `IsSkewCrossDisjointPairs` disjunction, the cyclic `Fin 3` family at `a = b = 1` has
cardinality `3 > (1 + 1).choose 1 = 2`. -/
theorem exists_isSkewCrossDisjointPairs_card_gt_choose :
    ∃ A B : Fin 3 → Finset (Fin 3),
      IsSkewCrossDisjointPairs A B ∧
      (∀ i, #(A i) ≤ 1) ∧ (∀ i, #(B i) ≤ 1) ∧
      Nat.choose (1 + 1) 1 < Fintype.card (Fin 3) := by
  refine ⟨fun i ↦ {i}, fun i ↦ {i + 1}, ?_, by decide, by decide, by decide⟩
  refine ⟨by decide, fun i j hij ↦ ?_⟩
  revert i j hij
  decide

/-- Nontrivial negative witness for `Finset.IsSkewCrossDisjointPairs` failing diagonal
disjointness on `Fin 2`. -/
theorem exists_not_isSkewCrossDisjointPairs_diag :
    Nontrivial (Fin 2) ∧
      ∃ A B : Fin 2 → Finset (Fin 2), ¬ IsSkewCrossDisjointPairs A B := by
  refine ⟨inferInstance, fun _ ↦ {0}, fun _ ↦ {0}, ?_⟩
  intro h
  exact (singleton_nonempty (0 : Fin 2)).ne_empty
    ((disjoint_self_iff_empty {0}).1 (h.disjoint 0))

/-- Nontrivial negative witness on `Fin 3` satisfying diagonal disjointness and size bounds
`≤ 1` (`(∅, {0})`, `({0}, {1})`, `({1}, ∅)`), yet failing skew intersection between indices
`0` and `2`. -/
theorem exists_disjoint_not_isSkewCrossDisjointPairs_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ A B : Fin 3 → Finset (Fin 2),
        (∀ i, Disjoint (A i) (B i)) ∧
        (∀ i, #(A i) ≤ 1 ∧ #(B i) ≤ 1) ∧
        ¬ IsSkewCrossDisjointPairs A B := by
  let A : Fin 3 → Finset (Fin 2) := fun i ↦ match i with | 0 => ∅ | 1 => {0} | 2 => {1}
  let B : Fin 3 → Finset (Fin 2) := fun i ↦ match i with | 0 => {0} | 1 => {1} | 2 => ∅
  refine ⟨inferInstance, A, B, by decide, by decide, ?_⟩
  intro h
  have h02 : ¬ Disjoint (A 0) (B 2) ∨ ¬ Disjoint (A 2) (B 0) :=
    h.not_disjoint_or (by decide : (0 : Fin 3) ≠ 2)
  revert h02
  decide

end Witnesses

end Finset
