module

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.KatonaCircle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Union Set Families, Simultaneous Shifting, and Katona's Circle Method

This module develops the foundational theory of cross-union and `r`-wise union set families over
finite ground types:

1. **Core predicates and canonical star families**: `Finset.IsCrossUnion`,
   `Finset.IsUnionBounded` (the Frankl–Kupavskii union property `U(r, q)`),
   `Finset.IsRWiseUnion`, and the canonical element-avoiding star family
   `Finset.avoidStarFamily x₀ k = (Finset.univ.erase x₀).powersetCard k`, together with
   complement duality to `Set.CrossIntersecting`, equivalence invariance, and the exact bridge to
   `Finset.setMatchingNum` at `Fintype.card α = k * (s + 1)`.
2. **Canonical conjectures**: `Finset.FranklCrossUnionConjecture` (Frankl's arithmetic-mean
   cross-union conjecture) and `Finset.CrossErdosMatchingMinConjecture` (the Aharoni–Howard /
   Huang–Loh–Sudakov minimum-size cross Erdős matching conjecture).
3. **Simultaneous coordinate shifting**: invariance of both `Finset.IsUnionBounded q` and
   `Finset.IsCrossUnion` under simultaneous elementary `(u, v)`-coordinate shifts
   (`Finset.coordShift`), finite termination on `Fin n` to a tuple of left-compressed families
   (`Finset.exists_tuple_isLeftCompressed_of_isCrossUnion`), and initial-segment membership in
   nonempty left-compressed families.
4. **Probabilistic Katona circle method and nested equality rigidity**: double-counting over
   `Equiv.Perm α` / `Numbering α` proving `∑ i, #(𝒢 i) / binom(n, k i) ≤ Fintype.card ι - 1`
   whenever `n ≤ ∑ i, k i`, together with exact partition hitting and nested equality rigidity
   (`𝒢 0 = ... = 𝒢 s`) when `2 ≤ s` and `n = (s + 1) * k`.

## Main declarations

- `Finset.IsCrossUnion`, `Finset.IsUnionBounded`, `Finset.IsRWiseUnion`,
  `Finset.avoidStarFamily`: cross-union, bounded-union, `r`-wise union, and avoiding-star
  families with `_def`, `_iff`, and `@[simp]` APIs.
- `Finset.isCrossUnion_bool_iff_crossIntersecting_compls`,
  `Finset.isCrossUnion_const_iff_setMatchingNum_le`: binary cross-intersecting duality and
  equivalence with `Finset.setMatchingNum ≤ s` at `Fintype.card α = k * (s + 1)`.
- `Finset.FranklCrossUnionConjecture`: Frankl's (2021) cross-union conjecture predicate (settled
  by Cambie–Kim–Liu–Tran, 2022) in `Finset`.
- `Finset.CrossErdosMatchingMinConjecture`: the open minimum-size cross Erdős matching
  conjecture predicate in `Finset`.
- `Finset.IsUnionBounded.coordShift`, `Finset.IsCrossUnion.coordShift`,
  `Finset.exists_tuple_isLeftCompressed_of_isCrossUnion`,
  `Finset.finInitialSegment_mem_of_isLeftCompressed`: multi-family simultaneous shifting.
- `Finset.sum_card_div_choose_le_of_isCrossUnion`,
  `Finset.card_partition_filter_notMem_eq_one_of_sum_eq`,
  `Finset.eq_of_sum_card_div_choose_eq_of_isCrossUnion`: Katona's probabilistic cross-union
  inequality, exact partition uniqueness, and nested equality rigidity.
- `Finset.exists_crossUnion_witnesses_fin_five`: concrete `[Nontrivial]` non-vacuity and
  sharpness witnesses.

## References

* Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan Tran, *A proof of Frankl's conjecture on cross-union
  families*, arXiv:2202.10365 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily Nat

namespace Finset

/-! ### 1. Core cross-union predicates, bounded unions, and avoiding stars -/

section CoreDefs

/-- A tuple of finite set families `ℱ : ι → Finset (Finset α)` is *cross-union* if no transversal
choice `(F i ∈ ℱ i)` covers the entire ambient ground type `α`. -/
def IsCrossUnion {ι α : Type*} (ℱ : ι → Finset (Finset α)) : Prop :=
  ∀ F : ι → Finset α, (∀ i, F i ∈ ℱ i) → ∃ x : α, ∀ i, x ∉ F i

/-- Definitional unfolding of `Finset.IsCrossUnion`. -/
theorem isCrossUnion_def {ι α : Type*} (ℱ : ι → Finset (Finset α)) :
    IsCrossUnion ℱ = (∀ F : ι → Finset α, (∀ i, F i ∈ ℱ i) → ∃ x : α, ∀ i, x ∉ F i) := rfl

/-- Characterization of `Finset.IsCrossUnion`. -/
@[grind =]
theorem isCrossUnion_iff {ι α : Type*} {ℱ : ι → Finset (Finset α)} :
    IsCrossUnion ℱ ↔ ∀ F : ι → Finset α, (∀ i, F i ∈ ℱ i) → ∃ x : α, ∀ i, x ∉ F i := Iff.rfl

/-- Characterization of `Finset.IsCrossUnion` on finite ground types as `univ.biUnion F ≠ univ`. -/
theorem isCrossUnion_iff_biUnion_ne_univ {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {ℱ : ι → Finset (Finset α)} :
    IsCrossUnion ℱ ↔ ∀ F : ι → Finset α, (∀ i, F i ∈ ℱ i) → univ.biUnion F ≠ univ := by
  refine forall₂_congr fun F _ ↦ ?_
  simp only [ne_eq, eq_univ_iff_forall, not_forall, mem_biUnion, mem_univ, true_and, not_exists]

/-- Downward monotonicity of `Finset.IsCrossUnion` in each coordinate family. -/
theorem IsCrossUnion.mono {ι α : Type*} {ℱ 𝒢 : ι → Finset (Finset α)}
    (hsub : ∀ i, ℱ i ⊆ 𝒢 i) (h𝒢 : IsCrossUnion 𝒢) : IsCrossUnion ℱ :=
  fun F hF ↦ h𝒢 F fun i ↦ hsub i (hF i)

/-- Reindexing `Finset.IsCrossUnion` along an equivalence of index types. -/
theorem isCrossUnion_comp_equiv {ι ι' α : Type*} (e : ι ≃ ι') {ℱ : ι' → Finset (Finset α)} :
    IsCrossUnion (fun i ↦ ℱ (e i)) ↔ IsCrossUnion ℱ := by
  refine ⟨fun h F hF ↦ ?_, fun h F hF ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (fun i ↦ F (e i)) (fun i ↦ hF (e i))
    exact ⟨x, fun j ↦ by simpa using hx (e.symm j)⟩
  · obtain ⟨x, hx⟩ := h (fun j ↦ F (e.symm j)) (fun j ↦ by simpa using hF (e.symm j))
    exact ⟨x, fun i ↦ by simpa using hx (e i)⟩

/-- Mapping every set in a tuple of families by an equivalence `e : α ≃ β` preserves and reflects
`Finset.IsCrossUnion`. -/
theorem isCrossUnion_image_equiv {ι α β : Type*} [DecidableEq β] (e : α ≃ β)
    {ℱ : ι → Finset (Finset α)} :
    IsCrossUnion (fun i ↦ (ℱ i).image (Finset.map e.toEmbedding)) ↔ IsCrossUnion ℱ := by
  refine ⟨fun h F hF ↦ ?_, fun h F hF ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (fun i ↦ (F i).map e.toEmbedding) fun i ↦ mem_image_of_mem _ (hF i)
    exact ⟨e.symm y, fun i hi ↦ hy i (mem_map.mpr ⟨e.symm y, hi, e.apply_symm_apply y⟩)⟩
  · choose G hG using fun i ↦ mem_image.mp (hF i)
    obtain ⟨x, hx⟩ := h G fun i ↦ (hG i).1
    refine ⟨e x, fun i hi ↦ ?_⟩
    rw [← (hG i).2, mem_map] at hi
    obtain ⟨z, hzG, hzx⟩ := hi
    exact hx i (e.injective hzx ▸ hzG)

/-- A collection of families `ℱ : ι → Finset (Finset α)` satisfies the Frankl–Kupavskii bounded
union property `U(|ι|, q)` (`Finset.IsUnionBounded q ℱ`) if every transversal union has cardinality
at most `q`. -/
def IsUnionBounded {ι α : Type*} [Fintype ι] [DecidableEq α] (q : ℕ)
    (ℱ : ι → Finset (Finset α)) : Prop :=
  ∀ F : ι → Finset α, (∀ i, F i ∈ ℱ i) → #(univ.biUnion F) ≤ q

/-- Definitional unfolding of `Finset.IsUnionBounded`. -/
theorem isUnionBounded_def {ι α : Type*} [Fintype ι] [DecidableEq α] (q : ℕ)
    (ℱ : ι → Finset (Finset α)) :
    IsUnionBounded q ℱ =
      (∀ F : ι → Finset α, (∀ i, F i ∈ ℱ i) → #(univ.biUnion F) ≤ q) := rfl

/-- Characterization of `Finset.IsUnionBounded`. -/
@[grind =]
theorem isUnionBounded_iff {ι α : Type*} [Fintype ι] [DecidableEq α] {q : ℕ}
    {ℱ : ι → Finset (Finset α)} :
    IsUnionBounded q ℱ ↔ ∀ F : ι → Finset α, (∀ i, F i ∈ ℱ i) → #(univ.biUnion F) ≤ q :=
  Iff.rfl

/-- Downward monotonicity of `Finset.IsUnionBounded` in each coordinate family. -/
theorem IsUnionBounded.mono {ι α : Type*} [Fintype ι] [DecidableEq α] {q : ℕ}
    {ℱ 𝒢 : ι → Finset (Finset α)} (hsub : ∀ i, ℱ i ⊆ 𝒢 i) (h𝒢 : IsUnionBounded q 𝒢) :
    IsUnionBounded q ℱ :=
  fun F hF ↦ h𝒢 F fun i ↦ hsub i (hF i)

/-- Monotonicity of `Finset.IsUnionBounded` in the upper bound `q`. -/
theorem IsUnionBounded.mono_right {ι α : Type*} [Fintype ι] [DecidableEq α] {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) {ℱ : ι → Finset (Finset α)} (h : IsUnionBounded q₁ ℱ) :
    IsUnionBounded q₂ ℱ :=
  fun F hF ↦ (h F hF).trans hq

/-- Equivalence between `Finset.IsCrossUnion` and `Finset.IsUnionBounded (Fintype.card α - 1)` on
any nonempty finite ground type `α`. -/
theorem isCrossUnion_iff_isUnionBounded {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq α] {ℱ : ι → Finset (Finset α)} :
    IsCrossUnion ℱ ↔ IsUnionBounded (Fintype.card α - 1) ℱ := by
  rw [isCrossUnion_iff_biUnion_ne_univ, isUnionBounded_iff]
  refine forall₂_congr fun F _ ↦ ?_
  have hle : #(univ.biUnion F) ≤ Fintype.card α := by simpa using card_le_univ (univ.biUnion F)
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  constructor
  · intro hne
    have hlt : #(univ.biUnion F) < Fintype.card α :=
      lt_of_le_of_ne hle fun heq ↦ hne (eq_univ_of_card _ (by simpa using heq))
    omega
  · intro hlt heq
    have hcard : #(univ.biUnion F) = Fintype.card α := by simp [heq]
    omega

/-- Mapping every set by an equivalence `e : α ≃ β` preserves `Finset.IsUnionBounded`. -/
theorem isUnionBounded_image_equiv {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {q : ℕ} {ℱ : ι → Finset (Finset α)} :
    IsUnionBounded q (fun i ↦ (ℱ i).image (Finset.map e.toEmbedding)) ↔ IsUnionBounded q ℱ := by
  refine ⟨fun h F hF ↦ ?_, fun h F hF ↦ ?_⟩
  · have hle := h (fun i ↦ (F i).map e.toEmbedding) fun i ↦ mem_image_of_mem _ (hF i)
    have hmap : (univ.biUnion fun i ↦ (F i).map e.toEmbedding) =
        (univ.biUnion F).map e.toEmbedding := by ext y; simp
    rwa [hmap, card_map] at hle
  · choose G hG using fun i ↦ mem_image.mp (hF i)
    have hEq : univ.biUnion F = (univ.biUnion G).map e.toEmbedding := by
      have hmap : (univ.biUnion fun i ↦ (G i).map e.toEmbedding) =
          (univ.biUnion G).map e.toEmbedding := by ext y; simp
      rw [← hmap]
      exact biUnion_congr rfl fun i _ ↦ (hG i).2.symm
    rw [hEq, card_map]
    exact h G fun i ↦ (hG i).1

/-- A finite set family `ℱ` is *`r`-wise union* if no `r` members of `ℱ` cover `α`. -/
def IsRWiseUnion {α : Type*} (r : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  IsCrossUnion (fun _ : Fin r ↦ ℱ)

/-- Definitional unfolding of `Finset.IsRWiseUnion`. -/
theorem isRWiseUnion_def {α : Type*} (r : ℕ) (ℱ : Finset (Finset α)) :
    IsRWiseUnion r ℱ = IsCrossUnion (fun _ : Fin r ↦ ℱ) := rfl

/-- Characterization of `Finset.IsRWiseUnion r ℱ`. -/
@[grind =]
theorem isRWiseUnion_iff {α : Type*} {r : ℕ} {ℱ : Finset (Finset α)} :
    IsRWiseUnion r ℱ ↔ ∀ F : Fin r → Finset α, (∀ i, F i ∈ ℱ) → ∃ x : α, ∀ i, x ∉ F i :=
  Iff.rfl

/-- Downward monotonicity of `Finset.IsRWiseUnion` in the family argument. -/
theorem IsRWiseUnion.mono {α : Type*} {r : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (hsub : ℱ ⊆ 𝒢) (h𝒢 : IsRWiseUnion r 𝒢) : IsRWiseUnion r ℱ :=
  fun F hF ↦ h𝒢 F fun i ↦ hsub (hF i)

/-- Monotonicity of `Finset.IsRWiseUnion r ℱ` downward in `r` when `1 ≤ r₁ ≤ r₂`. -/
theorem IsRWiseUnion.mono_left {α : Type*} {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (h : r₁ ≤ r₂)
    {ℱ : Finset (Finset α)} (hℱ : IsRWiseUnion r₂ ℱ) : IsRWiseUnion r₁ ℱ := by
  intro F hF
  let G : Fin r₂ → Finset α := fun j ↦
    if hj : j.val < r₁ then F ⟨j.val, hj⟩ else F ⟨0, hr₁⟩
  obtain ⟨x, hx⟩ := hℱ G fun j ↦ by
    dsimp only [G]
    split_ifs <;> exact hF _
  refine ⟨x, fun i ↦ ?_⟩
  have hGi := hx (Fin.castLE h i)
  simpa [G, i.isLt] using hGi

/-- Mapping each member of `ℱ` by `e : α ≃ β` preserves `Finset.IsRWiseUnion`. -/
theorem isRWiseUnion_image_equiv {α β : Type*} [DecidableEq β] (e : α ≃ β) {r : ℕ}
    {ℱ : Finset (Finset α)} :
    IsRWiseUnion r (ℱ.image (Finset.map e.toEmbedding)) ↔ IsRWiseUnion r ℱ :=
  isCrossUnion_image_equiv e

/-- The canonical element-avoiding `k`-uniform star family `((univ.erase x₀).powersetCard k)` on a
finite type `α`. -/
def avoidStarFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (k : ℕ) :
    Finset (Finset α) :=
  (univ.erase x₀).powersetCard k

/-- Definitional unfolding of `Finset.avoidStarFamily`. -/
theorem avoidStarFamily_def {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (k : ℕ) :
    avoidStarFamily x₀ k = (univ.erase x₀).powersetCard k := rfl

/-- Membership in `Finset.avoidStarFamily x₀ k`. -/
@[simp, grind =]
theorem mem_avoidStarFamily {α : Type*} [Fintype α] [DecidableEq α] {x₀ : α} {k : ℕ}
    {A : Finset α} :
    A ∈ avoidStarFamily x₀ k ↔ #A = k ∧ x₀ ∉ A := by
  simp only [avoidStarFamily_def, mem_powersetCard, subset_erase, subset_univ, true_and]
  exact and_comm

/-- Every member of `avoidStarFamily x₀ k` has cardinality `k`. -/
theorem sized_avoidStarFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (k : ℕ) :
    (avoidStarFamily x₀ k : Set (Finset α)).Sized k :=
  fun _A hA ↦ (mem_avoidStarFamily.mp hA).1

/-- Exact cardinality of `avoidStarFamily x₀ k`: `(Fintype.card α - 1).choose k`. -/
@[simp]
theorem card_avoidStarFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (k : ℕ) :
    #(avoidStarFamily x₀ k) = (Fintype.card α - 1).choose k := by
  rw [avoidStarFamily_def, card_powersetCard, card_erase_of_mem (mem_univ x₀), card_univ]

/-- Any tuple of subfamilies of `avoidStarFamily x₀ k` is cross-union. -/
theorem isCrossUnion_avoidStarFamily {ι α : Type*} [Fintype α] [DecidableEq α] (x₀ : α)
    (k : ℕ) : IsCrossUnion (fun _ : ι ↦ avoidStarFamily x₀ k) :=
  fun _F hF ↦ ⟨x₀, fun i ↦ (mem_avoidStarFamily.mp (hF i)).2⟩

/-- `avoidStarFamily x₀ k` is `r`-wise union for every `r : ℕ`. -/
theorem isRWiseUnion_avoidStarFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α)
    (k r : ℕ) : IsRWiseUnion r (avoidStarFamily x₀ k) :=
  isCrossUnion_avoidStarFamily x₀ k

end CoreDefs

/-! ### 2. Complement duality, matching equivalence, and canonical conjectures -/

section DualityAndConjectures

/-- Binary cross-union for `Bool`-indexed families is equivalent to `Set.CrossIntersecting` on
their complements `ᶜˢ`. -/
theorem isCrossUnion_bool_iff_crossIntersecting_compls {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Bool → Finset (Finset α)} :
    IsCrossUnion ℱ ↔
      Set.CrossIntersecting (((ℱ false)ᶜˢ : Finset (Finset α)) : Set (Finset α))
        (((ℱ true)ᶜˢ : Finset (Finset α)) : Set (Finset α)) := by
  rw [isCrossUnion_iff, Set.crossIntersecting_iff]
  constructor
  · intro h A hA B hB hdisj
    rw [mem_coe, mem_compls] at hA hB
    obtain ⟨x, hx⟩ := h (fun b ↦ if b then Bᶜ else Aᶜ) (fun b ↦ by cases b <;> simpa)
    have hnotA : x ∈ A := by simpa using hx false
    have hnotB : x ∈ B := by simpa using hx true
    exact disjoint_left.mp hdisj hnotA hnotB
  · intro h F hF
    let A : Finset α := (F false)ᶜ
    let B : Finset α := (F true)ᶜ
    have hA : A ∈ (((ℱ false)ᶜˢ : Finset (Finset α)) : Set (Finset α)) := by
      simpa [A] using hF false
    have hB : B ∈ (((ℱ true)ᶜˢ : Finset (Finset α)) : Set (Finset α)) := by
      simpa [B] using hF true
    obtain ⟨x, hx⟩ := not_disjoint_iff.mp (h hA hB)
    refine ⟨x, fun b ↦ ?_⟩
    cases b
    · exact (mem_compl.mp hx.1)
    · exact (mem_compl.mp hx.2)

/-- Complement duality for `Fin 2`-indexed cross-union families. -/
theorem isCrossUnion_finTwo_iff_crossIntersecting_compls {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Fin 2 → Finset (Finset α)} :
    IsCrossUnion ℱ ↔
      Set.CrossIntersecting (((ℱ 0)ᶜˢ : Finset (Finset α)) : Set (Finset α))
        (((ℱ 1)ᶜˢ : Finset (Finset α)) : Set (Finset α)) := by
  let e : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun i ↦ decide (i.val = 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [← isCrossUnion_comp_equiv e, isCrossUnion_bool_iff_crossIntersecting_compls]
  simp [e]

/-- **Cross-Union / Erdős Matching Equivalence**: when `1 ≤ k` and `Fintype.card α = k * (s + 1)`,
a `k`-uniform family `ℱ` satisfies `IsCrossUnion (fun _ : Fin (s + 1) ↦ ℱ)` iff `ℱ` has no
matching of size `s + 1` (`setMatchingNum ℱ ≤ s`). -/
theorem isCrossUnion_const_iff_setMatchingNum_le {α : Type*} [Fintype α]
    {k s : ℕ} (hk : 1 ≤ k) (hn : Fintype.card α = k * (s + 1)) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    IsCrossUnion (fun _ : Fin (s + 1) ↦ ℱ) ↔ setMatchingNum ℱ ≤ s := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  rw [isCrossUnion_iff_biUnion_ne_univ, setMatchingNum_le_iff]
  constructor
  · intro hcu M hM
    by_contra! hgt
    obtain ⟨N, hNsub, hNcard⟩ := exists_subset_card_eq (s := M) (by omega : s + 1 ≤ #M)
    have hN : IsSetMatching N ℱ := ⟨hNsub.trans hM.1, fun A hA B hB hne' ↦ hM.2 (hNsub hA)
      (hNsub hB) hne'⟩
    let e : Fin (s + 1) ≃ N := (Fintype.equivFinOfCardEq (by simpa using hNcard)).symm
    let F : Fin (s + 1) → Finset α := fun i ↦ (e i).val
    have hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j) := fun i j hij ↦
      hN.2 (e i).property (e j).property fun heq ↦ hij (e.injective (Subtype.ext heq))
    have hunion_card : #(univ.biUnion F) = Fintype.card α := by
      rw [card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
      calc ∑ i : Fin (s + 1), #(F i) = ∑ _i : Fin (s + 1), k :=
            sum_congr rfl fun i _ ↦ hsz (hN.1 (e i).property)
        _ = (s + 1) * k := by simp
        _ = Fintype.card α := by rw [hn, mul_comm]
    exact hcu F (fun i ↦ hN.1 (e i).property) (eq_univ_of_card _ (by simpa using hunion_card))
  · intro hm F hF heq
    have hcard_eq : #(univ.biUnion F) = ∑ i : Fin (s + 1), #(F i) := by
      rw [heq, card_univ, hn]
      calc k * (s + 1) = ∑ _i : Fin (s + 1), k := by simp [mul_comm]
        _ = ∑ i : Fin (s + 1), #(F i) := sum_congr rfl fun i _ ↦ (hsz (hF i)).symm
    have hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j) := by
      intro i j hij
      by_contra hnd
      obtain ⟨x, hx⟩ := not_disjoint_iff.mp hnd
      let rest : Finset (Fin (s + 1)) := (univ.erase i).erase j
      have huniv : univ = insert i (insert j rest) := by
        ext t
        simp only [mem_univ, mem_insert, mem_erase, ne_eq, rest, and_true, true_iff]
        tauto
      have hcov : univ.biUnion F = (F i ∪ F j) ∪ rest.biUnion F := by
        rw [huniv, biUnion_insert, biUnion_insert, union_assoc]
      have hle_u : #(F i ∪ F j) + 1 ≤ #(F i) + #(F j) := by
        have hpos : 0 < #(F i ∩ F j) := card_pos.mpr ⟨x, mem_inter.mpr hx⟩
        have := card_union_add_card_inter (F i) (F j)
        omega
      have hsum : ∑ t : Fin (s + 1), #(F t) = (#(F i) + #(F j)) + ∑ t ∈ rest, #(F t) := by
        rw [huniv, sum_insert (by simp [rest, hij]), sum_insert (by simp [rest]), add_assoc]
      have hle_tot : #(univ.biUnion F) + 1 ≤ ∑ t : Fin (s + 1), #(F t) := by
        calc #(univ.biUnion F) + 1
            ≤ (#(F i ∪ F j) + #(rest.biUnion F)) + 1 := by
              rw [hcov]; exact Nat.add_le_add_right (card_union_le _ _) 1
          _ ≤ (#(F i ∪ F j) + 1) + ∑ t ∈ rest, #(F t) := by
              have := card_biUnion_le (s := rest) (t := F); omega
          _ ≤ ∑ t : Fin (s + 1), #(F t) := by omega
      omega
    have hinj : Function.Injective F := fun i j hij ↦ by
      by_contra hne'
      have hds := hdisj hne'
      dsimp only at hds
      rw [hij, disjoint_self, Finset.bot_eq_empty] at hds
      have h0 := hsz (hF j)
      rw [hds, card_empty] at h0
      omega
    have hM : IsSetMatching (univ.image F) ℱ := by
      rw [isSetMatching_iff]
      refine ⟨image_subset_iff.mpr fun i _ ↦ hF i, fun A hA B hB hAB ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_image.mp hA
      obtain ⟨j, -, rfl⟩ := mem_image.mp hB
      exact hdisj fun hij ↦ hAB (congrArg F hij)
    have hle := hm (univ.image F) hM
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hle
    omega

/-- **Frankl's Cross-Union Conjecture** (2021): for every `ℓ ≥ 1`, there exists `s₀ ≥ 2`
(depending only on `ℓ`) such that for all `k ≥ max 2 ℓ`, `s ≥ s₀`, and all nonempty `k`-uniform
cross-union families `ℱ 0, ..., ℱ s` on `Fin (s * k + ℓ)`, their arithmetic mean cardinality is at
most `(s * k + ℓ - 1).choose k`. -/
def FranklCrossUnionConjecture : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ k s : ℕ, 2 ≤ k → ℓ ≤ k → s₀ ≤ s →
    let n := s * k + ℓ
    ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin n)),
      (∀ i, (ℱ i).Nonempty) →
      (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
      IsCrossUnion ℱ →
      ((∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1)) ≤ ((n - 1).choose k : ℝ)

/-- Definitional unfolding of `Finset.FranklCrossUnionConjecture`. -/
theorem franklCrossUnionConjecture_def :
    FranklCrossUnionConjecture =
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ k s : ℕ, 2 ≤ k → ℓ ≤ k → s₀ ≤ s →
        let n := s * k + ℓ
        ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin n)),
          (∀ i, (ℱ i).Nonempty) →
          (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
          IsCrossUnion ℱ →
          ((∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1)) ≤ ((n - 1).choose k : ℝ)) := rfl

private lemma map_equiv_family_props {ι α β : Type*} [DecidableEq β] (e : α ≃ β) {k : ℕ}
    {ℱ : ι → Finset (Finset α)} (hne : ∀ i, (ℱ i).Nonempty)
    (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k) :
    let ℱ' : ι → Finset (Finset β) := fun i ↦ (ℱ i).image (Finset.map e.toEmbedding)
    (∀ i, (ℱ' i).Nonempty) ∧ (∀ i, (ℱ' i : Set (Finset β)).Sized k) ∧ ∀ i, #(ℱ' i) = #(ℱ i) := by
  refine ⟨fun i ↦ (hne i).image _, fun i B hB ↦ ?_,
    fun i ↦ card_image_of_injective _ (map_injective e.toEmbedding)⟩
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  rw [card_map]
  exact hsz i hA

/-- Arbitrary finite ground-type specialization of `Finset.FranklCrossUnionConjecture` in any
universe `u`. -/
theorem franklCrossUnionConjecture_iff_fintype.{u} :
    FranklCrossUnionConjecture ↔
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ k s : ℕ, 2 ≤ k → ℓ ≤ k → s₀ ≤ s →
        ∀ {α : Type u} [Fintype α] [DecidableEq α], Fintype.card α = s * k + ℓ →
        ∀ ℱ : Fin (s + 1) → Finset (Finset α),
          (∀ i, (ℱ i).Nonempty) →
          (∀ i, (ℱ i : Set (Finset α)).Sized k) →
          IsCrossUnion ℱ →
          ((∑ i, #(ℱ i) : ℝ) / ((s : ℝ) + 1)) ≤ ((s * k + ℓ - 1).choose k : ℝ)) := by
  refine ⟨fun h ℓ hℓ₁ ↦ ?_, fun h ℓ hℓ₁ ↦ ?_⟩
  · obtain ⟨s₀, hs₀, hs⟩ := h ℓ hℓ₁
    refine ⟨s₀, hs₀, fun k s hk hℓk hs' α _ _ hn ℱ hne hsz hcu ↦ ?_⟩
    let e := Fintype.equivFinOfCardEq hn
    obtain ⟨hne', hsz', hcard⟩ := map_equiv_family_props e hne hsz
    simpa only [hcard] using hs k s hk hℓk hs' _ hne' hsz' ((isCrossUnion_image_equiv e).mpr hcu)
  · obtain ⟨s₀, hs₀, hs⟩ := h ℓ hℓ₁
    refine ⟨s₀, hs₀, fun k s hk hℓk hs' ℱ hne hsz hcu ↦ ?_⟩
    let e : Fin (s * k + ℓ) ≃ ULift.{u} (Fin (s * k + ℓ)) := Equiv.ulift.symm
    obtain ⟨hne', hsz', hcard⟩ := map_equiv_family_props e hne hsz
    have hres := hs k s hk hℓk hs' (by simp) _ hne' hsz' ((isCrossUnion_image_equiv e).mpr hcu)
    simpa only [hcard] using hres

/-- **Cross Erdős Matching Minimum-Size Conjecture** (Aharoni–Howard; Huang–Loh–Sudakov):
whenever `n ≥ k * (s + 1)` and `ℱ 0, ..., ℱ s` are nonempty `k`-uniform families on `Fin n`
satisfying `U(s + 1, k * (s + 1) - 1)`, the smallest family has cardinality at most
`max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)`. -/
def CrossErdosMatchingMinConjecture : Prop :=
  ∀ n k s : ℕ, k * (s + 1) ≤ n →
    ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin n)),
      (∀ i, (ℱ i).Nonempty) →
      (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
      IsUnionBounded (k * (s + 1) - 1) ℱ →
      ∃ i : Fin (s + 1),
        #(ℱ i) ≤ max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)

/-- Definitional unfolding of `Finset.CrossErdosMatchingMinConjecture`. -/
theorem crossErdosMatchingMinConjecture_def :
    CrossErdosMatchingMinConjecture =
      (∀ n k s : ℕ, k * (s + 1) ≤ n →
        ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin n)),
          (∀ i, (ℱ i).Nonempty) →
          (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
          IsUnionBounded (k * (s + 1) - 1) ℱ →
          ∃ i : Fin (s + 1),
            #(ℱ i) ≤ max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)) := rfl

/-- Arbitrary finite ground-type characterization of `Finset.CrossErdosMatchingMinConjecture` in
any universe `u`. -/
theorem crossErdosMatchingMinConjecture_iff_fintype.{u} :
    CrossErdosMatchingMinConjecture ↔
      (∀ {α : Type u} [Fintype α] [DecidableEq α] (k s : ℕ),
        k * (s + 1) ≤ Fintype.card α →
        ∀ ℱ : Fin (s + 1) → Finset (Finset α),
          (∀ i, (ℱ i).Nonempty) →
          (∀ i, (ℱ i : Set (Finset α)).Sized k) →
          IsUnionBounded (k * (s + 1) - 1) ℱ →
          (Finset.univ.inf' Finset.univ_nonempty fun i ↦ #(ℱ i)) ≤
            max ((Fintype.card α).choose k - (Fintype.card α - s).choose k)
              ((k * (s + 1) - 1).choose k)) := by
  constructor
  · intro h α _ _ k s hkn ℱ hne hsz hub
    let e := Fintype.equivFin α
    obtain ⟨hne', hsz', hcard⟩ := map_equiv_family_props e hne hsz
    obtain ⟨i, hi⟩ :=
      h (Fintype.card α) k s hkn _ hne' hsz' ((isUnionBounded_image_equiv e).mpr hub)
    exact (Finset.inf'_le (fun j ↦ #(ℱ j)) (mem_univ i)).trans (hcard i ▸ hi)
  · intro h n k s hkn ℱ hne hsz hub
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    obtain ⟨hne', hsz', hcard⟩ := map_equiv_family_props e hne hsz
    have hinf := h k s (by simpa using hkn) _ hne' hsz' ((isUnionBounded_image_equiv e).mpr hub)
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin (s + 1) ↦ #((ℱ i).image (Finset.map e.toEmbedding)))
    rw [Fintype.card_ulift, Fintype.card_fin] at hinf
    exact ⟨i, hcard i ▸ hi ▸ hinf⟩

end DualityAndConjectures

/-! ### 3. Simultaneous multi-family coordinate shifting -/

section SimultaneousShifting

private lemma mem_coordShift_of_notMem {α : Type*} [DecidableEq α] {u v : α}
    {𝒜 : Finset (Finset α)} {A' : Finset α} (hA' : A' ∈ coordShift u v 𝒜) (hnot : A' ∉ 𝒜) :
    u ∈ A' ∧ v ∉ A' ∧ insert v (A'.erase u) ∈ 𝒜 := by
  rcases mem_coordShift.mp hA' with ⟨hmem, _⟩ | ⟨_, hu, hv, hins⟩
  · exact (hnot hmem).elim
  · exact ⟨hu, hv, hins⟩

private lemma insert_erase_mem_of_coordShift {α : Type*} [DecidableEq α] {u v : α}
    {𝒜 : Finset (Finset α)} {A' : Finset α} (hA' : A' ∈ coordShift u v 𝒜)
    (hu : u ∉ A') (hv : v ∈ A') : insert u (A'.erase v) ∈ 𝒜 := by
  rcases mem_coordShift.mp hA' with ⟨_, hfix⟩ | ⟨_, hu', _⟩
  · exact hfix hu hv
  · exact (hu hu').elim

private lemma exists_pullback_cover_of_coordShift {ι α : Type*} [DecidableEq α] {u v : α}
    {ℱ : ι → Finset (Finset α)} {F' : ι → Finset α}
    (hF' : ∀ i, F' i ∈ coordShift u v (ℱ i)) :
    (∀ i, F' i ∈ ℱ i) ∨
    (∃ F : ι → Finset α, (∀ i, F i ∈ ℱ i) ∧
      ∀ x : α, (∃ i, x ∈ F' i) → ∃ i, x ∈ F i) ∨
    (∃ F : ι → Finset α, (∀ i, F i ∈ ℱ i) ∧
      (∀ i, v ∉ F' i) ∧ (∃ m, v ∈ F m) ∧
      ∀ x : α, x ≠ u → (∃ i, x ∈ F' i) → ∃ i, x ∈ F i) := by
  classical
  let moved : ι → Prop := fun i ↦ F' i ∉ ℱ i
  by_cases hm_any : ∃ m : ι, moved m
  · obtain ⟨m, hm⟩ := hm_any
    obtain ⟨hm_u, hm_v, hm_in⟩ := mem_coordShift_of_notMem (hF' m) hm
    by_cases hv : ∃ j : ι, v ∈ F' j
    · by_cases hex : ∃ j : ι, u ∉ F' j ∧ v ∈ F' j
      · right; left
        let F : ι → Finset α := fun i ↦
          if moved i then insert v ((F' i).erase u)
          else if u ∉ F' i ∧ v ∈ F' i then insert u ((F' i).erase v)
          else F' i
        refine ⟨F, fun i ↦ ?_, fun x hx ↦ ?_⟩
        · dsimp only [F]
          split_ifs with hmi hci
          · exact (mem_coordShift_of_notMem (hF' i) hmi).2.2
          · exact insert_erase_mem_of_coordShift (hF' i) hci.1 hci.2
          · rcases mem_coordShift.mp (hF' i) with ⟨hmem, _⟩ | ⟨hnot, _⟩
            · exact hmem
            · exact (hmi hnot).elim
        · obtain ⟨i, hxi⟩ := hx
          by_cases hxu : x = u
          · subst hxu
            obtain ⟨j, hju, hjv⟩ := hex
            have hj_nm : ¬ moved j := fun hm' ↦ hju (mem_coordShift_of_notMem (hF' j) hm').1
            exact ⟨j, by simp [F, hj_nm, hju, hjv]⟩
          · by_cases hxv : x = v
            · subst hxv
              exact ⟨m, by simp [F, hm]⟩
            · refine ⟨i, ?_⟩
              dsimp only [F]
              split_ifs
              · exact mem_insert_of_mem (mem_erase.mpr ⟨hxu, hxi⟩)
              · exact mem_insert_of_mem (mem_erase.mpr ⟨hxv, hxi⟩)
              · exact hxi
      · right; left
        obtain ⟨j₀, hj₀_v⟩ := hv
        have hj₀_u : u ∈ F' j₀ := by_contra fun hnot ↦ hex ⟨j₀, hnot, hj₀_v⟩
        have hj₀_nm : ¬ moved j₀ := fun hm' ↦ (mem_coordShift_of_notMem (hF' j₀) hm').2.1 hj₀_v
        let F : ι → Finset α := fun i ↦
          if moved i then insert v ((F' i).erase u) else F' i
        refine ⟨F, fun i ↦ ?_, fun x hx ↦ ?_⟩
        · dsimp only [F]
          split_ifs with hmi
          · exact (mem_coordShift_of_notMem (hF' i) hmi).2.2
          · rcases mem_coordShift.mp (hF' i) with ⟨hmem, _⟩ | ⟨hnot, _⟩
            · exact hmem
            · exact (hmi hnot).elim
        · obtain ⟨i, hxi⟩ := hx
          by_cases hxu : x = u
          · subst hxu
            exact ⟨j₀, by simpa [F, hj₀_nm] using hj₀_u⟩
          · refine ⟨i, ?_⟩
            dsimp only [F]
            split_ifs
            · exact mem_insert_of_mem (mem_erase.mpr ⟨hxu, hxi⟩)
            · exact hxi
    · right; right
      let F : ι → Finset α := fun i ↦
        if moved i then insert v ((F' i).erase u) else F' i
      refine ⟨F, fun i ↦ ?_, fun i hvi ↦ hv ⟨i, hvi⟩, ⟨m, by simp [F, hm]⟩, fun x hxu hx ↦ ?_⟩
      · dsimp only [F]
        split_ifs with hmi
        · exact (mem_coordShift_of_notMem (hF' i) hmi).2.2
        · rcases mem_coordShift.mp (hF' i) with ⟨hmem, _⟩ | ⟨hnot, _⟩
          · exact hmem
          · exact (hmi hnot).elim
      · obtain ⟨i, hxi⟩ := hx
        refine ⟨i, ?_⟩
        dsimp only [F]
        split_ifs
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hxu, hxi⟩)
        · exact hxi
  · left
    exact fun i ↦ not_not.mp fun hnot ↦ hm_any ⟨i, hnot⟩

/-- Simultaneous `(u, v)`-coordinate shifting preserves `Finset.IsUnionBounded q` for all `u, v : α`
and all `q : ℕ`. -/
theorem IsUnionBounded.coordShift {ι α : Type*} [Fintype ι] [DecidableEq α] {u v : α} {q : ℕ}
    {ℱ : ι → Finset (Finset α)} (hℱ : IsUnionBounded q ℱ) :
    IsUnionBounded q (fun i ↦ Finset.coordShift u v (ℱ i)) := by
  intro F' hF'
  rcases exists_pullback_cover_of_coordShift hF' with hstay | ⟨F, hFin, hsub⟩ |
      ⟨F, hFin, hnv, ⟨m, hvm⟩, hsub⟩
  · exact hℱ F' hstay
  · refine (card_le_card fun x hx ↦ ?_).trans (hℱ F hFin)
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨j, hxj⟩ := hsub x ⟨i, hxi⟩
    exact mem_biUnion.mpr ⟨j, mem_univ j, hxj⟩
  · have hm_mem : v ∈ univ.biUnion F := mem_biUnion.mpr ⟨m, mem_univ m, hvm⟩
    have hsub' : univ.biUnion F' ⊆ insert u ((univ.biUnion F).erase v) := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      by_cases hxu : x = u
      · rw [hxu]; exact mem_insert_self u _
      · have hxv : x ≠ v := fun h ↦ hnv i (h ▸ hxi)
        obtain ⟨j, hxj⟩ := hsub x hxu ⟨i, hxi⟩
        exact mem_insert_of_mem (mem_erase.mpr ⟨hxv, mem_biUnion.mpr ⟨j, mem_univ j, hxj⟩⟩)
    calc #(univ.biUnion F')
        ≤ #(insert u ((univ.biUnion F).erase v)) := card_le_card hsub'
      _ ≤ #((univ.biUnion F).erase v) + 1 := card_insert_le _ _
      _ = #(univ.biUnion F) := card_erase_add_one hm_mem
      _ ≤ q := hℱ F hFin

/-- Simultaneous `(u, v)`-coordinate shifting preserves `Finset.IsCrossUnion` on arbitrary index
and ground types. -/
theorem IsCrossUnion.coordShift {ι α : Type*} [DecidableEq α] {u v : α}
    {ℱ : ι → Finset (Finset α)} (hℱ : IsCrossUnion ℱ) :
    IsCrossUnion (fun i ↦ Finset.coordShift u v (ℱ i)) := by
  intro F' hF'
  rcases exists_pullback_cover_of_coordShift hF' with hstay | ⟨F, hFin, hsub⟩ |
      ⟨F, hFin, hnv, _, hsub⟩
  · exact hℱ F' hstay
  · obtain ⟨x, hx⟩ := hℱ F hFin
    exact ⟨x, fun i hxi ↦ let ⟨j, hxj⟩ := hsub x ⟨i, hxi⟩; hx j hxj⟩
  · obtain ⟨x, hx⟩ := hℱ F hFin
    by_cases hxu : x = u
    · exact ⟨v, hnv⟩
    · exact ⟨x, fun i hxi ↦ let ⟨j, hxj⟩ := hsub x hxu ⟨i, hxi⟩; hx j hxj⟩

/-- Finite simultaneous termination of elementary left-shifts on a tuple of families over `Fin n`,
preserving any shift-invariant predicate `P`, every coordinate family's cardinality, and `Set.Sized`
uniformity. -/
theorem exists_tuple_isLeftCompressed_of_invariant {ι : Type*} [Finite ι] {n : ℕ}
    {P : (ι → Finset (Finset (Fin n))) → Prop} {ℱ : ι → Finset (Finset (Fin n))} (hP : P ℱ)
    (hshift : ∀ ⦃𝒢 : ι → Finset (Finset (Fin n))⦄, P 𝒢 →
      ∀ u v : Fin n, u < v → P (fun i ↦ Finset.coordShift u v (𝒢 i))) :
    ∃ ℱ' : ι → Finset (Finset (Fin n)),
      (∀ i, IsLeftCompressed (ℱ' i)) ∧ P ℱ' ∧ (∀ i, #(ℱ' i) = #(ℱ i)) ∧
        ∀ i r, (ℱ i : Set (Finset (Fin n))).Sized r → (ℱ' i : Set (Finset (Fin n))).Sized r := by
  cases nonempty_fintype ι
  let w : (ι → Finset (Finset (Fin n))) → ℕ := fun 𝒢 ↦ ∑ i : ι, familyCoordSum (𝒢 i)
  suffices hmain : ∀ (m : ℕ) (𝒢 : ι → Finset (Finset (Fin n))),
      w 𝒢 = m → P 𝒢 →
      ∃ ℱ' : ι → Finset (Finset (Fin n)),
        (∀ i, IsLeftCompressed (ℱ' i)) ∧ P ℱ' ∧ (∀ i, #(ℱ' i) = #(𝒢 i)) ∧
          ∀ i r, (𝒢 i : Set (Finset (Fin n))).Sized r →
            (ℱ' i : Set (Finset (Fin n))).Sized r from
    hmain (w ℱ) ℱ rfl hP
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro 𝒢 hm hP𝒢
    by_cases hlc : ∀ i, IsLeftCompressed (𝒢 i)
    · exact ⟨𝒢, hlc, hP𝒢, fun _ ↦ rfl, fun _ _ h ↦ h⟩
    · push Not at hlc
      obtain ⟨i₀, hi₀⟩ := hlc
      obtain ⟨u, v, huv, hlt⟩ := not_isLeftCompressed_iff_exists_coordShift_lt.mp hi₀
      let 𝒢' : ι → Finset (Finset (Fin n)) := fun i ↦ Finset.coordShift u v (𝒢 i)
      have hw_lt : w 𝒢' < w 𝒢 := sum_lt_sum
        (fun i _ ↦ familyCoordSum_coordShift_le huv (𝒢 i)) ⟨i₀, mem_univ i₀, hlt⟩
      obtain ⟨ℱ', hℱ'lc, hℱ'P, hℱ'card, hℱ'sz⟩ := ih _ (hm ▸ hw_lt) 𝒢' rfl (hshift hP𝒢 u v huv)
      refine ⟨ℱ', hℱ'lc, hℱ'P, fun i ↦ (hℱ'card i).trans (card_coordShift u v (𝒢 i)),
        fun i r hir ↦ hℱ'sz i r hir.coordShift⟩

/-- Simultaneous left-compression of a finite tuple of `IsUnionBounded q` families on `Fin n`,
preserving cardinalities, uniformities, and `Finset.IsUnionBounded q`. -/
theorem exists_tuple_isLeftCompressed_of_isUnionBounded {ι : Type*} [Fintype ι] {n q : ℕ}
    {ℱ : ι → Finset (Finset (Fin n))} (hℱ : IsUnionBounded q ℱ) :
    ∃ ℱ' : ι → Finset (Finset (Fin n)),
      (∀ i, IsLeftCompressed (ℱ' i)) ∧ IsUnionBounded q ℱ' ∧ (∀ i, #(ℱ' i) = #(ℱ i)) ∧
        ∀ i r, (ℱ i : Set (Finset (Fin n))).Sized r → (ℱ' i : Set (Finset (Fin n))).Sized r :=
  exists_tuple_isLeftCompressed_of_invariant hℱ fun _ h𝒢 _ _ _ ↦ h𝒢.coordShift

/-- Simultaneous left-compression of a tuple of `IsCrossUnion` families on `Fin n`, preserving
cardinalities, uniformities, and `Finset.IsCrossUnion`. -/
theorem exists_tuple_isLeftCompressed_of_isCrossUnion {ι : Type*} [Finite ι] {n : ℕ}
    {ℱ : ι → Finset (Finset (Fin n))} (hℱ : IsCrossUnion ℱ) :
    ∃ ℱ' : ι → Finset (Finset (Fin n)),
      (∀ i, IsLeftCompressed (ℱ' i)) ∧ IsCrossUnion ℱ' ∧ (∀ i, #(ℱ' i) = #(ℱ i)) ∧
        ∀ i r, (ℱ i : Set (Finset (Fin n))).Sized r → (ℱ' i : Set (Finset (Fin n))).Sized r :=
  exists_tuple_isLeftCompressed_of_invariant hℱ fun _ h𝒢 _ _ _ ↦ h𝒢.coordShift

/-- Any nonempty `k`-uniform left-compressed family on `Fin n` (`k ≤ n`) contains the initial
segment `finInitialSegment n k`. -/
theorem finInitialSegment_mem_of_isLeftCompressed {n k : ℕ} (hk : k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℱ) (hne : ℱ.Nonempty)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) :
    finInitialSegment n k ∈ ℱ := by
  obtain ⟨A, hA⟩ := hne
  have hle : IsCoordLe (finInitialSegment n k) A := by
    rw [isCoordLe_iff_card_filter_le]
    refine ⟨(card_finInitialSegment_of_le hk).trans (hsz hA).symm, fun m ↦ ?_⟩
    by_cases hkm : k ≤ m.val + 1
    · have heq : {x ∈ finInitialSegment n k | x ≤ m} = finInitialSegment n k :=
        filter_true_of_mem fun x hx ↦
          show x.val ≤ m.val by have := mem_finInitialSegment.mp hx; omega
      rw [heq, card_finInitialSegment_of_le hk]
      exact (card_le_card (filter_subset _ A)).trans_eq (hsz hA)
    · have hsub1 : {x ∈ A | x ≤ m} ⊆ finInitialSegment n (m.val + 1) := fun x hx ↦
        mem_finInitialSegment.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
      have hsub2 : finInitialSegment n (m.val + 1) ⊆ {x ∈ finInitialSegment n k | x ≤ m} :=
        fun x hx ↦ by
          have hxm := mem_finInitialSegment.mp hx
          exact mem_filter.mpr ⟨mem_finInitialSegment.mpr (by omega), Nat.le_of_lt_succ hxm⟩
      exact (card_le_card hsub1).trans (card_le_card hsub2)
  exact (isCoordShifted_iff_isLeftCompressed.mpr hlc) hA hle

end SimultaneousShifting

/-! ### 4. Probabilistic Katona circle method and nested equality rigidity -/

section KatonaCrossUnion

private lemma card_perm_filter_map_eq {α : Type*} [Fintype α] [DecidableEq α]
    (B A : Finset α) (hcard : #B = #A) :
    #((univ : Finset (Equiv.Perm α)).filter fun σ : Equiv.Perm α ↦ B.map σ.toEmbedding = A) =
      (#B)! * (Fintype.card α - #B)! := by
  have hpref_ne : (Numbering.prefixed B).Nonempty :=
    card_pos.mp (by rw [Numbering.card_prefixed]; positivity)
  obtain ⟨π₀, hπ₀⟩ := hpref_ne
  rw [Numbering.mem_prefixed] at hπ₀
  have hcard_pref : #(Numbering.prefixed A) = (#B)! * (Fintype.card α - #B)! := by
    rw [Numbering.card_prefixed, hcard]
  rw [← hcard_pref]
  refine Finset.card_bij (fun σ _ ↦ σ.symm.trans π₀) (fun σ hσ ↦ ?_) ?_ ?_
  · rw [mem_filter] at hσ
    rw [Numbering.mem_prefixed]
    intro x
    have hxA : x ∈ A ↔ x ∈ B.map σ.toEmbedding := by rw [hσ.2]
    rw [Equiv.trans_apply, hxA, mem_map]
    simp only [Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Equiv.symm_apply_apply]
      simpa [hcard] using (hπ₀ y).mp hy
    · intro hlt
      have hy : σ.symm x ∈ B := (hπ₀ (σ.symm x)).mpr (hcard ▸ hlt)
      exact ⟨σ.symm x, hy, σ.apply_symm_apply x⟩
  · intro σ₁ _ σ₂ _ heq
    have hinv : σ₁.symm = σ₂.symm := Equiv.ext fun x ↦ π₀.injective (DFunLike.congr_fun heq x)
    exact Equiv.symm_bijective.injective hinv
  · intro π hπ
    rw [Numbering.mem_prefixed] at hπ
    refine ⟨π₀.trans π.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · ext x
      rw [mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hlt : π₀ y < #B := (hπ₀ y).mp hy
        have hlt' : π ((π₀.trans π.symm) y) < #A := by
          simpa [Equiv.trans_apply, hcard] using hlt
        exact (hπ _).mpr hlt'
      · intro hx
        have hlt : π x < #A := (hπ x).mp hx
        refine ⟨(π₀.trans π.symm).symm x, (hπ₀ _).mpr ?_, Equiv.apply_symm_apply _ x⟩
        simpa [Equiv.trans_apply, hcard] using hlt
    · ext x
      simp

private lemma sum_card_div_choose_eq_perm_avg {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {k : ι → ℕ} {𝒢 : ι → Finset (Finset α)}
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized (k i))
    {B : ι → Finset α} (hBcard : ∀ i, #(B i) = k i) :
    ∑ i : ι, (#(𝒢 i) : ℝ) / ((Fintype.card α).choose (k i) : ℝ) =
      (∑ σ : Equiv.Perm α, (#{i : ι | (B i).map σ.toEmbedding ∈ 𝒢 i} : ℝ)) /
        ((Fintype.card α)! : ℝ) := by
  set n := Fintype.card α
  have hkn : ∀ i, k i ≤ n := fun i ↦ (hBcard i) ▸ (B i).card_le_univ
  have hn_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hterm : ∀ i : ι, (#(𝒢 i) : ℝ) / (n.choose (k i) : ℝ) =
      (∑ σ : Equiv.Perm α, (if (B i).map σ.toEmbedding ∈ 𝒢 i then (1 : ℝ) else 0)) / (n ! : ℝ) := by
    intro i
    have hch : (n.choose (k i) : ℝ) * (((k i)! * (n - k i)! : ℕ) : ℝ) = (n ! : ℝ) := by
      exact_mod_cast (mul_assoc _ _ _).symm.trans (Nat.choose_mul_factorial_mul_factorial (hkn i))
    have hfac_pos : (0 : ℝ) < (((k i)! * (n - k i)! : ℕ) : ℝ) := by positivity
    have hch_pos : (0 : ℝ) < (n.choose (k i) : ℝ) := by
      exact_mod_cast Nat.choose_pos (hkn i)
    have hcount : ∑ σ : Equiv.Perm α, (if (B i).map σ.toEmbedding ∈ 𝒢 i then (1 : ℝ) else 0) =
        (#(𝒢 i) : ℝ) * (((k i)! * (n - k i)! : ℕ) : ℝ) := by
      have hnat : (∑ σ : Equiv.Perm α, (if (B i).map σ.toEmbedding ∈ 𝒢 i then 1 else 0)) =
          #(𝒢 i) * ((k i)! * (n - k i)!) := by
        calc ∑ σ : Equiv.Perm α, (if (B i).map σ.toEmbedding ∈ 𝒢 i then 1 else 0)
            = ∑ σ : Equiv.Perm α,
                ∑ A ∈ 𝒢 i, (if (B i).map σ.toEmbedding = A then 1 else 0) := by
              refine sum_congr rfl fun σ _ ↦ ?_
              rw [sum_ite_eq (𝒢 i) ((B i).map σ.toEmbedding) (fun _ ↦ 1)]
          _ = ∑ A ∈ 𝒢 i, ∑ σ : Equiv.Perm α,
                (if (B i).map σ.toEmbedding = A then 1 else 0) := sum_comm
          _ = ∑ A ∈ 𝒢 i, #((univ : Finset (Equiv.Perm α)).filter
                fun σ : Equiv.Perm α ↦ (B i).map σ.toEmbedding = A) := by
              refine sum_congr rfl fun A _ ↦ by rw [card_filter]
          _ = ∑ _A ∈ 𝒢 i, ((k i)! * (n - k i)!) := by
              refine sum_congr rfl fun A hA ↦ ?_
              rw [card_perm_filter_map_eq (B i) A ((hBcard i).trans (hsz i hA).symm), hBcard i]
          _ = #(𝒢 i) * ((k i)! * (n - k i)!) := by simp
      simpa [Nat.cast_sum] using congrArg ((↑) : ℕ → ℝ) hnat
    rw [hcount, div_eq_div_iff hch_pos.ne' hn_pos.ne']
    nlinarith
  simp_rw [hterm, ← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [card_filter, Nat.cast_sum]
  simp

private lemma exists_cover_fin_card_eq {ι α : Type*} [Fintype ι] [Nonempty α] [Fintype α]
    [DecidableEq α] {k : ι → ℕ} (hkn : ∀ i, k i ≤ Fintype.card α)
    (hsum : Fintype.card α ≤ ∑ i, k i) :
    ∃ B : ι → Finset α, (∀ i, #(B i) = k i) ∧ univ.biUnion B = univ := by
  set n := Fintype.card α
  set m := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  let e : Fin n ≃ α := (Fintype.equivFin α).symm
  let eι : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let k' : Fin m → ℕ := fun t ↦ k (eι t)
  let p : Fin m → ℕ := fun j ↦ ∑ t : Fin m with t < j, k' t
  let B₀ : Fin m → Finset (Fin n) := fun j ↦
    (range (k' j)).image fun t ↦ ⟨(p j + t) % n, Nat.mod_lt _ hn_pos⟩
  have hB₀_card : ∀ j : Fin m, #(B₀ j) = k' j := fun j ↦ by
    rw [card_image_of_injOn ?_, card_range]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [mem_coe, mem_range] at ht₁ ht₂
    have hlt₁ : t₁ < n := ht₁.trans_le (hkn (eι j))
    have hlt₂ : t₂ < n := ht₂.trans_le (hkn (eι j))
    have hmod : (p j + t₁) % n = (p j + t₂) % n := congrArg Fin.val heq
    have hdvd : (n : ℤ) ∣ ((t₂ : ℤ) - (t₁ : ℤ)) := by
      have h1 : (n : ℤ) * ((p j + t₁) / n : ℤ) + ((p j + t₁) % n : ℤ) = (p j : ℤ) + (t₁ : ℤ) := by
        exact_mod_cast Nat.div_add_mod (p j + t₁) n
      have h2 : (n : ℤ) * ((p j + t₂) / n : ℤ) + ((p j + t₂) % n : ℤ) = (p j : ℤ) + (t₂ : ℤ) := by
        exact_mod_cast Nat.div_add_mod (p j + t₂) n
      have hm : (((p j + t₁) % n : ℕ) : ℤ) = (((p j + t₂) % n : ℕ) : ℤ) := by
        exact_mod_cast hmod
      refine ⟨((p j + t₂) / n : ℤ) - ((p j + t₁) / n : ℤ), ?_⟩
      linarith
    obtain ⟨q, hq⟩ := hdvd
    have hbounds : -(n : ℤ) < (t₂ : ℤ) - (t₁ : ℤ) ∧ (t₂ : ℤ) - (t₁ : ℤ) < (n : ℤ) := by omega
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · nlinarith [show q ≤ -1 by omega]
      · nlinarith [show 1 ≤ q by omega]
    have hsub0 : (t₂ : ℤ) - (t₁ : ℤ) = 0 := by rw [hq, hq0, mul_zero]
    omega
  have hsum_k' : ∑ j : Fin m, k' j = ∑ i : ι, k i := eι.sum_comp k
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := by omega
    have hm_emp : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm_zero
    simp at hsum
    omega
  have hB₀_cov : univ.biUnion B₀ = univ := by
    refine eq_univ_of_forall fun x ↦ mem_biUnion.mpr ?_
    let S : Finset (Fin m) := univ.filter fun j ↦ x.val < ∑ t : Fin m with t ≤ j, k' t
    have hS_ne : S.Nonempty := by
      let last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
      refine ⟨last, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have heq_univ : (univ.filter fun t : Fin m ↦ t ≤ last) = univ :=
        filter_true_of_mem fun t _ ↦ Nat.le_sub_one_of_lt t.isLt
      rw [heq_univ, hsum_k']
      exact x.isLt.trans_le hsum
    let j₀ : Fin m := S.min' hS_ne
    have hj₀ : j₀ ∈ S := min'_mem S hS_ne
    have hj₀_lt : x.val < ∑ t : Fin m with t ≤ j₀, k' t := (mem_filter.mp hj₀).2
    have hj₀_ge : p j₀ ≤ x.val := by
      rcases eq_or_lt_of_le (Nat.zero_le j₀.val) with h0 | hpos
      · have hp0 : p j₀ = 0 := by
          dsimp only [p]
          have hemp : (univ.filter fun t : Fin m ↦ t < j₀) = ∅ :=
            filter_eq_empty_iff.mpr fun t _ hlt ↦ by have : t.val < j₀.val := hlt; omega
          rw [hemp, sum_empty]
        omega
      · let j₁ : Fin m := ⟨j₀.val - 1, by omega⟩
        have hj₁_lt : j₁ < j₀ := by change j₀.val - 1 < j₀.val; omega
        have hj₁_not : j₁ ∉ S := fun hm ↦ (min'_le S j₁ hm).not_gt hj₁_lt
        rw [mem_filter, not_and, not_lt] at hj₁_not
        have hfilt_eq : (univ.filter fun t : Fin m ↦ t < j₀) =
            univ.filter fun t : Fin m ↦ t ≤ j₁ := by
          ext t; simp only [mem_filter, mem_univ, true_and]; exact Nat.lt_iff_le_pred hpos
        change ∑ t : Fin m with t < j₀, k' t ≤ x.val
        rw [hfilt_eq]
        exact hj₁_not (mem_univ j₁)
    have hsplit : (∑ t : Fin m with t ≤ j₀, k' t) = p j₀ + k' j₀ := by
      have hfilt : (univ.filter fun t : Fin m ↦ t ≤ j₀) =
          insert j₀ (univ.filter fun t : Fin m ↦ t < j₀) := by
        ext t; simp only [mem_filter, mem_univ, true_and, mem_insert]
        exact le_iff_eq_or_lt
      have hnot : j₀ ∉ univ.filter fun t : Fin m ↦ t < j₀ := fun hm ↦
        (mem_filter.mp hm).2.false
      rw [hfilt, sum_insert hnot, add_comm]
    have ht_lt : x.val - p j₀ < k' j₀ := by omega
    refine ⟨j₀, mem_univ j₀, mem_image.mpr ⟨x.val - p j₀, mem_range.mpr ht_lt, ?_⟩⟩
    ext
    simp only [Nat.add_sub_cancel' hj₀_ge, Nat.mod_eq_of_lt x.isLt]
  refine ⟨fun i ↦ (B₀ (eι.symm i)).map e.toEmbedding, fun i ↦ ?_, ?_⟩
  · rw [card_map, hB₀_card, show k' (eι.symm i) = k i by simp [k']]
  · ext a
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    have he_mem : e.symm a ∈ univ.biUnion B₀ := hB₀_cov ▸ mem_univ (e.symm a)
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp he_mem
    exact ⟨eι j, mem_map.mpr ⟨e.symm a, by simpa using hj, e.apply_symm_apply a⟩⟩

private lemma sum_ite_zero_one_eq_card_sub_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i₀ : ι) :
    ∑ i : ι, (if i = i₀ then (0 : ℝ) else 1) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have h1 : (∑ _i ∈ univ.erase i₀, (1 : ℝ)) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, nsmul_eq_mul, mul_one]
  rw [← add_sum_erase univ (fun i ↦ if i = i₀ then (0 : ℝ) else 1) (mem_univ i₀)]
  simp only [↓reduceIte, zero_add]
  exact (sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_erase hi)).trans
    h1

/-- **Probabilistic Katona Circle Inequality** (`sum_card_div_choose_le_of_isCrossUnion`): if
`𝒢` is a cross-union tuple of `k i`-uniform families on a finite ground type `α` satisfying
`Fintype.card α ≤ ∑ i, k i`, then
`∑ i, #(𝒢 i) / (Fintype.card α).choose (k i) ≤ Fintype.card ι - 1`. -/
theorem sum_card_div_choose_le_of_isCrossUnion {ι α : Type*} [Fintype ι] [Fintype α]
    {k : ι → ℕ} {𝒢 : ι → Finset (Finset α)} (hsum : Fintype.card α ≤ ∑ i, k i)
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized (k i)) (hcu : IsCrossUnion 𝒢) :
    ∑ i : ι, (#(𝒢 i) : ℝ) / ((Fintype.card α).choose (k i) : ℝ) ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  classical
  by_cases hemp : IsEmpty ι
  · simp [Fintype.card_eq_zero]
  have hne_ι : Nonempty ι := not_isEmpty_iff.mp hemp
  by_cases hα : IsEmpty α
  · have hge : ∃ i, 𝒢 i = ∅ := by
      by_contra! hall
      choose F hF using hall
      obtain ⟨x, _⟩ := hcu F hF
      exact IsEmpty.false x
    obtain ⟨i₂, hi₂⟩ := hge
    have hterm : ∀ i, (#(𝒢 i) : ℝ) / ((Fintype.card α).choose (k i) : ℝ) ≤
        if i = i₂ then 0 else 1 := fun i ↦ by
      split_ifs with hi
      · simp [hi, hi₂]
      · have hle_ch : #(𝒢 i) ≤ (Fintype.card α).choose (k i) := (hsz i).card_le
        by_cases hch0 : (Fintype.card α).choose (k i) = 0
        · have : #(𝒢 i) = 0 := by omega
          simp [this]
        · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hch0)]
          exact_mod_cast hle_ch
    have hle_sum : ∑ i : ι, (#(𝒢 i) : ℝ) / ((Fintype.card α).choose (k i) : ℝ) ≤
        ∑ i : ι, (if i = i₂ then (0 : ℝ) else 1) := sum_le_sum fun i _ ↦ hterm i
    exact hle_sum.trans_eq (sum_ite_zero_one_eq_card_sub_one i₂)
  have hne_α : Nonempty α := not_isEmpty_iff.mp hα
  by_cases hbig : ∃ i₀ : ι, Fintype.card α < k i₀
  · obtain ⟨i₀, hi₀⟩ := hbig
    have h𝒢₀ : 𝒢 i₀ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      have hc := (hsz i₀ hA).symm ▸ A.card_le_univ
      omega
    have hterm : ∀ i : ι, (#(𝒢 i) : ℝ) / ((Fintype.card α).choose (k i) : ℝ) ≤
        if i = i₀ then 0 else 1 := fun i ↦ by
      split_ifs with hi
      · simp [hi, h𝒢₀]
      · by_cases hle : k i ≤ Fintype.card α
        · rw [div_le_one (by exact_mod_cast Nat.choose_pos hle)]
          exact_mod_cast (hsz i).card_le
        · have hch0 : (Fintype.card α).choose (k i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hch0]
    have hle_sum : ∑ i : ι, (#(𝒢 i) : ℝ) / ((Fintype.card α).choose (k i) : ℝ) ≤
        ∑ i : ι, (if i = i₀ then (0 : ℝ) else 1) := sum_le_sum fun i _ ↦ hterm i
    exact hle_sum.trans_eq (sum_ite_zero_one_eq_card_sub_one i₀)
  · push Not at hbig
    obtain ⟨B, hBcard, hBcov⟩ := exists_cover_fin_card_eq hbig hsum
    rw [sum_card_div_choose_eq_perm_avg hsz hBcard]
    have hperm_le : ∀ σ : Equiv.Perm α, #{i : ι | (B i).map σ.toEmbedding ∈ 𝒢 i} ≤
        Fintype.card ι - 1 := fun σ ↦ by
      have hne_univ : univ.filter (fun i : ι ↦ (B i).map σ.toEmbedding ∈ 𝒢 i) ≠ univ := by
        intro heq
        obtain ⟨x, hx⟩ := hcu (fun i ↦ (B i).map σ.toEmbedding) fun i ↦ by
          have hm : i ∈ univ.filter (fun i : ι ↦ (B i).map σ.toEmbedding ∈ 𝒢 i) :=
            heq.symm ▸ mem_univ i
          exact (mem_filter.mp hm).2
        have hx_cov : σ.symm x ∈ univ.biUnion B := hBcov ▸ mem_univ _
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx_cov
        exact hx i (mem_map.mpr ⟨σ.symm x, hi, σ.apply_symm_apply x⟩)
      have hlt : #{i : ι | (B i).map σ.toEmbedding ∈ 𝒢 i} < Fintype.card ι :=
        lt_of_le_of_ne (card_filter_le _ _) fun hcard ↦
          hne_univ (eq_univ_of_card _ (by simpa using hcard))
      omega
    have hn_pos : (0 : ℝ) < ((Fintype.card α)! : ℝ) := by positivity
    rw [div_le_iff₀ hn_pos]
    calc ∑ σ : Equiv.Perm α, (#{i : ι | (B i).map σ.toEmbedding ∈ 𝒢 i} : ℝ)
        ≤ ∑ _σ : Equiv.Perm α, ((Fintype.card ι - 1 : ℕ) : ℝ) :=
          sum_le_sum fun σ _ ↦ by exact_mod_cast hperm_le σ
      _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * ((Fintype.card α)! : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, mul_comm]

/-- **Katona Partition Hitting Uniqueness**: whenever equality holds in
`sum_card_div_choose_le_of_isCrossUnion` for a cross-union tuple `𝒢` and `P : ι → Finset α` is any
covering tuple with `#(P i) = k i` and `univ.biUnion P = univ`, there is a unique index `i : ι`
satisfying `P i ∉ 𝒢 i`. -/
theorem card_partition_filter_notMem_eq_one_of_sum_eq {ι α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] {k : ι → ℕ} {𝒢 : ι → Finset (Finset α)}
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized (k i)) (hcu : IsCrossUnion 𝒢)
    (heq : ∑ i : ι, (#(𝒢 i) : ℝ) / ((Fintype.card α).choose (k i) : ℝ) =
      ((Fintype.card ι - 1 : ℕ) : ℝ))
    {P : ι → Finset α} (hPcard : ∀ i, #(P i) = k i) (hPcov : univ.biUnion P = univ) :
    #{i : ι | P i ∉ 𝒢 i} = 1 := by
  have havg := sum_card_div_choose_eq_perm_avg hsz hPcard
  rw [heq] at havg
  have hn_pos : (0 : ℝ) < ((Fintype.card α)! : ℝ) := by positivity
  have hperm_le : ∀ σ : Equiv.Perm α, #{i : ι | (P i).map σ.toEmbedding ∈ 𝒢 i} ≤
      Fintype.card ι - 1 := fun σ ↦ by
    have hne_univ : univ.filter (fun i : ι ↦ (P i).map σ.toEmbedding ∈ 𝒢 i) ≠ univ := by
      intro heq'
      obtain ⟨x, hx⟩ := hcu (fun i ↦ (P i).map σ.toEmbedding) fun i ↦ by
        have hm : i ∈ univ.filter (fun i : ι ↦ (P i).map σ.toEmbedding ∈ 𝒢 i) :=
          heq'.symm ▸ mem_univ i
        exact (mem_filter.mp hm).2
      have hx_cov : σ.symm x ∈ univ.biUnion P := hPcov ▸ mem_univ _
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx_cov
      exact hx i (mem_map.mpr ⟨σ.symm x, hi, σ.apply_symm_apply x⟩)
    have hlt : #{i : ι | (P i).map σ.toEmbedding ∈ 𝒢 i} < Fintype.card ι :=
      lt_of_le_of_ne (card_filter_le _ _) fun hcard ↦
        hne_univ (eq_univ_of_card _ (by simpa using hcard))
    omega
  have hsum_eq : ∑ σ : Equiv.Perm α,
      (((Fintype.card ι - 1 : ℕ) : ℝ) - (#{i : ι | (P i).map σ.toEmbedding ∈ 𝒢 i} : ℝ)) = 0 := by
    have hmul : ∑ σ : Equiv.Perm α, (#{i : ι | (P i).map σ.toEmbedding ∈ 𝒢 i} : ℝ) =
        ((Fintype.card ι - 1 : ℕ) : ℝ) * ((Fintype.card α)! : ℝ) :=
      (div_eq_iff hn_pos.ne').mp havg.symm
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, mul_comm, hmul,
      sub_self]
  have hrefl_zero := (sum_eq_zero_iff_of_nonneg fun σ _ ↦ by
    have := hperm_le σ
    exact sub_nonneg.mpr (by exact_mod_cast this)).mp hsum_eq (Equiv.refl α) (mem_univ _)
  have hrefl_card : #{i : ι | P i ∈ 𝒢 i} = Fintype.card ι - 1 := by
    have hcast : ((#{i : ι | P i ∈ 𝒢 i} : ℕ) : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      have hrefl : #{i : ι | (P i).map (Equiv.refl α).toEmbedding ∈ 𝒢 i} =
          #{i : ι | P i ∈ 𝒢 i} := by simp
      rw [hrefl] at hrefl_zero
      linarith
    exact_mod_cast hcast
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ P i ∈ 𝒢 i)
  rw [card_univ, hrefl_card] at hpart
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  omega

private lemma fin_one_ne_zero {s : ℕ} (hs : 1 ≤ s) : (1 : Fin (s + 1)) ≠ 0 := by
  intro h
  have hv : (1 : Fin (s + 1)).val = (0 : Fin (s + 1)).val := congrArg Fin.val h
  change 1 % (s + 1) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_two_ne_zero {s : ℕ} (hs : 2 ≤ s) : (2 : Fin (s + 1)) ≠ 0 := by
  intro h
  have hv : (2 : Fin (s + 1)).val = (0 : Fin (s + 1)).val := congrArg Fin.val h
  change 2 % (s + 1) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_two_ne_one {s : ℕ} (hs : 2 ≤ s) : (2 : Fin (s + 1)) ≠ 1 := by
  intro h
  have hv : (2 : Fin (s + 1)).val = (1 : Fin (s + 1)).val := congrArg Fin.val h
  change 2 % (s + 1) = 1 % (s + 1) at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma biUnion_comp_perm_eq_univ {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {P : ι → Finset α} (hP : univ.biUnion P = univ) (π : Equiv.Perm ι) :
    univ.biUnion (P ∘ π) = univ := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, Function.comp_apply, iff_true]
  have hx : x ∈ univ.biUnion P := hP ▸ mem_univ x
  obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx
  exact ⟨π.symm t, by simpa using hxt⟩

private lemma pairwise_disjoint_cons_sdiff {α : Type*} [DecidableEq α] {s : ℕ}
    {A U : Finset α} {Q : Fin s → Finset α} (hQdisj : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hQcov : univ.biUnion Q = U \ A) :
    Pairwise fun i j : Fin (s + 1) ↦
      Disjoint (Fin.cons (α := fun _ ↦ Finset α) A Q i)
        (Fin.cons (α := fun _ ↦ Finset α) A Q j) := by
  intro i j hij
  induction i using Fin.induction with
  | zero =>
    induction j using Fin.induction with
    | zero => exact (hij rfl).elim
    | succ b =>
      exact disjoint_sdiff_self_right.mono_right (hQcov ▸ subset_biUnion_of_mem Q (mem_univ b))
  | succ a =>
    induction j using Fin.induction with
    | zero =>
      exact (disjoint_sdiff_self_right.mono_right
        (hQcov ▸ subset_biUnion_of_mem Q (mem_univ a))).symm
    | succ b => exact hQdisj fun h' ↦ hij (congrArg Fin.succ h')

private lemma biUnion_fin_cons {α : Type*} [DecidableEq α] {s : ℕ}
    (A : Finset α) (Q : Fin s → Finset α) :
    univ.biUnion (Fin.cons A Q) = A ∪ univ.biUnion Q := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.induction with
    | zero => left; exact hi
    | succ a => right; exact ⟨a, hi⟩
  · rintro (hx | ⟨a, hx⟩)
    · exact ⟨0, hx⟩
    · exact ⟨a.succ, hx⟩

private lemma exists_partition_finset {α : Type*} [DecidableEq α] :
    ∀ (t k : ℕ) (U : Finset α), #U = t * k →
      ∃ P : Fin t → Finset α, (∀ i, #(P i) = k) ∧
        (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧ univ.biUnion P = U
  | 0, _, U, hU => by
    rw [zero_mul, card_eq_zero] at hU
    subst hU
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
  | t + 1, k, U, hU => by
    have hle : k ≤ #U := by rw [hU, Nat.add_mul, one_mul]; omega
    obtain ⟨A, hAU, hAk⟩ := exists_subset_card_eq hle
    have hsd : #(U \ A) = t * k := by
      rw [card_sdiff_of_subset hAU, hU, hAk, Nat.add_mul, one_mul, Nat.add_sub_cancel_right]
    obtain ⟨Q, hQcard, hQdisj, hQcov⟩ := exists_partition_finset t k (U \ A) hsd
    refine ⟨Fin.cons A Q, Fin.cases hAk hQcard, pairwise_disjoint_cons_sdiff hQdisj hQcov, ?_⟩
    rw [biUnion_fin_cons, hQcov, union_sdiff_of_subset hAU]

private lemma exists_partition_with_one {α : Type*} [Fintype α] [DecidableEq α] {s k : ℕ}
    (hn : Fintype.card α = (s + 1) * k) {A : Finset α} (hA : #A = k) (j₀ : Fin (s + 1)) :
    ∃ P : Fin (s + 1) → Finset α, P j₀ = A ∧ (∀ i, #(P i) = k) ∧
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧ univ.biUnion P = univ := by
  have hcompl : #((univ : Finset α) \ A) = s * k := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, hn, hA, Nat.add_mul, one_mul,
      Nat.add_sub_cancel_right]
  obtain ⟨Q, hQcard, hQdisj, hQcov⟩ := exists_partition_finset s k (univ \ A) hcompl
  let P₀ : Fin (s + 1) → Finset α := Fin.cons A Q
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 j₀
  refine ⟨P₀ ∘ σ, by simp [P₀, σ], fun i ↦ ?_, fun i j hij ↦
    pairwise_disjoint_cons_sdiff hQdisj hQcov (σ.injective.ne hij), ?_⟩
  · dsimp only [Function.comp_apply, P₀]
    cases σ i using Fin.cases with
    | zero => exact hA
    | succ a => exact hQcard a
  · have hcov₀ : univ.biUnion P₀ = univ := by
      rw [biUnion_fin_cons, hQcov, union_sdiff_of_subset (subset_univ A)]
    exact biUnion_comp_perm_eq_univ hcov₀ σ

private lemma exists_partition_with_two {α : Type*} [Fintype α] [DecidableEq α] {s k : ℕ}
    (hs : 1 ≤ s) (hn : Fintype.card α = (s + 1) * k) {A B : Finset α}
    (hA : #A = k) (hB : #B = k) (hdisj : Disjoint A B) :
    ∃ P : Fin (s + 1) → Finset α, P 0 = A ∧ P 1 = B ∧ (∀ i, #(P i) = k) ∧
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧ univ.biUnion P = univ := by
  have hsd : #((univ : Finset α) \ (A ∪ B)) = (s - 1) * k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, card_union_of_disjoint hdisj, hA, hB]
    have hmul : (s + 1) * k = (s - 1) * k + (k + k) := by
      have : s + 1 = (s - 1) + 2 := by omega
      rw [this, Nat.add_mul, Nat.two_mul]
    omega
  obtain ⟨Q, hQcard, hQdisj, hQcov⟩ := exists_partition_finset (s - 1) k (univ \ (A ∪ B)) hsd
  let P : Fin (s + 1) → Finset α := fun i ↦ match i with
    | ⟨0, _⟩ => A
    | ⟨1, _⟩ => B
    | ⟨m + 2, hm⟩ => Q ⟨m, by omega⟩
  have h1val : (1 : Fin (s + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (by change (1 : ℕ) % (s + 1) = 1; exact Nat.mod_eq_of_lt (by omega))
  have hdisj_Q : ∀ (a : Fin (s - 1)), Disjoint A (Q a) ∧ Disjoint B (Q a) := fun a ↦ by
    have hsub : Q a ⊆ univ \ (A ∪ B) := hQcov ▸ subset_biUnion_of_mem Q (mem_univ a)
    exact ⟨disjoint_left.mpr fun x hxA hxQ ↦ (mem_sdiff.mp (hsub hxQ)).2 (mem_union_left B hxA),
      disjoint_left.mpr fun x hxB hxQ ↦ (mem_sdiff.mp (hsub hxQ)).2 (mem_union_right A hxB)⟩
  refine ⟨P, rfl, by rw [h1val], ?_, ?_, ?_⟩
  · rintro ⟨_ | _ | ni, hi⟩
    · exact hA
    · exact hB
    · exact hQcard _
  · intro i j hij
    rcases i with ⟨_ | _ | ni, hi⟩ <;> rcases j with ⟨_ | _ | nj, hj⟩
    · exact (hij rfl).elim
    · exact hdisj
    · exact (hdisj_Q _).1
    · exact hdisj.symm
    · exact (hij rfl).elim
    · exact (hdisj_Q _).2
    · exact (hdisj_Q _).1.symm
    · exact (hdisj_Q _).2.symm
    · exact hQdisj fun heq ↦
        hij (Fin.ext (by dsimp; have := congrArg Fin.val heq; dsimp at this; omega))
  · refine eq_univ_of_forall fun x ↦ mem_biUnion.mpr ?_
    by_cases hxA : x ∈ A
    · exact ⟨⟨0, by omega⟩, mem_univ _, hxA⟩
    · by_cases hxB : x ∈ B
      · exact ⟨⟨1, by omega⟩, mem_univ _, hxB⟩
      · have hxQ : x ∈ univ.biUnion Q := by
          rw [hQcov, mem_sdiff, mem_union]
          exact ⟨mem_univ x, not_or.mpr ⟨hxA, hxB⟩⟩
        obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hxQ
        exact ⟨⟨t.val + 2, by omega⟩, mem_univ _, hxt⟩

private lemma eq_of_card_filter_notMem_eq_one_unique_aux {ι : Type*} [Fintype ι]
    {P : ι → Prop} [DecidablePred P] (hcard : #{i : ι | ¬ P i} = 1) {j : ι} (hj : ¬ P j) :
    ∀ i : ι, i ≠ j → P i := by
  classical
  have hj_mem : j ∈ univ.filter (fun i : ι ↦ ¬ P i) := mem_filter.mpr ⟨mem_univ j, hj⟩
  have hsing : univ.filter (fun i : ι ↦ ¬ P i) = {j} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj_mem)
      (by rw [hcard, card_singleton])).symm
  intro i hij
  by_contra hni
  have him : i ∈ univ.filter (fun i : ι ↦ ¬ P i) := mem_filter.mpr ⟨mem_univ i, hni⟩
  rw [hsing, mem_singleton] at him
  exact hij him

private lemma eq_one_of_sum_card_div_choose_eq {α : Type*} [Fintype α]
    {s k : ℕ} (hn : Fintype.card α = (s + 1) * k) {𝒢 : Fin (s + 1) → Finset (Finset α)}
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized k) (hcu : IsCrossUnion 𝒢) (hmono : Monotone 𝒢)
    (heq : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) = (s : ℝ)) :
    ∀ i : Fin (s + 1), i ≠ 0 → 𝒢 i = 𝒢 1 := by
  classical
  have heq_card : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) =
      ((Fintype.card (Fin (s + 1)) - 1 : ℕ) : ℝ) := by
    simpa [Fintype.card_fin] using heq
  have hpart1 : ∀ {P : Fin (s + 1) → Finset α}, (∀ i, #(P i) = k) → univ.biUnion P = univ →
      #{i : Fin (s + 1) | P i ∉ 𝒢 i} = 1 :=
    fun hPcard hPcov ↦ card_partition_filter_notMem_eq_one_of_sum_eq hsz hcu heq_card hPcard hPcov
  intro i hi0
  have hs1 : 1 ≤ s := by
    by_contra! hs0
    have hsz0 : s = 0 := by omega
    subst hsz0
    exact hi0 (Fin.ext (by omega))
  have h10 : (1 : Fin (s + 1)) ≠ 0 := fin_one_ne_zero hs1
  have h1i : (1 : Fin (s + 1)) ≤ i := by
    rw [Fin.le_def]
    change 1 % (s + 1) ≤ i.val
    rw [Nat.mod_eq_of_lt (by omega)]
    have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    omega
  refine Subset.antisymm (fun B hB ↦ ?_) (hmono h1i)
  by_contra hB1
  obtain ⟨P, hP1, hPcard, _, hPcov⟩ := exists_partition_with_one hn (hsz i hB) 1
  have hall0 : ∀ j : Fin (s + 1), j ≠ 1 → P j ∈ 𝒢 0 := fun j hj1 ↦ by
    let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 j
    have hcnt := hpart1 (fun t ↦ hPcard (σ t)) (biUnion_comp_perm_eq_univ hPcov σ)
    have h1_not : (P ∘ σ) 1 ∉ 𝒢 1 := by
      have hσ1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne h10 (Ne.symm hj1)
      simpa [hσ1, hP1] using hB1
    have h0_mem := eq_of_card_filter_notMem_eq_one_unique_aux hcnt h1_not 0 h10.symm
    simpa [σ] using h0_mem
  let τ : Equiv.Perm (Fin (s + 1)) := Equiv.swap i 1
  have hcnt' := hpart1 (fun t ↦ hPcard (τ t)) (biUnion_comp_perm_eq_univ hPcov τ)
  obtain ⟨u, hu⟩ := card_pos.mp
    (show 0 < #{t | (P ∘ τ) t ∉ 𝒢 t} by rw [show #{t | (P ∘ τ) t ∉ 𝒢 t} = 1 from hcnt']; omega)
  have hu_not : (P ∘ τ) u ∉ 𝒢 u := (mem_filter.mp hu).2
  have hτu1 : τ u = 1 := by
    by_contra hne1
    exact hu_not (hmono (Fin.zero_le u) (hall0 (τ u) hne1))
  have hui : u = i := τ.injective (by simpa [τ] using hτu1)
  rw [hui] at hu_not
  have hτi : τ i = 1 := by simp [τ]
  rw [Function.comp_apply, hτi, hP1] at hu_not
  exact hu_not hB

private lemma mem_one_and_notMem_zero_of_partition {α : Type*} [Fintype α] [DecidableEq α]
    {s k : ℕ} {𝒢 : Fin (s + 1) → Finset (Finset α)} (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized k)
    (hcu : IsCrossUnion 𝒢)
    (heq : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) = (s : ℝ))
    (h1s : ∀ i : Fin (s + 1), i ≠ 0 → 𝒢 i = 𝒢 1)
    {P : Fin (s + 1) → Finset α} (hPcard : ∀ i, #(P i) = k) (hPcov : univ.biUnion P = univ)
    (hex : ∃ j, P j ∈ 𝒢 1 ∧ P j ∉ 𝒢 0) : ∀ i : Fin (s + 1), P i ∈ 𝒢 1 ∧ P i ∉ 𝒢 0 := by
  have heq_card : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) =
      ((Fintype.card (Fin (s + 1)) - 1 : ℕ) : ℝ) := by
    simpa [Fintype.card_fin] using heq
  have hpart1 : ∀ {Q : Fin (s + 1) → Finset α}, (∀ i, #(Q i) = k) → univ.biUnion Q = univ →
      #{i : Fin (s + 1) | Q i ∉ 𝒢 i} = 1 :=
    fun hQcard hQcov ↦ card_partition_filter_notMem_eq_one_of_sum_eq hsz hcu heq_card hQcard hQcov
  obtain ⟨j, hj1, hj0⟩ := hex
  have hall1 : ∀ t : Fin (s + 1), P t ∈ 𝒢 1 := fun t ↦ by
    by_cases htj : t = j
    · exact htj ▸ hj1
    · let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 j
      have hcnt := hpart1 (fun u ↦ hPcard (σ u)) (biUnion_comp_perm_eq_univ hPcov σ)
      have h0_not : (P ∘ σ) 0 ∉ 𝒢 0 := by simpa [σ] using hj0
      have hsig_ne0 : σ.symm t ≠ 0 := fun h ↦ htj (by simpa [σ] using congrArg σ h)
      have hmem := eq_of_card_filter_notMem_eq_one_unique_aux hcnt h0_not (σ.symm t) hsig_ne0
      have h1_eq : 𝒢 (σ.symm t) = 𝒢 1 := h1s (σ.symm t) hsig_ne0
      have hmem' : P t ∈ 𝒢 (σ.symm t) := by
        simpa [Function.comp_apply, Equiv.apply_symm_apply] using hmem
      rwa [h1_eq] at hmem'
  intro i
  refine ⟨hall1 i, ?_⟩
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 i
  have hcnt := hpart1 (fun u ↦ hPcard (σ u)) (biUnion_comp_perm_eq_univ hPcov σ)
  obtain ⟨u, hu⟩ := card_pos.mp
    (show 0 < #{u | (P ∘ σ) u ∉ 𝒢 u} by rw [show #{u | (P ∘ σ) u ∉ 𝒢 u} = 1 from hcnt]; omega)
  have hu_not : (P ∘ σ) u ∉ 𝒢 u := (mem_filter.mp hu).2
  have hu0 : u = 0 := by
    by_contra hu_ne0
    exact hu_not ((h1s u hu_ne0).symm ▸ hall1 (σ u))
  simpa [σ, hu0] using hu_not

private lemma exists_notMem_one_of_ne_zero {α : Type*} [Fintype α] {s k : ℕ}
    (hn : Fintype.card α = (s + 1) * k) {𝒢 : Fin (s + 1) → Finset (Finset α)}
    (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized k) (hne : (𝒢 0).Nonempty)
    (heq : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) = (s : ℝ))
    (h1s : ∀ i : Fin (s + 1), i ≠ 0 → 𝒢 i = 𝒢 1) :
    ∃ C : Finset α, #C = k ∧ C ∉ 𝒢 1 := by
  classical
  by_contra! hall_mem
  have h𝒢1_full : 𝒢 1 = univ.powersetCard k := Subset.antisymm
    (fun A hA ↦ mem_powersetCard_univ.mpr (hsz 1 hA))
    (fun A hA ↦ hall_mem A (mem_powersetCard.mp hA).2)
  have hch_pos : (0 : ℝ) < ((Fintype.card α).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by rw [hn]; exact Nat.le_mul_of_pos_left k (by omega))
  have hcard_one : ∀ i : Fin (s + 1), i ≠ 0 →
      (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) = 1 := fun i hi0 ↦ by
    rw [h1s i hi0, h𝒢1_full, card_powersetCard, card_univ]
    exact div_self hch_pos.ne'
  have hsum_nz : ∑ i ∈ univ.erase (0 : Fin (s + 1)),
      (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) = (s : ℝ) := by
    rw [sum_congr rfl fun i hi ↦ hcard_one i (ne_of_mem_erase hi), sum_const,
      card_erase_of_mem (mem_univ (0 : Fin (s + 1))), card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    simp
  have h0_zero : (#(𝒢 0) : ℝ) / ((Fintype.card α).choose k : ℝ) = 0 := by
    have hadd := add_sum_erase univ
      (fun i : Fin (s + 1) ↦ (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ))
      (mem_univ (0 : Fin (s + 1)))
    linarith
  have h0_empty : #(𝒢 0) = 0 := by
    have : (#(𝒢 0) : ℝ) = 0 := (div_eq_zero_iff.mp h0_zero).resolve_right hch_pos.ne'
    exact_mod_cast this
  exact hne.ne_empty (card_eq_zero.mp h0_empty)

private lemma replace_pair_in_partition {α : Type*} [Fintype α] [DecidableEq α] {s k : ℕ}
    (hs : 2 ≤ s) {P : Fin (s + 1) → Finset α} (hPcard : ∀ i, #(P i) = k)
    (hPdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (hPcov : univ.biUnion P = univ)
    {C : Finset α} (hCk : #C = k) :
    ∃ P' : Fin (s + 1) → Finset α, P' 0 ⊆ (P 0 ∪ P 1) \ C ∧ P' 2 = P 2 ∧
      (∀ i, #(P' i) = k) ∧ univ.biUnion P' = univ := by
  have h10 : (1 : Fin (s + 1)) ≠ 0 := fin_one_ne_zero (by omega)
  have h20 : (2 : Fin (s + 1)) ≠ 0 := fin_two_ne_zero hs
  have h21 : (2 : Fin (s + 1)) ≠ 1 := fin_two_ne_one hs
  have hdisj01 : Disjoint (P 0) (P 1) := hPdisj h10.symm
  have hcard_u : #(P 0 ∪ P 1) = 2 * k := by
    rw [card_union_of_disjoint hdisj01, hPcard 0, hPcard 1, Nat.two_mul]
  have hsd_ge : k ≤ #((P 0 ∪ P 1) \ C) := by
    have hle := le_card_sdiff C (P 0 ∪ P 1)
    rw [hcard_u, hCk] at hle
    omega
  obtain ⟨B'₀, hB'₀_sub, hB'₀_card⟩ := exists_subset_card_eq hsd_ge
  let B'₁ := (P 0 ∪ P 1) \ B'₀
  have hB'₁_card : #B'₁ = k := by
    have hsub_u : B'₀ ⊆ P 0 ∪ P 1 := hB'₀_sub.trans (sdiff_subset (s := P 0 ∪ P 1) (t := C))
    rw [card_sdiff_of_subset hsub_u, hcard_u, hB'₀_card]
    omega
  let P' : Fin (s + 1) → Finset α := fun i ↦ if i = 0 then B'₀ else if i = 1 then B'₁ else P i
  refine ⟨P', by simpa [P'] using hB'₀_sub, by simp [P', h20, h21], fun i ↦ ?_, ?_⟩
  · dsimp only [P']; split_ifs <;> simp [hB'₀_card, hB'₁_card, hPcard]
  · refine eq_univ_of_forall fun x ↦ mem_biUnion.mpr ?_
    have hx_cov : x ∈ univ.biUnion P := hPcov ▸ mem_univ x
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx_cov
    by_cases hxB0 : x ∈ B'₀
    · exact ⟨0, mem_univ 0, by simpa [P'] using hxB0⟩
    · by_cases hx01 : x ∈ P 0 ∪ P 1
      · refine ⟨1, mem_univ 1, ?_⟩
        have hP'1 : P' 1 = B'₁ := by simp [P', h10]
        rw [hP'1]
        exact mem_sdiff.mpr ⟨hx01, hxB0⟩
      · have hi0 : i ≠ 0 := fun h ↦ hx01 (mem_union_left _ (h ▸ hxi))
        have hi1 : i ≠ 1 := fun h ↦ hx01 (mem_union_right _ (h ▸ hxi))
        exact ⟨i, mem_univ i, by simpa [P', hi0, hi1] using hxi⟩

/-- **Katona Nested Equality Rigidity**: for `2 ≤ s`, `Fintype.card α = (s + 1) * k`, and monotone
nested cross-union `k`-uniform families `𝒢 0 ⊆ 𝒢 1 ⊆ ... ⊆ 𝒢 s` with `(𝒢 0).Nonempty`, equality
`∑ i, #(𝒢 i) / (Fintype.card α).choose k = s` forces all families to coincide:
`∀ i, 𝒢 i = 𝒢 0`. -/
theorem eq_of_sum_card_div_choose_eq_of_isCrossUnion {α : Type*} [Fintype α]
    {s k : ℕ} (hs : 2 ≤ s) (hn : Fintype.card α = (s + 1) * k)
    {𝒢 : Fin (s + 1) → Finset (Finset α)} (hsz : ∀ i, (𝒢 i : Set (Finset α)).Sized k)
    (hcu : IsCrossUnion 𝒢) (hne : (𝒢 0).Nonempty) (hmono : Monotone 𝒢)
    (heq : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) = (s : ℝ)) :
    ∀ i : Fin (s + 1), 𝒢 i = 𝒢 0 := by
  classical
  have h10 : (1 : Fin (s + 1)) ≠ 0 := fin_one_ne_zero (by omega)
  have heq_card : ∑ i : Fin (s + 1), (#(𝒢 i) : ℝ) / ((Fintype.card α).choose k : ℝ) =
      ((Fintype.card (Fin (s + 1)) - 1 : ℕ) : ℝ) := by
    simpa [Fintype.card_fin] using heq
  have h1s := eq_one_of_sum_card_div_choose_eq hn hsz hcu hmono heq
  have h01 : 𝒢 0 = 𝒢 1 := by
    by_contra hne01
    have h0le1 : (0 : Fin (s + 1)) ≤ 1 := Fin.zero_le 1
    have hsub01 : 𝒢 0 ⊂ 𝒢 1 := ssubset_iff_subset_ne.mpr ⟨hmono h0le1, hne01⟩
    obtain ⟨B₀, hB₀1, hB₀0⟩ := exists_of_ssubset hsub01
    obtain ⟨C, hCk, hC1⟩ := exists_notMem_one_of_ne_zero hn hsz hne heq h1s
    obtain ⟨P, hP0, hPcard, hPdisj, hPcov⟩ := exists_partition_with_one hn (hsz 1 hB₀1) 0
    have hPall := mem_one_and_notMem_zero_of_partition hsz hcu heq h1s hPcard hPcov
      ⟨0, hP0.symm ▸ hB₀1, hP0.symm ▸ hB₀0⟩
    obtain ⟨P', hP'0_sub, hP'2, hP'card, hP'cov⟩ :=
      replace_pair_in_partition hs hPcard hPdisj hPcov hCk
    have hB'₀_not0 : P' 0 ∉ 𝒢 0 :=
      (mem_one_and_notMem_zero_of_partition hsz hcu heq h1s hP'card hP'cov
        ⟨2, hP'2.symm ▸ (hPall 2).1, hP'2.symm ▸ (hPall 2).2⟩ 0).2
    have hdisj_CB' : Disjoint (P' 0) C :=
      disjoint_left.mpr fun x hx ↦ (mem_sdiff.mp (hP'0_sub hx)).2
    obtain ⟨Q, hQ0, hQ1, hQcard, _, hQcov⟩ :=
      exists_partition_with_two (by omega) hn (hP'card 0) hCk hdisj_CB'
    have hQcnt := card_partition_filter_notMem_eq_one_of_sum_eq hsz hcu heq_card hQcard hQcov
    have h2le : 2 ≤ #{i : Fin (s + 1) | Q i ∉ 𝒢 i} := by
      refine (card_le_card (insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨mem_univ 0, hQ0.symm ▸ hB'₀_not0⟩,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ 1, hQ1.symm ▸ hC1⟩)⟩)).trans_eq' ?_
      rw [card_pair h10.symm]
    omega
  intro i
  by_cases hi0 : i = 0
  · rw [hi0]
  · rw [h1s i hi0, ← h01]

end KatonaCrossUnion

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` cross-union, shiftedness, and Katona circle sharpness witnesses on
`Fin 5` and `Fin 4`. -/
theorem exists_crossUnion_witnesses_fin_five :
    Nontrivial (Fin 5) ∧
      IsCrossUnion (fun _ : Fin 3 ↦ avoidStarFamily (0 : Fin 5) 2) ∧
      (∀ _i : Fin 3, IsLeftCompressed (Finset.coordShift 0 4 (avoidStarFamily (0 : Fin 5) 2))) ∧
      ¬ IsCrossUnion (fun _ : Fin 2 ↦ (univ : Finset (Fin 4)).powersetCard 2) ∧
      ∑ _i : Fin 2, (#(avoidStarFamily (0 : Fin 4) 2) : ℝ) /
        ((Fintype.card (Fin 4)).choose 2 : ℝ) = (1 : ℝ) := by
  refine ⟨inferInstance, isCrossUnion_avoidStarFamily (0 : Fin 5) 2, fun _ ↦ ?_, fun hcu ↦ ?_,
    ?_⟩
  · exact isLeftCompressed_iff_forall_mem_insert_erase.mpr (by decide)
  · obtain ⟨x, hx⟩ := hcu (fun i ↦ if i = 0 then ({0, 1} : Finset (Fin 4)) else {2, 3})
      (fun i ↦ by fin_cases i <;> decide)
    fin_cases x
    · exact hx 0 (by decide)
    · exact hx 0 (by decide)
    · exact hx 1 (by decide)
    · exact hx 1 (by decide)
  · simp only [Fin.isValue, card_avoidStarFamily, Fintype.card_fin, Nat.add_one_sub_one,
      Nat.choose_succ_self_right, Nat.reduceAdd, Nat.cast_ofNat, sum_const, card_univ, nsmul_eq_mul]
    have h42 : Nat.choose 4 2 = 6 := by decide
    rw [h42]
    norm_num

end Witnesses

end Finset
