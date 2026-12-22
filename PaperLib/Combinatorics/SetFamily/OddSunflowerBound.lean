/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.OddSunflower

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Exponential Lower Bounds for Odd-Sunflower-Free Families

This module develops the triangle-substitution blowup and proves the asymptotic
Frankl–Pach–Pálvölgyi lower bound for odd-sunflower-free families of nonempty subsets of `Fin n`:

1. **Triangle-substitution operator (`Finset.triangleSubstFamily`)**: replacing each active element
   of a member `B ∈ ℋ` by one of the three pairs of the triangle `{{0, 1}, {0, 2}, {1, 2}}` on
   `Fin 3` yields a family of size `∑ B ∈ ℋ, 3 ^ #B` on `α × Fin 3` that preserves
   odd-sunflower-freeness (`Finset.isOddSunflowerFree_triangleSubstFamily`).
2. **Odd co-singleton layers**: for odd `m ≥ 3`, the full `(m - 1)`-layer on `Fin m` is
   odd-sunflower-free (`Finset.isOddSunflowerFree_powersetCard_sub_one_of_odd`).
3. **Frankl–Pach–Pálvölgyi `27`-element block and asymptotic `1.502 ^ n` bound**: applying
   `triangleSubstFamily` to the nine `8`-subsets of `Fin 9` produces a `16`-uniform
   odd-sunflower-free antichain of size `9 * 3 ^ 8 = 59049` on `Fin 27` (`59049 ^ (1 / 27) >
   1.5021`). Iterating `Finset.sumProdFamily` yields odd-sunflower-free families of nonempty sets
   of size strictly exceeding `(1502 / 1000) ^ n` for all sufficiently large `n`
   (`Finset.exists_isOddSunflowerFree_gt_fpp_const_eventually`).

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Finset.triangleSubstFamily`: triangle-substitution blowup on `α × Fin 3` replacing each active
  coordinate by one of `{0, 1}`, `{0, 2}`, `{1, 2}`.

## Main results

* `Finset.triangleSubstFamily_def`, `Finset.mem_triangleSubstFamily`: unfolding and membership
  characterization for `Finset.triangleSubstFamily`.
* `Finset.isOddSunflowerFree_triangleSubstFamily`: preservation of odd-sunflower-freeness under
  triangle substitution for families of nonempty sets.
* `Finset.card_triangleSubstFamily`: exact cardinality formula `∑ B ∈ ℋ, 3 ^ #B`.
* `Finset.isOddSunflowerFree_powersetCard_sub_one_of_odd`: odd co-singleton layers are
  odd-sunflower-free for odd `m ≥ 3`.
* `Finset.exists_fpp_block_27`: `16`-uniform odd-sunflower-free antichain of size `59049` on
  `Fin 27`.
* `Finset.exists_isOddSunflowerFree_gt_fpp_const_eventually`: asymptotic Frankl–Pach–Pálvölgyi
  lower bound exceeding `(1502 / 1000) ^ n` for all sufficiently large `n`.

## References

* P. Frankl, J. Pach, and D. Pálvölgyi, *Odd-sunflowers*, Journal of Combinatorial Theory,
  Series A **206** (2024), 105889, doi:10.1016/j.jcta.2024.105889.
* P. Erdős and R. Rado, *Intersection theorems for systems of sets*, Journal of the London
  Mathematical Society **s1-35** (1960), no. 1, 85–90, doi:10.1112/jlms/s1-35.1.85.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000, doi:10.1002/0471722154.
* Jan Petr, Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings*,
  arXiv:2406.18437 (2024) (source licensed under CC BY 4.0).

## Tags

combinatorics, set families, odd-sunflower, triangle substitution, exponential lower bound
-/

public section

namespace Finset

section TriangleSubstitution

private def coordFiber {α : Type*} [DecidableEq α]
    (S : Finset (α × Fin 3)) (i : α) : Finset (Fin 3) :=
  (univ : Finset (Fin 3)).filter fun y ↦ (i, y) ∈ S

@[simp]
private lemma mem_coordFiber {α : Type*} [DecidableEq α]
    {S : Finset (α × Fin 3)} {i : α} {y : Fin 3} :
    y ∈ coordFiber S i ↔ (i, y) ∈ S := by
  simp [coordFiber]

private lemma coordFiber_eq_empty_of_notMem {α : Type*} [DecidableEq α]
    {S : Finset (α × Fin 3)} {i : α} (hi : i ∉ S.image Prod.fst) :
    coordFiber S i = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  exact hi (mem_image.mpr ⟨(i, y), mem_coordFiber.mp hy, rfl⟩)

private lemma card_eq_sum_card_coordFiber {α : Type*} [DecidableEq α]
    (S : Finset (α × Fin 3)) :
    #S = ∑ i ∈ S.image Prod.fst, #(coordFiber S i) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S.image Prod.fst)
    fun _ hp ↦ mem_image_of_mem Prod.fst hp]
  refine sum_congr rfl fun i _ ↦ ?_
  refine card_bij (fun p _ ↦ p.2)
    (fun p hp ↦ mem_coordFiber.mpr ((mem_filter.mp hp).2 ▸ (mem_filter.mp hp).1))
    (fun _ hp₁ _ hp₂ hEq ↦ Prod.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) hEq)
    (fun y hy ↦ ⟨(i, y), mem_filter.mpr ⟨mem_coordFiber.mp hy, rfl⟩, rfl⟩)

private lemma card_filter_pair_mem_eq_add {α : Type*} [DecidableEq α]
    (𝒪 : Finset (Finset (α × Fin 3))) (i : α) (y : Fin 3)
    (P₁ P₂ P₃ : Finset (Fin 3))
    (hfiber : ∀ S ∈ 𝒪, i ∈ S.image Prod.fst →
      coordFiber S i = P₁ ∨ coordFiber S i = P₂ ∨ coordFiber S i = P₃)
    (hne₁₂ : P₁ ≠ P₂) (hy₁ : y ∈ P₁) (hy₂ : y ∈ P₂) (hy₃ : y ∉ P₃) :
    (𝒪.filter ((i, y) ∈ ·)).card =
      (𝒪.filter fun S ↦ coordFiber S i = P₁).card +
        (𝒪.filter fun S ↦ coordFiber S i = P₂).card := by
  have hdisj : Disjoint (𝒪.filter fun S ↦ coordFiber S i = P₁)
      (𝒪.filter fun S ↦ coordFiber S i = P₂) :=
    disjoint_left.mpr fun _ h1 h2 ↦
      hne₁₂ ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [← card_union_of_disjoint hdisj]
  congr 1; ext S
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hS, hyS⟩
    rcases hfiber S hS (mem_image.mpr ⟨(i, y), hyS, rfl⟩) with h | h | h
    · exact Or.inl ⟨hS, h⟩
    · exact Or.inr ⟨hS, h⟩
    · exact absurd (h ▸ mem_coordFiber.mpr hyS) hy₃
  · rintro (⟨hS, h⟩ | ⟨hS, h⟩)
    · exact ⟨hS, mem_coordFiber.mp (h ▸ hy₁)⟩
    · exact ⟨hS, mem_coordFiber.mp (h ▸ hy₂)⟩

private lemma coordFiber_eq {α : Type*} [DecidableEq α]
    (S : Finset (α × Fin 3)) (i : α) :
    coordFiber S i = (univ : Finset (Fin 3)).filter fun y ↦ (i, y) ∈ S :=
  rfl

private lemma coordFiber_eq_of_filter_card_eq_zero {α : Type*} [DecidableEq α]
    {𝒪 : Finset (Finset (α × Fin 3))} {i : α} {P₁ P₂ P₃ : Finset (Fin 3)}
    (hfiber : ∀ S ∈ 𝒪, i ∈ S.image Prod.fst →
      coordFiber S i = P₁ ∨ coordFiber S i = P₂ ∨ coordFiber S i = P₃)
    (h1 : (𝒪.filter fun S ↦ coordFiber S i = P₁).card = 0)
    (h2 : (𝒪.filter fun S ↦ coordFiber S i = P₂).card = 0)
    {S : Finset (α × Fin 3)} (hS : S ∈ 𝒪) (hi : i ∈ S.image Prod.fst) :
    coordFiber S i = P₃ := by
  rcases hfiber S hS hi with hEq | hEq | hEq
  · have hmem : S ∈ 𝒪.filter fun S ↦ coordFiber S i = P₁ := mem_filter.mpr ⟨hS, hEq⟩
    exact absurd (card_pos.mpr ⟨S, hmem⟩) (by omega)
  · have hmem : S ∈ 𝒪.filter fun S ↦ coordFiber S i = P₂ := mem_filter.mpr ⟨hS, hEq⟩
    exact absurd (card_pos.mpr ⟨S, hmem⟩) (by omega)
  · exact hEq

/-- Triangle-substitution family on `α × Fin 3`: subsets `S ⊆ α × Fin 3` whose nonempty fiber
support `{i | ∃ y, (i, y) ∈ S}` belongs to `ℋ` and whose `i`-fiber belongs to the triangle
`{{0, 1}, {0, 2}, {1, 2}}` for every active coordinate `i`. -/
@[expose]
def triangleSubstFamily {α : Type*} [Fintype α] [DecidableEq α]
    (ℋ : Finset (Finset α)) : Finset (Finset (α × Fin 3)) :=
  (univ : Finset (Finset (α × Fin 3))).filter fun S ↦
    S.image Prod.fst ∈ ℋ ∧
      ∀ i ∈ S.image Prod.fst,
        (univ : Finset (Fin 3)).filter (fun y ↦ (i, y) ∈ S) ∈
          ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3)))

/-- Definitional unfolding of `Finset.triangleSubstFamily`. -/
theorem triangleSubstFamily_def {α : Type*} [Fintype α] [DecidableEq α]
    (ℋ : Finset (Finset α)) :
    triangleSubstFamily ℋ =
      (univ : Finset (Finset (α × Fin 3))).filter fun S ↦
        S.image Prod.fst ∈ ℋ ∧
          ∀ i ∈ S.image Prod.fst,
            (univ : Finset (Fin 3)).filter (fun y ↦ (i, y) ∈ S) ∈
              ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) :=
  rfl

/-- Membership characterization for `Finset.triangleSubstFamily`. -/
@[simp, grind =]
theorem mem_triangleSubstFamily {α : Type*} [Fintype α] [DecidableEq α]
    {ℋ : Finset (Finset α)} {S : Finset (α × Fin 3)} :
    S ∈ triangleSubstFamily ℋ ↔
      S.image Prod.fst ∈ ℋ ∧
        ∀ i ∈ S.image Prod.fst,
          (univ : Finset (Fin 3)).filter (fun y ↦ (i, y) ∈ S) ∈
            ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
  simp [triangleSubstFamily_def]

/-- **Triangle-Substitution Preservation**: if `ℋ` is an odd-sunflower-free family of nonempty
subsets of `α`, then `triangleSubstFamily ℋ` is odd-sunflower-free on `α × Fin 3`. -/
theorem isOddSunflowerFree_triangleSubstFamily {α : Type*} [Fintype α] [DecidableEq α]
    {ℋ : Finset (Finset α)} (hℋ : IsOddSunflowerFree ℋ) (hne : ∀ B ∈ ℋ, B.Nonempty) :
    IsOddSunflowerFree (triangleSubstFamily ℋ) := by
  intro 𝒪 h𝒪 hOdd
  -- Step 1: Analyze each coordinate `i : α` by partitioning active sets by triangle fiber.
  have hfiber_mem : ∀ S ∈ 𝒪, ∀ i ∈ S.image Prod.fst,
      coordFiber S i = {0, 1} ∨ coordFiber S i = {0, 2} ∨ coordFiber S i = {1, 2} := by
    intro S hS i hi
    have hm := (mem_triangleSubstFamily.mp (h𝒪 hS)).2 i hi
    rw [← coordFiber_eq] at hm
    simpa only [mem_insert, mem_singleton] using hm
  have hfiber_ne : ∀ S ∈ 𝒪, ∀ i, i ∈ S.image Prod.fst ↔ coordFiber S i ≠ ∅ := by
    intro S hS i
    refine ⟨fun hi heq ↦ ?_, fun hne' ↦ ?_⟩
    · rcases hfiber_mem S hS i hi with h | h | h <;> rw [h] at heq <;> exact absurd heq (by decide)
    · by_contra hni
      exact hne' (coordFiber_eq_empty_of_notMem hni)
  have hblock : ∀ i : α,
      (∀ S₁ ∈ 𝒪, ∀ S₂ ∈ 𝒪, i ∈ S₁.image Prod.fst → i ∈ S₂.image Prod.fst →
        coordFiber S₁ i = coordFiber S₂ i) ∧
      ((𝒪.filter fun S ↦ i ∈ S.image Prod.fst).card = 0 ∨
        Odd (𝒪.filter fun S ↦ i ∈ S.image Prod.fst).card) := by
    intro i
    let A := 𝒪.filter fun S ↦ coordFiber S i = {0, 1}
    let B := 𝒪.filter fun S ↦ coordFiber S i = {0, 2}
    let C := 𝒪.filter fun S ↦ coordFiber S i = {1, 2}
    have hdisjAB : Disjoint A B := disjoint_left.mpr fun _ h1 h2 ↦
      by have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; exact absurd this (by decide)
    have hdisjAC : Disjoint A C := disjoint_left.mpr fun _ h1 h2 ↦
      by have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; exact absurd this (by decide)
    have hdisjBC : Disjoint B C := disjoint_left.mpr fun _ h1 h2 ↦
      by have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; exact absurd this (by decide)
    have hpart_act : (𝒪.filter fun S ↦ i ∈ S.image Prod.fst) = A ∪ B ∪ C := by
      ext S
      simp only [mem_filter, mem_union, A, B, C]
      constructor
      · rintro ⟨hS, hiS⟩
        rcases hfiber_mem S hS i hiS with h | h | h
        · exact Or.inl (Or.inl ⟨hS, h⟩)
        · exact Or.inl (Or.inr ⟨hS, h⟩)
        · exact Or.inr ⟨hS, h⟩
      · rintro ((⟨hS, h⟩ | ⟨hS, h⟩) | ⟨hS, h⟩) <;>
          exact ⟨hS, (hfiber_ne S hS i).mpr (by rw [h]; decide)⟩
    have hd0 : (𝒪.filter ((i, (0 : Fin 3)) ∈ ·)).card = #A + #B :=
      card_filter_pair_mem_eq_add 𝒪 i 0 {0, 1} {0, 2} {1, 2}
        (fun S hS hiS ↦ hfiber_mem S hS i hiS) (by decide) (by decide) (by decide) (by decide)
    have hd1 : (𝒪.filter ((i, (1 : Fin 3)) ∈ ·)).card = #A + #C :=
      card_filter_pair_mem_eq_add 𝒪 i 1 {0, 1} {1, 2} {0, 2}
        (fun S hS hiS ↦ by rcases hfiber_mem S hS i hiS with h | h | h <;> tauto)
        (by decide) (by decide) (by decide) (by decide)
    have hd2 : (𝒪.filter ((i, (2 : Fin 3)) ∈ ·)).card = #B + #C :=
      card_filter_pair_mem_eq_add 𝒪 i 2 {0, 2} {1, 2} {0, 1}
        (fun S hS hiS ↦ by rcases hfiber_mem S hS i hiS with h | h | h <;> tauto)
        (by decide) (by decide) (by decide) (by decide)
    have hodd0 := hOdd.2.2 (i, 0); rw [hd0] at hodd0
    have hodd1 := hOdd.2.2 (i, 1); rw [hd1] at hodd1
    have hodd2 := hOdd.2.2 (i, 2); rw [hd2] at hodd2
    have hcard_act : (𝒪.filter fun S ↦ i ∈ S.image Prod.fst).card = #A + #B + #C := by
      rw [hpart_act, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
        card_union_of_disjoint hdisjAB]
    have hcases : (#A = 0 ∧ #B = 0) ∨ (#A = 0 ∧ #C = 0) ∨ (#B = 0 ∧ #C = 0) := by
      rcases hodd0 with h0 | ⟨k0, hk0⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · rcases hodd1 with h1 | ⟨k1, hk1⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · rcases hodd2 with h2 | ⟨k2, hk2⟩
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · omega
    refine ⟨fun S₁ hS₁ S₂ hS₂ hi₁ hi₂ ↦ ?_, ?_⟩
    · rcases hcases with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
      · exact (coordFiber_eq_of_filter_card_eq_zero (fun S hS hiS ↦ hfiber_mem S hS i hiS)
          hA hB hS₁ hi₁).trans
          (coordFiber_eq_of_filter_card_eq_zero (fun S hS hiS ↦ hfiber_mem S hS i hiS)
          hA hB hS₂ hi₂).symm
      · have hfib' : ∀ S ∈ 𝒪, i ∈ S.image Prod.fst →
            coordFiber S i = {0, 1} ∨ coordFiber S i = {1, 2} ∨ coordFiber S i = {0, 2} :=
          fun S hS hiS ↦ by rcases hfiber_mem S hS i hiS with h | h | h <;> tauto
        exact (coordFiber_eq_of_filter_card_eq_zero hfib' hA hC hS₁ hi₁).trans
          (coordFiber_eq_of_filter_card_eq_zero hfib' hA hC hS₂ hi₂).symm
      · have hfib' : ∀ S ∈ 𝒪, i ∈ S.image Prod.fst →
            coordFiber S i = {0, 2} ∨ coordFiber S i = {1, 2} ∨ coordFiber S i = {0, 1} :=
          fun S hS hiS ↦ by rcases hfiber_mem S hS i hiS with h | h | h <;> tauto
        exact (coordFiber_eq_of_filter_card_eq_zero hfib' hB hC hS₁ hi₁).trans
          (coordFiber_eq_of_filter_card_eq_zero hfib' hB hC hS₂ hi₂).symm
    · rw [hcard_act]
      rcases hcases with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩ <;> simp_all
  -- Step 2: Project `𝒪` onto `ℋ` injectively and derive an odd-sunflower contradiction in `ℋ`.
  have hinj : Set.InjOn (fun S : Finset (α × Fin 3) ↦ S.image Prod.fst)
      (𝒪 : Set (Finset (α × Fin 3))) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    dsimp only at hEq
    ext ⟨i, y⟩
    have hfib : coordFiber S₁ i = coordFiber S₂ i := by
      by_cases hi : i ∈ S₁.image Prod.fst
      · exact (hblock i).1 S₁ hS₁ S₂ hS₂ hi (hEq ▸ hi)
      · rw [coordFiber_eq_empty_of_notMem hi, coordFiber_eq_empty_of_notMem (hEq ▸ hi)]
    simpa [mem_coordFiber] using congrArg (y ∈ ·) hfib
  let 𝒪_H : Finset (Finset α) := 𝒪.image (Finset.image Prod.fst)
  have h𝒪_H_sub : 𝒪_H ⊆ ℋ := fun B hB ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hB
    exact (mem_triangleSubstFamily.mp (h𝒪 hS)).1
  have h𝒪_H_card : 2 ≤ #𝒪_H := by rw [card_image_of_injOn hinj]; exact hOdd.1
  refine hℋ 𝒪_H h𝒪_H_sub ⟨h𝒪_H_card, fun B hB ↦ hne B (h𝒪_H_sub hB), fun i ↦ ?_⟩
  have hdeg : (𝒪_H.filter (i ∈ ·)).card = (𝒪.filter fun S ↦ i ∈ S.image Prod.fst).card := by
    rw [filter_image, card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ 𝒪)))]
  rw [hdeg]
  exact (hblock i).2

/-- Exact cardinality of `Finset.triangleSubstFamily ℋ`:
`#(triangleSubstFamily ℋ) = ∑ B ∈ ℋ, 3 ^ #B`. -/
theorem card_triangleSubstFamily {α : Type*} [Fintype α] [DecidableEq α]
    (ℋ : Finset (Finset α)) :
    #(triangleSubstFamily ℋ) = ∑ B ∈ ℋ, 3 ^ #B := by
  let T : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  have hT_card : #T = 3 := by decide
  have hmaps : ∀ S ∈ triangleSubstFamily ℋ, S.image Prod.fst ∈ ℋ :=
    fun S hS ↦ (mem_triangleSubstFamily.mp hS).1
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun B hB ↦ ?_
  let fib : Finset (Finset (α × Fin 3)) :=
    (triangleSubstFamily ℋ).filter fun S ↦ S.image Prod.fst = B
  have hbij : #fib = #(Fintype.piFinset fun _ : B ↦ T) := by
    refine card_bij (fun S _ i ↦ coordFiber S i.val) ?_ ?_ ?_
    · intro S hS
      rw [Fintype.mem_piFinset]
      intro i
      obtain ⟨hS_mem, hS_eq⟩ := mem_filter.mp hS
      exact (mem_triangleSubstFamily.mp hS_mem).2 i.val (hS_eq.symm ▸ i.property)
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := (mem_filter.mp hS₁).2; have h2 := (mem_filter.mp hS₂).2
      ext ⟨i, y⟩
      by_cases hi : i ∈ B
      · simpa [mem_coordFiber] using congrArg (y ∈ ·) (congrFun hEq ⟨i, hi⟩)
      · have hno1 : (i, y) ∉ S₁ := fun h ↦ hi (h1 ▸ mem_image.mpr ⟨(i, y), h, rfl⟩)
        have hno2 : (i, y) ∉ S₂ := fun h ↦ hi (h2 ▸ mem_image.mpr ⟨(i, y), h, rfl⟩)
        exact ⟨fun h ↦ absurd h hno1, fun h ↦ absurd h hno2⟩
    · intro g hg
      rw [Fintype.mem_piFinset] at hg
      let S : Finset (α × Fin 3) :=
        B.attach.biUnion fun i ↦ (g i).map ⟨fun y ↦ (i.val, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hmemS : ∀ p : α × Fin 3, p ∈ S ↔ ∃ h : p.1 ∈ B, p.2 ∈ g ⟨p.1, h⟩ := by
        intro ⟨i, y⟩
        simp only [S, mem_biUnion, mem_attach, true_and, mem_map]
        constructor
        · rintro ⟨⟨j, hj⟩, z, hz, hmk⟩
          rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          exact ⟨hj, hz⟩
        · rintro ⟨hi, hy⟩; exact ⟨⟨i, hi⟩, y, hy, rfl⟩
      have himg : S.image Prod.fst = B := by
        ext i
        simp only [mem_image, Prod.exists, hmemS]
        constructor
        · rintro ⟨_, y, ⟨hi, _⟩, rfl⟩; exact hi
        · intro hi
          have hgi : g ⟨i, hi⟩ ∈ T := hg ⟨i, hi⟩
          have hne : (g ⟨i, hi⟩).Nonempty := by
            simp only [T, mem_insert, mem_singleton] at hgi
            rcases hgi with h | h | h <;> rw [h] <;> decide
          obtain ⟨y, hy⟩ := hne
          exact ⟨i, y, ⟨hi, hy⟩, rfl⟩
      have hfib_eq : ∀ i : B, coordFiber S i.val = g i := fun i ↦ by
        ext y; simp [mem_coordFiber, hmemS, i.property]
      refine ⟨S, mem_filter.mpr ⟨mem_triangleSubstFamily.mpr ⟨himg.symm ▸ hB, fun i hi ↦ ?_⟩,
        himg⟩, funext hfib_eq⟩
      have hiB : i ∈ B := himg ▸ hi
      rw [show (univ : Finset (Fin 3)).filter (fun y ↦ (i, y) ∈ S) = coordFiber S i from rfl,
        hfib_eq ⟨i, hiB⟩]
      exact hg ⟨i, hiB⟩
  rw [hbij, Fintype.card_piFinset, prod_const, hT_card, card_univ, Fintype.card_coe]

end TriangleSubstitution

section AsymptoticLowerBound

private lemma eq_univ_erase_of_card_sub_one_of_notMem {m : ℕ} {S : Finset (Fin m)}
    (hS : #S = m - 1) {x : Fin m} (hx : x ∉ S) :
    S = univ.erase x :=
  eq_of_subset_of_card_le (fun y hy ↦ mem_erase.mpr ⟨fun h ↦ hx (h ▸ hy), mem_univ y⟩)
    (by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hS])

/-- All `(m - 1)`-subsets of `Fin m` form an odd-sunflower-free family whenever `m` is odd and
`3 ≤ m`. -/
theorem isOddSunflowerFree_powersetCard_sub_one_of_odd {m : ℕ} (hodd : Odd m) (hm : 3 ≤ m) :
    IsOddSunflowerFree ((univ : Finset (Fin m)).powersetCard (m - 1)) := by
  intro 𝒪 h𝒪 hOdd
  -- Step 1: Index `𝒪` by the omitted elements `X := {x | univ.erase x ∈ 𝒪}`.
  let X : Finset (Fin m) := univ.filter fun x ↦ univ.erase x ∈ 𝒪
  have hbij : #𝒪 = #X := by
    refine (card_bij (fun x _ ↦ univ.erase x) (fun _ hx ↦ (mem_filter.mp hx).2)
      (fun x₁ _ x₂ _ hEq ↦ ?_) (fun S hS ↦ ?_)).symm
    · by_contra hne
      have hx₁ : x₁ ∈ univ.erase x₂ := mem_erase.mpr ⟨hne, mem_univ x₁⟩
      rw [← hEq] at hx₁
      exact notMem_erase x₁ univ hx₁
    · have hS_card : #S = m - 1 := mem_powersetCard_univ.mp (h𝒪 hS)
      have hc : #(Sᶜ) = 1 := by rw [card_compl, Fintype.card_fin, hS_card]; omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hc
      have hSeq : univ.erase x = S := by
        ext z; rw [mem_erase, and_iff_left (mem_univ z)]
        have : z ∈ Sᶜ ↔ z = x := by rw [hx, mem_singleton]
        rw [mem_compl] at this; exact (not_congr this.symm).trans not_not
      exact ⟨x, mem_filter.mpr ⟨mem_univ x, hSeq.symm ▸ hS⟩, hSeq⟩
  -- Step 2: Compute degrees for `x ∈ X` (`#𝒪 - 1`) and `x ∉ X` (`#𝒪`).
  have hdeg_in : ∀ x ∈ X, (𝒪.filter (x ∈ ·)).card = #𝒪 - 1 := fun x hx ↦ by
    have hmem : univ.erase x ∈ 𝒪 := (mem_filter.mp hx).2
    have hfilt : 𝒪.filter (x ∈ ·) = 𝒪.erase (univ.erase x) := by
      ext S
      simp only [mem_filter, mem_erase]
      refine ⟨fun ⟨hS, hxS⟩ ↦ ⟨fun hEq ↦ notMem_erase x univ (hEq ▸ hxS), hS⟩,
        fun ⟨hneS, hS⟩ ↦ ⟨hS, ?_⟩⟩
      by_contra hnx
      exact hneS (eq_univ_erase_of_card_sub_one_of_notMem (mem_powersetCard_univ.mp (h𝒪 hS)) hnx)
    rw [hfilt, card_erase_of_mem hmem]
  have hdeg_out : ∀ x ∉ X, (𝒪.filter (x ∈ ·)).card = #𝒪 := fun x hx ↦ by
    have hfilt : 𝒪.filter (x ∈ ·) = 𝒪 := filter_true_of_mem fun S hS ↦ by
      by_contra hnx
      have hEq := eq_univ_erase_of_card_sub_one_of_notMem (mem_powersetCard_univ.mp (h𝒪 hS)) hnx
      exact hx (mem_filter.mpr ⟨mem_univ x, hEq ▸ hS⟩)
    rw [hfilt]
  -- Step 3: Derive a parity contradiction whether `X = univ` or `X ≠ univ`.
  have h𝒪2 : 2 ≤ #𝒪 := hOdd.1
  by_cases hXuniv : X = univ
  · have hcard_eq : #𝒪 = m := by rw [hbij, hXuniv, card_univ, Fintype.card_fin]
    have hx0 : (⟨0, by omega⟩ : Fin m) ∈ X := hXuniv ▸ mem_univ _
    have h0 := hOdd.2.2 ⟨0, by omega⟩
    rw [hdeg_in _ hx0, hcard_eq] at h0
    rcases h0 with h0 | ⟨r, hr⟩
    · omega
    · obtain ⟨k, hk⟩ := hodd; omega
  · have hXne : X.Nonempty := card_pos.mp (by omega)
    obtain ⟨x₁, hx₁⟩ := hXne
    have hnot : ∃ x₂ : Fin m, x₂ ∉ X := by
      by_contra hall; push Not at hall
      exact hXuniv (eq_univ_iff_forall.mpr hall)
    obtain ⟨x₂, hx₂⟩ := hnot
    have h1 := hOdd.2.2 x₁; rw [hdeg_in x₁ hx₁] at h1
    have h2 := hOdd.2.2 x₂; rw [hdeg_out x₂ hx₂] at h2
    rcases h1 with h1 | ⟨r₁, hr₁⟩ <;> rcases h2 with h2 | ⟨r₂, hr₂⟩ <;> omega

/-- **Frankl–Pach–Pálvölgyi `27`-Element Block**: on `Fin 27`, triangle-substituting the nine
`8`-subsets of `Fin 9` produces a `16`-uniform odd-sunflower-free antichain of nonempty sets of
cardinality `9 * 3 ^ 8 = 59049` (with `59049 ^ (1 / 27) > 1.5021 > 1.502`). -/
theorem exists_fpp_block_27 :
    ∃ ℬ : Finset (Finset (Fin 27)),
      IsOddSunflowerFree ℬ ∧
        IsAntichain (· ⊆ ·) (ℬ : Set (Finset (Fin 27))) ∧
        (∀ A ∈ ℬ, #A = 16) ∧
        (∀ A ∈ ℬ, A.Nonempty) ∧
        #ℬ = 59049 := by
  let ℋ : Finset (Finset (Fin 9)) := (univ : Finset (Fin 9)).powersetCard 8
  let ℬ₀ : Finset (Finset (Fin 9 × Fin 3)) := triangleSubstFamily ℋ
  let e : Fin 9 × Fin 3 ≃ Fin 27 := finProdFinEquiv
  have hℋ_free : IsOddSunflowerFree ℋ :=
    isOddSunflowerFree_powersetCard_sub_one_of_odd (m := 9) (by decide) (by decide)
  have hℋ_ne : ∀ B ∈ ℋ, B.Nonempty := fun B hB ↦
    card_pos.mp (by rw [mem_powersetCard_univ.mp hB]; decide)
  have hℬ₀_free : IsOddSunflowerFree ℬ₀ := isOddSunflowerFree_triangleSubstFamily hℋ_free hℋ_ne
  have hℬ₀_card : #ℬ₀ = 59049 := by
    rw [card_triangleSubstFamily]
    have hterm : ∀ B ∈ ℋ, 3 ^ #B = 3 ^ 8 := fun B hB ↦ by rw [mem_powersetCard_univ.mp hB]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hℬ₀_unif : ∀ S ∈ ℬ₀, #S = 16 := fun S hS ↦ by
    obtain ⟨himg, hfib⟩ := mem_triangleSubstFamily.mp hS
    have htwo : ∀ i ∈ S.image Prod.fst, #(coordFiber S i) = 2 := fun i hi ↦ by
      have hm := hfib i hi
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h <;> rw [show coordFiber S i = _ from h] <;> decide
    rw [card_eq_sum_card_coordFiber, sum_congr rfl htwo, sum_const, smul_eq_mul,
      mem_powersetCard_univ.mp himg]
  refine ⟨ℬ₀.image (Finset.map e.toEmbedding),
    (isOddSunflowerFree_image_equiv_iff e ℬ₀).mpr hℬ₀_free, ?_, ?_, ?_, ?_⟩
  · intro A hA B hB hne hsub
    obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨S₂, hS₂, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    exact hne (eq_of_subset_of_card_le hsub (by rw [card_map, card_map, hℬ₀_unif S₁ hS₁,
      hℬ₀_unif S₂ hS₂]))
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    rw [card_map, hℬ₀_unif S hS]
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    exact card_pos.mp (by rw [card_map, hℬ₀_unif S hS]; decide)
  · rw [card_image_of_injective _ (map_injective e.toEmbedding), hℬ₀_card]

private lemma exists_pow_block_27 : ∀ q : ℕ, 1 ≤ q →
    ∃ ℱ : Finset (Finset (Fin (27 * q))),
      IsOddSunflowerFree ℱ ∧ (∀ A ∈ ℱ, A.Nonempty) ∧ #ℱ = 59049 ^ q
  | 0, h => absurd h (by decide)
  | 1, _ => by
    obtain ⟨ℬ, hfree, _, _, hne, hcard⟩ := exists_fpp_block_27
    exact ⟨ℬ, hfree, hne, by simpa using hcard⟩
  | q + 2, _ => by
    obtain ⟨ℬ, hℬ_free, hℬ_anti, _, hℬ_ne, hℬ_card⟩ := exists_fpp_block_27
    obtain ⟨𝒢, h𝒢_free, _, h𝒢_card⟩ := exists_pow_block_27 (q + 1) (Nat.succ_pos q)
    let e : Fin 27 ⊕ Fin (27 * (q + 1)) ≃ Fin (27 * (q + 2)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    refine ⟨(sumProdFamily ℬ 𝒢).image (Finset.map e.toEmbedding),
      (isOddSunflowerFree_image_equiv_iff e _).mpr
        (isOddSunflowerFree_sumProdFamily hℬ_free hℬ_anti hℬ_ne h𝒢_free), ?_, ?_⟩
    · intro A hA
      obtain ⟨_, hu, rfl⟩ := mem_image.mp hA
      obtain ⟨z, hz⟩ := nonempty_of_mem_sumProdFamily hℬ_ne hu
      exact ⟨e z, mem_map.mpr ⟨z, hz, rfl⟩⟩
    · rw [card_image_of_injective _ (map_injective e.toEmbedding), card_sumProdFamily, hℬ_card,
        h𝒢_card]
      ring

/-- **Asymptotic Frankl–Pach–Pálvölgyi Lower Bound**: for all sufficiently large `n`, there exists
an odd-sunflower-free family `ℱ` of nonempty subsets of `Fin n` with `((1502 : ℚ) / 1000) ^ n < #ℱ`.
-/
theorem exists_isOddSunflowerFree_gt_fpp_const_eventually :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ ℱ : Finset (Finset (Fin n)),
        IsOddSunflowerFree ℱ ∧ (∀ A ∈ ℱ, A.Nonempty) ∧
        ((1502 : ℚ) / 1000) ^ n < (#ℱ : ℚ) := by
  refine ⟨27 * 400 * 59049, fun n hn ↦ ?_⟩
  -- Step 1: Embed `q = n / 27` disjoint copies of the `27`-element block into `Fin n`.
  set q := n / 27
  set r := n % 27
  have hq_ge : 400 * 59049 ≤ q := by omega
  have hr_lt : r < 27 := Nat.mod_lt n (by decide)
  have hdiv : 27 * q + r = n := Nat.div_add_mod n 27
  obtain ⟨ℱ₀, hfree₀, hne₀, hcard₀⟩ := exists_pow_block_27 q (by omega)
  let ι : Fin (27 * q) ↪ Fin n := Fin.castLEEmb (by omega)
  let ℱ : Finset (Finset (Fin n)) := ℱ₀.image (Finset.map ι)
  refine ⟨ℱ, (isOddSunflowerFree_image_map_iff ι ℱ₀).mpr hfree₀, fun A hA ↦ ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    obtain ⟨x, hx⟩ := hne₀ S hS
    exact ⟨ι x, mem_map.mpr ⟨x, hx, rfl⟩⟩
  -- Step 2: Compare `((1502 : ℚ) / 1000) ^ n` with `59049 ^ q` via Bernoulli's inequality.
  · have hcard : #ℱ = 59049 ^ q := by
      rw [card_image_of_injective _ (map_injective ι), hcard₀]
    rw [hcard]
    set c : ℚ := (1502 : ℚ) / 1000
    have hc1 : (1 : ℚ) ≤ c := by norm_num [c]
    have hc27_pos : (0 : ℚ) < c ^ 27 := by positivity
    have hratio : (1 : ℚ) + 1 / 400 ≤ (59049 : ℚ) / c ^ 27 := by
      rw [le_div_iff₀ hc27_pos]
      norm_num [c]
    have hc27_lt : c ^ 27 < (59049 : ℚ) := by norm_num [c]
    have hbern : (1 : ℚ) + (q : ℚ) * (1 / 400 : ℚ) ≤ ((1 : ℚ) + 1 / 400) ^ q :=
      one_add_mul_le_pow (by norm_num : (-2 : ℚ) ≤ 1 / 400) q
    have hpow_ge : (59049 : ℚ) < ((59049 : ℚ) / c ^ 27) ^ q := by
      have hq_rat : (400 * 59049 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_ge
      have h1 : (59049 : ℚ) < (1 : ℚ) + (q : ℚ) * (1 / 400 : ℚ) := by linarith
      exact h1.trans_le (hbern.trans (pow_le_pow_left₀ (by norm_num) hratio q))
    have hcr_le : c ^ r ≤ c ^ 27 := pow_le_pow_right₀ hc1 hr_lt.le
    calc c ^ n = c ^ (27 * q + r) := by rw [hdiv]
      _ = (c ^ 27) ^ q * c ^ r := by rw [pow_add, pow_mul]
      _ ≤ (c ^ 27) ^ q * c ^ 27 := mul_le_mul_of_nonneg_left hcr_le (pow_nonneg hc27_pos.le q)
      _ < (c ^ 27) ^ q * (59049 : ℚ) :=
          mul_lt_mul_of_pos_left hc27_lt (pow_pos hc27_pos q)
      _ < (c ^ 27) ^ q * ((59049 : ℚ) / c ^ 27) ^ q :=
          mul_lt_mul_of_pos_left hpow_ge (pow_pos hc27_pos q)
      _ = ((59049 ^ q : ℕ) : ℚ) := by
          rw [← mul_pow, mul_div_cancel₀ _ hc27_pos.ne']
          norm_cast

end AsymptoticLowerBound

end Finset
