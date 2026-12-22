module

public import PaperLib.Combinatorics.Enumerative.TreeLukasiewicz.OrderedTree
public import PaperLib.Combinatorics.Enumerative.TreeLukasiewicz.Bijection
public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries

/-!
# Outdegree-Weighted Tree Generating Series, Forest Powers, and Lagrange Inversion

This module identifies outdegree-weighted finite rooted ordered Ulam–Harris tree sums
(`ProbabilityTheory.finsetRootedOrderedTrees`) and $m$-forest sums
(`ProbabilityTheory.finsetRootedOrderedForests`) with the formal generating series
`PowerSeries.implicitTreeSeries`, `PowerSeries.lagrangeSeries`, and `PowerSeries.lukasiewiczSeries`:

1. **Generating series and forest powers (`PowerSeries`)**:
   unconditional identification of outdegree-weighted rooted ordered tree sums with
   `PowerSeries.implicitTreeSeries`, unit-constant identification with
   `PowerSeries.lagrangeSeries`, $m$-forest power expansions, and specialization to
   `PowerSeries.lukasiewiczSeries`.

## Main declarations

- `PowerSeries.mk_sum_orderedTreeWeight_eq_implicitTreeSeries`
- `PowerSeries.sum_orderedTreeWeight_eq_coeff_implicitTreeSeries`
- `PowerSeries.sum_orderedTreeWeight_eq_coeff_lagrangeSeries`
- `PowerSeries.sum_orderedForestWeight_eq_coeff_pow_implicitTreeSeries`
- `PowerSeries.sum_orderedForestWeight_eq_coeff_pow_lagrangeSeries`
- `PowerSeries.sum_orderedTreeWeight_eq_coeff_lukasiewiczSeries`

## References

* Víctor J. Maciá, *Galton-Watson processes, simple varieties of trees and Khinchin families*,
  arXiv:2506.18370 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PowerSeries

open ProbabilityTheory Combinatorics

section TreeAndForestSeries

variable {R : Type*} [CommRing R]

private lemma coeff_pow_eq_sum_finsetRootedOrderedForests (b : ℕ → R) :
    ∀ m n : ℕ,
      coeff n ((PowerSeries.mk fun k ↦
        ∑ V ∈ finsetRootedOrderedTrees k, orderedTreeWeight b V) ^ m) =
        ∑ F ∈ finsetRootedOrderedForests m n, ∏ i : Fin m, orderedTreeWeight b (F i)
  | 0, n => by
    rw [pow_zero, coeff_one]; rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, finsetRootedOrderedForests_def]
      have hsub : (Fintype.piFinset fun _ : Fin 0 ↦ finsetRootedOrderedTreesUpTo 0).filter
          (fun F ↦ ∑ i : Fin 0, (F i).card = 0) = Finset.univ := by ext F; simp
      rw [hsub, Finset.sum_congr rfl fun _ _ ↦ Fin.prod_univ_zero _, Finset.sum_const,
        Finset.card_univ, Fintype.card_unique]; simp
    · simp only [hn, ↓reduceIte, finsetRootedOrderedForests_def]
      have hempty : (Fintype.piFinset fun _ : Fin 0 ↦ finsetRootedOrderedTreesUpTo n).filter
          (fun F ↦ ∑ i : Fin 0, (F i).card = n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro F _; simp [hn.symm]
      rw [hempty, Finset.sum_empty]
  | m + 1, n => by
    let T : R⟦X⟧ := PowerSeries.mk fun k ↦
      ∑ V ∈ finsetRootedOrderedTrees k, orderedTreeWeight b V
    rw [pow_succ' T m, coeff_mul]
    have hprod : ∑ kr ∈ Finset.antidiagonal n, coeff kr.1 T * coeff kr.2 (T ^ m) =
        ∑ kr ∈ Finset.antidiagonal n, ∑ V ∈ finsetRootedOrderedTrees kr.1,
          ∑ G ∈ finsetRootedOrderedForests m kr.2,
            orderedTreeWeight b V * ∏ j : Fin m, orderedTreeWeight b (G j) := by
      refine Finset.sum_congr rfl fun kr _ ↦ ?_
      rw [coeff_mk, coeff_pow_eq_sum_finsetRootedOrderedForests b m kr.2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun V _ ↦ Finset.mul_sum _ _ _
    let S := (Finset.antidiagonal n).sigma fun kr ↦
      finsetRootedOrderedTrees kr.1 ×ˢ finsetRootedOrderedForests m kr.2
    have hS : (∑ kr ∈ Finset.antidiagonal n, ∑ V ∈ finsetRootedOrderedTrees kr.1,
          ∑ G ∈ finsetRootedOrderedForests m kr.2,
            orderedTreeWeight b V * ∏ j : Fin m, orderedTreeWeight b (G j)) =
        ∑ p ∈ S, orderedTreeWeight b p.2.1 * ∏ j : Fin m, orderedTreeWeight b (p.2.2 j) := by
      simp_rw [← Finset.sum_product']
      exact (Finset.sum_sigma (Finset.antidiagonal n)
        (fun kr ↦ finsetRootedOrderedTrees kr.1 ×ˢ finsetRootedOrderedForests m kr.2)
        (fun p ↦ orderedTreeWeight b p.2.1 * ∏ j : Fin m, orderedTreeWeight b (p.2.2 j))).symm
    rw [hprod, hS]; refine Finset.sum_bij (fun p _ ↦ Fin.cons p.2.1 p.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨⟨k, r⟩, ⟨V, G⟩⟩ hp
      simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_finsetRootedOrderedTrees_iff, mem_finsetRootedOrderedForests_iff] at hp
      rw [mem_finsetRootedOrderedForests_iff]; refine ⟨Fin.cases hp.2.1.1 hp.2.2.1, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hp.2.1.2, hp.2.2.2, hp.1]
    · rintro ⟨⟨k₁, r₁⟩, ⟨V₁, G₁⟩⟩ hp₁ ⟨⟨k₂, r₂⟩, ⟨V₂, G₂⟩⟩ hp₂ hcons
      simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_finsetRootedOrderedTrees_iff, mem_finsetRootedOrderedForests_iff] at hp₁ hp₂
      have hV : V₁ = V₂ := by simpa using congrFun hcons 0
      have hG : G₁ = G₂ := funext fun j ↦ by simpa using congrFun hcons j.succ
      subst hV; subst hG; have hk : k₁ = k₂ := hp₁.2.1.2.symm.trans hp₂.2.1.2
      have hr : r₁ = r₂ := hp₁.2.2.2.symm.trans hp₂.2.2.2; subst hk; subst hr; rfl
    · intro F hF; rw [mem_finsetRootedOrderedForests_iff] at hF
      have hsum : (F 0).card + ∑ j : Fin m, (F j.succ).card = n := by
        simpa [Fin.sum_univ_succ] using hF.2
      refine ⟨⟨((F 0).card, ∑ j : Fin m, (F j.succ).card), (F 0, fun j ↦ F j.succ)⟩, ?_,
        funext (Fin.cases rfl fun _ ↦ rfl)⟩
      simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_finsetRootedOrderedTrees_iff, mem_finsetRootedOrderedForests_iff]
      exact ⟨hsum, ⟨hF.1 0, trivial⟩, ⟨fun j ↦ hF.1 j.succ, trivial⟩⟩
    · intro p _; rw [Fin.prod_univ_succ]; rfl

/-- Generating series identification: the formal power series whose `n`-th coefficient is the sum of
`orderedTreeWeight b V` over `finsetRootedOrderedTrees n` equals `implicitTreeSeries (mk b)`. -/
theorem mk_sum_orderedTreeWeight_eq_implicitTreeSeries (b : ℕ → R) :
    (PowerSeries.mk fun n ↦ ∑ V ∈ finsetRootedOrderedTrees n, orderedTreeWeight b V) =
      implicitTreeSeries (PowerSeries.mk b) := by
  let T : R⟦X⟧ := PowerSeries.mk fun n ↦
    ∑ V ∈ finsetRootedOrderedTrees n, orderedTreeWeight b V
  have hT0 : constantCoeff T = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, finsetRootedOrderedTrees_zero,
      Finset.sum_empty]
  have hTs : HasSubst T := .of_constantCoeff_zero' hT0
  rw [eq_implicitTreeSeries_iff]; refine ⟨hT0, ?_⟩; ext n; cases n with
  | zero => rw [coeff_zero_eq_constantCoeff, hT0, map_mul, constantCoeff_X, zero_mul]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_mk, coeff_subst' hTs]
    have hfin : (∑ᶠ d : ℕ, coeff d (PowerSeries.mk b) • coeff m (T ^ d)) =
        ∑ d ∈ Finset.range (m + 1), b d * coeff m (T ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
      · exact Finset.sum_congr rfl fun d _ ↦ by rw [coeff_mk, smul_eq_mul]
      · intro d hd; rw [Function.mem_support, smul_eq_mul] at hd
        rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
        have hdm : m < d := not_lt.mp hge
        have hcoeff0 : coeff m (T ^ d) = 0 := by
          rw [coeff_pow_eq_sum_finsetRootedOrderedForests b d m]
          refine Finset.sum_eq_zero fun F hF ↦ False.elim ?_
          rw [mem_finsetRootedOrderedForests_iff] at hF
          have hge_d : d ≤ ∑ i : Fin d, (F i).card := by
            simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
              one_le_card_of_isRootedOrderedTree (hF.1 i)
          omega
        exact hd (by rw [hcoeff0, mul_zero])
    have hsum_step : (∑ d ∈ Finset.range (m + 1), b d * coeff m (T ^ d)) =
        ∑ p ∈ (Finset.range (m + 1)).sigma (fun d ↦ finsetRootedOrderedForests d m),
          b p.1 * ∏ i : Fin p.1, orderedTreeWeight b (p.2 i) := by
      rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun d _ ↦ by
        rw [coeff_pow_eq_sum_finsetRootedOrderedForests b d m, Finset.mul_sum]
    rw [hfin, hsum_step]; refine (Finset.sum_bij (fun p _ ↦ treeBranch p.1 p.2) ?_ ?_ ?_ ?_).symm
    · rintro ⟨k, F⟩ hp; rw [Finset.mem_sigma, mem_finsetRootedOrderedForests_iff] at hp
      rw [mem_finsetRootedOrderedTrees_iff]
      exact ⟨IsRootedOrderedTree.treeBranch hp.2.1, by rw [card_treeBranch, hp.2.2, add_comm]⟩
    · rintro ⟨k₁, F₁⟩ hp₁ ⟨k₂, F₂⟩ hp₂ heq
      rw [Finset.mem_sigma, mem_finsetRootedOrderedForests_iff] at hp₁ hp₂
      dsimp only at hp₁ hp₂ heq
      obtain ⟨rfl, hF⟩ := (treeBranch_eq_iff hp₁.2.1 hp₂.2.1).mp heq
      exact Sigma.ext rfl (heq_of_eq (funext hF))
    · intro V hV; rw [mem_finsetRootedOrderedTrees_iff] at hV
      obtain ⟨hF, hc, hk_le⟩ := root_subtrees_props hV.1
      have hsum : ∑ i : Fin (treeOffspringCount V []), (treeSubtree V [(i : ℕ)]).card = m := by
        rw [hV.2] at hc; omega
      refine ⟨⟨treeOffspringCount V [], fun i ↦ treeSubtree V [(i : ℕ)]⟩, ?_,
        (eq_treeBranch_root hV.1).symm⟩
      rw [Finset.mem_sigma, mem_finsetRootedOrderedForests_iff]; dsimp only
      exact ⟨Finset.mem_range.mpr (by omega), hF, hsum⟩
    · rintro ⟨k, F⟩ hp; rw [Finset.mem_sigma, mem_finsetRootedOrderedForests_iff] at hp
      exact (orderedTreeWeight_treeBranch b hp.2.1).symm

/-- **Unconditional weighted tree generating series identity.** Over any commutative ring `R` and
any weight sequence `b : ℕ → R` (with no unit hypothesis on `b 0`), for every `n : ℕ`, the sum of
`orderedTreeWeight b V` over rooted ordered trees on `n` vertices equals `[X^n] implicitTreeSeries
(PowerSeries.mk b)`. -/
theorem sum_orderedTreeWeight_eq_coeff_implicitTreeSeries (b : ℕ → R) (n : ℕ) :
    ∑ V ∈ finsetRootedOrderedTrees n, orderedTreeWeight b V =
      coeff n (implicitTreeSeries (PowerSeries.mk b)) := by
  rw [← mk_sum_orderedTreeWeight_eq_implicitTreeSeries b, coeff_mk]

/-- **Lagrange tree generating series identity.** Whenever `b 0` is a unit of `R`, the weighted
tree sum over `finsetRootedOrderedTrees n` equals `[X^n] lagrangeSeries (PowerSeries.mk b) hb0`. -/
theorem sum_orderedTreeWeight_eq_coeff_lagrangeSeries (b : ℕ → R)
    (hb0 : IsUnit (constantCoeff (PowerSeries.mk b))) (n : ℕ) :
    ∑ V ∈ finsetRootedOrderedTrees n, orderedTreeWeight b V =
      coeff n (lagrangeSeries (PowerSeries.mk b) hb0) := by
  rw [sum_orderedTreeWeight_eq_coeff_implicitTreeSeries,
    implicitTreeSeries_eq_lagrangeSeries (PowerSeries.mk b) hb0]

/-- **Unconditional forest power identity.** Over any commutative ring `R` and any weight sequence
`b : ℕ → R`, for all `m n : ℕ`, summing `∏ i : Fin m, orderedTreeWeight b (F i)` over `m`-tuples
of rooted ordered trees with total vertex count `n` equals
`[X^n] (implicitTreeSeries (PowerSeries.mk b) ^ m)`. -/
theorem sum_orderedForestWeight_eq_coeff_pow_implicitTreeSeries (b : ℕ → R) (m n : ℕ) :
    ∑ F ∈ finsetRootedOrderedForests m n, ∏ i : Fin m, orderedTreeWeight b (F i) =
      coeff n (implicitTreeSeries (PowerSeries.mk b) ^ m) := by
  rw [← mk_sum_orderedTreeWeight_eq_implicitTreeSeries b,
    coeff_pow_eq_sum_finsetRootedOrderedForests]

/-- **Lagrange forest power identity.** Whenever `b 0` is a unit of `R`, for all `m n : ℕ`, summing
`∏ i : Fin m, orderedTreeWeight b (F i)` over `m`-tuples of rooted ordered trees with total vertex
count `n` equals `[X^n] (lagrangeSeries (PowerSeries.mk b) hb0 ^ m)`. -/
theorem sum_orderedForestWeight_eq_coeff_pow_lagrangeSeries (b : ℕ → R)
    (hb0 : IsUnit (constantCoeff (PowerSeries.mk b))) (m n : ℕ) :
    ∑ F ∈ finsetRootedOrderedForests m n, ∏ i : Fin m, orderedTreeWeight b (F i) =
      coeff n (lagrangeSeries (PowerSeries.mk b) hb0 ^ m) := by
  rw [sum_orderedForestWeight_eq_coeff_pow_implicitTreeSeries,
    implicitTreeSeries_eq_lagrangeSeries (PowerSeries.mk b) hb0]

/-- Specialization to `PowerSeries.lukasiewiczSeries`: when `b 0 = 1` and `f j = b (j + 1)`, the
weighted tree sum over `finsetRootedOrderedTrees (n + 1)` equals `[X^n] lukasiewiczSeries f`. -/
theorem sum_orderedTreeWeight_eq_coeff_lukasiewiczSeries (f : ℕ → R) (n : ℕ) :
    ∑ V ∈ finsetRootedOrderedTrees (n + 1),
        orderedTreeWeight (fun j ↦ if j = 0 then (1 : R) else f (j - 1)) V =
      coeff n (lukasiewiczSeries f) := by
  let b : ℕ → R := fun j ↦ if j = 0 then 1 else f (j - 1)
  have hmk : PowerSeries.mk b = lukasiewiczStepSeries f := by
    ext k; cases k with | zero => simp [b, lukasiewiczStepSeries_def] | succ j =>
      simp [b, lukasiewiczStepSeries_def]
  have hb0 : IsUnit (constantCoeff (PowerSeries.mk b)) := by
    rw [hmk, constantCoeff_lukasiewiczStepSeries]; exact isUnit_one
  rw [sum_orderedTreeWeight_eq_coeff_lagrangeSeries b hb0 (n + 1)]
  have hlag : lagrangeSeries (PowerSeries.mk b) hb0 =
      lagrangeSeries (lukasiewiczStepSeries f) (by simp) := by congr 1
  rw [hlag, ← X_mul_lukasiewiczSeries_eq_lagrangeSeries f, coeff_succ_X_mul]

end TreeAndForestSeries

end PowerSeries

end
