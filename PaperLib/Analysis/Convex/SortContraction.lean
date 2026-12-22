/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ArrangementOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Contraction of Decreasing and Increasing Rearrangements

This module establishes the classical $\ell^2$-contraction (nonexpansiveness) property of the
decreasing and increasing coordinate rearrangements `TauCeti.decSort` and `TauCeti.incSort` on
finite real tuples `Fin n → ℝ` and on `EuclideanSpace ℝ (Fin n)`, together with exact equality
characterizations via `TauCeti.ArrangementEquiv`.

## Main declarations

* `Convex.sum_sub_sq_decSort_le`, `Convex.sum_sub_sq_incSort_le`:
  squared-$\ell^2$ contraction for `decSort` and `incSort` on `Fin n → ℝ`.
* `Convex.sum_sub_sq_decSort_eq_iff`, `Convex.sum_sub_sq_incSort_eq_iff`:
  rigidity / equality characterizations showing equality holds if and only if `(x, y)` is
  arrangement-equivalent to `(decSort x, decSort y)` (respectively `(incSort x, incSort y)`).
* `Convex.dist_decSort_le`, `Convex.dist_incSort_le`,
  `Convex.lipschitzWith_decSort`, `Convex.lipschitzWith_incSort`:
  Euclidean distance contraction and `LipschitzWith 1` statements on `EuclideanSpace ℝ (Fin n)`.
* `Convex.exists_strict_contraction_decSort_fin2`,
  `Convex.exists_nonantitone_eq_dist_decSort_fin3`:
  nontrivial witnesses exhibiting strict contraction in dimension $2$ and equality for
  non-antitone similarly ordered vectors in dimension $3$.

## References

* Radu Balan, Efstratios Tsoukanis, Matthias Wellershoff, *Stability of sorting based
  embeddings*, arXiv:2410.05446 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function TauCeti

namespace Convex

section SortContraction

variable {n : ℕ}

private lemma sum_sq_decSort (x : Fin n → ℝ) :
    ∑ i, (decSort x i) ^ 2 = ∑ i, (x i) ^ 2 := by
  obtain ⟨σ, hσ⟩ := exists_perm_decSort x
  rw [hσ]
  exact Equiv.sum_comp σ (fun i ↦ (x i) ^ 2)

private lemma sum_sq_incSort (x : Fin n → ℝ) :
    ∑ i, (incSort x i) ^ 2 = ∑ i, (x i) ^ 2 := by
  obtain ⟨σ, hσ⟩ := exists_perm_incSort x
  rw [hσ]
  exact Equiv.sum_comp σ (fun i ↦ (x i) ^ 2)

private lemma sum_sub_sq_expansion (u v : Fin n → ℝ) :
    ∑ i, (u i - v i) ^ 2 = ∑ i, (u i) ^ 2 - 2 * ∑ i, u i * v i + ∑ i, (v i) ^ 2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
  have hcross : ∑ i : Fin n, 2 * u i * v i = 2 * ∑ i : Fin n, u i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcross]

/-- **Decreasing rearrangement $\ell^2$-contraction**: sorting both tuples in nonincreasing order
never increases the squared Euclidean distance. -/
theorem sum_sub_sq_decSort_le (x y : Fin n → ℝ) :
    ∑ i, (decSort x i - decSort y i) ^ 2 ≤ ∑ i, (x i - y i) ^ 2 := by
  rw [sum_sub_sq_expansion, sum_sub_sq_expansion, sum_sq_decSort, sum_sq_decSort]
  have hle := (arrangementLe_decSort_decSort_right x y).sum_mul_le
  linarith

/-- **Increasing rearrangement $\ell^2$-contraction**: sorting both tuples in nondecreasing order
never increases the squared Euclidean distance. -/
theorem sum_sub_sq_incSort_le (x y : Fin n → ℝ) :
    ∑ i, (incSort x i - incSort y i) ^ 2 ≤ ∑ i, (x i - y i) ^ 2 := by
  rw [sum_sub_sq_expansion, sum_sub_sq_expansion, sum_sq_incSort, sum_sq_incSort]
  have hle := (arrangementLe_incSort_incSort_right x y).sum_mul_le
  linarith

/-- Equality holds in `Convex.sum_sub_sq_decSort_le` if and only if `(x, y)` is
arrangement-equivalent to `(decSort x, decSort y)`. -/
theorem sum_sub_sq_decSort_eq_iff (x y : Fin n → ℝ) :
    ∑ i, (decSort x i - decSort y i) ^ 2 = ∑ i, (x i - y i) ^ 2 ↔
      ArrangementEquiv (x, y) (decSort x, decSort y) := by
  rw [sum_sub_sq_expansion, sum_sub_sq_expansion, sum_sq_decSort, sum_sq_decSort]
  constructor
  · intro heq
    have hsum : ∑ i, x i * y i = ∑ i, decSort x i * decSort y i := by linarith
    exact (arrangementLe_decSort_decSort_right x y).arrangementEquiv_of_sum_mul_eq hsum
  · intro heqv
    have hsum : ∑ i, x i * y i = ∑ i, decSort x i * decSort y i := heqv.sum_mul_eq
    linarith

/-- Equality holds in `Convex.sum_sub_sq_incSort_le` if and only if `(x, y)` is
arrangement-equivalent to `(incSort x, incSort y)`. -/
theorem sum_sub_sq_incSort_eq_iff (x y : Fin n → ℝ) :
    ∑ i, (incSort x i - incSort y i) ^ 2 = ∑ i, (x i - y i) ^ 2 ↔
      ArrangementEquiv (x, y) (incSort x, incSort y) := by
  rw [sum_sub_sq_expansion, sum_sub_sq_expansion, sum_sq_incSort, sum_sq_incSort]
  constructor
  · intro heq
    have hsum : ∑ i, x i * y i = ∑ i, incSort x i * incSort y i := by linarith
    exact (arrangementLe_incSort_incSort_right x y).arrangementEquiv_of_sum_mul_eq hsum
  · intro heqv
    have hsum : ∑ i, x i * y i = ∑ i, incSort x i * incSort y i := heqv.sum_mul_eq
    linarith

/-- Euclidean distance contraction for `decSort` on `EuclideanSpace ℝ (Fin n)`. -/
theorem dist_decSort_le (x y : EuclideanSpace ℝ (Fin n)) :
    dist (WithLp.toLp 2 (decSort x.ofLp)) (WithLp.toLp 2 (decSort y.ofLp)) ≤ dist x y := by
  have hsq : dist (WithLp.toLp 2 (decSort x.ofLp)) (WithLp.toLp 2 (decSort y.ofLp)) ^ 2 ≤
      dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simpa [Real.dist_eq, sq_abs] using sum_sub_sq_decSort_le x.ofLp y.ofLp
  nlinarith [dist_nonneg (x := x) (y := y),
    dist_nonneg (x := WithLp.toLp 2 (decSort x.ofLp)) (y := WithLp.toLp 2 (decSort y.ofLp))]

/-- Euclidean distance contraction for `incSort` on `EuclideanSpace ℝ (Fin n)`. -/
theorem dist_incSort_le (x y : EuclideanSpace ℝ (Fin n)) :
    dist (WithLp.toLp 2 (incSort x.ofLp)) (WithLp.toLp 2 (incSort y.ofLp)) ≤ dist x y := by
  have hsq : dist (WithLp.toLp 2 (incSort x.ofLp)) (WithLp.toLp 2 (incSort y.ofLp)) ^ 2 ≤
      dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simpa [Real.dist_eq, sq_abs] using sum_sub_sq_incSort_le x.ofLp y.ofLp
  nlinarith [dist_nonneg (x := x) (y := y),
    dist_nonneg (x := WithLp.toLp 2 (incSort x.ofLp)) (y := WithLp.toLp 2 (incSort y.ofLp))]

/-- Decreasing rearrangement is `1`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_decSort (n : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (decSort x.ofLp)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_decSort_le x y

/-- Increasing rearrangement is `1`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_incSort (n : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (incSort x.ofLp)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_incSort_le x y

end SortContraction

section Witnesses

/-- Positive strict-contraction witness in dimension `2`: `x = (1, 0)` and `y = (0, 2)` satisfy
`∑ (decSort x i - decSort y i)^2 = 1 < 5 = ∑ (x i - y i)^2`. -/
theorem exists_strict_contraction_decSort_fin2 :
    ∃ x y : Fin 2 → ℝ,
      ∑ i, (decSort x i - decSort y i) ^ 2 < ∑ i, (x i - y i) ^ 2 := by
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![0, 2]
  have hx : decSort x = ![1, 0] :=
    decSort_eq_self_of_antitone fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
  have hy : decSort y = ![2, 0] := by
    have hperm : decSort y = ![2, 0] ∘ Equiv.refl _ := by
      rw [← decSort_eq_self_of_antitone (x := ![2, 0])]
      · have hyperm : y = ![(2 : ℝ), 0] ∘ Equiv.swap 0 1 := by
          ext i; fin_cases i <;> simp [y]
        rw [hyperm, decSort_comp_perm]; rfl
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    simpa using hperm
  refine ⟨x, y, ?_⟩
  rw [hx, hy]
  norm_num [Fin.sum_univ_two, x, y]

/-- Non-antitone equality witness in dimension `3`: `x = (0, 1, 2)` and `y = (1, 3, 5)` are not
antitone, yet are similarly ordered so `decSort` achieves exact isometric equality. -/
theorem exists_nonantitone_eq_dist_decSort_fin3 :
    ∃ x y : Fin 3 → ℝ,
      ¬ Antitone x ∧ ¬ Antitone y ∧
      ∑ i, (decSort x i - decSort y i) ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let y : Fin 3 → ℝ := ![1, 3, 5]
  have hx_not : ¬ Antitone x := fun h ↦ by
    have h01 := h (show (0 : Fin 3) ≤ 1 by decide)
    norm_num [x] at h01
  have hy_not : ¬ Antitone y := fun h ↦ by
    have h01 := h (show (0 : Fin 3) ≤ 1 by decide)
    norm_num [y] at h01
  have heqv : ArrangementEquiv (x, y) (decSort x, decSort y) := by
    have hxdec : decSort x = x ∘ Fin.revPerm := by
      have hmono : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
      rw [decSort_def, incSort_eq_self_of_monotone hmono]; rfl
    have hydec : decSort y = y ∘ Fin.revPerm := by
      have hmono : Monotone y := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] at hij ⊢
        · exact le_rfl
        · norm_num [y]
        · norm_num [y]
        · exact absurd hij (by decide)
        · exact le_rfl
        · norm_num [y]
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact le_rfl
      rw [decSort_def, incSort_eq_self_of_monotone hmono]; rfl
    rw [hxdec, hydec]
    exact arrangementEquiv_comp_perm_right x y Fin.revPerm
  exact ⟨x, y, hx_not, hy_not, (sum_sub_sq_decSort_eq_iff x y).mpr heqv⟩

end Witnesses

end Convex
