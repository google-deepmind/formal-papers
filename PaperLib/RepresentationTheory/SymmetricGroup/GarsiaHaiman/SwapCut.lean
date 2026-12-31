/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

/- Source paper attribution (adapted work):
Stephen Griffeth, The n! theorem via quaternionic rotation of Cherednik algebras,
https://arxiv.org/abs/2611.27113v2 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted to the real regular representation and the bigraded character calculation.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.MomentMap
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Transpositions across a cut

For two commuting equivariant families of real matrices, one equation for the
total self-commutator implies one for every pair of indices. Form the array
of commutators `kernel` and the mixed differences `skew`. Their squared
Hilbert–Schmidt norms sum to the squared norm of the moment. The array
`lap` of transpositions has the same squared norm as the moment, and its
pairing with `kernel` has that value too. Hence `kernel = lap` and `skew = 0`.

Summing over a square of indices leaves just the transpositions across its
boundary, each with a minus sign. We derive these identities from the moment
equation on the real regular representation.

## References

* S. Griffeth, *The $n!$ theorem via quaternionic rotation of Cherednik algebras*,
  arXiv:2611.27113v2, Lemmas 2.2 and 3.2, (2.4) and (3.1).
-/

public section

namespace PaperLib.GarsiaHaiman

open Matrix Equiv

noncomputable section

variable {d : Type*} [Fintype d]

private def sqNorm (A : Matrix d d ℝ) : ℝ := trace (Aᵀ * A)

private lemma sqNorm_nonneg (A : Matrix d d ℝ) : 0 ≤ sqNorm A := by
  simpa only [sqNorm, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self A).trace_nonneg

private lemma sqNorm_add_transpose (A B : Matrix d d ℝ) :
    sqNorm (A + Bᵀ) = sqNorm A + sqNorm B + 2 * trace (A * B) := by
  simp only [sqNorm, transpose_add, transpose_transpose, add_mul, mul_add, trace_add,
    trace_transpose_mul]
  rw [trace_mul_comm B Bᵀ, trace_mul_comm B A]
  ring

private lemma sqNorm_sub_transpose (A B : Matrix d d ℝ) :
    sqNorm (A - Bᵀ) = sqNorm A + sqNorm B - 2 * trace (A * B) := by
  simpa only [sqNorm, transpose_neg, neg_mul, mul_neg, neg_neg, trace_neg,
    sub_eq_add_neg] using
    sqNorm_add_transpose A (-B)

/-- Exchange the cross term for a mixed commutator pairing. -/
private lemma commutator_squares (X Y U V : Matrix d d ℝ) (h : Commute Y V) :
    sqNorm (⁅X, Yᵀ⁆ + ⁅V, Uᵀ⁆) + sqNorm (⁅X, Vᵀ⁆ - ⁅Y, Uᵀ⁆) =
      sqNorm ⁅X, Yᵀ⁆ + sqNorm ⁅X, Vᵀ⁆ + (sqNorm ⁅U, Yᵀ⁆ + sqNorm ⁅U, Vᵀ⁆) := by
  have ht := commute_transpose_iff.mpr h
  have hp := sqNorm_sub_transpose ⁅X, Vᵀ⁆ ⁅U, Yᵀ⁆
  have he := sqNorm_add_transpose ⁅X, Yᵀ⁆ ⁅U, Vᵀ⁆
  rw [lie_transpose, transpose_transpose] at hp
  rw [lie_transpose, transpose_transpose, trace_commutator_mul_commutator ht] at he
  rw [he, hp]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Mat (ι : Type*) := Matrix (Perm ι) (Perm ι) ℝ

private def edge (i j : ι) : Mat ι :=
  if i = j then 0 else regularMatrix (swap i j)

private def lap (i j : ι) : Mat ι :=
  edge i j - if i = j then ∑ k, edge i k else 0

private lemma lap_transpose (i j : ι) : (lap i j)ᵀ = lap i j := by
  simp only [lap, edge, transpose_sub, apply_ite Matrix.transpose, transpose_zero,
    transpose_sum, regularMatrix_transpose, swap_inv]

private lemma lap_diag (i : ι) : lap i i = -∑ j, edge i j := by
  simp [lap, edge]

private lemma sum_lap_diag : ∑ i : ι, lap i i = -swapSum ι := by
  simp only [lap_diag, Finset.sum_neg_distrib, edge, swapSum_def]

private lemma sum_lap_pair (F : ι → ι → Mat ι)
    (hfix : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → trace (regularMatrix (swap i j) * F k k) = 0)
    (hmove : ∀ i j, i ≠ j →
      trace (regularMatrix (swap i j) * F i j) = -trace (regularMatrix (swap i j) * F j j)) :
    ∑ i, ∑ j, trace (lap i j * F i j) = trace (-swapSum ι * ∑ k, F k k) := by
  have hs : swapSum ι = ∑ i, ∑ j, edge i j := swapSum_def ι
  rw [hs, neg_mul, trace_neg, Matrix.sum_mul, trace_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [lap, sub_mul, trace_sub, ite_mul, zero_mul, apply_ite trace, trace_zero,
    Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.sum_mul, trace_sum,
    ← Finset.sum_neg_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [edge, hij]
  rw [edge, ite_eq_right hij, hmove i j hij, Matrix.mul_sum, trace_sum,
    ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)) (fun k _ hk ↦
      hfix i j k hij (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h]))),
    Finset.sum_pair hij]
  ring

private lemma trace_fixed_pair {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) (l : ι) :
    trace (regularMatrix (swap i j) * edge k l) = 0 := by
  by_cases h : k = l
  · simp [edge, h]
  rw [edge, ite_eq_right h, ← map_mul]
  apply trace_regularMatrix
  intro he
  have he' : swap k l = swap i j := by
    simpa only [swap_inv] using (eq_inv_of_mul_eq_one_right he)
  exact h ((swap_apply_left k l).symm.trans
    ((congrArg (fun σ : Perm ι ↦ σ k) he').trans (swap_apply_of_ne_of_ne hki hkj))).symm

private lemma lap_sq : ∑ i : ι, ∑ j : ι, sqNorm (lap i j) =
    trace ((-swapSum ι) * (-swapSum ι)) := by
  simp only [sqNorm, lap_transpose]
  rw [← sum_lap_diag (ι := ι)]
  refine (sum_lap_pair lap ?_ ?_).trans ?_
  · intro i j k _ hki hkj
    simp only [lap_diag, mul_neg, trace_neg, Matrix.mul_sum, trace_sum,
      trace_fixed_pair hki hkj, Finset.sum_const_zero, neg_zero]
  · intro i j hij
    rw [lap_diag, mul_neg, trace_neg, neg_neg, Matrix.mul_sum, trace_sum, lap,
      ite_eq_right hij, sub_zero, Finset.sum_eq_single i]
    · simp [edge, hij, hij.symm, swap_comm i j]
    · intro k _ hki
      by_cases hkj : k = j
      · simp [edge, hkj]
      simpa only [edge, ite_eq_right hkj, ite_eq_right (Ne.symm hkj), swap_comm k j] using
        trace_fixed_pair hki hkj j
    · simp
  · rw [sum_lap_diag]

private lemma trace_fixed_commutator {T X : Matrix d d ℝ} (h : T * X = X * T)
    (Y : Matrix d d ℝ) : trace (T * ⁅X, Y⁆) = 0 := by
  rw [Ring.lie_def, mul_sub, trace_sub, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
    trace_mul_cycle' T Y X, sub_self]

private lemma lap_pair_commutator (X : ι → Mat ι)
    (heqv : ∀ (σ : Perm ι) i, regularMatrix σ * X i = X (σ i) * regularMatrix σ) :
    ∑ i, ∑ j, trace (lap i j * ⁅X i, (X j)ᵀ⁆) = trace (-swapSum ι * moment X) := by
  rw [moment_def]
  refine sum_lap_pair (fun i j ↦ ⁅X i, (X j)ᵀ⁆) ?_ ?_
  · intro i j k _ hki hkj
    exact trace_fixed_commutator (by rw [heqv, swap_apply_of_ne_of_ne hki hkj]) _
  · intro i j _
    have hs : regularMatrix (swap i j) * (X i + X j) = (X i + X j) * regularMatrix (swap i j) := by
      rw [mul_add, heqv, heqv, swap_apply_left, swap_apply_right, add_mul, add_comm]
    have hz := trace_fixed_commutator hs (X j)ᵀ
    let : LieRing (Mat ι) := LieRing.ofAssociativeRing
    rw [add_lie, mul_add, trace_add] at hz
    exact eq_neg_of_add_eq_zero_left hz

private def kernel (Z : ι ⊕ ι → Mat ι) (i j : ι) : Mat ι :=
  ⁅Z (.inl i), (Z (.inl j))ᵀ⁆ + ⁅Z (.inr j), (Z (.inr i))ᵀ⁆

private def skew (Z : ι ⊕ ι → Mat ι) (i j : ι) : Mat ι :=
  ⁅Z (.inl i), (Z (.inr j))ᵀ⁆ - ⁅Z (.inl j), (Z (.inr i))ᵀ⁆

private lemma kernel_squares (Z : ι ⊕ ι → Mat ι) (hcomm : ∀ i j, Commute (Z i) (Z j)) :
    ∑ i, ∑ j, (sqNorm (kernel Z i j) + sqNorm (skew Z i j)) = sqNorm (moment Z) := by
  have hs : ∑ i, ∑ j, sqNorm ⁅Z i, (Z j)ᵀ⁆ = sqNorm (moment Z) := sum_sq_commutator Z hcomm
  rw [← hs]
  simp only [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    commutator_squares _ _ _ _ (hcomm (.inl j) (.inr j))

private lemma lap_pair_kernel (Z : ι ⊕ ι → Mat ι)
    (heqv : ∀ (σ : Perm ι) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ) :
    ∑ i, ∑ j, trace (lap i j * kernel Z i j) = trace (-swapSum ι * moment Z) := by
  have hk (i j : ι) : trace (lap i j * kernel Z i j) =
      trace (lap i j * ⁅Z (.inl i), (Z (.inl j))ᵀ⁆) +
      trace (lap i j * ⁅Z (.inr i), (Z (.inr j))ᵀ⁆) := by
    rw [kernel, mul_add, trace_add]
    congr 1
    rw [← trace_transpose_mul, lap_transpose, lie_transpose, transpose_transpose]
  simp only [hk, Finset.sum_add_distrib]
  rw [lap_pair_commutator (fun i ↦ Z (.inl i)) (fun σ i ↦ heqv σ (.inl i)),
    lap_pair_commutator (fun i ↦ Z (.inr i)) (fun σ i ↦ heqv σ (.inr i))]
  simp only [moment_def, Fintype.sum_sum_type, mul_add, trace_add]

private lemma sqNorm_eq_zero {A : Matrix d d ℝ} (h : sqNorm A = 0) : A = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  simpa only [sqNorm, conjTranspose_eq_transpose_of_trivial] using h

private lemma kernel_eq_lap (Z : ι ⊕ ι → Mat ι)
    (hcomm : ∀ i j, Commute (Z i) (Z j))
    (heqv : ∀ (σ : Perm ι) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ)
    (hbal : moment Z = -swapSum ι) (i j : ι) :
    kernel Z i j = lap i j ∧ skew Z i j = 0 := by
  let f (k l : ι) := sqNorm (kernel Z k l - lap k l) + sqNorm (skew Z k l)
  have he (k l : ι) :
      f k l = sqNorm (kernel Z k l) + sqNorm (skew Z k l) + sqNorm (lap k l) -
        2 * trace (lap k l * kernel Z k l) := by
    have e := sqNorm_sub_transpose (kernel Z k l) (lap k l)
    rw [lap_transpose, trace_mul_comm (kernel Z k l)] at e
    unfold f
    rw [e]
    ring
  have hsum : ∑ k, ∑ l, f k l = 0 := by
    have hs := kernel_squares Z hcomm
    simp only [Finset.sum_add_distrib] at hs
    simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs, lap_pair_kernel Z heqv, lap_sq, ← hbal, sqNorm, moment_transpose]
    ring
  have hn (k l : ι) : 0 ≤ f k l := add_nonneg (sqNorm_nonneg _) (sqNorm_nonneg _)
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ hn k l).mp hsum i (Finset.mem_univ _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hn i l).mp hrow j (Finset.mem_univ _)
  obtain ⟨hk, ha⟩ := (add_eq_zero_iff_of_nonneg (sqNorm_nonneg _) (sqNorm_nonneg _)).mp hz
  exact ⟨sub_eq_zero.mp (sqNorm_eq_zero hk), sqNorm_eq_zero ha⟩

/-- The moment equation forces the two families of commutator identities. -/
theorem balanced_commutators {Z : (ι ⊕ ι) → Matrix (Perm ι) (Perm ι) ℝ}
    (hcomm : ∀ i j, Commute (Z i) (Z j))
    (heqv : ∀ (σ : Perm ι) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ)
    (hbal : moment Z = -swapSum ι) (i j : ι) :
    ⁅Z (.inl i), (Z (.inl j))ᵀ⁆ + ⁅Z (.inr j), (Z (.inr i))ᵀ⁆ =
      (if i = j then -∑ k, if i = k then 0 else regularMatrix (swap i k)
       else regularMatrix (swap i j)) ∧
    ⁅Z (.inl i), (Z (.inr j))ᵀ⁆ = ⁅Z (.inl j), (Z (.inr i))ᵀ⁆ := by
  obtain ⟨hk, ha⟩ := kernel_eq_lap Z hcomm heqv hbal i j
  refine ⟨?_, sub_eq_zero.mp ha⟩
  change kernel Z i j = _
  rw [hk]
  by_cases hij : i = j <;> simp [lap, edge, hij]

/-- On a subset of the coordinates, the self-commutator is minus the sum of
transpositions moving one index out of that subset. -/
theorem swap_cut {Z : (ι ⊕ ι) → Matrix (Perm ι) (Perm ι) ℝ}
    (hcomm : ∀ i j, Commute (Z i) (Z j))
    (heqv : ∀ (σ : Perm ι) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ)
    (hbal : moment Z = -swapSum ι) (B : Finset ι) :
    ⁅∑ i ∈ B, Z (.inl i), (∑ i ∈ B, Z (.inl i))ᵀ⁆ +
      ⁅∑ i ∈ B, Z (.inr i), (∑ i ∈ B, Z (.inr i))ᵀ⁆ =
        -∑ j ∈ Bᶜ, ∑ i ∈ B, regularMatrix (swap i j) := by
  let : LieRing (Mat ι) := LieRing.ofAssociativeRing
  calc
    _ = ∑ i ∈ B, ∑ j ∈ B, kernel Z i j := by
      simp only [kernel, Finset.sum_add_distrib, transpose_sum, sum_lie, lie_sum]
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [fun i j ↦ (kernel_eq_lap Z hcomm heqv hbal i j).1]
      rw [Finset.sum_comm (s := Bᶜ), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [show (∑ j ∈ B, lap i j) = (∑ j ∈ B, edge i j) - ∑ j, edge i j by
        simp [lap, Finset.sum_sub_distrib, hi], ← Finset.sum_add_sum_compl B (edge i),
        sub_add_cancel_left]
      exact congrArg Neg.neg <| Finset.sum_congr rfl fun j hj ↦
        ite_eq_right (ne_of_mem_of_not_mem hi (Finset.mem_compl.mp hj))

end

end PaperLib.GarsiaHaiman
