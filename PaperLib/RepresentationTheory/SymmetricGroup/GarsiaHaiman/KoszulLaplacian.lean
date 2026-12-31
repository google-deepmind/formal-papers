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

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.DunklOpdam
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.Exterior
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.MomentMap
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Ring.Semiconj
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.KoszulTrace
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.SwapCut
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Rotation and the two Koszul Laplacians

For two commuting families `P`, `Q` on the regular representation, the balanced
commutator equations give a rational Cherednik pair `X = P + Qᵀ`, `Y = Pᵀ - Q`.
This inverts Griffeth's rotation. In his notation `P = p`, `Q = q`, `X = x`
and `Y = -y`.

The Koszul boundary for `P` lowers exterior degree. The coboundary for `Q`
raises it. Subtracting their Laplacians leaves the first Dunkl–Opdam power
sum, less the transposition sum for the diagonal action on exterior forms.
Compare the Dirac square calculation of Ciubotaru and De Martino.
Here `t = 0`, `c(s) = 1` and we use the whole permutation representation
for `h`. On `∧ h` their `τₛ` acts as minus the exterior action of `s`.

## References

* S. Griffeth, *The $n!$ theorem via quaternionic rotation of Cherednik algebras*,
  arXiv:2611.27113v2, §3.2, (3.1).
* D. Ciubotaru and M. De Martino, *Dirac induction for rational Cherednik algebras*,
  arXiv:1710.06847, Proposition 3.1.
-/

public section

namespace PaperLib.GarsiaHaiman

open Matrix Equiv Finset
open scoped Kronecker

noncomputable section

section Rotation

variable {ι b : Type*} [Fintype ι] [Fintype b]

/-- If the mixed sum vanishes then the rotated products sum to a symmetric matrix. -/
theorem sum_rotation_mul (P Q : ι → Matrix b b ℝ) (hpq : ∑ i, P i * Q i = 0) :
    ∑ i, (P i + (Q i)ᵀ) * ((P i)ᵀ - Q i) =
      ∑ i, (P i * (P i)ᵀ - (Q i)ᵀ * Q i) := by
  have ht : ∑ i, (Q i)ᵀ * (P i)ᵀ = 0 := by
    simpa [transpose_sum] using congrArg transpose hpq
  simp only [add_mul, mul_sub, sum_add_distrib, sum_sub_distrib, hpq, ht, add_zero, zero_add]

/-- Rotation takes a commuting pair to a tuple with zero moment. -/
theorem moment_rotation (P Q : ι → Matrix b b ℝ) (hpq : ∀ i, Commute (P i) (Q i)) :
    moment (Sum.elim (fun i ↦ P i + (Q i)ᵀ) (fun i ↦ (P i)ᵀ - Q i)) = 0 := by
  rw [moment_def, Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_eq_zero fun i _ ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr, Ring.lie_def, transpose_add, transpose_sub,
    transpose_transpose, add_mul, mul_add, sub_mul, mul_sub, (hpq i).eq,
    (commute_transpose_iff.mpr (hpq i)).eq]
  abel

variable [DecidableEq ι]

local notation "M" => Matrix (Perm ι) (Perm ι) ℝ

private lemma rotate_eq (P Q : ι → M)
    (hpq : ∀ i j, Commute (P i) (Q j)) (i j : ι) :
    ⁅P i + (Q i)ᵀ, (P j)ᵀ - Q j⁆ = ⁅P i, (P j)ᵀ⁆ + ⁅Q j, (Q i)ᵀ⁆ := by
  let : LieRing M := LieRing.ofAssociativeRing
  rw [add_lie, lie_sub, lie_sub, (hpq i j).lie_eq, sub_zero,
    (commute_transpose_iff.mpr (hpq j i)).symm.lie_eq, zero_sub, lie_skew]

private lemma rotate_commute (P Q : ι → M)
    (hp : ∀ i j, Commute (P i) (P j)) (hq : ∀ i j, Commute (Q i) (Q j))
    (ha : ∀ i j, ⁅P i, (Q j)ᵀ⁆ = ⁅P j, (Q i)ᵀ⁆) (i j : ι) :
    Commute (P i + (Q i)ᵀ) (P j + (Q j)ᵀ) ∧
      Commute ((P i)ᵀ - Q i) ((P j)ᵀ - Q j) := by
  let : LieRing M := LieRing.ofAssociativeRing
  constructor
  · rw [commute_iff_lie_eq, add_lie, lie_add, lie_add, (hp i j).lie_eq,
      (commute_transpose_iff.mpr (hq i j)).lie_eq, zero_add, add_zero, ha i j,
      ← neg_eq_iff_add_eq_zero, lie_skew]
  · have hh := congrArg transpose (ha i j)
    simp only [lie_transpose, transpose_transpose] at hh
    rw [commute_iff_lie_eq, sub_lie, lie_sub, lie_sub, (hq i j).lie_eq,
      (commute_transpose_iff.mpr (hp i j)).lie_eq, zero_sub, sub_zero, lie_skew, hh, sub_self]

/-- The inverse rotation gives the rational Cherednik relations at parameter zero. -/
theorem cherednikPair_of_balanced (P Q : ι → M)
    (hcomm : ∀ i j, Commute (Sum.elim P Q i) (Sum.elim P Q j))
    (heqv : ∀ (σ : Perm ι) i, regularMatrix σ * Sum.elim P Q i =
      Sum.elim P Q (sumCongr σ σ i) * regularMatrix σ)
    (hbal : moment (Sum.elim P Q) = -swapSum ι) :
    CherednikPair regularMatrix (fun i ↦ P i + (Q i)ᵀ) (fun i ↦ (P i)ᵀ - Q i) := by
  have hm := balanced_commutators hcomm heqv hbal
  have hc := rotate_commute P Q (fun i j ↦ hcomm (.inl i) (.inl j))
    (fun i j ↦ hcomm (.inr i) (.inr j)) (fun i j ↦ (hm i j).2)
  have he := rotate_eq P Q (fun i j ↦ hcomm (.inl i) (.inr j))
  refine ⟨fun i j ↦ (hc i j).1, fun i j ↦ (hc i j).2, ?_, ?_, ?_, ?_⟩
  · intro σ i
    exact SemiconjBy.add_right (heqv σ (.inl i))
      (regularMatrix_mul_transpose (heqv σ (.inr i)))
  · intro σ i
    exact SemiconjBy.sub_right (regularMatrix_mul_transpose (heqv σ (.inl i)))
      (heqv σ (.inr i))
  · intro i j hij
    simpa [Ring.lie_def, hij] using (he i j).trans (hm i j).1
  · intro i
    have hh := (he i i).trans (hm i i).1
    rw [ite_eq_left rfl, Ring.lie_def] at hh
    rw [← neg_sub, hh, neg_neg, ← sum_erase_add _ _ (mem_univ i), ite_eq_left rfl, add_zero]
    exact sum_congr rfl fun j hj ↦ ite_eq_right (ne_of_mem_erase hj).symm

end Rotation

section Laplacian

variable {ι : Type*}
local notation "M" => Matrix (Perm ι) (Perm ι) ℝ
local notation "E" => Matrix (Finset ι) (Finset ι) ℝ

private lemma sub_kronecker (A B : M) (C : E) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C :=
  LinearMap.map_sub₂ (kroneckerBilinear (R := ℝ)) A B C

private lemma kronecker_sub (A : M) (B C : E) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C :=
  map_sub (kroneckerBilinear (R := ℝ) A) B C

private lemma sum_kronecker (s : Finset ι) (A : ι → M) (B : E) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B :=
  LinearMap.map_sum₂ (kroneckerBilinear (R := ℝ)) s A B

variable [Fintype ι] [LinearOrder ι]

/-- Move contraction past creation. The scalar term comes from equal indices,
and the remaining terms pair mixed commutators with elementary exterior operators. -/
private lemma expand_laplacian (P : ι → M) :
    let D := ∑ i, P i ⊗ₖ (creation i)ᵀ
    D * Dᵀ + Dᵀ * D = (∑ i, P i * (P i)ᵀ) ⊗ₖ (1 : E) -
      ∑ i, ∑ j, ⁅P i, (P j)ᵀ⁆ ⊗ₖ (creation j * (creation i)ᵀ) := by
  dsimp only
  simp only [transpose_sum, ← kroneckerMap_transpose, transpose_transpose, sum_mul, mul_sum]
  conv_lhs => lhs; rw [sum_comm]
  simp only [← sum_add_distrib, koszul_anticommutator, sum_sub_distrib, sum_ite_eq,
    mem_univ, ite_true, sum_kronecker]

/-- The diagonal commutators are the negative row sums of the off-diagonal ones.
Pairing the two orders of each transposition gives its action on exterior forms. -/
private lemma sum_lie_kronecker {X Y : ι → M} (h : CherednikPair regularMatrix X Y) :
    (2 : ℝ) • (∑ i, ∑ j, ⁅X i, Y j⁆ ⊗ₖ (creation j * (creation i)ᵀ)) =
      (∑ i, ∑ j, if i = j then 0 else
        regularMatrix (swap i j) ⊗ₖ exteriorPerm (swap i j)) - swapSum ι ⊗ₖ (1 : E) := by
  let F (i j : ι) := regularMatrix (swap i j) ⊗ₖ ((creation j - creation i) * (creation i)ᵀ)
  have he (i : ι) : (∑ j, ⁅X i, Y j⁆ ⊗ₖ (creation j * (creation i)ᵀ)) = ∑ j, F i j := by
    have hd : ⁅X i, Y i⁆ = 0 - ∑ j ∈ univ.erase i, regularMatrix (swap i j) := by
      rw [Ring.lie_def, ← h.diag, zero_sub, neg_sub]
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (F i) (mem_univ i),
      show F i i = 0 by simp [F], add_zero, hd, sub_kronecker, zero_kronecker,
      sum_kronecker, zero_sub, ← sub_eq_add_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Ring.lie_def, h.off i j (ne_of_mem_erase hj).symm, ← kronecker_sub, ← sub_mul]
  rw [two_smul, swapSum_def]
  simp only [he, sum_kronecker]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij, F]
  rw [ite_eq_right hij, ite_eq_right hij, exteriorPerm_swap]
  unfold F
  rw [swap_comm j i, ← kronecker_add, ← kronecker_sub, transpose_sub]
  congr 1
  simp only [sub_mul, mul_sub]
  abel

/-- The two Koszul Laplacians differ by the first Dunkl–Opdam sum on coefficients
minus the transposition sum on the diagonal representation. Both sums are doubled
to count ordered pairs. -/
theorem koszul_laplacian_difference (P Q : ι → M)
    (hpq : ∀ i j, Commute (P i) (Q j)) (hs : ∑ i, P i * Q i = 0)
    (h : CherednikPair regularMatrix (fun i ↦ P i + (Q i)ᵀ) (fun i ↦ (P i)ᵀ - Q i)) :
    let D := ∑ i, P i ⊗ₖ (creation i)ᵀ
    let B := ∑ i, Q i ⊗ₖ creation i
    (2 : ℝ) • (D * Dᵀ + Dᵀ * D - (B * Bᵀ + Bᵀ * B)) =
      ((2 : ℝ) • (∑ i, (P i + (Q i)ᵀ) * ((P i)ᵀ - Q i)) + swapSum ι) ⊗ₖ (1 : E) -
        ∑ i, ∑ j, if i = j then 0 else
          regularMatrix (swap i j) ⊗ₖ exteriorPerm (swap i j) := by
  intro D B
  have hb : (∑ i, (Q i)ᵀ ⊗ₖ (creation i)ᵀ) = Bᵀ := by
    simp only [B, transpose_sum, kroneckerMap_transpose]
  have hq := expand_laplacian (fun i ↦ (Q i)ᵀ)
  dsimp only at hq
  rw [hb, transpose_transpose, add_comm] at hq
  simp only [transpose_transpose] at hq
  have he (i j : ι) : ⁅P i, (P j)ᵀ⁆ - ⁅(Q i)ᵀ, Q j⁆ = ⁅P i + (Q i)ᵀ, (P j)ᵀ - Q j⁆ := by
    rw [rotate_eq P Q hpq, sub_eq_add_neg]
    simp only [Ring.lie_def, neg_sub]
  rw [expand_laplacian P, hq, sub_sub_sub_comm, ← sub_kronecker]
  simp only [← sum_sub_distrib, ← sub_kronecker, he]
  rw [smul_sub, sum_lie_kronecker h, sum_rotation_mul P Q hs, add_kronecker,
    smul_kronecker]
  abel

end Laplacian

end

end PaperLib.GarsiaHaiman
