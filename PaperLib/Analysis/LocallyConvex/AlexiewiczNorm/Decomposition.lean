module

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bidiagonal Shear Geometry, Unit-Norm Decomposition, and Euclidean Leaky Norms

Extends `PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic` with:
1. the lower bidiagonal difference-shear characterization of the undamped Alexiewicz unit ball;
2. constructive unit-norm integer discrepancy decomposition via signed prefix clamping;
3. Euclidean leaky norms (`PaperLib.MeasureTheory.l2LeakyNorm`,
   `PaperLib.MeasureTheory.l2LeakyNormOn`, `PaperLib.MeasureTheory.leakyInner`,
   `PaperLib.MeasureTheory.leakyL2Norm`).

## Main definitions

* `PaperLib.MeasureTheory.bidiagonalMatrix`, `PaperLib.MeasureTheory.finVecToSpikeTrain`:
  lower bidiagonal finite-difference matrix and finite-grid impulse embedding.
* `PaperLib.MeasureTheory.IsIntValued`, `PaperLib.MeasureTheory.unitNormLayer`:
  integer-valued finite impulse distributions and signed prefix-clamping unit-norm layer.
* `PaperLib.MeasureTheory.l2LeakyNormOn`, `PaperLib.MeasureTheory.l2LeakyNorm`,
  `PaperLib.MeasureTheory.leakyInner`, `PaperLib.MeasureTheory.leakyL2Norm`:
  discrete and continuous-time Euclidean leaky norms and bilinear exponential kernel pairing.

## Main results

* `PaperLib.MeasureTheory.bidiagonalMatrix_mulVec`,
  `PaperLib.MeasureTheory.prefixSum_mulVec_bidiagonal`,
  `PaperLib.MeasureTheory.alexiewiczNorm_zero_finVecToSpikeTrain_le_one_iff`,
  `PaperLib.MeasureTheory.sum_abs_le_two_mul_sub_one_of_alexiewiczNorm_le_one`.
* `PaperLib.MeasureTheory.alexiewiczNorm_zero_unitNormLayer`,
  `PaperLib.MeasureTheory.alexiewiczNorm_zero_sub_unitNormLayer`,
  `PaperLib.MeasureTheory.exists_unitNorm_decomposition_of_isIntValued`.
* `PaperLib.MeasureTheory.l2LeakyNormOn_add_le`, `PaperLib.MeasureTheory.l2LeakyNorm_top_add_le`,
  `PaperLib.MeasureTheory.two_mul_toReal_mul_integral_dampedPartialSum_eq_leakyInner`,
  `PaperLib.MeasureTheory.leakyL2Norm_add_le`.

## References

* Andrzej Alexiewicz and Zbigniew Semadeni, *Linear functionals on two-norm spaces*,
  Studia Mathematica 17 (1958), no. 2, 121–140, DOI: 10.4064/sm-17-2-121-140.
* Fernando Albiac and Nigel J. Kalton, *Topics in Banach Space Theory*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 233, Springer, 2016.
* Bernhard A. Moser, Michael Lunglmayr, *Spiking Neural Networks in the Alexiewicz Topology: A
  New Perspective on Analysis and Error Bounds*, arXiv:2305.05772 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Finset Function Set Filter Topology
open scoped ENNReal NNReal Interval

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma dampedPartialSum_finset_sum {ι : Type*} (α : ℝ≥0∞) (s : Finset ι)
    (g : ι → (ℝ →₀ ℝ)) (t : ℝ) :
    dampedPartialSum α (∑ i ∈ s, g i) t = ∑ i ∈ s, dampedPartialSum α (g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dampedPartialSum_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dampedPartialSum_add, ih]

private lemma sum_finsupp_eq_of_subset' {α M : Type*} [AddCommMonoid M] (u : α →₀ ℝ)
    {S : Finset α} (hS : u.support ⊆ S) (g : α → ℝ → M) (hg : ∀ k, g k 0 = 0) :
    ∑ k ∈ u.support, g k (u k) = ∑ k ∈ S, g k (u k) :=
  Finset.sum_subset hS fun k _ hnk ↦ by rw [Finsupp.notMem_support_iff.mp hnk, hg k]

private lemma sum_filter_le_eq_of_subset {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (u : α →₀ ℝ) {S : Finset α} (hS : u.support ⊆ S) (n : α) (g : α → ℝ → M)
    (hg : ∀ k, g k 0 = 0) :
    ∑ k ∈ u.support.filter (· ≤ n), g k (u k) = ∑ k ∈ S.filter (· ≤ n), g k (u k) := by
  refine Finset.sum_subset (Finset.filter_subset_filter _ hS) fun k hk hnk ↦ ?_
  have hnot : k ∉ u.support := fun hm ↦
    hnk (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hk).2⟩)
  rw [Finsupp.notMem_support_iff.mp hnot, hg k]

private lemma integrable_finsetSum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero ℝ ℝ volume
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Bidiagonal shear characterization of the undamped unit ball -/

/-- Lower bidiagonal finite-difference matrix `B_N` of size `N × N` over `ℝ`. -/
def bidiagonalMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0

theorem bidiagonalMatrix_apply (N : ℕ) (i j : Fin N) :
    bidiagonalMatrix N i j =
      if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by rfl

theorem bidiagonalMatrix_isLowerTriangular (N : ℕ) : (bidiagonalMatrix N).IsLowerTriangular := by
  intro i j hij; have hij' : (i : ℕ) < (j : ℕ) := hij
  rw [bidiagonalMatrix_apply, ite_eq_right (Fin.ne_of_val_ne (by omega)),
    ite_eq_right (show (i : ℕ) ≠ (j : ℕ) + 1 by omega)]

theorem bidiagonalMatrix_det (N : ℕ) : (bidiagonalMatrix N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (bidiagonalMatrix_isLowerTriangular N)]
  exact Finset.prod_eq_one fun i _ ↦ by rw [bidiagonalMatrix_apply, ite_eq_left rfl]

/-- Row evaluation of `(bidiagonalMatrix N).mulVec y`. -/
theorem bidiagonalMatrix_mulVec {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    (bidiagonalMatrix N).mulVec y i = if _ : (i : ℕ) = 0 then y i
      else y i - y ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩ := by
  rw [Matrix.mulVec_apply_eq_sum]; split_ifs with hi0
  · refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hn ↦ (hn (Finset.mem_univ i)).elim)).trans
      (by rw [bidiagonalMatrix_apply, ite_eq_left rfl, one_mul])
    rw [bidiagonalMatrix_apply, ite_eq_right hji.symm,
      ite_eq_right (show (i : ℕ) ≠ (j : ℕ) + 1 by omega), zero_mul]
  · let i' : Fin N := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩
    have hii' : i ≠ i' := fun eq ↦ by have := congrArg Fin.val eq; dsimp [i'] at this; omega
    have hsum : ∑ j : Fin N, bidiagonalMatrix N i j * y j =
        bidiagonalMatrix N i i * y i + bidiagonalMatrix N i i' * y i' := by
      rw [← Finset.sum_erase_add Finset.univ (fun j ↦ bidiagonalMatrix N i j * y j)
        (Finset.mem_univ i')]
      congr 1; refine (Finset.sum_eq_single i (fun j hj hji ↦ ?_)
        (fun hn ↦ (hn (Finset.mem_erase.mpr ⟨hii', Finset.mem_univ i⟩)).elim)).trans rfl
      have hji' : j ≠ i' := (Finset.mem_erase.mp hj).1
      rw [bidiagonalMatrix_apply, ite_eq_right hji.symm,
        ite_eq_right (fun _ ↦ hji' (Fin.ext (by dsimp [i']; omega))), zero_mul]
    rw [hsum, bidiagonalMatrix_apply, ite_eq_left rfl, one_mul, bidiagonalMatrix_apply,
      ite_eq_right hii', ite_eq_left (show (i : ℕ) = (i' : ℕ) + 1 by dsimp [i']; omega)]; ring

@[simp] theorem bidiagonalMatrix_mulVec_zero {N : ℕ} (y : Fin (N + 1) → ℝ) :
    (bidiagonalMatrix (N + 1)).mulVec y 0 = y 0 := by
  rw [bidiagonalMatrix_mulVec, dite_eq_left (by simp)]

@[simp] theorem bidiagonalMatrix_mulVec_succ {N : ℕ} (y : Fin (N + 1) → ℝ) (k : Fin N) :
    (bidiagonalMatrix (N + 1)).mulVec y k.succ = y k.succ - y k.castSucc := by
  rw [bidiagonalMatrix_mulVec, dite_eq_right (show (k.succ : ℕ) ≠ 0 by simp)]
  have hidx : (⟨(k.succ : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le (k.succ : ℕ))
      k.succ.isLt⟩ : Fin (N + 1)) = k.castSucc := by ext; simp
  rw [hidx]

/-- Partial sums of `(bidiagonalMatrix N).mulVec y` telescope back to `y`. -/
theorem prefixSum_mulVec_bidiagonal {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), (bidiagonalMatrix N).mulVec y j = y i := by
  rcases i with ⟨k, hk⟩; induction k generalizing N with
  | zero =>
    have hfilt : Finset.univ.filter (· ≤ (⟨0, hk⟩ : Fin N)) = {⟨0, hk⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    rw [hfilt, Finset.sum_singleton, bidiagonalMatrix_mulVec, dite_eq_left rfl]
  | succ k ih =>
    let i' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hpart : Finset.univ.filter (· ≤ (⟨k + 1, hk⟩ : Fin N)) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (· ≤ i')) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; dsimp [i']; omega
    have hnot : (⟨k + 1, hk⟩ : Fin N) ∉ Finset.univ.filter (· ≤ i') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, i']; omega
    rw [hpart, Finset.sum_insert hnot]
    change (bidiagonalMatrix N).mulVec y ⟨k + 1, hk⟩ +
        ∑ j ∈ Finset.univ.filter (· ≤ i'), (bidiagonalMatrix N).mulVec y j = y ⟨k + 1, hk⟩
    rw [ih y (Nat.lt_of_succ_lt hk), bidiagonalMatrix_mulVec,
      dite_eq_right (show (⟨k + 1, hk⟩ : Fin N).val ≠ 0 by simp)]
    have hpred : (⟨↑(⟨k + 1, hk⟩ : Fin N) - 1,
        Nat.lt_of_le_of_lt (Nat.pred_le _) hk⟩ : Fin N) = i' := by ext; simp [i']
    rw [hpred]; ring

/-- Applying `bidiagonalMatrix N` to the prefix sums of `x` recovers `x`. -/
theorem bidiagonal_mulVec_prefixSum {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (bidiagonalMatrix N).mulVec (fun k ↦ ∑ j ∈ Finset.univ.filter (· ≤ k), x j) i = x i := by
  rw [bidiagonalMatrix_mulVec]; split_ifs with hi0
  · have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    rw [hfilt, Finset.sum_singleton]
  · let i' : Fin N := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩
    have hpart : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· ≤ i')) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; dsimp [i']; omega
    have hnot : i ∉ Finset.univ.filter (· ≤ i') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, i']; omega
    rw [hpart, Finset.sum_insert hnot]; ring

/-- Embed `x : Fin N → ℝ` onto grid locations `t : Fin N → ℝ`. -/
noncomputable def finVecToSpikeTrain {N : ℕ} (t : Fin N → ℝ) (x : Fin N → ℝ) : ℝ →₀ ℝ :=
  ∑ i, Finsupp.single (t i) (x i)

theorem finVecToSpikeTrain_def {N : ℕ} (t : Fin N → ℝ) (x : Fin N → ℝ) :
    finVecToSpikeTrain t x = ∑ i, Finsupp.single (t i) (x i) := by rfl

@[simp] theorem finVecToSpikeTrain_zero {N : ℕ} (t : Fin N → ℝ) : finVecToSpikeTrain t 0 = 0 := by
  simp [finVecToSpikeTrain_def]

theorem finVecToSpikeTrain_add {N : ℕ} (t : Fin N → ℝ) (x₁ x₂ : Fin N → ℝ) :
    finVecToSpikeTrain t (x₁ + x₂) = finVecToSpikeTrain t x₁ + finVecToSpikeTrain t x₂ := by
  simp_rw [finVecToSpikeTrain_def, Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]

theorem finVecToSpikeTrain_neg {N : ℕ} (t : Fin N → ℝ) (x : Fin N → ℝ) :
    finVecToSpikeTrain t (-x) = -finVecToSpikeTrain t x := by
  simp_rw [finVecToSpikeTrain_def, Pi.neg_apply, Finsupp.single_neg, Finset.sum_neg_distrib]

theorem finVecToSpikeTrain_sub {N : ℕ} (t : Fin N → ℝ) (x₁ x₂ : Fin N → ℝ) :
    finVecToSpikeTrain t (x₁ - x₂) = finVecToSpikeTrain t x₁ - finVecToSpikeTrain t x₂ := by
  rw [sub_eq_add_neg, finVecToSpikeTrain_add, finVecToSpikeTrain_neg, sub_eq_add_neg]

theorem finVecToSpikeTrain_smul {N : ℕ} (t : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) :
    finVecToSpikeTrain t (c • x) = c • finVecToSpikeTrain t x := by
  rw [finVecToSpikeTrain_def, finVecToSpikeTrain_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, Finsupp.smul_single, smul_eq_mul]

theorem finVecToSpikeTrain_support_subset {N : ℕ} (t : Fin N → ℝ) (x : Fin N → ℝ) :
    (finVecToSpikeTrain t x).support ⊆ Finset.univ.image t := by
  intro u hu; rw [Finsupp.mem_support_iff, finVecToSpikeTrain_def, finsupp_finset_sum_apply] at hu
  by_contra hnot; apply hu; exact Finset.sum_eq_zero fun i _ ↦
    Finsupp.single_eq_of_ne fun h ↦ hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)

theorem finVecToSpikeTrain_apply_of_injective {N : ℕ} {t : Fin N → ℝ} (ht : Function.Injective t)
    (x : Fin N → ℝ) (i : Fin N) : finVecToSpikeTrain t x (t i) = x i := by
  rw [finVecToSpikeTrain_def, finsupp_finset_sum_apply]
  exact (Finset.sum_eq_single i (fun j _ hji ↦ Finsupp.single_eq_of_ne (ht.ne hji.symm))
    (fun hn ↦ (hn (Finset.mem_univ i)).elim)).trans Finsupp.single_eq_same

theorem finVecToSpikeTrain_support_eq_of_injective {N : ℕ} {t : Fin N → ℝ}
    (ht : Function.Injective t) {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0) :
    (finVecToSpikeTrain t x).support = Finset.univ.image t := by
  refine Finset.Subset.antisymm (finVecToSpikeTrain_support_subset t x) fun u hu ↦ ?_
  rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
  rw [Finsupp.mem_support_iff, finVecToSpikeTrain_apply_of_injective ht x i]; exact hx i

theorem finVecToSpikeTrain_apply_of_notMem_range {N : ℕ} (t : Fin N → ℝ) (x : Fin N → ℝ)
    {u : ℝ} (hu : u ∉ Set.range t) : finVecToSpikeTrain t x u = 0 := by
  rw [finVecToSpikeTrain_def, finsupp_finset_sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne fun h ↦ hu ⟨i, h.symm⟩

theorem dampedPartialSum_finVecToSpikeTrain (α : ℝ≥0∞) {N : ℕ} (t : Fin N → ℝ) (x : Fin N → ℝ)
    (u : ℝ) : dampedPartialSum α (finVecToSpikeTrain t x) u =
      ∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ u), x i * dampedKernel α (u - t i) := by
  rw [finVecToSpikeTrain_def, dampedPartialSum_finset_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ dampedPartialSum_single α (t i) (x i) u

theorem dampedPartialSum_zero_finVecToSpikeTrain {N : ℕ} {t : Fin N → ℝ} (ht : StrictMono t)
    (x : Fin N → ℝ) (i : Fin N) :
    dampedPartialSum 0 (finVecToSpikeTrain t x) (t i) = ∑ j ∈ Finset.univ.filter (· ≤ i), x j := by
  rw [dampedPartialSum_finVecToSpikeTrain]
  have hfilt : Finset.univ.filter (fun j ↦ t j ≤ t i) = Finset.univ.filter (· ≤ i) := by
    ext j; simp [ht.le_iff_le]
  rw [hfilt]; exact Finset.sum_congr rfl fun j _ ↦ by rw [dampedKernel_zero_param, mul_one]

/-- Bidiagonal shear characterization of the undamped Alexiewicz unit ball. -/
theorem alexiewiczNorm_zero_finVecToSpikeTrain_le_one_iff {N : ℕ} {t : Fin N → ℝ}
    (ht : StrictMono t) (x : Fin N → ℝ) :
    alexiewiczNorm 0 (finVecToSpikeTrain t x) ≤ 1 ↔
      ∃ y : Fin N → ℝ, (∀ i, y i ∈ Set.Icc (-1) 1) ∧ (bidiagonalMatrix N).mulVec y = x := by
  constructor
  · intro hnorm
    refine ⟨fun i ↦ dampedPartialSum 0 (finVecToSpikeTrain t x) (t i),
      fun i ↦ abs_le.mp ((abs_dampedPartialSum_le_alexiewiczNorm 0 _ (t i)).trans hnorm), ?_⟩
    ext i; simp_rw [dampedPartialSum_zero_finVecToSpikeTrain ht x]
    exact bidiagonal_mulVec_prefixSum x i
  · rintro ⟨y, hy, rfl⟩; refine alexiewiczNorm_le_iff.mpr fun u ↦ ?_
    rw [dampedPartialSum_finVecToSpikeTrain]; simp_rw [dampedKernel_zero_param, mul_one]
    by_cases hF : (Finset.univ.filter (fun i : Fin N ↦ t i ≤ u)).Nonempty
    · let i₀ := (Finset.univ.filter (fun i : Fin N ↦ t i ≤ u)).max' hF
      have hfilt : Finset.univ.filter (fun i : Fin N ↦ t i ≤ u) = Finset.univ.filter (· ≤ i₀) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hiu ↦ Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiu⟩),
          fun hii₀ ↦ (ht.monotone hii₀).trans (Finset.mem_filter.mp (Finset.max'_mem _ hF)).2⟩
      rw [hfilt, prefixSum_mulVec_bidiagonal]; exact abs_le.mpr (hy i₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty, abs_zero]; exact zero_le_one

/-- Total-variation bound `∑ i, |x i| ≤ 2 * N - 1` on the undamped Alexiewicz unit ball. -/
theorem sum_abs_le_two_mul_sub_one_of_alexiewiczNorm_le_one {M : ℕ} {t : Fin (M + 1) → ℝ}
    (ht : StrictMono t) {x : Fin (M + 1) → ℝ}
    (hx : alexiewiczNorm 0 (finVecToSpikeTrain t x) ≤ 1) :
    ∑ i : Fin (M + 1), |x i| ≤ 2 * ((M + 1 : ℕ) : ℝ) - 1 := by
  obtain ⟨y, hy, hyx⟩ := (alexiewiczNorm_zero_finVecToSpikeTrain_le_one_iff ht x).mp hx
  rw [← hyx, Fin.sum_univ_succ, bidiagonalMatrix_mulVec_zero]
  have hy_step : ∀ k : Fin M, |(bidiagonalMatrix (M + 1)).mulVec y k.succ| ≤ 2 := fun k ↦ by
    rw [bidiagonalMatrix_mulVec_succ]
    calc |y k.succ - y k.castSucc| ≤ |y k.succ| + |y k.castSucc| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_le.mpr (hy k.succ)) (abs_le.mpr (hy k.castSucc))
      _ = 2 := by norm_num
  calc |y 0| + ∑ k : Fin M, |(bidiagonalMatrix (M + 1)).mulVec y k.succ|
      ≤ 1 + ∑ _k : Fin M, (2 : ℝ) :=
        add_le_add (abs_le.mpr (hy 0)) (Finset.sum_le_sum fun k _ ↦ hy_step k)
    _ = 2 * ((M + 1 : ℕ) : ℝ) - 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ### Unit-norm integer discrepancy decomposition -/

/-- Predicate asserting that every impulse weight `η t` is an integer. -/
def IsIntValued (η : ℝ →₀ ℝ) : Prop := ∀ t : ℝ, ∃ k : ℤ, η t = k

theorem isIntValued_iff (η : ℝ →₀ ℝ) : IsIntValued η ↔ ∀ t : ℝ, ∃ k : ℤ, η t = k := Iff.rfl

theorem IsIntValued.zero : IsIntValued 0 := fun _ ↦ ⟨0, by simp⟩

theorem IsIntValued.add {η₁ η₂ : ℝ →₀ ℝ} (h₁ : IsIntValued η₁) (h₂ : IsIntValued η₂) :
    IsIntValued (η₁ + η₂) := fun t ↦ by
  obtain ⟨k₁, hk₁⟩ := h₁ t; obtain ⟨k₂, hk₂⟩ := h₂ t
  exact ⟨k₁ + k₂, by rw [add_apply, hk₁, hk₂, Int.cast_add]⟩

theorem IsIntValued.neg {η : ℝ →₀ ℝ} (hη : IsIntValued η) : IsIntValued (-η) := fun t ↦ by
  obtain ⟨k, hk⟩ := hη t; exact ⟨-k, by rw [neg_apply, hk, Int.cast_neg]⟩

theorem IsIntValued.sub {η₁ η₂ : ℝ →₀ ℝ} (h₁ : IsIntValued η₁) (h₂ : IsIntValued η₂) :
    IsIntValued (η₁ - η₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem IsIntValued.single (t : ℝ) (k : ℤ) : IsIntValued (Finsupp.single t (k : ℝ)) := fun s ↦ by
  by_cases hs : t = s
  · subst hs; exact ⟨k, Finsupp.single_eq_same⟩
  · exact ⟨0, by rw [Finsupp.single_eq_of_ne (Ne.symm hs), Int.cast_zero]⟩

theorem IsIntValued.zsmul {η : ℝ →₀ ℝ} (z : ℤ) (hη : IsIntValued η) :
    IsIntValued (z • η) := fun t ↦ by
  obtain ⟨k, hk⟩ := hη t; exact ⟨z * k, by rw [smul_apply, zsmul_eq_mul, hk, Int.cast_mul]⟩

private lemma intCast_finset_sum {ι : Type*} (s : Finset ι) (z : ι → ℤ) :
    ∑ i ∈ s, (z i : ℝ) = ((∑ i ∈ s, z i : ℤ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, Int.cast_add]

theorem IsIntValued.dampedPartialSum_zero_eq_intCast {η : ℝ →₀ ℝ} (hη : IsIntValued η) (t : ℝ) :
    ∃ k : ℤ, dampedPartialSum 0 η t = k := by
  classical
  rw [dampedPartialSum_zero_param]; choose z hz using hη
  refine ⟨∑ s ∈ η.support.filter (· ≤ t), z s, ?_⟩
  rw [← intCast_finset_sum]; exact Finset.sum_congr rfl fun s _ ↦ hz s

theorem alexiewiczNorm_zero_eq_natCast_of_isIntValued {η : ℝ →₀ ℝ} (hη : IsIntValued η) :
    ∃ m : ℕ, alexiewiczNorm 0 η = m := by
  by_cases hne : η.support.Nonempty
  · rw [alexiewiczNorm_def, dite_eq_left hne]
    obtain ⟨t, _, hmax⟩ := Finset.mem_image.mp
      (Finset.max'_mem (η.support.image fun t ↦ |dampedPartialSum 0 η t|) (hne.image _))
    obtain ⟨k, hk⟩ := hη.dampedPartialSum_zero_eq_intCast t
    refine ⟨k.natAbs, ?_⟩; rw [← hmax, hk, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  · rw [Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne), alexiewiczNorm_zero]
    exact ⟨0, by simp⟩

/-- First unit-norm integer layer of `η : ℝ →₀ ℝ` via signed prefix clamping. -/
noncomputable def unitNormLayer (η : ℝ →₀ ℝ) : ℝ →₀ ℝ :=
  let e := η.support.orderEmbOfFin rfl
  finVecToSpikeTrain e ((bidiagonalMatrix η.support.card).mulVec
    fun i ↦ (Int.sign (Real.truncZero (dampedPartialSum 0 η (e i))) : ℝ))

theorem unitNormLayer_def (η : ℝ →₀ ℝ) :
    unitNormLayer η = let e := η.support.orderEmbOfFin rfl
      finVecToSpikeTrain e ((bidiagonalMatrix η.support.card).mulVec
        fun i ↦ (Int.sign (Real.truncZero (dampedPartialSum 0 η (e i))) : ℝ)) := by rfl

@[simp] theorem unitNormLayer_zero : unitNormLayer 0 = 0 := by
  rw [unitNormLayer_def]; simp [finVecToSpikeTrain_def]

theorem unitNormLayer_support_subset (η : ℝ →₀ ℝ) : (unitNormLayer η).support ⊆ η.support := by
  rw [unitNormLayer_def]; intro u hu
  rcases Finset.mem_image.mp (finVecToSpikeTrain_support_subset _ _ hu) with ⟨i, _, rfl⟩
  exact Finset.orderEmbOfFin_mem η.support rfl i

theorem unitNormLayer_isIntValued (η : ℝ →₀ ℝ) : IsIntValued (unitNormLayer η) := by
  intro t; let e := η.support.orderEmbOfFin rfl
  by_cases ht : t ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ht
    rw [unitNormLayer_def, finVecToSpikeTrain_apply_of_injective e.injective,
      bidiagonalMatrix_mulVec]
    split_ifs with hi0
    · exact ⟨Int.sign (Real.truncZero (dampedPartialSum 0 η (e i))), rfl⟩
    · let i' : Fin η.support.card := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩
      exact ⟨Int.sign (Real.truncZero (dampedPartialSum 0 η (e i))) -
        Int.sign (Real.truncZero (dampedPartialSum 0 η (e i'))), by push_cast; rfl⟩
  · rw [unitNormLayer_def, finVecToSpikeTrain_apply_of_notMem_range _ _ ht]; exact ⟨0, by simp⟩

theorem dampedPartialSum_zero_unitNormLayer_orderEmbOfFin (η : ℝ →₀ ℝ)
    (i : Fin η.support.card) :
    dampedPartialSum 0 (unitNormLayer η) (η.support.orderEmbOfFin rfl i) =
      (Int.sign (Real.truncZero (dampedPartialSum 0 η (η.support.orderEmbOfFin rfl i))) : ℝ) := by
  rw [unitNormLayer_def]; dsimp only
  rw [dampedPartialSum_zero_finVecToSpikeTrain (η.support.orderEmbOfFin rfl).strictMono,
    prefixSum_mulVec_bidiagonal]

private lemma int_sign_mem_Icc (z : ℤ) : (Int.sign z : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases Int.lt_trichotomy z 0 with hz | rfl | hz
  · rw [Int.sign_eq_neg_one_of_neg hz]; norm_num
  · simp
  · rw [Int.sign_eq_one_of_pos hz]; norm_num

theorem alexiewiczNorm_zero_unitNormLayer_le_one (η : ℝ →₀ ℝ) :
    alexiewiczNorm 0 (unitNormLayer η) ≤ 1 := by
  rw [unitNormLayer_def]
  exact (alexiewiczNorm_zero_finVecToSpikeTrain_le_one_iff
    (η.support.orderEmbOfFin rfl).strictMono _).mpr ⟨_, fun i ↦ int_sign_mem_Icc _, rfl⟩

/-- For any nonzero integer-valued `η`, `alexiewiczNorm 0 (unitNormLayer η) = 1`. -/
theorem alexiewiczNorm_zero_unitNormLayer {η : ℝ →₀ ℝ} (hη : IsIntValued η) (hne : η ≠ 0) :
    alexiewiczNorm 0 (unitNormLayer η) = 1 := by
  refine le_antisymm (alexiewiczNorm_zero_unitNormLayer_le_one η) ?_
  have hsupp : η.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let e := η.support.orderEmbOfFin rfl
  let i₀ : Fin η.support.card := ⟨0, Finset.card_pos.mpr hsupp⟩
  have hfilt : η.support.filter (· ≤ e i₀) = {e i₀} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hs, hse⟩ ↦ ?_, fun h ↦ ⟨h ▸ Finset.orderEmbOfFin_mem _ rfl i₀, h.le⟩⟩
    have hmem : s ∈ (η.support : Set ℝ) := hs
    rw [← Finset.range_orderEmbOfFin η.support rfl] at hmem; obtain ⟨j, rfl⟩ := hmem
    have hj : j = i₀ := Fin.ext (Nat.le_zero.mp (e.strictMono.le_iff_le.mp hse)); rw [hj]
  obtain ⟨k, hk⟩ := hη (e i₀)
  have hk_ne : k ≠ 0 := fun hk0 ↦ (Finsupp.mem_support_iff.mp
    (Finset.orderEmbOfFin_mem η.support rfl i₀)) (by rw [hk, hk0, Int.cast_zero])
  have hval : |dampedPartialSum 0 (unitNormLayer η) (e i₀)| = 1 := by
    rw [dampedPartialSum_zero_unitNormLayer_orderEmbOfFin,
      show dampedPartialSum 0 η (e i₀) = η (e i₀) by
        rw [dampedPartialSum_zero_param, hfilt, Finset.sum_singleton], hk, Real.truncZero_intCast]
    rcases Int.lt_trichotomy k 0 with hneg | rfl | hpos_k
    · rw [Int.sign_eq_neg_one_of_neg hneg]; norm_num
    · exact (hk_ne rfl).elim
    · rw [Int.sign_eq_one_of_pos hpos_k]; norm_num
  exact hval ▸ abs_dampedPartialSum_le_alexiewiczNorm 0 (unitNormLayer η) (e i₀)

private lemma int_abs_sub_sign_le {z : ℤ} {m : ℕ} (hm : 1 ≤ m) (hz : |z| ≤ (m : ℤ)) :
    |z - Int.sign z| ≤ (m : ℤ) - 1 := by
  rcases Int.lt_trichotomy z 0 with hneg | rfl | hpos
  · rw [Int.sign_eq_neg_one_of_neg hneg, abs_of_nonpos (by omega)]; have := (abs_le.mp hz).1; omega
  · simp; omega
  · rw [Int.sign_eq_one_of_pos hpos, abs_of_nonneg (by omega)]; have := (abs_le.mp hz).2; omega

/-- Peeling `unitNormLayer η` from nonzero integer-valued `η` reduces its norm by `1`. -/
theorem alexiewiczNorm_zero_sub_unitNormLayer {η : ℝ →₀ ℝ} (hη : IsIntValued η) (hne : η ≠ 0) :
    alexiewiczNorm 0 (η - unitNormLayer η) = alexiewiczNorm 0 η - 1 := by
  obtain ⟨m, hm⟩ := alexiewiczNorm_zero_eq_natCast_of_isIntValued hη
  have hm_ne : m ≠ 0 := fun hm0 ↦ hne (alexiewiczNorm_eq_zero.mp (by rw [hm, hm0, Nat.cast_zero]))
  have hsupp_sub : (η - unitNormLayer η).support ⊆ η.support := Finsupp.support_sub.trans
    (Finset.union_subset Finset.Subset.rfl (unitNormLayer_support_subset η))
  refine le_antisymm ?_ ?_
  · rw [alexiewiczNorm_eq_sup_finset 0 hsupp_sub (Finsupp.support_nonempty_iff.mpr hne),
      Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    have ht_mem : t ∈ (η.support : Set ℝ) := ht
    rw [← Finset.range_orderEmbOfFin η.support rfl] at ht_mem; obtain ⟨i, rfl⟩ := ht_mem
    obtain ⟨z, hz⟩ := hη.dampedPartialSum_zero_eq_intCast (η.support.orderEmbOfFin rfl i)
    have hz_le : |z| ≤ (m : ℤ) := by
      have hreal : |(z : ℝ)| ≤ (m : ℝ) := by
        rw [← hz, ← hm]; exact abs_dampedPartialSum_le_alexiewiczNorm 0 η _
      exact_mod_cast hreal
    rw [dampedPartialSum_sub, dampedPartialSum_zero_unitNormLayer_orderEmbOfFin, hz,
      Real.truncZero_intCast, hm]
    simpa using (show ((|(z - Int.sign z : ℤ)| : ℤ) : ℝ) ≤ ((m : ℤ) - 1 : ℤ) from
      by exact_mod_cast int_abs_sub_sign_le (Nat.pos_of_ne_zero hm_ne) hz_le)
  · have htri : alexiewiczNorm 0 η ≤
        alexiewiczNorm 0 (η - unitNormLayer η) + alexiewiczNorm 0 (unitNormLayer η) := by
      nth_rw 1 [show η = (η - unitNormLayer η) + unitNormLayer η by abel]
      exact alexiewiczNorm_add_le 0 _ _
    rw [alexiewiczNorm_zero_unitNormLayer hη hne] at htri; linarith

/-- Constructive unit-norm decomposition of any integer-valued finite impulse distribution. -/
theorem exists_unitNorm_decomposition_of_isIntValued {η : ℝ →₀ ℝ} (hη : IsIntValued η) :
    ∃ (m : ℕ) (Δ : Fin m → (ℝ →₀ ℝ)),
      (m : ℝ) = alexiewiczNorm 0 η ∧
      (∀ r, IsIntValued (Δ r) ∧ (Δ r).support ⊆ η.support ∧ alexiewiczNorm 0 (Δ r) = 1) ∧
      η = ∑ r, Δ r := by
  obtain ⟨m, hm⟩ := alexiewiczNorm_zero_eq_natCast_of_isIntValued hη
  suffices h : ∀ (n : ℕ) (ψ : ℝ →₀ ℝ), IsIntValued ψ → alexiewiczNorm 0 ψ = n →
      ∃ Δ : Fin n → (ℝ →₀ ℝ),
        (∀ r, IsIntValued (Δ r) ∧ (Δ r).support ⊆ ψ.support ∧ alexiewiczNorm 0 (Δ r) = 1) ∧
        ψ = ∑ r, Δ r by
    obtain ⟨Δ, hΔ, heq⟩ := h m η hη hm; exact ⟨m, Δ, hm.symm, hΔ, heq⟩
  intro n; induction n with
  | zero =>
    intro ψ _ hψ; refine ⟨Fin.elim0, fun r ↦ r.elim0, ?_⟩
    simp [(alexiewiczNorm_eq_zero (α := 0)).mp (by simpa using hψ)]
  | succ n ih =>
    intro ψ hψ hψ_norm
    have hne : ψ ≠ 0 := fun h0 ↦
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (by rw [← hψ_norm, h0, alexiewiczNorm_zero])
    let ψ' := ψ - unitNormLayer ψ
    obtain ⟨Δ', hΔ', hsum'⟩ := ih ψ' (hψ.sub (unitNormLayer_isIntValued ψ))
      (by rw [alexiewiczNorm_zero_sub_unitNormLayer hψ hne, hψ_norm]; push_cast; ring)
    refine ⟨Fin.cons (unitNormLayer ψ) Δ', fun r ↦ ?_, ?_⟩
    · refine Fin.cases ⟨unitNormLayer_isIntValued ψ, unitNormLayer_support_subset ψ,
        alexiewiczNorm_zero_unitNormLayer hψ hne⟩ (fun k ↦ ⟨(hΔ' k).1, (hΔ' k).2.1.trans
          (Finsupp.support_sub.trans (Finset.union_subset Finset.Subset.rfl
            (unitNormLayer_support_subset ψ))), (hΔ' k).2.2⟩) r
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum']; dsimp [ψ']; abel

/-! ### Euclidean leaky norms -/

/-- Grid-restricted Euclidean leaky norm `(∑ t ∈ S, (dampedPartialSum α η t)^2)^(1/2)`. -/
noncomputable def l2LeakyNormOn (α : ℝ≥0∞) (S : Finset ℝ) (η : ℝ →₀ ℝ) : ℝ :=
  Real.sqrt (∑ t ∈ S, (dampedPartialSum α η t) ^ 2)

/-- Support-sum Euclidean leaky norm `(∑ t ∈ η.support, (dampedPartialSum α η t)^2)^(1/2)`. -/
noncomputable def l2LeakyNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : ℝ :=
  Real.sqrt (∑ t ∈ η.support, (dampedPartialSum α η t) ^ 2)

theorem l2LeakyNorm_def (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    l2LeakyNorm α η = Real.sqrt (∑ t ∈ η.support, (dampedPartialSum α η t) ^ 2) := by rfl

theorem l2LeakyNormOn_def (α : ℝ≥0∞) (S : Finset ℝ) (η : ℝ →₀ ℝ) :
    l2LeakyNormOn α S η = Real.sqrt (∑ t ∈ S, (dampedPartialSum α η t) ^ 2) := by rfl

@[simp, grind =] theorem l2LeakyNorm_zero (α : ℝ≥0∞) : l2LeakyNorm α 0 = 0 := by
  simp [l2LeakyNorm_def]

@[simp, grind =] theorem l2LeakyNorm_single (α : ℝ≥0∞) (t a : ℝ) :
    l2LeakyNorm α (Finsupp.single t a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [l2LeakyNorm_def, Finsupp.support_single t ha, Finset.sum_singleton,
      dampedPartialSum_single, ite_eq_left le_rfl, sub_self, dampedKernel_zero, mul_one,
      Real.sqrt_sq_eq_abs]

theorem l2LeakyNorm_nonneg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : 0 ≤ l2LeakyNorm α η := Real.sqrt_nonneg _

theorem l2LeakyNormOn_nonneg (α : ℝ≥0∞) (S : Finset ℝ) (η : ℝ →₀ ℝ) : 0 ≤ l2LeakyNormOn α S η :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem l2LeakyNorm_eq_zero {α : ℝ≥0∞} {η : ℝ →₀ ℝ} :
    l2LeakyNorm α η = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ l2LeakyNorm_zero α⟩; by_contra hne
  have hsupp : η.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let t₀ := η.support.min' hsupp; have ht₀ := η.support.min'_mem hsupp
  have hfilt : η.support.filter (· ≤ t₀) = {t₀} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hs, hst⟩ ↦ le_antisymm hst (η.support.min'_le s hs), fun hs ↦ ⟨hs ▸ ht₀, hs.le⟩⟩
  have hval : dampedPartialSum α η t₀ = η t₀ := by
    rw [dampedPartialSum_def, hfilt, Finset.sum_singleton, sub_self, dampedKernel_zero, mul_one]
  have hsum0 : ∑ t ∈ η.support, (dampedPartialSum α η t) ^ 2 = 0 := by
    rw [l2LeakyNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h; exact h
  have hterm0 : (dampedPartialSum α η t₀) ^ 2 = 0 :=
    le_antisymm (hsum0 ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) ht₀) (sq_nonneg _)
  rw [hval, sq_eq_zero_iff] at hterm0; exact (Finsupp.mem_support_iff.mp ht₀) hterm0

@[simp, grind =] theorem l2LeakyNorm_neg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    l2LeakyNorm α (-η) = l2LeakyNorm α η := by
  rw [l2LeakyNorm_def, l2LeakyNorm_def, Finsupp.support_neg]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [dampedPartialSum_neg, neg_sq]

theorem l2LeakyNorm_smul (α : ℝ≥0∞) (c : ℝ) (η : ℝ →₀ ℝ) :
    l2LeakyNorm α (c • η) = |c| * l2LeakyNorm α η := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, l2LeakyNorm_zero, abs_zero, zero_mul]
  · rw [l2LeakyNorm_def, l2LeakyNorm_def, Finsupp.support_smul_eq hc]
    have hsum : ∑ t ∈ η.support, (dampedPartialSum α (c • η) t) ^ 2 =
        c ^ 2 * ∑ t ∈ η.support, (dampedPartialSum α η t) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [dampedPartialSum_smul, mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma sqrt_sum_sq_add_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ t ∈ S, (f t + g t) ^ 2) ≤
      Real.sqrt (∑ t ∈ S, (f t) ^ 2) + Real.sqrt (∑ t ∈ S, (g t) ^ 2) := by
  have hf_nn := Finset.sum_nonneg fun t (_ : t ∈ S) ↦ sq_nonneg (f t)
  have hg_nn := Finset.sum_nonneg fun t (_ : t ∈ S) ↦ sq_nonneg (g t)
  rw [Real.sqrt_le_iff]; refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : ∑ t ∈ S, f t * g t ≤
      Real.sqrt (∑ t ∈ S, (f t) ^ 2) * Real.sqrt (∑ t ∈ S, (g t) ^ 2) := by
    rw [← Real.sqrt_mul hf_nn]; exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S f g)
  have hexp : ∑ t ∈ S, (f t + g t) ^ 2 =
      (∑ t ∈ S, (f t) ^ 2) + 2 * (∑ t ∈ S, f t * g t) + ∑ t ∈ S, (g t) ^ 2 := by
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]; linarith

theorem l2LeakyNormOn_add_le (α : ℝ≥0∞) (S : Finset ℝ) (η₁ η₂ : ℝ →₀ ℝ) :
    l2LeakyNormOn α S (η₁ + η₂) ≤ l2LeakyNormOn α S η₁ + l2LeakyNormOn α S η₂ := by
  simp_rw [l2LeakyNormOn_def, dampedPartialSum_add]; exact sqrt_sum_sq_add_le S _ _

theorem l2LeakyNorm_add_le_union (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    l2LeakyNorm α (η₁ + η₂) ≤
      l2LeakyNormOn α (η₁.support ∪ η₂.support) η₁ +
        l2LeakyNormOn α (η₁.support ∪ η₂.support) η₂ :=
  (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add
    fun _ _ _ ↦ sq_nonneg _)).trans (l2LeakyNormOn_add_le α (η₁.support ∪ η₂.support) η₁ η₂)

theorem l2LeakyNorm_top_add_le (η₁ η₂ : ℝ →₀ ℝ) :
    l2LeakyNorm ⊤ (η₁ + η₂) ≤ l2LeakyNorm ⊤ η₁ + l2LeakyNorm ⊤ η₂ := by
  have h1 : l2LeakyNormOn ⊤ (η₁.support ∪ η₂.support) η₁ = l2LeakyNorm ⊤ η₁ := by
    rw [l2LeakyNormOn_def, l2LeakyNorm_def]; congr 1
    exact (Finset.sum_subset Finset.subset_union_left fun t _ hnt ↦ by
      rw [dampedPartialSum_top_param, Finsupp.notMem_support_iff.mp hnt]; simp).symm
  have h2 : l2LeakyNormOn ⊤ (η₁.support ∪ η₂.support) η₂ = l2LeakyNorm ⊤ η₂ := by
    rw [l2LeakyNormOn_def, l2LeakyNorm_def]; congr 1
    exact (Finset.sum_subset Finset.subset_union_right fun t _ hnt ↦ by
      rw [dampedPartialSum_top_param, Finsupp.notMem_support_iff.mp hnt]; simp).symm
  exact (l2LeakyNorm_add_le_union ⊤ η₁ η₂).trans_eq (by rw [h1, h2])

theorem l2LeakyNorm_add_le_of_support_eq (α : ℝ≥0∞) {η₁ η₂ : ℝ →₀ ℝ}
    (hsupp : η₁.support = η₂.support) :
    l2LeakyNorm α (η₁ + η₂) ≤ l2LeakyNorm α η₁ + l2LeakyNorm α η₂ := by
  have hu : η₁.support ∪ η₂.support = η₁.support := by rw [hsupp, Finset.union_self]
  have h := l2LeakyNorm_add_le_union α η₁ η₂
  rwa [hu, l2LeakyNormOn_def, ← l2LeakyNorm_def, l2LeakyNormOn_def, hsupp, ← l2LeakyNorm_def] at h

theorem alexiewiczNorm_le_l2LeakyNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α η ≤ l2LeakyNorm α η := by
  rw [alexiewiczNorm_def]; split_ifs with hne
  · rw [Finset.max'_le_iff]; rintro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    rw [l2LeakyNorm_def, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) ht)
  · exact l2LeakyNorm_nonneg α η

theorem l2LeakyNorm_le_sqrt_card_mul_alexiewiczNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    l2LeakyNorm α η ≤ Real.sqrt (η.support.card : ℝ) * alexiewiczNorm α η := by
  rw [l2LeakyNorm_def]
  have hsum : ∑ t ∈ η.support, (dampedPartialSum α η t) ^ 2 ≤
      (η.support.card : ℝ) * (alexiewiczNorm α η) ^ 2 := calc
    ∑ t ∈ η.support, (dampedPartialSum α η t) ^ 2
      ≤ ∑ _t ∈ η.support, (alexiewiczNorm α η) ^ 2 := Finset.sum_le_sum fun t _ ↦ by
        rw [← sq_abs (dampedPartialSum α η t)]
        exact sq_le_sq' (by linarith [abs_nonneg (dampedPartialSum α η t),
          abs_dampedPartialSum_le_alexiewiczNorm α η t])
          (abs_dampedPartialSum_le_alexiewiczNorm α η t)
    _ = (η.support.card : ℝ) * (alexiewiczNorm α η) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ t ∈ η.support, (dampedPartialSum α η t) ^ 2)
      ≤ Real.sqrt ((η.support.card : ℝ) * (alexiewiczNorm α η) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (η.support.card : ℝ) * alexiewiczNorm α η := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (alexiewiczNorm_nonneg α η)]

theorem exists_not_l2LeakyNorm_add_le_zero :
    ∃ η₁ η₂ : ℝ →₀ ℝ, l2LeakyNorm 0 η₁ + l2LeakyNorm 0 η₂ < l2LeakyNorm 0 (η₁ + η₂) := by
  let η₁ : ℝ →₀ ℝ := Finsupp.single 0 1; let η₂ : ℝ →₀ ℝ := Finsupp.single 1 1
  refine ⟨η₁, η₂, ?_⟩
  have hsupp : (η₁ + η₂).support = {0, 1} := by
    ext x; simp only [η₁, η₂, Finsupp.mem_support_iff, add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne x 0 with rfl | hx0; · norm_num
    rcases eq_or_ne x 1 with rfl | hx1; · norm_num
    rw [ite_eq_right hx0, ite_eq_right hx1, add_zero]
    exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h.elim hx0 hx1)⟩
  have hps0 : dampedPartialSum 0 (η₁ + η₂) 0 = 1 := by rw [dampedPartialSum_add]; simp [η₁, η₂]
  have hps1 : dampedPartialSum 0 (η₁ + η₂) 1 = 2 := by
    rw [dampedPartialSum_add]; simp [η₁, η₂]; norm_num
  have hsum : l2LeakyNorm 0 (η₁ + η₂) = Real.sqrt 5 := by
    rw [l2LeakyNorm_def, hsupp, Finset.sum_pair (by norm_num), hps0, hps1]; norm_num
  rw [show l2LeakyNorm 0 η₁ = 1 by simp [η₁], show l2LeakyNorm 0 η₂ = 1 by simp [η₂], hsum]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Bilinear exponential kernel inner product. -/
noncomputable def leakyInner (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) : ℝ :=
  ∑ s ∈ η₁.support, ∑ u ∈ η₂.support, η₁ s * η₂ u * dampedKernel α |s - u|

/-- Continuous-time Euclidean leaky norm `Real.sqrt (leakyInner α η η)`. -/
noncomputable def leakyL2Norm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : ℝ := Real.sqrt (leakyInner α η η)

theorem leakyInner_def (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    leakyInner α η₁ η₂ =
      ∑ s ∈ η₁.support, ∑ u ∈ η₂.support, η₁ s * η₂ u * dampedKernel α |s - u| := by rfl

theorem leakyL2Norm_def (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    leakyL2Norm α η = Real.sqrt (leakyInner α η η) := by rfl

private lemma leakyInner_eq_sum_finset (α : ℝ≥0∞) {η₁ η₂ : ℝ →₀ ℝ} {S₁ S₂ : Finset ℝ}
    (hS₁ : η₁.support ⊆ S₁) (hS₂ : η₂.support ⊆ S₂) :
    leakyInner α η₁ η₂ = ∑ s ∈ S₁, ∑ u ∈ S₂, η₁ s * η₂ u * dampedKernel α |s - u| := by
  rw [leakyInner_def]
  calc ∑ s ∈ η₁.support, ∑ u ∈ η₂.support, η₁ s * η₂ u * dampedKernel α |s - u|
      = ∑ s ∈ η₁.support, ∑ u ∈ S₂, η₁ s * η₂ u * dampedKernel α |s - u| :=
        Finset.sum_congr rfl fun s _ ↦ sum_finsupp_eq_of_subset' η₂ hS₂
          (fun u a ↦ η₁ s * a * dampedKernel α |s - u|) (fun _ ↦ by simp)
    _ = ∑ s ∈ S₁, ∑ u ∈ S₂, η₁ s * η₂ u * dampedKernel α |s - u| :=
        sum_finsupp_eq_of_subset' η₁ hS₁
          (fun s a ↦ ∑ u ∈ S₂, a * η₂ u * dampedKernel α |s - u|) (fun _ ↦ by simp)

theorem leakyInner_symm (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) : leakyInner α η₁ η₂ = leakyInner α η₂ η₁ := by
  rw [leakyInner_def, leakyInner_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [abs_sub_comm]; ring

theorem leakyInner_add_left (α : ℝ≥0∞) (η₁ η₂ η₃ : ℝ →₀ ℝ) :
    leakyInner α (η₁ + η₂) η₃ = leakyInner α η₁ η₃ + leakyInner α η₂ η₃ := by
  rw [leakyInner_eq_sum_finset α Finsupp.support_add Finset.Subset.rfl,
    leakyInner_eq_sum_finset α Finset.subset_union_left Finset.Subset.rfl,
    leakyInner_eq_sum_finset α Finset.subset_union_right Finset.Subset.rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [add_apply]; ring

theorem leakyInner_smul_left (α : ℝ≥0∞) (c : ℝ) (η₁ η₂ : ℝ →₀ ℝ) :
    leakyInner α (c • η₁) η₂ = c * leakyInner α η₁ η₂ := by
  rw [leakyInner_eq_sum_finset α Finsupp.support_smul Finset.Subset.rfl, leakyInner_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_apply, smul_eq_mul]; ring

theorem leakyInner_zero_param (η₁ η₂ : ℝ →₀ ℝ) :
    leakyInner 0 η₁ η₂ = (∑ s ∈ η₁.support, η₁ s) * (∑ u ∈ η₂.support, η₂ u) := by
  rw [leakyInner_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [dampedKernel_zero_param, mul_one]

theorem leakyInner_top_param (η₁ η₂ : ℝ →₀ ℝ) :
    leakyInner ⊤ η₁ η₂ = ∑ s ∈ η₁.support, η₁ s * η₂ s := by
  rw [leakyInner_eq_sum_finset ⊤ (S₁ := η₁.support) (S₂ := η₁.support ∪ η₂.support)
    Finset.Subset.rfl Finset.subset_union_right]
  refine Finset.sum_congr rfl fun s hs ↦ (Finset.sum_eq_single s ?_ ?_).trans ?_
  · intro u _ hus
    rw [dampedKernel_top, ite_eq_right (abs_ne_zero.mpr (sub_ne_zero.mpr hus.symm)), mul_zero]
  · exact fun hns ↦ (hns (Finset.mem_union_left _ hs)).elim
  · simp [dampedKernel_zero]

private lemma integral_exp_pair_kernel {a : ℝ} (ha : 0 < a) (s u : ℝ) :
    Integrable (fun t : ℝ ↦ (if s ≤ t then Real.exp (-(a * (t - s))) else 0) *
        (if u ≤ t then Real.exp (-(a * (t - u))) else 0)) ∧
      (2 * a) * ∫ t : ℝ, (if s ≤ t then Real.exp (-(a * (t - s))) else 0) *
          (if u ≤ t then Real.exp (-(a * (t - u))) else 0) = Real.exp (-(a * |s - u|)) := by
  let m := max s u; have h2a : 0 < 2 * a := by positivity
  have hmsu : 2 * m - |s - u| = s + u := by
    rcases le_total s u with h | h
    · rw [show m = u from max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [show m = s from max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hpoint : (fun t : ℝ ↦ (if s ≤ t then Real.exp (-(a * (t - s))) else 0) *
        (if u ≤ t then Real.exp (-(a * (t - u))) else 0)) =
      (Ici m).indicator (fun t ↦ Real.exp (a * (s + u)) * Real.exp (-(2 * a * t))) := by
    ext t; by_cases ht : m ≤ t
    · rw [ite_eq_left ((le_max_left s u).trans ht), ite_eq_left ((le_max_right s u).trans ht),
        Set.indicator_of_mem ht, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    · rw [Set.indicator_of_notMem ht]
      have hnot : ¬s ≤ t ∨ ¬u ≤ t := by by_contra h; push Not at h; exact ht (max_le h.1 h.2)
      rcases hnot with h1 | h2
      · rw [ite_eq_right h1, zero_mul]
      · rw [ite_eq_right h2, mul_zero]
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (a * (s + u)) * Real.exp (-(2 * a * t)))
      (Ioi m) := Integrable.const_mul ((integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x)) m h2a).mpr (integrableOn_exp_neg_Ioi (2 * a * m))) _
  rw [hpoint]; refine ⟨(integrable_indicator_iff measurableSet_Ici).mpr
    (hint_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm), ?_⟩
  rw [integral_indicator measurableSet_Ici, ← setIntegral_congr_set Ioi_ae_eq_Ici,
    integral_const_mul, integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) m h2a,
    integral_exp_neg_Ioi (2 * a * m), smul_eq_mul]
  have hexp : Real.exp (a * (s + u)) * Real.exp (-(2 * a * m)) = Real.exp (-(a * |s - u|)) := by
    rw [← Real.exp_add]; congr 1; linear_combination -a * hmsu
  calc (2 * a) * (Real.exp (a * (s + u)) * ((2 * a)⁻¹ * Real.exp (-(2 * a * m))))
      = ((2 * a) * (2 * a)⁻¹) * (Real.exp (a * (s + u)) * Real.exp (-(2 * a * m))) := by ring
    _ = Real.exp (-(a * |s - u|)) := by rw [mul_inv_cancel₀ h2a.ne', one_mul, hexp]

theorem two_mul_toReal_mul_integral_dampedPartialSum_eq_leakyInner {α : ℝ≥0∞}
    (hα0 : α ≠ 0) (hα_top : α ≠ ⊤) (η₁ η₂ : ℝ →₀ ℝ) :
    2 * α.toReal * ∫ t : ℝ, dampedPartialSum α η₁ t * dampedPartialSum α η₂ t =
      leakyInner α η₁ η₂ := by
  have ha : 0 < α.toReal := ENNReal.toReal_pos hα0 hα_top
  have hexpand : ∀ t : ℝ, dampedPartialSum α η₁ t * dampedPartialSum α η₂ t =
      ∑ s ∈ η₁.support, ∑ u ∈ η₂.support, (η₁ s * η₂ u) •
        ((if s ≤ t then Real.exp (-(α.toReal * (t - s))) else 0) *
         (if u ≤ t then Real.exp (-(α.toReal * (t - u))) else 0)) := fun t ↦ by
    have hps : ∀ η : ℝ →₀ ℝ, dampedPartialSum α η t =
        ∑ s ∈ η.support, η s * (if s ≤ t then Real.exp (-(α.toReal * (t - s))) else 0) := fun η ↦ by
      rw [dampedPartialSum_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [dampedKernel_of_ne_top hα_top]; split_ifs <;> simp
    rw [hps η₁, hps η₂, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_eq_mul]; ring
  simp_rw [hexpand]
  have hint_u : ∀ s u, Integrable (fun t : ℝ ↦ (η₁ s * η₂ u) •
      ((if s ≤ t then Real.exp (-(α.toReal * (t - s))) else 0) *
       (if u ≤ t then Real.exp (-(α.toReal * (t - u))) else 0))) := fun s u ↦
    (integral_exp_pair_kernel ha s u).1.smul (η₁ s * η₂ u)
  rw [integral_finsetSum _ (fun s _ ↦ integrable_finsetSum_real _ _ fun u _ ↦ hint_u s u),
    Finset.mul_sum, leakyInner_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum η₂.support (fun u _ ↦ hint_u s u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_smul, smul_eq_mul, dampedKernel_of_ne_top hα_top]
  calc 2 * α.toReal * (η₁ s * η₂ u * ∫ t : ℝ, _)
      = η₁ s * η₂ u * (2 * α.toReal * ∫ t : ℝ, _) := by ring
    _ = η₁ s * η₂ u * Real.exp (-(α.toReal * |s - u|)) := by
        rw [(integral_exp_pair_kernel ha s u).2]

theorem leakyInner_self_nonneg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : 0 ≤ leakyInner α η η := by
  by_cases hα0 : α = 0
  · subst hα0; rw [leakyInner_zero_param]; exact mul_self_nonneg _
  · by_cases hα_top : α = ⊤
    · subst hα_top; rw [leakyInner_top_param]; exact Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _
    · rw [← two_mul_toReal_mul_integral_dampedPartialSum_eq_leakyInner hα0 hα_top η η]
      exact mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ mul_self_nonneg _)

theorem leakyInner_sq_le (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    (leakyInner α η₁ η₂) ^ 2 ≤ leakyInner α η₁ η₁ * leakyInner α η₂ η₂ := by
  let a := leakyInner α η₁ η₁; let b := leakyInner α η₂ η₂; let c := leakyInner α η₁ η₂
  have hb : 0 ≤ b := leakyInner_self_nonneg α η₂
  have hQ : ∀ r : ℝ, 0 ≤ a + 2 * r * c + r ^ 2 * b := fun r ↦ by
    have h := leakyInner_self_nonneg α (η₁ + r • η₂)
    simp only [leakyInner_add_left, leakyInner_smul_left] at h
    rw [leakyInner_symm α η₁ (η₁ + r • η₂), leakyInner_symm α η₂ (η₁ + r • η₂)] at h
    simp only [leakyInner_add_left, leakyInner_smul_left] at h
    rw [leakyInner_symm α η₂ η₁] at h; dsimp only [a, b, c]; linarith
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · have hc0 : c = 0 := by
      by_contra hc_ne
      have hneg := hQ (-(a + 1) / (2 * c)); rw [← hb0, mul_zero, add_zero] at hneg
      have hsimp : a + 2 * (-(a + 1) / (2 * c)) * c = -1 := by field_simp [hc_ne]; ring
      linarith
    change c ^ 2 ≤ a * b; rw [hc0, zero_pow two_ne_zero]
    exact mul_nonneg (leakyInner_self_nonneg α η₁) hb
  · have h := hQ (-c / b)
    have hsimp : a + 2 * (-c / b) * c + (-c / b) ^ 2 * b = a - c ^ 2 / b := by
      field_simp [hb_pos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hb_pos] at h; exact h

theorem leakyL2Norm_nonneg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : 0 ≤ leakyL2Norm α η := Real.sqrt_nonneg _

theorem leakyL2Norm_add_le (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    leakyL2Norm α (η₁ + η₂) ≤ leakyL2Norm α η₁ + leakyL2Norm α η₂ := by
  rw [leakyL2Norm_def, leakyL2Norm_def, leakyL2Norm_def, Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have ha := leakyInner_self_nonneg α η₁; have hb := leakyInner_self_nonneg α η₂
  have hexp : leakyInner α (η₁ + η₂) (η₁ + η₂) =
      leakyInner α η₁ η₁ + 2 * leakyInner α η₁ η₂ + leakyInner α η₂ η₂ := by
    rw [leakyInner_add_left, leakyInner_symm α η₁ (η₁ + η₂), leakyInner_symm α η₂ (η₁ + η₂),
      leakyInner_add_left, leakyInner_add_left, leakyInner_symm α η₂ η₁]; ring
  have hcs : leakyInner α η₁ η₂ ≤
      Real.sqrt (leakyInner α η₁ η₁) * Real.sqrt (leakyInner α η₂ η₂) := by
    rw [← Real.sqrt_mul ha]; exact Real.le_sqrt_of_sq_le (leakyInner_sq_le α η₁ η₂)
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith

theorem leakyL2Norm_top_eq_l2LeakyNorm (η : ℝ →₀ ℝ) : leakyL2Norm ⊤ η = l2LeakyNorm ⊤ η := by
  rw [leakyL2Norm_def, l2LeakyNorm_def, leakyInner_top_param]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [dampedPartialSum_top_param, sq]


end PaperLib.MeasureTheory
