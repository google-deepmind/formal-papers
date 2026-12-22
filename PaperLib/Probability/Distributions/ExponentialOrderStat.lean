module

public import PaperLib.Data.Fin.DescendingSort
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Fin.PartialSums
import TauCeti.MeasureTheory.Measure.Lebesgue.PartialSums
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Rényi Representation for Exponential Order Statistics and Weighted Exponential Sums

This module develops Rényi's finite-$n$ spacing representation for order statistics of independent
identically distributed exponential random variables, together with exact moments, Laplace
transforms, and Chebyshev concentration bounds for linear combinations of independent exponential
variables and descending exponential order statistics:

1. **Rényi linear coordinate transformations**:
   `ProbabilityTheory.renyiAscendingEquiv`, `ProbabilityTheory.renyiDescending`, and
   `ProbabilityTheory.renyiDescendingEquiv` on $\mathrm{Fin}\,n \to \mathbb{R}$, with explicit
   inverse formulas, determinant evaluations equal to $(n!)^{-1}$, sum preservation, and
   measurability.
2. **Joint Rényi law for exponential order statistics**:
   `ProbabilityTheory.map_orderStatistics_pi_expMeasure` for ascending order statistics via Jacobian
   change of variables from product exponential density on $\mathbb{R}_{> 0}^n$ to the strictly
   increasing positive chamber, `ProbabilityTheory.map_descendingSort_pi_expMeasure` for
   `Tuple.descendingSort`, and `ProbabilityTheory.hasLaw_descendingSort_iid_expMeasure` for i.i.d.
   exponential families.
3. **Weighted-sum algebra, moments, Laplace transform, and Chebyshev bounds**:
   Abel summation identity `ProbabilityTheory.sum_mul_renyiDescending`, $L^2$ regularity, mean,
   variance, Laplace transform, and Chebyshev concentration for weighted sums
   $\sum_k a_k x_k$ under `Measure.pi (fun _ : Fin n ↦ expMeasure r)` and for linear combinations
   of descending exponential order statistics.
4. **Non-vacuity and sharpness witnesses**:
   exact law $\mathrm{Exp}(2)$ of the minimum and mean $3/2$ of the maximum of two i.i.d.
   unit-rate exponentials, negative-rate sharpness for the linear-combination mean formula, and
   boundary sharpness of the Laplace integrability threshold.

## Main declarations

- `ProbabilityTheory.renyiAscendingEquiv`, `ProbabilityTheory.renyiAscendingEquiv_def`,
  `ProbabilityTheory.renyiAscendingEquiv_apply`,
  `ProbabilityTheory.renyiAscendingEquiv_symm_apply`, `ProbabilityTheory.det_renyiAscendingEquiv`,
  `ProbabilityTheory.sum_renyiAscendingEquiv`.
- `ProbabilityTheory.renyiDescending`, `ProbabilityTheory.renyiDescending_def`,
  `ProbabilityTheory.renyiDescending_apply`, `ProbabilityTheory.renyiDescendingEquiv`,
  `ProbabilityTheory.renyiDescendingEquiv_apply`,
  `ProbabilityTheory.renyiDescendingEquiv_symm_apply`,
  `ProbabilityTheory.measurable_renyiDescending`, `ProbabilityTheory.det_renyiDescending`,
  `ProbabilityTheory.det_renyiDescendingEquiv`, `ProbabilityTheory.coe_det_renyiDescendingEquiv`,
  `ProbabilityTheory.sum_renyiDescending`.
- `ProbabilityTheory.map_orderStatistics_pi_expMeasure`,
  `ProbabilityTheory.map_descendingSort_pi_expMeasure`,
  `ProbabilityTheory.hasLaw_descendingSort_iid_expMeasure`.
- `ProbabilityTheory.sum_mul_renyiDescending`,
  `ProbabilityTheory.memLp_linearComb_pi_expMeasure`,
  `ProbabilityTheory.integral_linearComb_pi_expMeasure`,
  `ProbabilityTheory.variance_linearComb_pi_expMeasure`,
  `ProbabilityTheory.integral_renyiDescending_pi_expMeasure`,
  `ProbabilityTheory.variance_renyiDescending_pi_expMeasure`,
  `ProbabilityTheory.integrable_exp_neg_mul_linearComb_pi_expMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_linearComb_pi_expMeasure`,
  `ProbabilityTheory.measureReal_abs_sub_linearComb_ge_le`,
  `ProbabilityTheory.map_linearComb_descendingSort_pi_expMeasure`,
  `ProbabilityTheory.integral_linearComb_descendingSort_pi_expMeasure`,
  `ProbabilityTheory.variance_linearComb_descendingSort_pi_expMeasure`,
  `ProbabilityTheory.measureReal_abs_sub_linearComb_descendingSort_ge_le`.
- `ProbabilityTheory.map_descendingSort_fin_two_last_expMeasure_one`,
  `ProbabilityTheory.integral_descendingSort_fin_two_zero_expMeasure_one`,
  `ProbabilityTheory.integral_linearComb_pi_expMeasure_neg_sharpness`,
  `ProbabilityTheory.not_integrable_exp_neg_mul_linearComb_pi_expMeasure_boundary`.

## References

* Andrea Baiocchi, Asmad Razzaque, *Asymptotic analysis of sum-rate under SIC*, arXiv:2405.12937
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Rényi Linear Coordinate Transformations -/

section RenyiMaps

private def renyiScaleEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun w i := w i / ((n : ℝ) - i)
  map_add' w₁ w₂ := by
    ext i
    simp [add_div]
  map_smul' c w := by
    ext i
    simp [mul_div_assoc]
  invFun z i := ((n : ℝ) - i) * z i
  left_inv w := by
    ext i
    have hne : (n : ℝ) - i ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr i.isLt).ne'
    exact mul_div_cancel₀ (w i) hne
  right_inv z := by
    ext i
    have hne : (n : ℝ) - i ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr i.isLt).ne'
    exact mul_div_cancel_left₀ (z i) hne

private def renyiRevEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x k := x k.rev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x k := x k.rev
  left_inv x := by
    ext k
    simp
  right_inv x := by
    ext k
    simp

private lemma prod_nat_add_one_fin (n : ℕ) :
    ∏ i : Fin n, ((i : ℝ) + 1) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    rw [ih]
    ring

private lemma sum_Ici_castSucc_sub_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ j ∈ Finset.Ici k, (f j.castSucc - f j.succ) = f k.castSucc - f (Fin.last n) := by
  have hrev :
      ∑ j ∈ Finset.Ici k, (f j.castSucc - f j.succ) =
        ∑ j ∈ Finset.Iic k.rev, ((f ∘ Fin.rev) j.succ - (f ∘ Fin.rev) j.castSucc) := by
    refine Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_ (fun _ _ ↦ Fin.rev_rev _)
      (fun _ _ ↦ Fin.rev_rev _) ?_
    · intro j hj
      rw [Finset.mem_Ici] at hj
      rw [Finset.mem_Iic]
      simpa only [Fin.rev_rev] using Fin.rev_anti hj
    · intro j hj
      rw [Finset.mem_Iic] at hj
      rw [Finset.mem_Ici]
      simpa only [Fin.rev_rev] using Fin.rev_anti hj
    · intro j _
      have h1 : j.rev.succ = j.castSucc.rev := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]
        omega)
      have h2 : j.rev.castSucc = j.succ.rev := Fin.ext (by
        simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]
        omega)
      simp [Function.comp_apply, h1, h2]
  rw [hrev, Fin.sum_Iic_sub k.rev (f ∘ Fin.rev)]
  have hk : k.rev.succ.rev = k.castSucc := Fin.ext (by
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
    omega)
  simp only [Function.comp_apply, hk, Fin.rev_zero]

/-- The ascending Rényi linear equivalence on $\mathrm{Fin}\,n \to \mathbb{R}$, mapping
normalized spacings $w$ to $(i \mapsto \sum_{l \le i} w_l / (n - l))$. -/
def renyiAscendingEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  (renyiScaleEquiv n).trans (TauCeti.partialSumsLinearEquiv ℝ n)

/-- Pointwise evaluation of `ProbabilityTheory.renyiAscendingEquiv`. -/
@[simp, grind =]
theorem renyiAscendingEquiv_apply (n : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    renyiAscendingEquiv n w i = ∑ l ∈ Finset.Iic i, w l / ((n : ℝ) - l) := by
  rw [renyiAscendingEquiv, LinearEquiv.trans_apply, TauCeti.partialSumsLinearEquiv_apply]
  have hs : ({j : Fin n | j.val < i.succ.val} : Finset (Fin n)) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.val_succ,
      Nat.lt_succ_iff]
    rw [Fin.le_def]
  simp only [Fin.partialSum, List.sum_take_ofFn, hs]
  rfl

/-- Functional unfolding of `ProbabilityTheory.renyiAscendingEquiv`. -/
theorem renyiAscendingEquiv_def (n : ℕ) :
    ⇑(renyiAscendingEquiv n) =
      fun (w : Fin n → ℝ) (i : Fin n) ↦ ∑ l ∈ Finset.Iic i, w l / ((n : ℝ) - l) := by
  funext w i
  exact renyiAscendingEquiv_apply n w i

/-- Pointwise evaluation of the inverse of `ProbabilityTheory.renyiAscendingEquiv`. -/
@[simp, grind =]
theorem renyiAscendingEquiv_symm_apply (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    (renyiAscendingEquiv n).symm y i =
      ((n : ℝ) - i) *
        ((Fin.cons 0 y : Fin (n + 1) → ℝ) i.succ -
          (Fin.cons 0 y : Fin (n + 1) → ℝ) i.castSucc) := by
  rw [renyiAscendingEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  change ((n : ℝ) - i) * ((TauCeti.partialSumsLinearEquiv ℝ n).symm y i) = _
  rw [TauCeti.partialSumsLinearEquiv_symm_apply]

/-- The determinant of `ProbabilityTheory.renyiAscendingEquiv n` equals $(n!)^{-1}$. -/
theorem det_renyiAscendingEquiv (n : ℕ) :
    LinearMap.det (renyiAscendingEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      (n.factorial : ℝ)⁻¹ := by
  have hcomp :
      (renyiAscendingEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        (TauCeti.partialSumsLinearEquiv ℝ n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
          (renyiScaleEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    rw [renyiAscendingEquiv, LinearEquiv.coe_trans]
  rw [hcomp, LinearMap.det_comp, TauCeti.partialSumsLinearEquiv_toLinearMap,
    TauCeti.det_partialSumsLinearMap, one_mul, ← LinearMap.det_toMatrix']
  have hmat :
      LinearMap.toMatrix' (renyiScaleEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        Matrix.diagonal fun i : Fin n ↦ ((n : ℝ) - i)⁻¹ := by
    ext i j
    simp only [LinearMap.toMatrix'_apply, renyiScaleEquiv, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [div_eq_mul_inv]
    · simp [hij]
  rw [hmat, Matrix.det_diagonal, Finset.prod_inv_distrib]
  congr 1
  have hrev :
      ∏ i : Fin n, ((n : ℝ) - (i : ℕ)) = ∏ i : Fin n, ((n : ℝ) - (i.rev : ℕ)) :=
    (Fin.revPerm.prod_comp Finset.univ (fun i : Fin n ↦ (n : ℝ) - (i : ℕ))
      (fun _ _ ↦ by simp)).symm
  rw [hrev]
  have hcast : ∀ i : Fin n, (n : ℝ) - (i.rev : ℕ) = (i : ℝ) + 1 := fun i ↦ by
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    have hnat : ((n - (i.rev : ℕ) : ℕ) : ℝ) = ((i : ℕ) + 1 : ℕ) := by
      congr 1
      simp only [Fin.val_rev]
      omega
    rw [Nat.cast_sub (by simp only [Fin.val_rev]; omega)] at hnat
    simp only [Nat.cast_add, Nat.cast_one] at hnat
    exact hnat
  simp_rw [hcast]
  exact prod_nat_add_one_fin n

/-- `ProbabilityTheory.renyiAscendingEquiv` preserves the coordinate sum. -/
theorem sum_renyiAscendingEquiv (n : ℕ) (w : Fin n → ℝ) :
    (∑ i, renyiAscendingEquiv n w i) = ∑ i, w i := by
  simp_rw [renyiAscendingEquiv_apply]
  have hfilter :
      ∑ i : Fin n, ∑ l ∈ Finset.Iic i, w l / ((n : ℝ) - l) =
        ∑ i : Fin n, ∑ l : Fin n, if l ≤ i then w l / ((n : ℝ) - l) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext l
    simp
  rw [hfilter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ l ≤ i)).card = n - (l : ℕ) := by
    have hbij : Finset.univ.filter (fun i : Fin n ↦ l ≤ i) = Finset.Ici l := by
      ext i; simp
    rw [hbij]
    have hdisj : Disjoint (Finset.Iio l) (Finset.Ici l) :=
      Finset.disjoint_left.mpr fun _ ha hb ↦
        not_lt.mpr (Finset.mem_Ici.mp hb) (Finset.mem_Iio.mp ha)
    have hpart : (Finset.Iio l).card + (Finset.Ici l).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : Finset.Iio l ∪ Finset.Ici l = Finset.univ := by
        ext i; simp [lt_or_ge]
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hl : (Finset.Iio l).card = (l : ℕ) := by
      have heq : Finset.Iio l =
          Finset.univ.map ⟨Fin.castLE l.isLt.le, Fin.castLE_injective _⟩ := by
        ext i
        simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hi
          exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩
          exact j.isLt
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hsub : ((n - (l : ℕ) : ℕ) : ℝ) = (n : ℝ) - (l : ℕ) := Nat.cast_sub l.isLt.le
  have hne : (n : ℝ) - (l : ℕ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr l.isLt).ne'
  rw [hsub, mul_div_cancel₀ _ hne]

/-- The descending Rényi linear map on $\mathrm{Fin}\,n \to \mathbb{R}$, sending normalized
spacings $x$ to $(k \mapsto \sum_{j \ge k} x_j / (j + 1))$. -/
@[expose] def renyiDescending (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := fun (x : Fin n → ℝ) (k : Fin n) ↦ ∑ j ∈ Finset.Ici k, x j / ((j : ℝ) + 1)
  map_add' x y := by
    ext k
    simp [add_div, Finset.sum_add_distrib]
  map_smul' c x := by
    ext k
    simp [mul_div_assoc, Finset.mul_sum]

/-- Functional unfolding of `ProbabilityTheory.renyiDescending`. -/
theorem renyiDescending_def (n : ℕ) :
    ⇑(renyiDescending n) =
      fun (x : Fin n → ℝ) (k : Fin n) ↦ ∑ j ∈ Finset.Ici k, x j / ((j : ℝ) + 1) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.renyiDescending`. -/
@[simp, grind =]
theorem renyiDescending_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    renyiDescending n x k = ∑ j ∈ Finset.Ici k, x j / ((j : ℝ) + 1) :=
  rfl

/-- The descending Rényi linear equivalence on $\mathrm{Fin}\,n \to \mathbb{R}$, extending
`ProbabilityTheory.renyiDescending` with explicit normalized-spacing inverse
$y \mapsto (k \mapsto (k + 1) (\mathrm{snoc}(y, 0)_k - \mathrm{snoc}(y, 0)_{k+1}))$. -/
@[expose] def renyiDescendingEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toLinearMap := renyiDescending n
  invFun := fun (y : Fin n → ℝ) (k : Fin n) ↦
    ((k : ℝ) + 1) *
      ((Fin.snoc y 0 : Fin (n + 1) → ℝ) k.castSucc - (Fin.snoc y 0 : Fin (n + 1) → ℝ) k.succ)
  left_inv x := by
    ext k
    simp only [LinearMap.toFun_eq_coe]
    have hsnoc (i : Fin (n + 1)) :
        (Fin.snoc (fun m : Fin n ↦ ∑ j ∈ Finset.Ici m, x j / ((j : ℝ) + 1)) 0 :
            Fin (n + 1) → ℝ) i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)),
            x j / ((j : ℝ) + 1) := by
      induction i using Fin.lastCases with
      | cast m =>
        rw [Fin.snoc_castSucc]
        congr 1
        ext j
        simp only [Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact Fin.le_def
      | last =>
        rw [Fin.snoc_last]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter, Fin.val_last] at hj
        omega
    change ((k : ℝ) + 1) *
        ((Fin.snoc (fun m ↦ ∑ j ∈ Finset.Ici m, x j / ((j : ℝ) + 1)) 0 :
          Fin (n + 1) → ℝ) k.castSucc -
          (Fin.snoc (fun m ↦ ∑ j ∈ Finset.Ici m, x j / ((j : ℝ) + 1)) 0 :
            Fin (n + 1) → ℝ) k.succ) = x k
    rw [hsnoc k.castSucc, hsnoc k.succ]
    have hsplit :
        Finset.univ.filter (fun j : Fin n ↦ (k.castSucc : ℕ) ≤ (j : ℕ)) =
          insert k (Finset.univ.filter (fun j : Fin n ↦ (k.succ : ℕ) ≤ (j : ℕ))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_castSucc,
        Fin.val_succ, Fin.ext_iff]
      omega
    have hk_not : k ∉ Finset.univ.filter (fun j : Fin n ↦ (k.succ : ℕ) ≤ (j : ℕ)) := by
      simp
    rw [hsplit, Finset.sum_insert hk_not, add_sub_cancel_right]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    exact mul_div_cancel₀ (x k) hne
  right_inv y := by
    ext k
    simp only [LinearMap.toFun_eq_coe, renyiDescending_apply]
    have hterm (j : Fin n) :
        ((j : ℝ) + 1) *
            ((Fin.snoc y 0 : Fin (n + 1) → ℝ) j.castSucc -
              (Fin.snoc y 0 : Fin (n + 1) → ℝ) j.succ) /
            ((j : ℝ) + 1) =
          (Fin.snoc y 0 : Fin (n + 1) → ℝ) j.castSucc -
            (Fin.snoc y 0 : Fin (n + 1) → ℝ) j.succ :=
      mul_div_cancel_left₀ _ (by positivity)
    simp_rw [hterm]
    rw [sum_Ici_castSucc_sub_succ (Fin.snoc y 0) k, Fin.snoc_castSucc, Fin.snoc_last, sub_zero]

/-- Coercion of `ProbabilityTheory.renyiDescendingEquiv n` to a linear map equals
`ProbabilityTheory.renyiDescending n`. -/
@[simp]
theorem renyiDescendingEquiv_toLinearMap (n : ℕ) :
    (renyiDescendingEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = renyiDescending n :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.renyiDescendingEquiv`. -/
@[simp, grind =]
theorem renyiDescendingEquiv_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    renyiDescendingEquiv n x k = ∑ j ∈ Finset.Ici k, x j / ((j : ℝ) + 1) :=
  rfl

/-- Pointwise evaluation of the inverse of `ProbabilityTheory.renyiDescendingEquiv`. -/
@[simp, grind =]
theorem renyiDescendingEquiv_symm_apply (n : ℕ) (y : Fin n → ℝ) (k : Fin n) :
    (renyiDescendingEquiv n).symm y k =
      ((k : ℝ) + 1) *
        ((Fin.snoc y 0 : Fin (n + 1) → ℝ) k.castSucc - (Fin.snoc y 0 : Fin (n + 1) → ℝ) k.succ) :=
  rfl

/-- `ProbabilityTheory.renyiDescending n` is Borel measurable on
$\mathrm{Fin}\,n \to \mathbb{R}$. -/
@[fun_prop]
theorem measurable_renyiDescending (n : ℕ) : Measurable (renyiDescending n) :=
  measurable_pi_iff.mpr fun k ↦
    Finset.measurable_sum (Finset.Ici k) fun j _ ↦ (measurable_pi_apply j).div_const _

private lemma renyiDescending_eq_conj (n : ℕ) :
    renyiDescending n =
      (renyiRevEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        ((renyiAscendingEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
          (renyiRevEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  simp only [renyiDescending_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply]
  change _ = renyiAscendingEquiv n (renyiRevEquiv n x) k.rev
  rw [renyiAscendingEquiv_apply]
  refine Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_ (fun _ _ ↦ Fin.rev_rev _)
    (fun _ _ ↦ Fin.rev_rev _) ?_
  · intro j hj
    rw [Finset.mem_Ici] at hj
    rw [Finset.mem_Iic]
    simpa only [Fin.rev_rev] using Fin.rev_anti hj
  · intro l hl
    rw [Finset.mem_Iic] at hl
    rw [Finset.mem_Ici]
    simpa only [Fin.rev_rev] using Fin.rev_anti hl
  · intro j _
    change x j / ((j : ℝ) + 1) = x j.rev.rev / ((n : ℝ) - (j.rev : ℕ))
    rw [Fin.rev_rev]
    congr 1
    have hnat : ((n - (j.rev : ℕ) : ℕ) : ℝ) = ((j : ℕ) + 1 : ℕ) := by
      congr 1
      simp only [Fin.val_rev]
      omega
    rw [Nat.cast_sub (by simp only [Fin.val_rev]; omega)] at hnat
    simp only [Nat.cast_add, Nat.cast_one] at hnat
    exact hnat.symm

/-- The determinant of `ProbabilityTheory.renyiDescending n` equals $(n!)^{-1}$. -/
theorem det_renyiDescending (n : ℕ) :
    LinearMap.det (renyiDescending n) = (n.factorial : ℝ)⁻¹ := by
  have hrev_symm : (renyiRevEquiv n).symm = renyiRevEquiv n := rfl
  rw [renyiDescending_eq_conj, ← hrev_symm]
  exact (LinearMap.det_conj (renyiAscendingEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (renyiRevEquiv n)).trans (det_renyiAscendingEquiv n)

/-- The coerced determinant of `ProbabilityTheory.renyiDescendingEquiv n` in $\mathbb{R}$ equals
$(n!)^{-1}$. -/
theorem coe_det_renyiDescendingEquiv (n : ℕ) :
    (LinearEquiv.det (renyiDescendingEquiv n) : ℝ) = (n.factorial : ℝ)⁻¹ := by
  rw [LinearEquiv.coe_det, renyiDescendingEquiv_toLinearMap, det_renyiDescending]

/-- The determinant of `ProbabilityTheory.renyiDescendingEquiv n` in $\mathbb{R}^\times$ equals the
unit $(n!)^{-1}$. -/
theorem det_renyiDescendingEquiv (n : ℕ) :
    LinearEquiv.det (renyiDescendingEquiv n) =
      Units.mk0 (n.factorial : ℝ)⁻¹
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) :=
  Units.val_injective (coe_det_renyiDescendingEquiv n)

/-- `ProbabilityTheory.renyiDescending n` preserves the coordinate sum. -/
theorem sum_renyiDescending {n : ℕ} (x : Fin n → ℝ) :
    (∑ k, renyiDescending n x k) = ∑ k, x k := by
  have hconj : ∀ k, renyiDescending n x k =
      renyiAscendingEquiv n (renyiRevEquiv n x) k.rev := fun k ↦ by
    have h := LinearMap.congr_fun (renyiDescending_eq_conj n) x
    exact congrFun h k
  simp_rw [hconj]
  have hrev1 : (∑ k : Fin n, renyiAscendingEquiv n (renyiRevEquiv n x) k.rev) =
      ∑ k : Fin n, renyiAscendingEquiv n (renyiRevEquiv n x) k :=
    Fin.revPerm.sum_comp Finset.univ
      (fun k ↦ renyiAscendingEquiv n (renyiRevEquiv n x) k) (fun _ _ ↦ by simp)
  have hrev2 : (∑ k : Fin n, renyiRevEquiv n x k) = ∑ k : Fin n, x k :=
    Fin.revPerm.sum_comp Finset.univ x (fun _ _ ↦ by simp)
  rw [hrev1, sum_renyiAscendingEquiv]
  exact hrev2

end RenyiMaps

/-! ### 2. Joint Rényi Law for Exponential Order Statistics -/

section JointLaw

private lemma measurable_descendingSort (n : ℕ) :
    Measurable (Tuple.descendingSort : (Fin n → ℝ) → (Fin n → ℝ)) := by
  have hfun : (Tuple.descendingSort : (Fin n → ℝ) → (Fin n → ℝ)) =
      fun x k ↦ TauCeti.orderStatistic k.rev x := by
    funext x k
    exact Tuple.descendingSort_apply_eq_orderStatistic_rev x k
  rw [hfun]
  exact measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k.rev

private lemma measurable_linearComb_descendingSort (n : ℕ) (c : Fin n → ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ ∑ k, c k * Tuple.descendingSort x k) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply k).comp (measurable_descendingSort n))

private lemma forall_pos_iff_strictMono_renyiAscendingEquiv (n : ℕ) (w : Fin n → ℝ) :
    (∀ i, 0 < w i) ↔
      StrictMono (renyiAscendingEquiv n w) ∧ ∀ i, 0 < renyiAscendingEquiv n w i := by
  constructor
  · intro hw
    refine ⟨fun a b hab ↦ ?_, fun i ↦ ?_⟩
    · simp only [renyiAscendingEquiv_apply]
      rw [← Finset.sum_sdiff (Finset.Iic_subset_Iic.mpr hab.le)]
      refine lt_add_of_pos_left _ (Finset.sum_pos (fun l _ ↦ ?_) ?_)
      · exact div_pos (hw l) (sub_pos.mpr (Nat.cast_lt.mpr l.isLt))
      · exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl,
          by simpa only [Finset.mem_Iic, not_le] using hab⟩⟩
    · rw [renyiAscendingEquiv_apply]
      exact Finset.sum_pos (fun l _ ↦ div_pos (hw l) (sub_pos.mpr (Nat.cast_lt.mpr l.isLt)))
        ⟨i, Finset.mem_Iic.mpr le_rfl⟩
  · rintro ⟨hmono, hy⟩ i
    rw [← LinearEquiv.symm_apply_apply (renyiAscendingEquiv n) w, renyiAscendingEquiv_symm_apply]
    refine mul_pos (sub_pos.mpr (Nat.cast_lt.mpr i.isLt)) ?_
    rw [sub_pos]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      induction i using Fin.cases with
      | zero => simpa using hy 0
      | succ j => simpa using hmono Fin.castSucc_lt_succ

/-- **Rényi representation for ascending exponential order statistics**: sorting $n$ i.i.d.
$\mathrm{Exp}(r)$ variables into ascending order has the same law as `renyiAscendingEquiv n`
applied to $n$ i.i.d. $\mathrm{Exp}(r)$ variables. Holds for all $n \in \mathbb{N}$ and
$r \in \mathbb{R}$. -/
theorem map_orderStatistics_pi_expMeasure (n : ℕ) (r : ℝ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (fun x i ↦ TauCeti.orderStatistic i x) =
      (Measure.pi fun _ : Fin n ↦ expMeasure r).map (renyiAscendingEquiv n) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [expMeasure_of_nonpos hr]
    cases n with
    | zero =>
      have hfun : (fun (x : Fin 0 → ℝ) (i : Fin 0) ↦ TauCeti.orderStatistic i x) =
          ⇑(renyiAscendingEquiv 0) := by
        funext x i
        exact Fin.elim0 i
      rw [hfun]
    | succ m =>
      have hpi0 : (Measure.pi fun _ : Fin (m + 1) ↦ (0 : Measure ℝ)) = 0 := by
        rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
        simp
      rw [hpi0, Measure.map_zero, Measure.map_zero]
  · let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    let _ : NullSingletonClass (expMeasure r) := TauCeti.Probability.nullSingletonClass_expMeasure r
    rw [TauCeti.Probability.map_orderStatistics_pi]
    have hpi : (Measure.pi fun _ : Fin n ↦ expMeasure r) =
        (volume : Measure (Fin n → ℝ)).withDensity fun w ↦ ∏ i, gammaPDF 1 r (w i) := by
      change (Measure.pi fun _ : Fin n ↦ gammaMeasure 1 r) = _
      exact TauCeti.Probability.pi_gammaMeasure_eq_withDensity (fun _ ↦ 1) (fun _ ↦ r)
    let g : (Fin n → ℝ) → ℝ≥0∞ := fun w ↦ ∏ i, gammaPDF 1 r (w i)
    let S : Set (Fin n → ℝ) := {y | StrictMono y}
    let eCLE : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := (renyiAscendingEquiv n).toContinuousLinearEquiv
    let eME : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := eCLE.toHomeomorph.toMeasurableEquiv
    have hS : MeasurableSet S := TauCeti.measurableSet_setOf_strictMono
    have hlhs :
        n.factorial • (Measure.pi fun _ : Fin n ↦ expMeasure r).restrict S =
          (n.factorial : ℝ≥0∞) • (volume : Measure (Fin n → ℝ)).withDensity (S.indicator g) := by
      rw [hpi, restrict_withDensity hS, withDensity_indicator hS, Nat.cast_smul_eq_nsmul]
    have hdet : LinearMap.det (renyiAscendingEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≠ 0 := by
      rw [det_renyiAscendingEquiv]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hvol : (volume : Measure (Fin n → ℝ)).map eME = (n.factorial : ℝ≥0∞) • volume := by
      change (volume : Measure (Fin n → ℝ)).map
        (renyiAscendingEquiv n : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = _
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet, det_renyiAscendingEquiv, inv_inv,
        abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hrhs :
        (Measure.pi fun _ : Fin n ↦ expMeasure r).map (renyiAscendingEquiv n) =
          (n.factorial : ℝ≥0∞) • (volume : Measure (Fin n → ℝ)).withDensity
            (fun y ↦ g (eME.symm y)) := by
      rw [hpi]
      change ((volume : Measure (Fin n → ℝ)).withDensity g).map eME = _
      rw [MeasurableEquiv.map_withDensity, hvol, withDensity_smul_measure]
    rw [hlhs, hrhs]
    congr 1
    refine withDensity_congr_ae ?_
    have hae_y : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), ∀ i : Fin n, y i ≠ 0 := by
      refine ae_all_iff.mpr fun i ↦ ?_
      rw [ae_iff]
      simp_rw [not_not]
      let K : Submodule ℝ (Fin n → ℝ) :=
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
      have hK : K ≠ ⊤ := by
        intro htop
        have hmem := (Submodule.eq_top_iff'.mp htop) (Pi.single i (1 : ℝ))
        simp [K] at hmem
      exact Measure.addHaar_submodule volume K hK
    have hae_w : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), ∀ i : Fin n, (eME.symm y) i ≠ 0 := by
      refine ae_all_iff.mpr fun i ↦ ?_
      rw [ae_iff]
      simp_rw [not_not]
      let K : Submodule ℝ (Fin n → ℝ) :=
        LinearMap.ker ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
          ((renyiAscendingEquiv n).symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
      have hK : K ≠ ⊤ := by
        intro htop
        have hmem : renyiAscendingEquiv n (Pi.single i (1 : ℝ)) ∈ K :=
          htop.symm ▸ Submodule.mem_top
        simp only [K, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
          Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.proj_apply,
          Pi.single_eq_same] at hmem
        exact one_ne_zero hmem
      exact Measure.addHaar_submodule volume K hK
    filter_upwards [hae_y, hae_w] with y hy0 hw0
    let w : Fin n → ℝ := eME.symm y
    have hyw : y = renyiAscendingEquiv n w := (eCLE.apply_symm_apply y).symm
    have hform (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) :
        g z = ENNReal.ofReal (r ^ n * Real.exp (-(r * ∑ i, z i))) := by
      have hterm (i : Fin n) : gammaPDF 1 r (z i) = ENNReal.ofReal (r * Real.exp (-(r * z i))) := by
        change ENNReal.ofReal (gammaPDFReal 1 r (z i)) = _
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hz i).le]
        simp
      simp_rw [g, hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg hr.le (Real.exp_nonneg _)),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    by_cases hw_pos : ∀ i, 0 < w i
    · have hy_sm : StrictMono y ∧ ∀ i, 0 < y i := by
        rw [hyw]
        exact (forall_pos_iff_strictMono_renyiAscendingEquiv n w).mp hw_pos
      rw [Set.indicator_of_mem hy_sm.1, hform y hy_sm.2, hform w hw_pos, hyw,
        sum_renyiAscendingEquiv]
    · obtain ⟨i, hi⟩ := not_forall.mp hw_pos
      have hwi : w i < 0 := lt_of_le_of_ne (not_lt.mp hi) (hw0 i)
      have hgw : g w = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (gammaPDF_of_neg hwi)
      rw [hgw]
      have hnot : ¬ (StrictMono y ∧ ∀ j, 0 < y j) := by
        rw [hyw]
        exact mt (forall_pos_iff_strictMono_renyiAscendingEquiv n w).mpr hw_pos
      by_cases hyS : y ∈ S
      · obtain ⟨j, hj⟩ := not_forall.mp (fun hyj ↦ hnot ⟨hyS, hyj⟩)
        have hyj : y j < 0 := lt_of_le_of_ne (not_lt.mp hj) (hy0 j)
        rw [Set.indicator_of_mem hyS]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (gammaPDF_of_neg hyj)
      · exact Set.indicator_of_notMem hyS g

/-- **Rényi representation for descending exponential order statistics**: sorting $n$ i.i.d.
$\mathrm{Exp}(r)$ variables into descending order (`Tuple.descendingSort`) has the same law as
`ProbabilityTheory.renyiDescending n` applied to $n$ i.i.d. $\mathrm{Exp}(r)$ variables. Holds for
all $n \in \mathbb{N}$ and $r \in \mathbb{R}$. -/
theorem map_descendingSort_pi_expMeasure (n : ℕ) (r : ℝ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map Tuple.descendingSort =
      (Measure.pi fun _ : Fin n ↦ expMeasure r).map (renyiDescending n) := by
  let revEquiv : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm
  have hord_meas : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ TauCeti.orderStatistic i x) :=
    measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i
  have hrenyi_asc_meas : Measurable (renyiAscendingEquiv n : (Fin n → ℝ) → (Fin n → ℝ)) :=
    (renyiAscendingEquiv n :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).continuous_of_finiteDimensional.measurable
  have hdesc_eq : (Tuple.descendingSort : (Fin n → ℝ) → (Fin n → ℝ)) =
      ⇑revEquiv ∘ fun x i ↦ TauCeti.orderStatistic i x := by
    funext x k
    rw [Function.comp_apply, show k = Fin.revPerm k.rev from (Fin.rev_rev k).symm,
      MeasurableEquiv.piCongrLeft_apply_apply, Fin.revPerm_apply, Fin.rev_rev,
      Tuple.descendingSort_apply_eq_orderStatistic_rev]
  have hrenyi_eq : ⇑(renyiDescending n) = (⇑revEquiv ∘ ⇑(renyiAscendingEquiv n)) ∘ ⇑revEquiv := by
    funext x k
    have h := LinearMap.congr_fun (renyiDescending_eq_conj n) x
    have h1 := congrFun h k
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply] at h1 ⊢
    rw [h1]
    change renyiAscendingEquiv n (renyiRevEquiv n x) k.rev =
      revEquiv (renyiAscendingEquiv n (revEquiv x)) k
    have hrev_eq : renyiRevEquiv n x = revEquiv x := by
      funext l
      change x l.rev = revEquiv x l
      rw [show l = Fin.revPerm l.rev from (Fin.rev_rev l).symm,
        MeasurableEquiv.piCongrLeft_apply_apply, Fin.revPerm_apply, Fin.rev_rev]
    rw [show k = Fin.revPerm k.rev from (Fin.rev_rev k).symm,
      MeasurableEquiv.piCongrLeft_apply_apply, Fin.revPerm_apply, Fin.rev_rev, hrev_eq]
  have hmp : MeasurePreserving revEquiv (Measure.pi fun _ : Fin n ↦ expMeasure r)
      (Measure.pi fun _ : Fin n ↦ expMeasure r) := by
    let _ : SigmaFinite (expMeasure r) := by
      change SigmaFinite (gammaMeasure 1 r)
      infer_instance
    exact measurePreserving_piCongrLeft (fun _ : Fin n ↦ expMeasure r) Fin.revPerm
  rw [hdesc_eq, ← Measure.map_map revEquiv.measurable hord_meas, map_orderStatistics_pi_expMeasure,
    Measure.map_map revEquiv.measurable hrenyi_asc_meas]
  conv_rhs => rw [hrenyi_eq, ← Measure.map_map (revEquiv.measurable.comp hrenyi_asc_meas)
    revEquiv.measurable, hmp.map_eq]

/-- For any family of independent identically distributed `expMeasure r` random variables
$Y : \mathrm{Fin}\,n \to \Omega \to \mathbb{R}$ on a measure space $(\Omega, P)$, the
descending order-statistic tuple `Tuple.descendingSort (fun i ↦ Y i ω)` has the same law as
`ProbabilityTheory.renyiDescending n` evaluated on $n$ i.i.d. `expMeasure r` variables. -/
theorem hasLaw_descendingSort_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {r : ℝ} {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (expMeasure r) P) :
    HasLaw (fun ω ↦ Tuple.descendingSort (fun i ↦ Y i ω))
      ((Measure.pi fun _ : Fin n ↦ expMeasure r).map (renyiDescending n)) P := by
  rw [← map_descendingSort_pi_expMeasure]
  exact (hasLaw_map (measurable_descendingSort n).aemeasurable).comp (hindep.hasLaw_pi hlaw)

end JointLaw

/-! ### 3. Weighted-Sum Algebra, Moments, Laplace Transform, and Chebyshev Bounds -/

section MomentsAndConcentration

/-- **Abel summation identity** for `ProbabilityTheory.renyiDescending`: any weighted sum
$\sum_r c_r (\mathrm{renyiDescending}\,n\,x)_r$ rearranges into a weighted sum of independent
coordinates $\sum_k \bigl(\frac{1}{k+1}\sum_{r \le k} c_r\bigr) x_k$. -/
theorem sum_mul_renyiDescending {n : ℕ} (c x : Fin n → ℝ) :
    (∑ r : Fin n, c r * renyiDescending n x r) =
      ∑ k : Fin n, ((∑ r ∈ Finset.Iic k, c r) / ((k : ℝ) + 1)) * x k := by
  simp_rw [renyiDescending_apply, Finset.mul_sum]
  have hfilter :
      ∑ r : Fin n, ∑ j ∈ Finset.Ici r, c r * (x j / ((j : ℝ) + 1)) =
        ∑ r : Fin n, ∑ j : Fin n, if r ≤ j then c r * (x j / ((j : ℝ) + 1)) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [hfilter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol :
      ∑ r : Fin n, (if r ≤ k then c r * (x k / ((k : ℝ) + 1)) else 0) =
        (∑ r ∈ Finset.Iic k, c r) * (x k / ((k : ℝ) + 1)) := by
    rw [← Finset.sum_filter, Finset.sum_mul]
    have hIic : Finset.univ.filter (fun r : Fin n ↦ r ≤ k) = Finset.Iic k := by
      ext r; simp
    rw [hIic]
  rw [hcol]
  ring

/-- Every linear combination $\sum_k a_k x_k$ belongs to $L^2$ under the product exponential
measure of positive rate $r$. -/
theorem memLp_linearComb_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (a : Fin n → ℝ) :
    MemLp (fun x : Fin n → ℝ ↦ ∑ k, a k * x k) 2 (Measure.pi fun _ ↦ expMeasure r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      MemLp (fun x : Fin n → ℝ ↦ a k * x k) 2 (Measure.pi fun _ ↦ expMeasure r) := fun k _ ↦ by
    have hk := (TauCeti.Probability.memLp_id_expMeasure hr).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ expMeasure r) k)
    exact hk.const_mul (a k)
  simpa using memLp_finsetSum (Finset.univ : Finset (Fin n)) hterm

/-- Expectation of a linear combination $\sum_k a_k x_k$ under the product exponential measure of
positive rate $r$. -/
theorem integral_linearComb_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (a : Fin n → ℝ) :
    ∫ x : Fin n → ℝ, (∑ k, a k * x k) ∂(Measure.pi fun _ ↦ expMeasure r) = (∑ k, a k) / r := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : Fin n → ℝ ↦ a k * x k) (Measure.pi fun _ ↦ expMeasure r) :=
    fun k _ ↦ ((TauCeti.Probability.memLp_id_expMeasure hr).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ expMeasure r) k)).const_mul (a k)
      |>.integrable one_le_two
  rw [integral_finsetSum _ hint]
  have hcoord (k : Fin n) :
      ∫ x : Fin n → ℝ, a k * x k ∂(Measure.pi fun _ ↦ expMeasure r) = a k * r⁻¹ := by
    rw [integral_const_mul,
      (measurePreserving_eval (fun _ : Fin n ↦ expMeasure r) k).hasLaw.integral_eq,
      TauCeti.Probability.integral_id_expMeasure hr]
  simp_rw [hcoord, ← Finset.sum_mul, div_eq_mul_inv]

/-- Variance of a linear combination $\sum_k a_k x_k$ under the product exponential measure of
positive rate $r$. -/
theorem variance_linearComb_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (a : Fin n → ℝ) :
    Var[fun x : Fin n → ℝ ↦ ∑ k, a k * x k; Measure.pi fun _ ↦ expMeasure r] =
      (∑ k, a k ^ 2) / r ^ 2 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hsum : (fun x : Fin n → ℝ ↦ ∑ k, a k * x k) =
      ∑ k : Fin n, fun x : Fin n → ℝ ↦ (fun y : ℝ ↦ a k * y) (x k) :=
    funext fun x ↦ (Finset.sum_apply x Finset.univ (fun k x ↦ a k * x k)).symm
  have hmp_term (k : Fin n) : MemLp (fun y : ℝ ↦ a k * y) 2 (expMeasure r) := by
    simpa [smul_eq_mul] using (TauCeti.Probability.memLp_id_expMeasure hr).const_mul (a k)
  rw [hsum, variance_sum_pi hmp_term]
  have hterm (k : Fin n) : Var[fun y : ℝ ↦ a k * y; expMeasure r] = a k ^ 2 * (r ^ 2)⁻¹ := by
    rw [variance_const_mul]
    change a k ^ 2 * Var[id; expMeasure r] = _
    rw [TauCeti.Probability.variance_id_expMeasure hr]
  simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]

/-- Expectation of coordinate $k$ of `ProbabilityTheory.renyiDescending n` under the product
exponential measure of positive rate $r$. -/
theorem integral_renyiDescending_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (k : Fin n) :
    ∫ x : Fin n → ℝ, renyiDescending n x k ∂(Measure.pi fun _ ↦ expMeasure r) =
      (∑ j ∈ Finset.Ici k, ((j : ℝ) + 1)⁻¹) / r := by
  let a : Fin n → ℝ := fun j ↦ if k ≤ j then ((j : ℝ) + 1)⁻¹ else 0
  have hfn : (fun x : Fin n → ℝ ↦ renyiDescending n x k) = fun x ↦ ∑ j, a j * x j := by
    funext x
    simp only [renyiDescending_apply, a, ite_mul, zero_mul, ← Finset.sum_filter]
    have hIci : Finset.univ.filter (fun j : Fin n ↦ k ≤ j) = Finset.Ici k := by
      ext j; simp
    rw [hIci]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfn, integral_linearComb_pi_expMeasure n hr a]
  congr 1
  simp only [a, ← Finset.sum_filter]
  have hIci : Finset.univ.filter (fun j : Fin n ↦ k ≤ j) = Finset.Ici k := by
    ext j; simp
  rw [hIci]

/-- Variance of coordinate $k$ of `ProbabilityTheory.renyiDescending n` under the product
exponential measure of positive rate $r$. -/
theorem variance_renyiDescending_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) (k : Fin n) :
    Var[fun x : Fin n → ℝ ↦ renyiDescending n x k; Measure.pi fun _ ↦ expMeasure r] =
      (∑ j ∈ Finset.Ici k, ((j : ℝ) + 1)⁻¹ ^ 2) / r ^ 2 := by
  let a : Fin n → ℝ := fun j ↦ if k ≤ j then ((j : ℝ) + 1)⁻¹ else 0
  have hfn : (fun x : Fin n → ℝ ↦ renyiDescending n x k) = fun x ↦ ∑ j, a j * x j := by
    funext x
    simp only [renyiDescending_apply, a, ite_mul, zero_mul, ← Finset.sum_filter]
    have hIci : Finset.univ.filter (fun j : Fin n ↦ k ≤ j) = Finset.Ici k := by
      ext j; simp
    rw [hIci]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfn, variance_linearComb_pi_expMeasure n hr a]
  congr 1
  have hsq : ∀ j : Fin n, a j ^ 2 = if k ≤ j then ((j : ℝ) + 1)⁻¹ ^ 2 else 0 := fun j ↦ by
    dsimp only [a]
    split_ifs <;> simp
  simp_rw [hsq, ← Finset.sum_filter]
  have hIci : Finset.univ.filter (fun j : Fin n ↦ k ≤ j) = Finset.Ici k := by
    ext j; simp
  rw [hIci]

/-- Exponential integrability of $x \mapsto \exp(-s \sum_k a_k x_k)$ under the product
exponential measure of positive rate $r$, provided $0 < r + a_k s$ for every $k$. -/
theorem integrable_exp_neg_mul_linearComb_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r)
    (a : Fin n → ℝ) {s : ℝ} (hs : ∀ k, 0 < r + a k * s) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (-(s * ∑ k, a k * x k)))
      (Measure.pi fun _ ↦ expMeasure r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let X : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ a k * x k
  have hindep : iIndepFun X (Measure.pi fun _ : Fin n ↦ expMeasure r) :=
    iIndepFun_pi (X := fun k (y : ℝ) ↦ a k * y) fun _ ↦ (measurable_const_mul _).aemeasurable
  have hmeas : ∀ k, Measurable (X k) := fun k ↦ measurable_const.mul (measurable_pi_apply k)
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x ↦ Real.exp ((-s) * X k x)) (Measure.pi fun _ ↦ expMeasure r) := by
    intro k _
    have hk_single : Integrable (fun y : ℝ ↦ Real.exp (-s * (a k * y))) (expMeasure r) := by
      have hlt : -(a k * s) < r := by linarith [hs k]
      have hbase := (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr
        (t := -(a k * s))).mpr hlt
      exact hbase.congr (ae_of_all _ fun y ↦ by ring_nf)
    exact (measurePreserving_eval (fun _ : Fin n ↦ expMeasure r) k).integrable_comp_of_integrable
      hk_single
  have hsum := hindep.integrable_exp_mul_sum hmeas hint (t := -s)
  simpa only [X, Finset.sum_apply, neg_mul] using hsum

/-- Exact Laplace transform of $\sum_k a_k x_k$ under the product exponential measure of positive
rate $r$, when $0 < r + a_k s$ for every $k$. -/
theorem integral_exp_neg_mul_linearComb_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r)
    (a : Fin n → ℝ) {s : ℝ} (hs : ∀ k, 0 < r + a k * s) :
    ∫ x : Fin n → ℝ, Real.exp (-(s * ∑ k, a k * x k))
      ∂(Measure.pi fun _ ↦ expMeasure r) = ∏ k, r / (r + a k * s) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let X : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ a k * x k
  have hindep : iIndepFun X (Measure.pi fun _ : Fin n ↦ expMeasure r) :=
    iIndepFun_pi (X := fun k (y : ℝ) ↦ a k * y) fun _ ↦ (measurable_const_mul _).aemeasurable
  have hmeas : ∀ k, Measurable (X k) := fun k ↦ measurable_const.mul (measurable_pi_apply k)
  have hmgf := hindep.mgf_sum hmeas Finset.univ (t := -s)
  have hlhs : mgf (∑ k ∈ Finset.univ, X k) (Measure.pi fun _ : Fin n ↦ expMeasure r) (-s) =
      ∫ x : Fin n → ℝ, Real.exp (-(s * ∑ k, a k * x k)) ∂(Measure.pi fun _ ↦ expMeasure r) := by
    simp only [mgf, X, Finset.sum_apply, neg_mul]
  rw [← hlhs, hmgf]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have heval : mgf (X k) (Measure.pi fun _ : Fin n ↦ expMeasure r) (-s) =
      mgf id (expMeasure r) (-(a k * s)) := by
    simp only [mgf, X]
    have hlaw_k := (measurePreserving_eval (fun _ : Fin n ↦ expMeasure r) k).hasLaw
    have hcomp := hlaw_k.integral_comp
      (f := fun y : ℝ ↦ Real.exp (-s * (a k * y))) (by fun_prop)
    change ∫ x, Real.exp (-s * (a k * x k)) ∂(Measure.pi fun _ : Fin n ↦ expMeasure r) = _
    rw [show (fun x : Fin n → ℝ ↦ Real.exp (-s * (a k * x k))) =
        (fun y : ℝ ↦ Real.exp (-s * (a k * y))) ∘ Function.eval k from rfl, hcomp]
    congr 1
    funext y
    simp only [id_eq]
    ring_nf
  rw [heval, TauCeti.Probability.mgf_id_expMeasure hr (by linarith [hs k]), sub_neg_eq_add]

/-- **Chebyshev inequality for linear combinations of i.i.d. exponential variables** of positive
rate $r$. -/
theorem measureReal_abs_sub_linearComb_ge_le (n : ℕ) {r : ℝ} (hr : 0 < r) (a : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).real
      {x : Fin n → ℝ | ε ≤ |∑ k, a k * x k - (∑ k, a k) / r|} ≤
        ((∑ k, a k ^ 2) / r ^ 2) / ε ^ 2 := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ expMeasure r
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let X : (Fin n → ℝ) → ℝ := fun x ↦ ∑ k, a k * x k
  have hLp : MemLp X 2 μ := memLp_linearComb_pi_expMeasure n hr a
  have hmean : μ[X] = (∑ k, a k) / r := integral_linearComb_pi_expMeasure n hr a
  have hvar : Var[X; μ] = (∑ k, a k ^ 2) / r ^ 2 := variance_linearComb_pi_expMeasure n hr a
  have hcheb := meas_ge_le_variance_div_sq hLp hε
  rw [hmean, hvar] at hcheb
  rw [measureReal_def]
  have hdiv_nn : 0 ≤ ((∑ k, a k ^ 2) / r ^ 2) / ε ^ 2 := by positivity
  simpa only [ENNReal.toReal_ofReal hdiv_nn] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb

/-- Any linear combination $\sum_k c_k (\mathrm{descendingSort}\,x)_k$ of descending exponential
order statistics has the same law as the independent weighted sum
$\sum_k \bigl(\frac{1}{k+1}\sum_{j \le k} c_j\bigr) x_k$. -/
theorem map_linearComb_descendingSort_pi_expMeasure (n : ℕ) (r : ℝ) (c : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (fun x ↦ ∑ k, c k * Tuple.descendingSort x k) =
      (Measure.pi fun _ : Fin n ↦ expMeasure r).map
        (fun x ↦ ∑ k, ((∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)) * x k) := by
  let L : (Fin n → ℝ) → ℝ := fun y ↦ ∑ k, c k * y k
  have hL : Measurable L :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have h1 : (fun x : Fin n → ℝ ↦ ∑ k, c k * Tuple.descendingSort x k) = L ∘ Tuple.descendingSort :=
    rfl
  have h2 : (fun x : Fin n → ℝ ↦ ∑ k, ((∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)) * x k) =
      L ∘ renyiDescending n := by
    funext x
    exact (sum_mul_renyiDescending c x).symm
  rw [h1, h2, ← Measure.map_map hL (measurable_descendingSort n),
    map_descendingSort_pi_expMeasure, Measure.map_map hL (measurable_renyiDescending n)]

/-- Expectation of any linear combination of descending exponential order statistics of positive
rate $r$. -/
theorem integral_linearComb_descendingSort_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r)
    (c : Fin n → ℝ) :
    ∫ x : Fin n → ℝ, (∑ k, c k * Tuple.descendingSort x k) ∂(Measure.pi fun _ ↦ expMeasure r) =
      (∑ k, (∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)) / r := by
  let a : Fin n → ℝ := fun k ↦ (∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)
  have hlaw := map_linearComb_descendingSort_pi_expMeasure n r c
  have h_eq : ∫ y : ℝ, id y ∂((Measure.pi fun _ : Fin n ↦ expMeasure r).map
      (fun x ↦ ∑ k, c k * Tuple.descendingSort x k)) =
      ∫ y : ℝ, id y ∂((Measure.pi fun _ : Fin n ↦ expMeasure r).map
        (fun x ↦ ∑ k, a k * x k)) := congrArg (fun ν ↦ ∫ y : ℝ, id y ∂ν) hlaw
  have hdesc_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, c k * Tuple.descendingSort x k) :=
    measurable_linearComb_descendingSort n c
  have ha_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, a k * x k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  rw [integral_map hdesc_meas.aemeasurable aestronglyMeasurable_id,
    integral_map ha_meas.aemeasurable aestronglyMeasurable_id] at h_eq
  simpa only [id_eq] using h_eq.trans (integral_linearComb_pi_expMeasure n hr a)

/-- Variance of any linear combination of descending exponential order statistics of positive
rate $r$. -/
theorem variance_linearComb_descendingSort_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r)
    (c : Fin n → ℝ) :
    Var[fun x : Fin n → ℝ ↦ ∑ k, c k * Tuple.descendingSort x k;
        Measure.pi fun _ ↦ expMeasure r] =
      (∑ k, ((∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)) ^ 2) / r ^ 2 := by
  let a : Fin n → ℝ := fun k ↦ (∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)
  have hlaw := map_linearComb_descendingSort_pi_expMeasure n r c
  have h_eq : Var[id; (Measure.pi fun _ : Fin n ↦ expMeasure r).map
      (fun x ↦ ∑ k, c k * Tuple.descendingSort x k)] =
      Var[id; (Measure.pi fun _ : Fin n ↦ expMeasure r).map
        (fun x ↦ ∑ k, a k * x k)] := congrArg (fun ν ↦ Var[id; ν]) hlaw
  have hdesc_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, c k * Tuple.descendingSort x k) :=
    measurable_linearComb_descendingSort n c
  have ha_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, a k * x k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  rw [variance_id_map hdesc_meas.aemeasurable, variance_id_map ha_meas.aemeasurable] at h_eq
  exact h_eq.trans (variance_linearComb_pi_expMeasure n hr a)

/-- **Chebyshev inequality for linear combinations of descending exponential order statistics** of
positive rate $r$. -/
theorem measureReal_abs_sub_linearComb_descendingSort_ge_le (n : ℕ) {r : ℝ} (hr : 0 < r)
    (c : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).real
      {x : Fin n → ℝ | ε ≤ |∑ k, c k * Tuple.descendingSort x k -
        (∑ k, (∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)) / r|} ≤
        ((∑ k, ((∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)) ^ 2) / r ^ 2) / ε ^ 2 := by
  let a : Fin n → ℝ := fun k ↦ (∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)
  have hlaw := map_linearComb_descendingSort_pi_expMeasure n r c
  have hdesc_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, c k * Tuple.descendingSort x k) :=
    measurable_linearComb_descendingSort n c
  have ha_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, a k * x k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  let T : Set ℝ := {y : ℝ | ε ≤ |y - (∑ k, a k) / r|}
  have hT : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have h_eq : (Measure.pi fun _ : Fin n ↦ expMeasure r).real
      {x : Fin n → ℝ | ε ≤ |∑ k, c k * Tuple.descendingSort x k - (∑ k, a k) / r|} =
      (Measure.pi fun _ : Fin n ↦ expMeasure r).real
        {x : Fin n → ℝ | ε ≤ |∑ k, a k * x k - (∑ k, a k) / r|} := by
    have h1 := map_measureReal_apply hdesc_meas hT (μ := Measure.pi fun _ : Fin n ↦ expMeasure r)
    have h2 := map_measureReal_apply ha_meas hT (μ := Measure.pi fun _ : Fin n ↦ expMeasure r)
    rw [hlaw] at h1
    exact h1.symm.trans h2
  rw [show (∑ k, (∑ j ∈ Finset.Iic k, c j) / ((k : ℝ) + 1)) / r = (∑ k, a k) / r from rfl, h_eq]
  exact measureReal_abs_sub_linearComb_ge_le n hr a hε

end MomentsAndConcentration

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness ($n = 2$, $r = 1$)**: the smaller of two i.i.d. unit-rate exponential
variables has law $\mathrm{Exp}(2)$. -/
theorem map_descendingSort_fin_two_last_expMeasure_one :
    (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).map (fun x ↦ Tuple.descendingSort x 1) =
      expMeasure 2 := by
  have heval : (fun x : Fin 2 → ℝ ↦ Tuple.descendingSort x 1) =
      (fun y : Fin 2 → ℝ ↦ y 1) ∘ Tuple.descendingSort := rfl
  rw [heval, ← Measure.map_map (measurable_pi_apply 1) (measurable_descendingSort 2),
    map_descendingSort_pi_expMeasure, Measure.map_map (measurable_pi_apply 1)
      (measurable_renyiDescending 2)]
  have hcomp : (fun y : Fin 2 → ℝ ↦ y 1) ∘ renyiDescending 2 =
      (fun y : ℝ ↦ (2 : ℝ)⁻¹ * y) ∘ (fun x : Fin 2 → ℝ ↦ x 1) := by
    funext x
    simp only [Function.comp_apply, renyiDescending_apply]
    have hIci : Finset.Ici (1 : Fin 2) = {1} := by
      ext j; fin_cases j <;> simp
    rw [hIci, Finset.sum_singleton]
    norm_num [div_eq_mul_inv, mul_comm]
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [hcomp, ← Measure.map_map (measurable_const_mul (2 : ℝ)⁻¹) (measurable_pi_apply 1),
    (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure 1) 1).map_eq,
    TauCeti.Probability.expMeasure_map_const_mul (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)]
  norm_num

/-- **Non-vacuity witness ($n = 2$, $r = 1$)**: the maximum of two i.i.d. unit-rate exponential
variables has mean $3 / 2 = 1 + 1 / 2$. -/
theorem integral_descendingSort_fin_two_zero_expMeasure_one :
    ∫ x : Fin 2 → ℝ, Tuple.descendingSort x 0 ∂(Measure.pi fun _ ↦ expMeasure 1) = 3 / 2 := by
  have hfn : (fun x : Fin 2 → ℝ ↦ Tuple.descendingSort x 0) =
      fun x ↦ ∑ k : Fin 2, Pi.single (0 : Fin 2) (1 : ℝ) k * Tuple.descendingSort x k := by
    funext x
    simp
  rw [hfn, integral_linearComb_descendingSort_pi_expMeasure 2 one_pos]
  rw [Fin.sum_univ_two]
  have h0 : Finset.Iic (0 : Fin 2) = {0} := by
    ext j; fin_cases j <;> simp
  have h1 : Finset.Iic (1 : Fin 2) = {0, 1} := by
    ext j; fin_cases j <;> simp
  rw [h0, h1]
  norm_num

/-- **Positivity sharpness witness**: the positive-rate hypothesis $0 < r$ in
`ProbabilityTheory.integral_linearComb_pi_expMeasure` cannot be dropped for $r < 0$: at $n = 1$,
$r = -1$, and $a \equiv 1$, the integral is $0$ whereas $(\sum_k a_k) / (-1) = -1$. -/
theorem integral_linearComb_pi_expMeasure_neg_sharpness :
    ∫ x : Fin 1 → ℝ, (∑ k : Fin 1, (1 : ℝ) * x k) ∂(Measure.pi fun _ ↦ expMeasure (-1)) ≠
      (∑ _ : Fin 1, (1 : ℝ)) / (-1) := by
  have hpi0 : (Measure.pi fun _ : Fin 1 ↦ expMeasure (-1)) = 0 := by
    rw [expMeasure_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), ← Measure.measure_univ_eq_zero,
      Measure.pi_univ]
    simp
  rw [hpi0, integral_zero_measure]
  norm_num

/-- **Threshold sharpness witness**: the Laplace integrability threshold $0 < r + a_k s$ in
`ProbabilityTheory.integrable_exp_neg_mul_linearComb_pi_expMeasure` is sharp at the boundary:
for $n = 1$, $r = 1$, $a \equiv 1$, and $s = -1$ (so $r + a_0 s = 0$), the integrand
$x \mapsto \exp(-s \sum_k a_k x_k)$ fails to be integrable. -/
theorem not_integrable_exp_neg_mul_linearComb_pi_expMeasure_boundary :
    ¬ Integrable (fun x : Fin 1 → ℝ ↦ Real.exp (-((-1) * ∑ k : Fin 1, (1 : ℝ) * x k)))
      (Measure.pi fun _ ↦ expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcomp :
      (fun x : Fin 1 → ℝ ↦ Real.exp (-((-1) * ∑ k : Fin 1, (1 : ℝ) * x k))) =
        (fun y : ℝ ↦ Real.exp (1 * y)) ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext x
    simp [MeasurableEquiv.funUnique]
  rw [hcomp]
  intro h
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 ↦ expMeasure 1) (expMeasure 1) :=
    measurePreserving_funUnique (expMeasure 1) (Fin 1)
  have h1 : Integrable (fun y : ℝ ↦ Real.exp (1 * y)) (expMeasure 1) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp h
  exact (lt_irrefl 1 ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos
    (t := 1)).mp h1))

end Witnesses

end ProbabilityTheory
