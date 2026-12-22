/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.WalshFourier.ShiftedMaximal

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Walsh Strong Cesàro Maximal Operator, Dyadic Square Function, and Calderón–Zygmund Bad Series

This module defines the strong Cesàro maximal operator
`PaperLib.Analysis.WalshFourier.walshStrongCesaroMaximal` and the dyadic Walsh–Littlewood–Paley
square function `PaperLib.Analysis.WalshFourier.walshDyadicSquareFun` on `[0, 1)`, proves the
good-part weak-type `(1, 1)` estimate for the Calderón–Zygmund decomposition
(`PaperLib.Analysis.WalshFourier.mul_volume_walshStrongCesaroMaximal_unitCZGood_gt_le`), and
develops the convergent series and level-truncated partial-sum API for the Calderón–Zygmund bad
part `PaperLib.Analysis.WalshFourier.unitCZBadSum` under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.WalshFourier.walshStrongCesaroMaximal`,
  `PaperLib.Analysis.WalshFourier.measurable_walshStrongCesaroMaximal`,
  `PaperLib.Analysis.WalshFourier.walshStrongCesaroMaximal_zero_fun`,
  `PaperLib.Analysis.WalshFourier.walshStrongCesaroMaximal_add_le`,
  `PaperLib.Analysis.WalshFourier.walshStrongCesaroMaximal_sub_le`,
  `PaperLib.Analysis.WalshFourier.sq_inv_mul_sum_Icc_abs_walshFunPartialSum_le`,
  `PaperLib.Analysis.WalshFourier.exists_dyadicBlock_sq_gt_of_lt_walshStrongCesaroMaximal`:
  strong Cesàro maximal operator of Walsh–Fourier partial sums and its $2^m$-block $L^2$ reduction.
* `PaperLib.Analysis.WalshFourier.walshDyadicSquareFun`,
  `PaperLib.Analysis.WalshFourier.measurable_walshDyadicSquareFun`,
  `PaperLib.Analysis.WalshFourier.ofReal_inv_two_pow_sum_sq_le_walshDyadicSquareFun`,
  `PaperLib.Analysis.WalshFourier.setLIntegral_walshDyadicSquareFun_le`,
  `PaperLib.Analysis.WalshFourier.mul_volume_walshStrongCesaroMaximal_unitCZGood_gt_le`:
  dyadic Walsh square function and the weak-type `(1, 1)` bound on the Calderón–Zygmund good part.
* `PaperLib.Analysis.WalshFourier.unitCZBadCubesLt`,
  `PaperLib.Analysis.WalshFourier.unitCZBadSum`,
  `PaperLib.Analysis.WalshFourier.unitCZBadTrunc`,
  `PaperLib.Analysis.WalshFourier.unitCZBadSum_eq_indicator_sub_unitCZGood`,
  `PaperLib.Analysis.WalshFourier.integrable_unitCZBad`,
  `PaperLib.Analysis.WalshFourier.integrable_unitCZBadSum`,
  `PaperLib.Analysis.WalshFourier.enorm_unitCZBadSum_eq_tsum`,
  `PaperLib.Analysis.WalshFourier.abs_unitCZBadTrunc_le_abs_unitCZBadSum`,
  `PaperLib.Analysis.WalshFourier.lintegral_enorm_unitCZBad_le`,
  `PaperLib.Analysis.WalshFourier.lintegral_enorm_unitCZBad_le_four_mul`,
  `PaperLib.Analysis.WalshFourier.setLIntegral_Ico_enorm_unitCZBad_eq`,
  `PaperLib.Analysis.WalshFourier.tsum_lintegral_enorm_unitCZBad_le`,
  `PaperLib.Analysis.WalshFourier.walshCoeff_unitCZBadSum_eq`,
  `PaperLib.Analysis.WalshFourier.walshCoeff_unitCZBad_eq_zero_of_lt`,
  `PaperLib.Analysis.WalshFourier.walshFunPartialSum_unitCZBadSum_eq_trunc`:
  integrability, $L^1$ estimates, mean-zero Walsh cancellation, and dyadic truncation of the
  Calderón–Zygmund bad series on `[0, 1)`.

## References

* V. A. Rodin, *The space BMO and strong means of Fourier series*, Anal. Math. **16** (1990),
  291–302, doi:10.1007/bf02630362.
* F. Weisz, *Strong convergence theorems for two-parameter Walsh-Fourier and trigonometric-Fourier
  series*, Studia Math. **117** (1996), 173–194, doi:10.4064/sm-117-2-173-194.
* F. Weisz, *Summability of Multi-Dimensional Fourier Series and Hardy Spaces*, Springer, 2002,
  doi:10.1007/978-94-017-3183-6.
* P. Simon and F. Weisz, *Weak inequalities for Cesàro and Riesz summability of Walsh–Fourier
  series*, J. Approx. Theory **151** (2007), 1–19, doi:10.1016/j.jat.2007.05.004.
* J. M. Wilson, *Weighted inequalities for the dyadic square function without dyadic $A_\infty$*,
  Duke Math. J. **55** (1987), no. 1, 19–49, doi:10.1215/s0012-7094-87-05502-5.
* Ushangi Goginava, *de la Vallée Poussin Means of Walsh-Fourier Expansions*, arXiv:2605.05135
  (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLib.Analysis.WalshFourier

section StrongCesaroMaximal

/-- The strong Cesàro maximal operator of the Walsh–Fourier series on `[0, 1)`:
`σ^* f(x) = ⨆ (n : ℕ) (_ : 1 ≤ n), ENNReal.ofReal (n⁻¹ * ∑ k ∈ Finset.Icc 1 n, |S_k(f; x)|)`. -/
def walshStrongCesaroMaximal (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n),
    ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x|)

theorem walshStrongCesaroMaximal_def (f : ℝ → ℝ) (x : ℝ) :
    walshStrongCesaroMaximal f x =
      ⨆ (n : ℕ) (_ : 1 ≤ n),
        ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x|) :=
  (rfl)

/-- Measurability of `walshStrongCesaroMaximal f`. -/
theorem measurable_walshStrongCesaroMaximal (f : ℝ → ℝ) :
    Measurable (walshStrongCesaroMaximal f) := by
  refine Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦ ?_
  exact (measurable_const.mul
    (Finset.measurable_sum _ fun k _ ↦ (measurable_walshFunPartialSum f k).norm)).ennreal_ofReal

/-- The strong Cesàro maximal function of the zero function vanishes identically. -/
@[simp] theorem walshStrongCesaroMaximal_zero_fun (x : ℝ) :
    walshStrongCesaroMaximal (fun _ ↦ 0) x = 0 := by
  simp [walshStrongCesaroMaximal_def]

/-- Subadditivity of `walshStrongCesaroMaximal` for `L¹([0, 1))` functions. -/
theorem walshStrongCesaroMaximal_add_le {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (x : ℝ) :
    walshStrongCesaroMaximal (fun y ↦ f y + g y) x ≤
      walshStrongCesaroMaximal f x + walshStrongCesaroMaximal g x := by
  rw [walshStrongCesaroMaximal_def]
  refine iSup₂_le fun n hn ↦ ?_
  have hsum :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum (fun y ↦ f y + g y) k x| ≤
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x| +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum g k x| := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    rw [walshFunPartialSum_add hf hg]
    exact abs_add_le _ _
  calc ENNReal.ofReal
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum (fun y ↦ f y + g y) k x|)
      ≤ ENNReal.ofReal
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x| +
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum g k x|) :=
        ENNReal.ofReal_le_ofReal hsum
    _ ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x|) +
          ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum g k x|) :=
        ENNReal.ofReal_add_le
    _ ≤ walshStrongCesaroMaximal f x + walshStrongCesaroMaximal g x :=
        add_le_add (le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) ↦ ENNReal.ofReal
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum f k x|)) n hn)
          (le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) ↦ ENNReal.ofReal
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum g k x|)) n hn)

/-- Subadditivity of `walshStrongCesaroMaximal` for differences of `L¹([0, 1))` functions. -/
theorem walshStrongCesaroMaximal_sub_le {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) (x : ℝ) :
    walshStrongCesaroMaximal (fun y ↦ f y - g y) x ≤
      walshStrongCesaroMaximal f x + walshStrongCesaroMaximal g x := by
  have heq : walshStrongCesaroMaximal (fun y ↦ f y - g y) x =
      walshStrongCesaroMaximal (fun y ↦ f y + (-g y)) x := by simp [sub_eq_add_neg]
  have hneg : walshStrongCesaroMaximal (fun y ↦ -g y) x = walshStrongCesaroMaximal g x := by
    simp [walshStrongCesaroMaximal_def, walshFunPartialSum_neg]
  rw [heq, ← hneg]
  exact walshStrongCesaroMaximal_add_le hf hg.neg x

/-- Cauchy–Schwarz bound reducing a squared strong Cesàro average of Walsh partial sums to a
power-of-two block mean square. -/
theorem sq_inv_mul_sum_Icc_abs_walshFunPartialSum_le (h : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum h k x|) ^ 2 ≤
      2 * (((2 : ℝ) ^ (Nat.log 2 n + 1))⁻¹ *
        ∑ k ∈ Finset.range (2 ^ (Nat.log 2 n + 1)), walshFunPartialSum h k x ^ 2) := by
  let m : ℕ := Nat.log 2 n + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hcs :
      (∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum h k x|) ^ 2 ≤
        (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, walshFunPartialSum h k x ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n)
      (fun _ ↦ (1 : ℝ)) (fun k ↦ |walshFunPartialSum h k x|)
    simpa [Nat.card_Icc, sq_abs] using h1
  have hsub : Finset.Icc 1 n ⊆ Finset.range (2 ^ m) := fun k hk ↦
    Finset.mem_range.2 ((Finset.mem_Icc.1 hk).2.trans_lt (Nat.lt_pow_succ_log_self one_lt_two n))
  have hsum_le :
      ∑ k ∈ Finset.Icc 1 n, walshFunPartialSum h k x ^ 2 ≤
        ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum h k x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have h2pow_le : (2 : ℝ) ^ m ≤ 2 * (n : ℝ) := by
    have hcast : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at hcast
    dsimp only [m]
    rw [pow_succ']
    linarith
  have hinv_le : (n : ℝ)⁻¹ ≤ 2 * ((2 : ℝ) ^ m)⁻¹ := by
    rw [inv_le_comm₀ hn_pos (by positivity)]
    have h1 : (2 * ((2 : ℝ) ^ m)⁻¹)⁻¹ = (2 : ℝ) ^ m / 2 := by field_simp
    rw [h1]
    linarith
  calc ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum h k x|) ^ 2
      = ((n : ℝ)⁻¹) ^ 2 * (∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum h k x|) ^ 2 := by ring
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ k ∈ Finset.Icc 1 n, walshFunPartialSum h k x ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, walshFunPartialSum h k x ^ 2 := by field_simp
    _ ≤ (2 * ((2 : ℝ) ^ m)⁻¹) * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum h k x ^ 2 :=
        mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = 2 * (((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum h k x ^ 2) := by ring

/-- Witnessing a dyadic level `m` whose mean-square partial sum exceeds `r^2 / 2` whenever
`ENNReal.ofReal r < walshStrongCesaroMaximal h x` for `0 < r`. -/
theorem exists_dyadicBlock_sq_gt_of_lt_walshStrongCesaroMaximal {h : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) {x : ℝ} (hx : ENNReal.ofReal r < walshStrongCesaroMaximal h x) :
    ∃ m : ℕ, r ^ 2 / 2 <
      ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum h k x ^ 2 := by
  rw [walshStrongCesaroMaximal_def] at hx
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hx
  obtain ⟨hn1, havg⟩ := lt_iSup_iff.1 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have havg_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum h k x| :=
    mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hreal : r < (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum h k x| :=
    (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.1 (pos_of_gt havg))).1 havg
  have hsq : r ^ 2 < ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, |walshFunPartialSum h k x|) ^ 2 :=
    sq_lt_sq.2 (by rwa [abs_of_pos hr, abs_of_nonneg havg_nn])
  refine ⟨Nat.log 2 n + 1, ?_⟩
  linarith [sq_inv_mul_sum_Icc_abs_walshFunPartialSum_le h hn1 x]

end StrongCesaroMaximal

section DyadicSquareFunction

/-- The dyadic Walsh–Littlewood–Paley square-average series
`∑' r : ℕ, ENNReal.ofReal (2⁻¹^r * ∑_{v < 2^r} S_v(r_{r+1} Δ_r h; x)^2)`. -/
def walshDyadicSquareFun (h : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' r : ℕ, ENNReal.ofReal (((2 : ℝ) ^ r)⁻¹ *
    ∑ v ∈ Finset.range (2 ^ r),
      walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff h r y) v x ^ 2)

theorem walshDyadicSquareFun_def (h : ℝ → ℝ) (x : ℝ) :
    walshDyadicSquareFun h x =
      ∑' r : ℕ, ENNReal.ofReal (((2 : ℝ) ^ r)⁻¹ *
        ∑ v ∈ Finset.range (2 ^ r),
          walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff h r y) v x ^ 2) :=
  (rfl)

/-- Measurability of `walshDyadicSquareFun h`. -/
theorem measurable_walshDyadicSquareFun (h : ℝ → ℝ) :
    Measurable (walshDyadicSquareFun h) :=
  Measurable.tsum fun _ ↦
    (measurable_const.mul (Finset.measurable_sum _ fun v _ ↦
      (measurable_walshFunPartialSum _ v).pow_const 2)).ennreal_ofReal

/-- Pointwise bound of the `2^m`-averaged squared partial sum of an essentially bounded function
on `[0, 1)` by `2 B^2 + 2 * walshDyadicSquareFun h x`. -/
theorem ofReal_inv_two_pow_sum_sq_le_walshDyadicSquareFun {h : ℝ → ℝ} {B : ℝ}
    (hh : IntegrableOn h (Set.Ico (0 : ℝ) 1) volume)
    (hhB : ∀ᵐ y ∂volume.restrict (Set.Ico (0 : ℝ) 1), |h y| ≤ B)
    (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum h k x ^ 2) ≤
      ENNReal.ofReal (2 * B ^ 2) + 2 * walshDyadicSquareFun h x := by
  let term : ℕ → ℝ := fun r ↦
    ((2 : ℝ) ^ r)⁻¹ * ∑ v ∈ Finset.range (2 ^ r),
      walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff h r y) v x ^ 2
  have hterm_nn : ∀ r, 0 ≤ term r := fun r ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbound := inv_two_pow_mul_sum_sq_walshFunPartialSum_le_of_ae_le hh hhB m hx
  calc ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum h k x ^ 2)
      ≤ ENNReal.ofReal (2 * B ^ 2 + 2 * ∑ r ∈ Finset.range m, term r) :=
        ENNReal.ofReal_le_ofReal hbound
    _ ≤ ENNReal.ofReal (2 * B ^ 2) + ENNReal.ofReal (2 * ∑ r ∈ Finset.range m, term r) :=
        ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (2 * B ^ 2) + 2 * ∑ r ∈ Finset.range m, ENNReal.ofReal (term r) := by
        congr 1
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hterm_nn r]
    _ ≤ ENNReal.ofReal (2 * B ^ 2) + 2 * walshDyadicSquareFun h x := by
        gcongr
        rw [walshDyadicSquareFun_def]
        exact sum_le_tsum (Finset.range m)

/-- $L^1([0, 1))$ control of `walshDyadicSquareFun h` by `∫_{[0, 1)} h^2` for `h ∈ L²([0, 1))`. -/
theorem setLIntegral_walshDyadicSquareFun_le {h : ℝ → ℝ}
    (hh : MemLp h 2 unitIntervalVolume) :
    ∫⁻ x in Set.Ico (0 : ℝ) 1, walshDyadicSquareFun h x ≤
      ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, h x ^ 2) := by
  let term : ℕ → ℝ → ℝ := fun r x ↦
    ((2 : ℝ) ^ r)⁻¹ * ∑ v ∈ Finset.range (2 ^ r),
      walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff h r y) v x ^ 2
  have hmeas_term : ∀ r, Measurable (fun x ↦ ENNReal.ofReal (term r x)) := fun _ ↦
    (measurable_const.mul (Finset.measurable_sum _ fun v _ ↦
      (measurable_walshFunPartialSum _ v).pow_const 2)).ennreal_ofReal
  have hint_sq : ∀ r v, IntegrableOn
      (fun x ↦ walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff h r y) v x ^ 2)
      (Set.Ico (0 : ℝ) 1) volume := fun r v ↦ by
    have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ∞ := by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    let C := (∑ k ∈ Finset.range v, |walshCoeff
      (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff h r y) k|) ^ 2
    refine (integrableOn_const (C := C) (hs := hfin)).mono'
      ((measurable_walshFunPartialSum _ v).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [walshFunPartialSum_def]
    calc |∑ k ∈ Finset.range v, walshCoeff _ k * walshFun k x|
        ≤ ∑ k ∈ Finset.range v, |walshCoeff _ k * walshFun k x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range v, |walshCoeff _ k| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_walshFun, mul_one]
  rw [show walshDyadicSquareFun h = fun x ↦ ∑' r : ℕ, ENNReal.ofReal (term r x) from
      funext (walshDyadicSquareFun_def h),
    lintegral_tsum fun r ↦ (hmeas_term r).aemeasurable, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m ↦ ?_
  have hint_term : ∀ r : ℕ, IntegrableOn (term r) (Set.Ico (0 : ℝ) 1) volume := fun r ↦
    Integrable.const_mul (integrable_finsetSum _ fun v _ ↦ hint_sq r v) _
  have hsum_eq :
      ∑ r ∈ Finset.range m, ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (term r x) =
        ENNReal.ofReal (∑ r ∈ Finset.range m, ∫ x in Set.Ico (0 : ℝ) 1, term r x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun r _ ↦ setIntegral_nonneg measurableSet_Ico fun x _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint_term r) (Eventually.of_forall fun x ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm_le : ∀ r : ℕ, ∫ x in Set.Ico (0 : ℝ) 1, term r x ≤
      ∑ k ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), walshCoeff h k ^ 2 := fun r ↦ by
    dsimp only [term]
    rw [integral_const_mul, integral_finsetSum _ fun v _ ↦ hint_sq r v]
    exact inv_two_pow_mul_sum_integral_sq_walshDyadicDiff_le h r
  exact (Finset.sum_le_sum fun r _ ↦ hterm_le r).trans (sum_range_sum_Ico_walshCoeff_sq_le hh m)

/-- Good-part weak-type `(1, 1)` estimate for `walshStrongCesaroMaximal` on
`unitCZGood f t₀` at threshold `lam > 4 * t₀` (`t₀ > 0`). -/
theorem mul_volume_walshStrongCesaroMaximal_unitCZGood_gt_le {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) {t₀ lam : ℝ}
    (ht₀ : 0 < t₀) (hlam : 4 * t₀ < lam) :
    ENNReal.ofReal (lam ^ 2 / 4 - 4 * t₀ ^ 2) *
        volume {x ∈ Set.Ico (0 : ℝ) 1 |
          ENNReal.ofReal lam < walshStrongCesaroMaximal (unitCZGood f t₀) x} ≤
      ENNReal.ofReal (2 * t₀) * ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |f x|) := by
  have hlam_pos : 0 < lam := by linarith
  have hδ_pos : 0 < lam ^ 2 / 4 - 4 * t₀ ^ 2 := by nlinarith
  let fLift : (Fin 1 → ℝ) → ℝ := fun y ↦ (Set.Ico (0 : ℝ) 1).indicator f (y 0)
  have hfLift_int : Integrable fLift volume :=
    ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 ((integrable_indicator_iff measurableSet_Ico).2 hf)
  let gLift := TauCeti.calderonZygmundGood fLift (ENNReal.ofReal t₀)
  have hgLift_int : Integrable gLift volume :=
    TauCeti.integrable_calderonZygmundGood hfLift_int (ENNReal.ofReal t₀)
  have hmp_symm := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hg_eq : unitCZGood f t₀ = gLift ∘ fun x : ℝ ↦ (fun _ : Fin 1 ↦ x) :=
    funext fun x ↦ unitCZGood_def f t₀ x
  have hg_int : IntegrableOn (unitCZGood f t₀) (Set.Ico (0 : ℝ) 1) volume := by
    rw [hg_eq]
    exact ((hmp_symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      hgLift_int).integrableOn
  have hg_ae_le : ∀ᵐ y ∂volume.restrict (Set.Ico (0 : ℝ) 1), |unitCZGood f t₀ y| ≤ 2 * t₀ := by
    have hae := TauCeti.ae_enorm_calderonZygmundGood_le (ι := Fin 1) hfLift_int
      (ne_of_gt (ENNReal.ofReal_pos.2 ht₀))
    have hae_R : ∀ᵐ x : ℝ, ‖unitCZGood f t₀ x‖ₑ ≤ ENNReal.ofReal (2 * t₀) := by
      have h1 := hmp_symm.quasiMeasurePreserving.ae (hae.mono fun y hy ↦ by
        simpa [Fintype.card_fin, pow_one, ENNReal.ofReal_mul zero_le_two] using hy)
      have hfun : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm =
          fun x : ℝ ↦ (fun _ : Fin 1 ↦ x) := rfl
      simpa [hg_eq, hfun] using h1
    refine ae_restrict_of_ae (hae_R.mono fun x hx ↦ ?_)
    rwa [← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two ht₀.le)] at hx
  have hg2_all : MemLp (unitCZGood f t₀) 2 volume := by
    have h2 := TauCeti.memLp_two_calderonZygmundGood (ι := Fin 1) hfLift_int
      (ne_of_gt (ENNReal.ofReal_pos.2 ht₀)) ENNReal.ofReal_ne_top
    rw [hg_eq]
    exact h2.comp_measurePreserving hmp_symm
  have hg_memLp : MemLp (unitCZGood f t₀) 2 unitIntervalVolume := by
    rw [unitIntervalVolume_eq_restrict_Ico]
    exact hg2_all.restrict _
  have hlint_fLift : ∫⁻ y : Fin 1 → ℝ, ‖fLift y‖ₑ =
      ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |f x|) := by
    have heq : ∫⁻ y : Fin 1 → ℝ, ‖fLift y‖ₑ =
        ∫⁻ x : ℝ, ‖(Set.Ico (0 : ℝ) 1).indicator f x‖ₑ :=
      (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _) (fun x ↦ ‖(Set.Ico (0 : ℝ) 1).indicator f x‖ₑ)
    have hcongr : (fun x : ℝ ↦ ‖(Set.Ico (0 : ℝ) 1).indicator f x‖ₑ) =
        (Set.Ico (0 : ℝ) 1).indicator (fun x ↦ ‖f x‖ₑ) := by
      ext x; by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [hx]
    rw [heq, hcongr, lintegral_indicator measurableSet_Ico]
    simp_rw [← ofReal_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    simp [Real.norm_eq_abs]
  have hg_sq_le : ∫ x in Set.Ico (0 : ℝ) 1, unitCZGood f t₀ x ^ 2 ≤
      2 * t₀ * ∫ x in Set.Ico (0 : ℝ) 1, |f x| := by
    have hsq := TauCeti.sq_eLpNorm_calderonZygmundGood_le (ι := Fin 1) hfLift_int
      (ne_of_gt (ENNReal.ofReal_pos.2 ht₀))
    simp only [Fintype.card_fin, pow_one, hlint_fLift] at hsq
    have hset_le : ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, unitCZGood f t₀ x ^ 2) ≤
        eLpNorm gLift 2 volume ^ 2 := by
      have h1 : eLpNorm (unitCZGood f t₀) 2 volume = eLpNorm gLift 2 volume := by
        rw [hg_eq]
        exact eLpNorm_comp_measurePreserving hgLift_int.aestronglyMeasurable hmp_symm
      have h2 := MemLp.eLpNorm_eq_integral_rpow_norm (p := 2) (by norm_num) (by norm_num) hg2_all
      have hfin : eLpNorm (unitCZGood f t₀) 2 volume ≠ ∞ := hg2_all.eLpNorm_lt_top.ne
      have htoReal : (eLpNorm (unitCZGood f t₀) 2 volume ^ 2).toReal =
          ∫ x : ℝ, unitCZGood f t₀ x ^ 2 := by
        simp only [Real.norm_eq_abs] at h2
        rw [ENNReal.toReal_pow, h2]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
          sq_nonneg _) _), ← Real.rpow_natCast, ← Real.rpow_mul
          (integral_nonneg fun _ ↦ sq_nonneg _)]
        norm_num
      rw [← h1, ← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hfin), htoReal]
      exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral hg2_all.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _))
    have hcomb := hset_le.trans hsq
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)] at hcomb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
  let E := {x ∈ Set.Ico (0 : ℝ) 1 |
    ENNReal.ofReal lam < walshStrongCesaroMaximal (unitCZGood f t₀) x}
  have hsub : E ⊆ {x ∈ Set.Ico (0 : ℝ) 1 |
      ENNReal.ofReal (lam ^ 2 / 4 - 4 * t₀ ^ 2) ≤
        walshDyadicSquareFun (unitCZGood f t₀) x} := by
    rintro x ⟨hxIco, hx_gt⟩
    refine ⟨hxIco, ?_⟩
    obtain ⟨m, hm⟩ := exists_dyadicBlock_sq_gt_of_lt_walshStrongCesaroMaximal hlam_pos hx_gt
    have hsq1 : ENNReal.ofReal (lam ^ 2 / 2) <
        ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹ *
          ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum (unitCZGood f t₀) k x ^ 2) :=
      (ENNReal.ofReal_lt_ofReal_iff ((by positivity : 0 < lam ^ 2 / 2).trans hm)).2 hm
    have hsq2 := ofReal_inv_two_pow_sum_sq_le_walshDyadicSquareFun hg_int hg_ae_le m hxIco
    have hlt := hsq1.trans_le hsq2
    have hB_eq : 2 * (2 * t₀) ^ 2 = 8 * t₀ ^ 2 := by ring
    rw [hB_eq] at hlt
    by_contra! hle
    have hsum_le : ENNReal.ofReal (8 * t₀ ^ 2) + 2 * walshDyadicSquareFun (unitCZGood f t₀) x ≤
        ENNReal.ofReal (lam ^ 2 / 2) := by
      calc ENNReal.ofReal (8 * t₀ ^ 2) + 2 * walshDyadicSquareFun (unitCZGood f t₀) x
          ≤ ENNReal.ofReal (8 * t₀ ^ 2) +
              2 * ENNReal.ofReal (lam ^ 2 / 4 - 4 * t₀ ^ 2) := by gcongr
        _ = ENNReal.ofReal (8 * t₀ ^ 2 + 2 * (lam ^ 2 / 4 - 4 * t₀ ^ 2)) := by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal (lam ^ 2 / 2) := by congr 1; ring
    exact not_lt_of_ge hsum_le hlt
  have hmarkov := mul_meas_ge_le_lintegral₀
    (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
    (measurable_walshDyadicSquareFun (unitCZGood f t₀)).aemeasurable
    (ENNReal.ofReal (lam ^ 2 / 4 - 4 * t₀ ^ 2))
  have hvol_le : volume E ≤ (volume.restrict (Set.Ico (0 : ℝ) 1))
      {x | ENNReal.ofReal (lam ^ 2 / 4 - 4 * t₀ ^ 2) ≤
        walshDyadicSquareFun (unitCZGood f t₀) x} := by
    rw [Measure.restrict_apply
      (measurableSet_le measurable_const (measurable_walshDyadicSquareFun _))]
    exact measure_mono fun x hx ↦ ⟨(hsub hx).2, (hsub hx).1⟩
  calc ENNReal.ofReal (lam ^ 2 / 4 - 4 * t₀ ^ 2) * volume E
      ≤ ENNReal.ofReal (lam ^ 2 / 4 - 4 * t₀ ^ 2) * (volume.restrict (Set.Ico (0 : ℝ) 1))
          {x | ENNReal.ofReal (lam ^ 2 / 4 - 4 * t₀ ^ 2) ≤
            walshDyadicSquareFun (unitCZGood f t₀) x} :=
        mul_le_mul_of_nonneg_left hvol_le zero_le
    _ ≤ ∫⁻ x in Set.Ico (0 : ℝ) 1, walshDyadicSquareFun (unitCZGood f t₀) x := hmarkov
    _ ≤ ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, unitCZGood f t₀ x ^ 2) :=
        setLIntegral_walshDyadicSquareFun_le hg_memLp
    _ ≤ ENNReal.ofReal (2 * t₀ * ∫ x in Set.Ico (0 : ℝ) 1, |f x|) :=
        ENNReal.ofReal_le_ofReal hg_sq_le
    _ = ENNReal.ofReal (2 * t₀) * ENNReal.ofReal (∫ x in Set.Ico (0 : ℝ) 1, |f x|) :=
        ENNReal.ofReal_mul (by positivity)

end DyadicSquareFunction

section UnitCalderonZygmundBadSeries

private def czCubeOfLevelIndex (s j : ℕ) : ℤ × (Fin 1 → ℤ) :=
  (-(s : ℤ), fun _ : Fin 1 ↦ (j : ℤ))

private abbrev czUnitLift (f : ℝ → ℝ) (y : Fin 1 → ℝ) : ℝ :=
  (Set.Ico (0 : ℝ) 1).indicator f (y 0)

private lemma integrable_czUnitLift {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) :
    Integrable (czUnitLift f) volume :=
  ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 ((integrable_indicator_iff measurableSet_Ico).2 hf)

private lemma unitCZCubes_eq_calderonZygmundCubes (f : ℝ → ℝ) (t₀ : ℝ) :
    unitCZCubes f t₀ =
      TauCeti.calderonZygmundCubes (fun y : Fin 1 → ℝ ↦ ‖czUnitLift f y‖ₑ) (ENNReal.ofReal t₀) :=
  unitCZCubes_def f t₀

private lemma subsingleton_support_unitCZBad (f : ℝ → ℝ) (t₀ x : ℝ) :
    (Function.support fun q : unitCZCubes f t₀ ↦ unitCZBad f q.val x).Subsingleton := by
  have hsub := TauCeti.subsingleton_support_calderonZygmundBad (czUnitLift f) (ENNReal.ofReal t₀)
    (fun _ : Fin 1 ↦ x)
  intro q₁ hq₁ q₂ hq₂
  have he : unitCZCubes f t₀ =
      TauCeti.calderonZygmundCubes (fun y : Fin 1 → ℝ ↦ ‖czUnitLift f y‖ₑ) (ENNReal.ofReal t₀) :=
    unitCZCubes_eq_calderonZygmundCubes f t₀
  have hm₁ : (⟨q₁.val, he ▸ q₁.property⟩ : TauCeti.calderonZygmundCubes _ _) ∈ Function.support
      (fun q : TauCeti.calderonZygmundCubes (fun y : Fin 1 → ℝ ↦ ‖czUnitLift f y‖ₑ)
        (ENNReal.ofReal t₀) ↦ TauCeti.calderonZygmundBad (czUnitLift f) q (fun _ ↦ x)) :=
    Function.mem_support.2 (by simpa only [unitCZBad_def] using Function.mem_support.1 hq₁)
  have hm₂ : (⟨q₂.val, he ▸ q₂.property⟩ : TauCeti.calderonZygmundCubes _ _) ∈ Function.support
      (fun q : TauCeti.calderonZygmundCubes (fun y : Fin 1 → ℝ ↦ ‖czUnitLift f y‖ₑ)
        (ENNReal.ofReal t₀) ↦ TauCeti.calderonZygmundBad (czUnitLift f) q (fun _ ↦ x)) :=
    Function.mem_support.2 (by simpa only [unitCZBad_def] using Function.mem_support.1 hq₂)
  exact Subtype.ext (congrArg (Subtype.val : TauCeti.calderonZygmundCubes _ _ → _)
    (hsub hm₁ hm₂))

/-- Finite set of one-dimensional Calderón–Zygmund cubes of `f` at height `t₀` with dyadic
refinement level `< m`. -/
def unitCZBadCubesLt (f : ℝ → ℝ) (t₀ : ℝ) (m : ℕ) : Finset (ℤ × (Fin 1 → ℤ)) := by
  classical
  exact (Finset.range m).biUnion fun s ↦
    ((Finset.range (2 ^ s)).filter (fun j ↦ czCubeOfLevelIndex s j ∈ unitCZCubes f t₀)).image
      (czCubeOfLevelIndex s)

/-- Total Calderón–Zygmund bad-part series `∑' q ∈ unitCZCubes f t₀, unitCZBad f q x`. -/
def unitCZBadSum (f : ℝ → ℝ) (t₀ : ℝ) (x : ℝ) : ℝ :=
  ∑' q : unitCZCubes f t₀, unitCZBad f q.val x

theorem unitCZBadSum_def (f : ℝ → ℝ) (t₀ : ℝ) (x : ℝ) :
    unitCZBadSum f t₀ x = ∑' q : unitCZCubes f t₀, unitCZBad f q.val x := (rfl)

/-- Level-`< m` truncated Calderón–Zygmund bad-part sum on `[0, 1)`. -/
def unitCZBadTrunc (f : ℝ → ℝ) (t₀ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ unitCZBadCubesLt f t₀ m, unitCZBad f q x

theorem unitCZBadTrunc_def (f : ℝ → ℝ) (t₀ : ℝ) (m : ℕ) (x : ℝ) :
    unitCZBadTrunc f t₀ m x = ∑ q ∈ unitCZBadCubesLt f t₀ m, unitCZBad f q x := (rfl)

/-- Measurability of `unitCZInterval q`. -/
theorem measurableSet_unitCZInterval (q : ℤ × (Fin 1 → ℤ)) :
    MeasurableSet (unitCZInterval q) := by
  rw [unitCZInterval_def, dyadicIco_def]; exact measurableSet_Ico

/-- Dyadic-interval equality `unitCZInterval q = dyadicInterval1D (unitCZLevel q) (unitCZIndex q)`.
-/
theorem unitCZInterval_eq_dyadicInterval1D (q : ℤ × (Fin 1 → ℤ)) :
    unitCZInterval q = dyadicInterval1D (unitCZLevel q : ℤ) (unitCZIndex q : ℤ) := by
  rw [unitCZInterval_def, dyadicIco_def, dyadicInterval1D_def]
  ext x
  simp only [Int.cast_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Every cube in `unitCZBadCubesLt f t₀ m` belongs to `unitCZCubes f t₀` and has level `< m`. -/
theorem mem_unitCZBadCubesLt_sub {f : ℝ → ℝ} {t₀ : ℝ} {m : ℕ}
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZBadCubesLt f t₀ m) :
    q ∈ unitCZCubes f t₀ ∧ unitCZLevel q < m := by
  classical
  rw [unitCZBadCubesLt, Finset.mem_biUnion] at hq
  rcases hq with ⟨s, hs, hq_img⟩
  rw [Finset.mem_image] at hq_img
  rcases hq_img with ⟨j, hj, rfl⟩
  have hj' : j ∈ (Finset.range (2 ^ s)).filter
      (fun j ↦ czCubeOfLevelIndex s j ∈ unitCZCubes f t₀) := by convert hj
  rw [Finset.mem_filter] at hj'
  refine ⟨hj'.2, ?_⟩
  rw [unitCZLevel_def, czCubeOfLevelIndex, neg_neg, Int.toNat_natCast]
  exact Finset.mem_range.1 hs

/-- Membership characterization of `unitCZBadCubesLt f t₀ m`. -/
theorem mem_unitCZBadCubesLt_iff {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {m : ℕ} {q : ℤ × (Fin 1 → ℤ)} :
    q ∈ unitCZBadCubesLt f t₀ m ↔ q ∈ unitCZCubes f t₀ ∧ unitCZLevel q < m := by
  classical
  refine ⟨mem_unitCZBadCubesLt_sub, ?_⟩
  rintro ⟨hq, hlt⟩
  have hp := unitCZCube_props hf ht₀ hq
  have hq_eq : q = czCubeOfLevelIndex (unitCZLevel q) (unitCZIndex q) := by
    refine Prod.ext hp.2.2.1 ?_
    ext i; fin_cases i; exact hp.2.2.2.2.1.symm
  rw [unitCZBadCubesLt, Finset.mem_biUnion]
  refine ⟨unitCZLevel q, Finset.mem_range.2 hlt, Finset.mem_image.2 ⟨unitCZIndex q, ?_, hq_eq.symm⟩⟩
  have hmem : unitCZIndex q ∈ (Finset.range (2 ^ unitCZLevel q)).filter
      (fun j ↦ czCubeOfLevelIndex (unitCZLevel q) j ∈ unitCZCubes f t₀) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2.2.2.2.2.1, hq_eq ▸ hq⟩
  convert hmem

/-- Vanishing of `unitCZBad f q x` outside `unitCZInterval q`. -/
theorem unitCZBad_eq_zero_of_notMem {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀)
    {x : ℝ} (hx : x ∉ unitCZInterval q) :
    unitCZBad f q x = 0 := by
  rw [unitCZBad_def]
  refine TauCeti.calderonZygmundBad_of_notMem fun hx_cube ↦ hx ?_
  have hp := unitCZCube_props hf ht₀ hq
  rw [TauCeti.dyadicCube_eq_pi] at hx_cube
  rw [hp.2.2.2.2.2.2.1, dyadicInterval1D_def, ← hp.2.2.1]
  exact hx_cube 0 (Set.mem_univ 0)

/-- Zero integral property of each Calderón–Zygmund bad piece `unitCZBad f q` on `unitCZInterval q`.
-/
theorem integral_unitCZInterval_unitCZBad {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀) :
    ∫ x in unitCZInterval q, unitCZBad f q x = 0 := by
  have heq : (unitCZInterval q).indicator (unitCZBad f q) = unitCZBad f q := by
    ext x
    by_cases hx : x ∈ unitCZInterval q
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, unitCZBad_eq_zero_of_notMem hf ht₀ hq hx]
  rw [← integral_indicator (measurableSet_unitCZInterval q), heq]
  have hmp_symm := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hbad_eq : unitCZBad f q =
      fun x ↦ TauCeti.calderonZygmundBad (czUnitLift f) q
        ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x) :=
    funext fun x ↦ unitCZBad_def f q x
  rw [hbad_eq, ← (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding.integral_map,
    hmp_symm.map_eq]
  exact TauCeti.integral_calderonZygmundBad (czUnitLift f) q

private lemma dyadicCube_eq_unitCZInterval {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀) :
    TauCeti.dyadicCube q.1 q.2 = {z : Fin 1 → ℝ | z 0 ∈ unitCZInterval q} := by
  have hp := unitCZCube_props hf ht₀ hq
  rw [TauCeti.dyadicCube_eq_pi, hp.2.2.2.2.2.2.1, dyadicInterval1D_def, ← hp.2.2.1]
  ext z; simp

private lemma setLIntegral_czUnitLift_eq {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀) :
    ∫⁻ z in TauCeti.dyadicCube q.1 q.2, ‖czUnitLift f z‖ₑ =
      ∫⁻ y in unitCZInterval q, ‖f y‖ₑ := by
  have hp := unitCZCube_props hf ht₀ hq
  rw [dyadicCube_eq_unitCZInterval hf ht₀ hq]
  exact ((volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun x ↦ ‖(Set.Ico (0 : ℝ) 1).indicator f x‖ₑ) (unitCZInterval q)).trans
    (setLIntegral_congr_fun (measurableSet_unitCZInterval q) fun x hx ↦ by
      rw [Set.indicator_of_mem (hp.2.2.2.2.2.2.2 hx)])

/-- Global Lebesgue integrability of each Calderón–Zygmund bad piece `unitCZBad f q`. -/
theorem integrable_unitCZBad {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (q : ℤ × (Fin 1 → ℤ)) :
    Integrable (unitCZBad f q) volume := by
  have hbadLift := TauCeti.integrable_calderonZygmundBad (integrable_czUnitLift hf) q
  have hbad_eq : unitCZBad f q =
      TauCeti.calderonZygmundBad (czUnitLift f) q ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm :=
    funext fun x ↦ unitCZBad_def f q x
  rw [hbad_eq]
  exact ((volume_preserving_funUnique (Fin 1) ℝ).symm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 hbadLift

/-- Exact Calderón–Zygmund identity `unitCZBadSum f t₀ x = 1_{[0, 1)}(x) f(x) - unitCZGood f t₀ x`.
-/
theorem unitCZBadSum_eq_indicator_sub_unitCZGood (f : ℝ → ℝ) (t₀ : ℝ) (x : ℝ) :
    unitCZBadSum f t₀ x = (Set.Ico (0 : ℝ) 1).indicator f x - unitCZGood f t₀ x := by
  have hdec := TauCeti.calderonZygmundGood_add_tsum_calderonZygmundBad (czUnitLift f)
    (ENNReal.ofReal t₀) (fun _ : Fin 1 ↦ x)
  have he : unitCZCubes f t₀ =
      TauCeti.calderonZygmundCubes (fun y : Fin 1 → ℝ ↦ ‖czUnitLift f y‖ₑ) (ENNReal.ofReal t₀) :=
    unitCZCubes_eq_calderonZygmundCubes f t₀
  have heq : (∑' q : TauCeti.calderonZygmundCubes (fun y : Fin 1 → ℝ ↦ ‖czUnitLift f y‖ₑ)
        (ENNReal.ofReal t₀), TauCeti.calderonZygmundBad (czUnitLift f) q.val (fun _ ↦ x)) =
      unitCZBadSum f t₀ x := by
    have hswap : ∀ (S₁ S₂ : Set (ℤ × (Fin 1 → ℤ))) (_ : S₁ = S₂) (g : ℤ × (Fin 1 → ℤ) → ℝ),
        (∑' q : S₁, g q.val) = ∑' q : S₂, g q.val := by
      rintro S _ rfl _; rfl
    rw [unitCZBadSum_def]
    simp only [unitCZBad_def]
    exact (hswap _ _ he (fun q ↦ TauCeti.calderonZygmundBad (czUnitLift f) q (fun _ ↦ x))).symm
  rw [← unitCZGood_def f t₀ x, heq] at hdec
  dsimp only [czUnitLift] at hdec
  linarith

/-- Global Lebesgue integrability of `unitCZBadSum f t₀`. -/
theorem integrable_unitCZBadSum {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (t₀ : ℝ) :
    Integrable (unitCZBadSum f t₀) volume := by
  rw [show unitCZBadSum f t₀ = fun x ↦ (Set.Ico (0 : ℝ) 1).indicator f x - unitCZGood f t₀ x from
    funext (unitCZBadSum_eq_indicator_sub_unitCZGood f t₀)]
  have hgLift :=
    TauCeti.integrable_calderonZygmundGood (integrable_czUnitLift hf) (ENNReal.ofReal t₀)
  have hg_eq : unitCZGood f t₀ =
      TauCeti.calderonZygmundGood (czUnitLift f) (ENNReal.ofReal t₀) ∘
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := funext (unitCZGood_def f t₀)
  have hg_int : Integrable (unitCZGood f t₀) volume := by
    rw [hg_eq]
    exact ((volume_preserving_funUnique (Fin 1) ℝ).symm.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hgLift
  exact ((integrable_indicator_iff measurableSet_Ico).2 hf).sub hg_int

/-- Pointwise extended-norm identity `‖unitCZBadSum f t₀ x‖ₑ = ∑' q, ‖unitCZBad f q x‖ₑ`. -/
theorem enorm_unitCZBadSum_eq_tsum (f : ℝ → ℝ) (t₀ : ℝ) (x : ℝ) :
    ‖unitCZBadSum f t₀ x‖ₑ = ∑' q : unitCZCubes f t₀, ‖unitCZBad f q.val x‖ₑ := by
  have hsub := subsingleton_support_unitCZBad f t₀ x
  by_cases hex : ∃ q₀ : unitCZCubes f t₀, unitCZBad f q₀.val x ≠ 0
  · obtain ⟨q₀, hq₀⟩ := hex
    have hzero : ∀ q : unitCZCubes f t₀, q ≠ q₀ → unitCZBad f q.val x = 0 := fun q hne ↦ by
      by_contra hnz
      exact hne (hsub hnz hq₀)
    rw [show unitCZBadSum f t₀ x = unitCZBad f q₀.val x from tsum_eq_single q₀ hzero,
      tsum_eq_single q₀ fun q hne ↦ by simp [hzero q hne]]
  · push Not at hex
    simp [unitCZBadSum_def, hex]

/-- Pointwise domination `|unitCZBadTrunc f t₀ m x| ≤ |unitCZBadSum f t₀ x|`. -/
theorem abs_unitCZBadTrunc_le_abs_unitCZBadSum (f : ℝ → ℝ) (t₀ : ℝ) (m : ℕ) (x : ℝ) :
    |unitCZBadTrunc f t₀ m x| ≤ |unitCZBadSum f t₀ x| := by
  have hsub := subsingleton_support_unitCZBad f t₀ x
  by_cases hex : ∃ q₀ : unitCZCubes f t₀, unitCZBad f q₀.val x ≠ 0
  · obtain ⟨q₀, hq₀⟩ := hex
    have hzero : ∀ q ∈ unitCZCubes f t₀, q ≠ q₀.val → unitCZBad f q x = 0 := fun q hq hne ↦ by
      by_contra hnz
      exact hne (congrArg Subtype.val (hsub (x := ⟨q, hq⟩) hnz hq₀))
    rw [show unitCZBadSum f t₀ x = unitCZBad f q₀.val x from
      tsum_eq_single q₀ fun q hne ↦ hzero q.val q.property (fun h ↦ hne (Subtype.ext h))]
    by_cases hmem : q₀.val ∈ unitCZBadCubesLt f t₀ m
    · rw [show unitCZBadTrunc f t₀ m x = unitCZBad f q₀.val x from Finset.sum_eq_single q₀.val
        (fun q hq hne ↦ hzero q (mem_unitCZBadCubesLt_sub hq).1 hne) (fun h ↦ absurd hmem h)]
    · rw [show unitCZBadTrunc f t₀ m x = 0 from Finset.sum_eq_zero fun q hq ↦
        hzero q (mem_unitCZBadCubesLt_sub hq).1 (fun h ↦ hmem (h ▸ hq)), abs_zero]
      exact abs_nonneg _
  · push Not at hex
    rw [show unitCZBadTrunc f t₀ m x = 0 from
      Finset.sum_eq_zero fun q hq ↦ hex ⟨q, (mem_unitCZBadCubesLt_sub hq).1⟩, abs_zero]
    exact abs_nonneg _

/-- Cubewise $L^1$ bound `∫⁻_{I_q} ‖b_q‖ₑ ≤ 2 ∫⁻_{I_q} ‖f‖ₑ`. -/
theorem lintegral_enorm_unitCZBad_le {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀) :
    ∫⁻ y in unitCZInterval q, ‖unitCZBad f q y‖ₑ ≤ 2 * ∫⁻ y in unitCZInterval q, ‖f y‖ₑ := by
  have hbad_eq : (fun y ↦ ‖unitCZBad f q y‖ₑ) =
      fun y ↦ ‖TauCeti.calderonZygmundBad (czUnitLift f) q
        ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm y)‖ₑ :=
    funext fun y ↦ congrArg (‖·‖ₑ) (unitCZBad_def f q y)
  calc ∫⁻ y in unitCZInterval q, ‖unitCZBad f q y‖ₑ
      ≤ ∫⁻ y : ℝ, ‖unitCZBad f q y‖ₑ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z : Fin 1 → ℝ, ‖TauCeti.calderonZygmundBad (czUnitLift f) q z‖ₑ := by
        rw [hbad_eq]
        exact (volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)
          (fun z ↦ ‖TauCeti.calderonZygmundBad (czUnitLift f) q z‖ₑ)
    _ ≤ 2 * ∫⁻ z in TauCeti.dyadicCube q.1 q.2, ‖czUnitLift f z‖ₑ :=
        TauCeti.lintegral_enorm_calderonZygmundBad_le (czUnitLift f) q
    _ = 2 * ∫⁻ y in unitCZInterval q, ‖f y‖ₑ := by
        rw [setLIntegral_czUnitLift_eq hf ht₀ hq]

/-- Cubewise $L^1$ height bound `∫⁻_{I_q} ‖b_q‖ₑ ≤ 4 t₀ · 2^{-s_q}`. -/
theorem lintegral_enorm_unitCZBad_le_four_mul {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀) :
    ∫⁻ y in unitCZInterval q, ‖unitCZBad f q y‖ₑ ≤
      ENNReal.ofReal (4 * t₀) * ENNReal.ofReal ((2 : ℝ) ^ (-(unitCZLevel q : ℤ))) := by
  have havg := TauCeti.setLAverage_le_of_mem_calderonZygmundCubes
    (g := fun y : Fin 1 → ℝ ↦ ‖czUnitLift f y‖ₑ) (t := ENNReal.ofReal t₀)
    (unitCZCubes_eq_calderonZygmundCubes f t₀ ▸ hq)
  simp only [Fintype.card_fin, pow_one] at havg
  have hvol_cube : volume (TauCeti.dyadicCube q.1 q.2) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(unitCZLevel q : ℤ))) := by
    rw [dyadicCube_eq_unitCZInterval hf ht₀ hq]
    exact ((volume_preserving_funUnique (Fin 1) ℝ).measure_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) (unitCZInterval q)).trans
      (by rw [unitCZInterval_eq_dyadicInterval1D, volume_dyadicInterval1D])
  have hvol_ne_top : volume (TauCeti.dyadicCube q.1 q.2) ≠ ∞ := by
    rw [hvol_cube]; exact ENNReal.ofReal_ne_top
  rw [setLAverage_eq,
    ENNReal.div_le_iff_le_mul
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top))
      (Or.inl hvol_ne_top),
    hvol_cube, setLIntegral_czUnitLift_eq hf ht₀ hq] at havg
  calc ∫⁻ y in unitCZInterval q, ‖unitCZBad f q y‖ₑ
      ≤ 2 * ∫⁻ y in unitCZInterval q, ‖f y‖ₑ := lintegral_enorm_unitCZBad_le hf ht₀ hq
    _ ≤ 2 * (2 * ENNReal.ofReal t₀ * ENNReal.ofReal ((2 : ℝ) ^ (-(unitCZLevel q : ℤ)))) :=
        mul_le_mul_of_nonneg_left havg zero_le
    _ = ENNReal.ofReal (4 * t₀) * ENNReal.ofReal ((2 : ℝ) ^ (-(unitCZLevel q : ℤ))) := by
        rw [← mul_assoc, ← mul_assoc]; congr 1
        rw [show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]

/-- Equality between `[0, 1)` and `unitCZInterval q` set $L^1$ norms of `unitCZBad f q`. -/
theorem setLIntegral_Ico_enorm_unitCZBad_eq {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀) :
    ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖unitCZBad f q y‖ₑ =
      ∫⁻ y in unitCZInterval q, ‖unitCZBad f q y‖ₑ := by
  have hp := unitCZCube_props hf ht₀ hq
  rw [← lintegral_indicator measurableSet_Ico,
    ← lintegral_indicator (measurableSet_unitCZInterval q)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hyq : y ∈ unitCZInterval q
  · rw [Set.indicator_of_mem hyq, Set.indicator_of_mem (hp.2.2.2.2.2.2.2 hyq)]
  · by_cases hyI : y ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hyI, Set.indicator_of_notMem hyq,
        unitCZBad_eq_zero_of_notMem hf ht₀ hq hyq, eNorm_zero]
    · rw [Set.indicator_of_notMem hyI, Set.indicator_of_notMem hyq]

/-- Summable $L^1$ bound `∑' q, ∫⁻_{I_q} ‖b_q‖ₑ ≤ 2 ∫⁻_{[0, 1)} ‖f‖ₑ`. -/
theorem tsum_lintegral_enorm_unitCZBad_le {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀) :
    ∑' q : unitCZCubes f t₀, ∫⁻ y in unitCZInterval q.val, ‖unitCZBad f q.val y‖ₑ ≤
      2 * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ := by
  have : Countable (unitCZCubes f t₀) := (Set.to_countable _).to_subtype
  have hdisj : Pairwise (Function.onFun Disjoint fun q : unitCZCubes f t₀ ↦ unitCZInterval q.val) :=
    fun q₁ q₂ hne ↦ pairwiseDisjoint_unitCZInterval hf ht₀ q₁.property q₂.property (fun h ↦ hne
        (Subtype.ext h))
  calc ∑' q : unitCZCubes f t₀, ∫⁻ y in unitCZInterval q.val, ‖unitCZBad f q.val y‖ₑ
      ≤ ∑' q : unitCZCubes f t₀, (2 * ∫⁻ y in unitCZInterval q.val, ‖f y‖ₑ) :=
        tsum_le_tsum fun q ↦ lintegral_enorm_unitCZBad_le hf ht₀ q.property
    _ = 2 * ∑' q : unitCZCubes f t₀, ∫⁻ y in unitCZInterval q.val, ‖f y‖ₑ := ENNReal.tsum_mul_left
    _ = 2 * ∫⁻ y in ⋃ q : unitCZCubes f t₀, unitCZInterval q.val, ‖f y‖ₑ := by
        rw [← lintegral_iUnion
            (fun q : unitCZCubes f t₀ ↦ measurableSet_unitCZInterval q.val) hdisj]
    _ ≤ 2 * ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖f y‖ₑ := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_set fun y hy ↦ ?_) zero_le
        obtain ⟨q, hyq⟩ := Set.mem_iUnion.1 hy
        exact (unitCZCube_props hf ht₀ q.property).2.2.2.2.2.2.2 hyq

/-- Termwise commutation of Walsh–Fourier coefficients with `unitCZBadSum f t₀`. -/
theorem walshCoeff_unitCZBadSum_eq {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀) (r : ℕ) :
    walshCoeff (unitCZBadSum f t₀) r =
        ∑' q : unitCZCubes f t₀, walshCoeff (unitCZBad f q.val) r := by
  have : Countable (unitCZCubes f t₀) := (Set.to_countable _).to_subtype
  have heq_mul : (fun x ↦ unitCZBadSum f t₀ x * walshFun r x) =
      fun x ↦ ∑' q : unitCZCubes f t₀, unitCZBad f q.val x * walshFun r x :=
    funext fun x ↦ by dsimp only [unitCZBadSum]; exact tsum_mul_right.symm
  rw [walshCoeff_def, heq_mul]
  have haes : ∀ q : unitCZCubes f t₀,
      AEStronglyMeasurable (fun x ↦ unitCZBad f q.val x * walshFun r x)
        (volume.restrict (Set.Ico 0 1)) := fun q ↦
    (integrable_unitCZBad hf q.val).aestronglyMeasurable.restrict.mul
      (measurable_walshFun r).aestronglyMeasurable
  have hlint_ne : (∑' q : unitCZCubes f t₀,
      ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖unitCZBad f q.val x * walshFun r x‖ₑ) ≠ ⊤ := by
    have hterm : ∀ q : unitCZCubes f t₀,
        (∫⁻ x in Set.Ico (0 : ℝ) 1, ‖unitCZBad f q.val x * walshFun r x‖ₑ) =
          ∫⁻ x in unitCZInterval q.val, ‖unitCZBad f q.val x‖ₑ := fun q ↦ by
      rw [show (fun x ↦ ‖unitCZBad f q.val x * walshFun r x‖ₑ) = fun x ↦ ‖unitCZBad f q.val x‖ₑ from
        funext fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_walshFun, mul_one]]
      exact setLIntegral_Ico_enorm_unitCZBad_eq hf ht₀ q.property
    simp_rw [hterm]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf.2.ne)
      (tsum_lintegral_enorm_unitCZBad_le hf ht₀)
  simpa only [walshCoeff_def] using integral_tsum haes hlint_ne

/-- Cancellation of low-frequency Walsh coefficients (`r < 2^m ≤ 2^{s_q}`) of `unitCZBad f q`. -/
theorem walshCoeff_unitCZBad_eq_zero_of_lt {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀)
    {m r : ℕ} (hm : m ≤ unitCZLevel q) (hr : r < 2 ^ m) :
    walshCoeff (unitCZBad f q) r = 0 := by
  have hr_q : r < 2 ^ unitCZLevel q := hr.trans_le (Nat.pow_le_pow_right (by omega) hm)
  have hp := unitCZCube_props hf ht₀ hq
  rw [walshCoeff_def]
  have hcongr : (fun x ↦ unitCZBad f q x * walshFun r x) =
      (unitCZInterval q).indicator (fun x ↦ walshSign (unitCZLevel q) (unitCZIndex q) r *
        unitCZBad f q x) := by
    ext x
    by_cases hx : x ∈ unitCZInterval q
    · rw [Set.indicator_of_mem hx, mul_comm]; congr 1
      exact walshFun_on_dyadicIco (unitCZInterval_def q ▸ hx) hr_q
    · rw [Set.indicator_of_notMem hx, unitCZBad_eq_zero_of_notMem hf ht₀ hq hx, zero_mul]
  rw [hcongr, setIntegral_indicator (measurableSet_unitCZInterval q),
    Set.inter_eq_self_of_subset_right hp.2.2.2.2.2.2.2, integral_const_mul,
    integral_unitCZInterval_unitCZBad hf ht₀ hq, mul_zero]

/-- Exact dyadic partial-sum truncation identity
`S_k(unitCZBadSum f t₀) = S_k(unitCZBadTrunc f t₀ m)` for `k ≤ 2^m`. -/
theorem walshFunPartialSum_unitCZBadSum_eq_trunc {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    (m k : ℕ) (hk : k ≤ 2 ^ m) (x : ℝ) :
    walshFunPartialSum (unitCZBadSum f t₀) k x =
      walshFunPartialSum (unitCZBadTrunc f t₀ m) k x := by
  rw [walshFunPartialSum_def, walshFunPartialSum_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < 2 ^ m := (Finset.mem_range.1 hr).trans_le hk
  congr 1
  rw [walshCoeff_unitCZBadSum_eq hf ht₀ r]
  have hzero : ∀ q : unitCZCubes f t₀, q.val ∉ unitCZBadCubesLt f t₀ m →
      walshCoeff (unitCZBad f q.val) r = 0 := fun q hnq ↦ by
    have hge : m ≤ unitCZLevel q.val := by
      by_contra! hlt
      exact hnq ((mem_unitCZBadCubesLt_iff hf ht₀).2 ⟨q.property, hlt⟩)
    exact walshCoeff_unitCZBad_eq_zero_of_lt hf ht₀ q.property hge hr_lt
  let toCube : {x // x ∈ unitCZBadCubesLt f t₀ m} → unitCZCubes f t₀ :=
    fun q ↦ ⟨q.val, (mem_unitCZBadCubesLt_sub q.property).1⟩
  have hinj : Function.Injective toCube :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : unitCZCubes f t₀ → _) h)
  let F : Finset (unitCZCubes f t₀) := (unitCZBadCubesLt f t₀ m).attach.map ⟨toCube, hinj⟩
  have htail : ∀ q ∉ F, walshCoeff (unitCZBad f q.val) r = 0 := fun q hnq ↦
    hzero q fun hm ↦ hnq (Finset.mem_map.2 ⟨⟨q.val, hm⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
  rw [tsum_eq_sum htail, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, toCube]
  rw [Finset.sum_attach (unitCZBadCubesLt f t₀ m) (fun q ↦ walshCoeff (unitCZBad f q) r),
    show unitCZBadTrunc f t₀ m = fun y ↦ ∑ q ∈ unitCZBadCubesLt f t₀ m, unitCZBad f q y from
      funext (unitCZBadTrunc_def f t₀ m)]
  exact (walshCoeff_finset_sum (unitCZBadCubesLt f t₀ m) (fun q y ↦ unitCZBad f q y)
    (fun q _ ↦ (integrable_unitCZBad hf q).integrableOn) r).symm

/-- If `x ∈ [0, 1) \ Ω` and a fine interval `I_{m, k}` lies inside both `dyadicBlock ℓ x` and a
cube `unitCZInterval q`, then `ℓ < unitCZLevel q` and `unitCZInterval q ⊆ dyadicBlock ℓ x`. -/
theorem dyadicInterval1D_subset_dyadicBlock_of_notMem {f : ℝ → ℝ} {t₀ : ℝ}
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hx_not : x ∉ ⋃ q ∈ unitCZCubes f t₀, unitCZInterval q)
    {q : ℤ × (Fin 1 → ℤ)} (hq : q ∈ unitCZCubes f t₀) {ℓ m k : ℕ}
    (hsub_blk : dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ dyadicBlock ℓ x)
    (hsub_q : dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ unitCZInterval q) :
    ℓ < unitCZLevel q ∧ unitCZInterval q ⊆ dyadicBlock ℓ x := by
  have hz_mem : (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∈ dyadicInterval1D (m : ℤ) (k : ℤ) := by
    rw [mem_dyadicInterval1D]
    exact ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _)⟩
  have hne : (unitCZInterval q ∩ dyadicBlock ℓ x).Nonempty := ⟨_, hsub_q hz_mem, hsub_blk hz_mem⟩
  have hblk_eq : dyadicBlock ℓ x = dyadicInterval1D (ℓ : ℤ) (⌊(2 : ℝ) ^ ℓ * x⌋₊ : ℤ) := by
    rw [dyadicBlock_def, dyadicIco_def, dyadicInterval1D_def]
    ext z; simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
  rcases le_or_gt (unitCZLevel q) ℓ with hle | hlt
  · exfalso
    rw [unitCZInterval_eq_dyadicInterval1D, hblk_eq] at hne
    rcases dyadicInterval1D_subset_or_disjoint (ℓ := (unitCZLevel q : ℤ)) (ℓ' := (ℓ : ℤ))
        (a := (unitCZIndex q : ℤ)) (a' := (⌊(2 : ℝ) ^ ℓ * x⌋₊ : ℤ)) (by exact_mod_cast hle) with
      hsub' | hdisj
    · apply hx_not; refine Set.mem_iUnion₂.2 ⟨q, hq, ?_⟩
      rw [unitCZInterval_eq_dyadicInterval1D]; exact hsub' (hblk_eq ▸ mem_dyadicBlock_self hx)
    · exact hne.ne_empty (Set.disjoint_iff_inter_eq_empty.1 hdisj.symm)
  · refine ⟨hlt, ?_⟩
    rw [unitCZInterval_eq_dyadicInterval1D, hblk_eq] at hne ⊢
    rcases dyadicInterval1D_subset_or_disjoint (ℓ := (ℓ : ℤ)) (ℓ' := (unitCZLevel q : ℤ))
        (a := (⌊(2 : ℝ) ^ ℓ * x⌋₊ : ℤ)) (a' := (unitCZIndex q : ℤ)) (by exact_mod_cast hlt.le) with
      hsub' | hdisj
    · exact hsub'
    · exact False.elim (hne.ne_empty (Set.disjoint_iff_inter_eq_empty.1 hdisj))

/-- Whenever `∫_{I_{m, k}} |unitCZBadTrunc f t₀ m| > 0`, there exists a unique cube
`q ∈ unitCZBadCubesLt f t₀ m` containing `dyadicInterval1D m k`. -/
theorem exists_unique_unitCZBadCubesLt_of_integral_pos {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume)
    {t₀ : ℝ} (ht₀ : ∫ x in Set.Ico (0 : ℝ) 1, |f x| < t₀)
    {m k : ℕ}
    (hpos : 0 < ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z|) :
    ∃! q ∈ unitCZBadCubesLt f t₀ m, dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ unitCZInterval q := by
  have hex :
      ∃ q ∈ unitCZBadCubesLt f t₀ m, dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ unitCZInterval q := by
    by_contra! hnone
    have hzero : ∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |unitCZBadTrunc f t₀ m z| = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
      rw [abs_eq_zero, unitCZBadTrunc_def]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hq_props := mem_unitCZBadCubesLt_sub hq
      have hdisj : Disjoint (dyadicInterval1D (m : ℤ) (k : ℤ)) (unitCZInterval q) := by
        rw [unitCZInterval_eq_dyadicInterval1D]
        rcases dyadicInterval1D_subset_or_disjoint (ℓ := (unitCZLevel q : ℤ)) (ℓ' := (m : ℤ))
            (a := (unitCZIndex q : ℤ)) (a' := (k : ℤ)) (by exact_mod_cast hq_props.2.le) with
          hsub | hdisj
        · exact False.elim (hnone q hq (unitCZInterval_eq_dyadicInterval1D q ▸ hsub))
        · exact hdisj
      exact unitCZBad_eq_zero_of_notMem hf ht₀ hq_props.1 (Set.disjoint_left.1 hdisj hz)
    linarith
  obtain ⟨q, hq, hsub⟩ := hex
  refine ⟨q, ⟨hq, hsub⟩, fun q' ⟨hq', hsub'⟩ ↦ ?_⟩
  by_contra! hne
  have hdisj := pairwiseDisjoint_unitCZInterval hf ht₀
    (mem_unitCZBadCubesLt_sub hq').1 (mem_unitCZBadCubesLt_sub hq).1 hne
  have hz_mem : (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∈ dyadicInterval1D (m : ℤ) (k : ℤ) := by
    rw [mem_dyadicInterval1D]
    exact ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _)⟩
  exact Set.disjoint_left.1 hdisj (hsub' hz_mem) (hsub hz_mem)

end UnitCalderonZygmundBadSeries

end PaperLib.Analysis.WalshFourier
