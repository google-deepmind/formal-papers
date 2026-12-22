module

public import PaperLib.Analysis.DiscreteHarmonic.Maximal
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt

import Mathlib.Analysis.MeanInequalities

/-!
# Discrete Fractional Maximal Operators and Discrete Riesz Potentials on `ℤ`

Definitions, algebraic properties, order-`0` specialization, central–noncentral comparability,
power-sum and off-diagonal kernel smoothness estimates, and Hedberg–Welland dyadic splitting and
geometric-mean domination for the discrete fractional maximal operators $M_\alpha$,
$\overline{M}_\alpha$ and the discrete Riesz potential $I_\alpha$ on $\mathbb{Z}$.

## Main declarations

* `MeasureTheory.discreteIntFractionalMaximalENorm`, `MeasureTheory.discreteIntFractionalMaximal`,
  `MeasureTheory.noncentralDiscreteIntFractionalMaximalENorm`,
  `MeasureTheory.noncentralDiscreteIntFractionalMaximal`, `MeasureTheory.discreteIntRieszPotential`:
  centered and noncentral discrete fractional maximal operators and discrete Riesz potential.
* `MeasureTheory.discreteIntFractionalMaximalENorm_zero_eq`,
  `MeasureTheory.discreteIntFractionalMaximal_zero_eq`,
  `MeasureTheory.discreteIntFractionalMaximalENorm_le_noncentral`,
  `MeasureTheory.discreteIntFractionalMaximal_le_noncentral`,
  `MeasureTheory.noncentralDiscreteIntFractionalMaximalENorm_le_two_rpow_mul`,
  `MeasureTheory.noncentralDiscreteIntFractionalMaximal_le_two_rpow_mul`,
  `MeasureTheory.discreteIntFractionalMaximal_comparable`: order-`0` identification and
  central–noncentral comparability $M_\alpha \le \overline{M}_\alpha \le 2^{1 - \alpha} M_\alpha$.
* `MeasureTheory.sum_Icc_rpow_sub_one_le`, `MeasureTheory.sum_Icc_rpow_sub_one_ge`,
  `MeasureTheory.sum_Ioc_inv_le_log`,
  `MeasureTheory.abs_rpow_sub_rpow_le_of_mem_symmInterval`,
  `MeasureTheory.abs_rpow_le_two_rpow_mul_center_of_not_mem`: power-sum bounds and off-diagonal
  Lipschitz smoothness for the discrete Riesz kernel $|k - i|^{\alpha - 1}$.
* `MeasureTheory.discreteIntRieszPotential_abs_le_dyadic_split`,
  `MeasureTheory.discreteIntRieszPotential_abs_le_geom_mean`,
  `MeasureTheory.discreteIntRieszPotential_abs_le_interp`: Hedberg–Welland dyadic splitting and
  pointwise geometric-mean / interpolation domination of $I_\alpha$ by $M_{\alpha_1}, M_{\alpha_2}$.

## References

* Xiong Hu, Xuebing Hao, Baode Li, *Endpoint estimates of discrete fractional operators on
  discrete weighted Lebesgue spaces*, arXiv:2412.19402 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Operator Definitions and Basic Calculus (`def:discrete-fractional-ops`) -/

/-- The $\mathbb{R}_{\ge 0\infty}$-valued centered discrete fractional maximal operator
$M_\alpha x(m) = \sup_{N \in \mathbb{N}} |S_{m, N}|^{\alpha - 1} \sum_{k \in S_{m, N}} |x(k)|$. -/
@[expose] noncomputable def discreteIntFractionalMaximalENorm (α : ℝ) (x : ℤ → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal
    ((∑ k ∈ discreteSymmInterval m N, |x k|) /
      ((discreteSymmInterval m N).card : ℝ) ^ (1 - α))

/-- The real-valued centered discrete fractional maximal operator $M_\alpha x(m)$. -/
@[expose] noncomputable def discreteIntFractionalMaximal (α : ℝ) (x : ℤ → ℝ) (m : ℤ) : ℝ :=
  (discreteIntFractionalMaximalENorm α x m).toReal

/-- The $\mathbb{R}_{\ge 0\infty}$-valued noncentral discrete fractional maximal operator
$\overline{M}_\alpha x(m) = \sup_{J \ni m} |J|^{\alpha - 1} \sum_{k \in J} |x(k)|$. -/
@[expose] noncomputable def noncentralDiscreteIntFractionalMaximalENorm (α : ℝ) (x : ℤ → ℝ)
    (m : ℤ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
    ENNReal.ofReal ((∑ k ∈ J, |x k|) / (J.card : ℝ) ^ (1 - α))

/-- The real-valued noncentral discrete fractional maximal operator $\overline{M}_\alpha x(m)$. -/
@[expose] noncomputable def noncentralDiscreteIntFractionalMaximal (α : ℝ) (x : ℤ → ℝ)
    (m : ℤ) : ℝ :=
  (noncentralDiscreteIntFractionalMaximalENorm α x m).toReal

/-- The discrete Riesz potential $I_\alpha x(k) = \sum_{i \ne k} x(i) / |k - i|^{1 - \alpha}$. -/
@[expose] noncomputable def discreteIntRieszPotential (α : ℝ) (x : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑' i : ℤ, if i = k then 0 else x i / ((k - i).natAbs : ℝ) ^ (1 - α)

theorem discreteIntFractionalMaximalENorm_def (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximalENorm α x m = ⨆ N : ℕ, ENNReal.ofReal
      ((∑ k ∈ discreteSymmInterval m N, |x k|) /
        ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) := rfl

theorem discreteIntFractionalMaximal_def (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximal α x m = (discreteIntFractionalMaximalENorm α x m).toReal := rfl

theorem noncentralDiscreteIntFractionalMaximalENorm_def (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    noncentralDiscreteIntFractionalMaximalENorm α x m =
      ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
        ENNReal.ofReal ((∑ k ∈ J, |x k|) / (J.card : ℝ) ^ (1 - α)) := rfl

theorem noncentralDiscreteIntFractionalMaximal_def (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    noncentralDiscreteIntFractionalMaximal α x m =
      (noncentralDiscreteIntFractionalMaximalENorm α x m).toReal := rfl

theorem discreteIntRieszPotential_def (α : ℝ) (x : ℤ → ℝ) (k : ℤ) :
    discreteIntRieszPotential α x k =
      ∑' i : ℤ, if i = k then 0 else x i / ((k - i).natAbs : ℝ) ^ (1 - α) := rfl

theorem discreteIntFractionalMaximal_nonneg (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    0 ≤ discreteIntFractionalMaximal α x m := ENNReal.toReal_nonneg

theorem noncentralDiscreteIntFractionalMaximal_nonneg (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    0 ≤ noncentralDiscreteIntFractionalMaximal α x m := ENNReal.toReal_nonneg

@[simp] theorem discreteIntFractionalMaximalENorm_zero (α : ℝ) (m : ℤ) :
    discreteIntFractionalMaximalENorm α 0 m = 0 := by
  simp [discreteIntFractionalMaximalENorm_def]

@[simp] theorem discreteIntFractionalMaximal_zero (α : ℝ) (m : ℤ) :
    discreteIntFractionalMaximal α 0 m = 0 := by
  simp [discreteIntFractionalMaximal_def]

@[simp] theorem noncentralDiscreteIntFractionalMaximalENorm_zero (α : ℝ) (m : ℤ) :
    noncentralDiscreteIntFractionalMaximalENorm α 0 m = 0 := by
  simp [noncentralDiscreteIntFractionalMaximalENorm_def]

@[simp] theorem noncentralDiscreteIntFractionalMaximal_zero (α : ℝ) (m : ℤ) :
    noncentralDiscreteIntFractionalMaximal α 0 m = 0 := by
  simp [noncentralDiscreteIntFractionalMaximal_def]

@[simp] theorem discreteIntRieszPotential_zero (α : ℝ) (k : ℤ) :
    discreteIntRieszPotential α 0 k = 0 := by
  simp [discreteIntRieszPotential_def]

theorem discreteIntFractionalMaximalENorm_add_le (α : ℝ) (x y : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximalENorm α (x + y) m ≤
      discreteIntFractionalMaximalENorm α x m + discreteIntFractionalMaximalENorm α y m := by
  rw [discreteIntFractionalMaximalENorm_def]
  refine iSup_le fun N ↦ ?_
  have hden : 0 ≤ ((discreteSymmInterval m N).card : ℝ) ^ (1 - α) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : ∑ k ∈ discreteSymmInterval m N, |(x + y) k| ≤
      (∑ k ∈ discreteSymmInterval m N, |x k|) + (∑ k ∈ discreteSymmInterval m N, |y k|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ abs_add_le (x k) (y k)
  calc ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |(x + y) k|) /
        ((discreteSymmInterval m N).card : ℝ) ^ (1 - α))
      ≤ ENNReal.ofReal (((∑ k ∈ discreteSymmInterval m N, |x k|) +
          (∑ k ∈ discreteSymmInterval m N, |y k|)) /
          ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsum hden)
    _ = ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |x k|) /
          ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) +
        ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |y k|) /
          ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) := by
        rw [add_div, ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hden)
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hden)]
    _ ≤ discreteIntFractionalMaximalENorm α x m + discreteIntFractionalMaximalENorm α y m := by
        rw [discreteIntFractionalMaximalENorm_def, discreteIntFractionalMaximalENorm_def]
        exact add_le_add
          (le_iSup (fun N ↦ ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |x k|) /
            ((discreteSymmInterval m N).card : ℝ) ^ (1 - α))) N)
          (le_iSup (fun N ↦ ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |y k|) /
            ((discreteSymmInterval m N).card : ℝ) ^ (1 - α))) N)

theorem discreteIntFractionalMaximalENorm_smul (α c : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximalENorm α (c • x) m =
      ENNReal.ofReal |c| * discreteIntFractionalMaximalENorm α x m := by
  simp only [discreteIntFractionalMaximalENorm_def, Pi.smul_apply, smul_eq_mul, abs_mul,
    ← Finset.mul_sum, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg c), ENNReal.mul_iSup]

theorem discreteIntFractionalMaximalENorm_mono_abs {α : ℝ} {x y : ℤ → ℝ}
    (hxy : ∀ k, |x k| ≤ |y k|) (m : ℤ) :
    discreteIntFractionalMaximalENorm α x m ≤ discreteIntFractionalMaximalENorm α y m := by
  refine iSup_mono fun N ↦ ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ ↦ hxy k) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem discreteIntFractionalMaximalENorm_le_of_summable {α : ℝ} (hα : α ≤ 1) {x : ℤ → ℝ}
    (hx : Summable (fun k ↦ |x k|)) (m : ℤ) :
    discreteIntFractionalMaximalENorm α x m ≤ ENNReal.ofReal (∑' k : ℤ, |x k|) := by
  refine iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_
  have hcard1 : (1 : ℝ) ≤ ((discreteSymmInterval m N).card : ℝ) := by
    rw [card_discreteSymmInterval]; push_cast; linarith
  have hden1 : (1 : ℝ) ≤ ((discreteSymmInterval m N).card : ℝ) ^ (1 - α) :=
    Real.one_le_rpow hcard1 (sub_nonneg.mpr hα)
  calc (∑ k ∈ discreteSymmInterval m N, |x k|) /
        ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)
      ≤ ∑ k ∈ discreteSymmInterval m N, |x k| :=
        div_le_self (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hden1
    _ ≤ ∑' k : ℤ, |x k| := hx.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)

theorem discreteIntFractionalMaximalENorm_lt_top_of_summable {α : ℝ} (hα : α ≤ 1) {x : ℤ → ℝ}
    (hx : Summable (fun k ↦ |x k|)) (m : ℤ) :
    discreteIntFractionalMaximalENorm α x m < ⊤ :=
  (discreteIntFractionalMaximalENorm_le_of_summable hα hx m).trans_lt ENNReal.ofReal_lt_top

theorem sum_abs_div_rpow_le_discreteIntFractionalMaximal {α : ℝ} {x : ℤ → ℝ} {m : ℤ}
    (hfin : discreteIntFractionalMaximalENorm α x m < ⊤) (N : ℕ) :
    (∑ k ∈ discreteSymmInterval m N, |x k|) / ((discreteSymmInterval m N).card : ℝ) ^ (1 - α) ≤
      discreteIntFractionalMaximal α x m := by
  have hle : ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |x k|) /
      ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) ≤
      discreteIntFractionalMaximalENorm α x m := by
    rw [discreteIntFractionalMaximalENorm_def]
    exact le_iSup (fun N ↦ ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |x k|) /
      ((discreteSymmInterval m N).card : ℝ) ^ (1 - α))) N
  have h := ENNReal.toReal_mono hfin.ne hle
  rwa [ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))] at h

theorem discreteIntRieszPotential_eq_sum_of_support {α : ℝ} {x : ℤ → ℝ} {S : Finset ℤ}
    (hx : ∀ i ∉ S, x i = 0) (k : ℤ) :
    discreteIntRieszPotential α x k =
      ∑ i ∈ S.erase k, x i / ((k - i).natAbs : ℝ) ^ (1 - α) := by
  rw [discreteIntRieszPotential_def, tsum_eq_sum (s := S.erase k)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  · intro i hi
    simp only [Finset.mem_erase, not_and_or, ne_eq, not_not] at hi
    rcases hi with rfl | hiS
    · simp
    · simp [hx i hiS]

theorem discreteIntRieszPotential_nonneg {α : ℝ} {x : ℤ → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ℤ) :
    0 ≤ discreteIntRieszPotential α x k := by
  rw [discreteIntRieszPotential_def]
  refine tsum_nonneg fun i ↦ ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hx i) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem discreteIntRieszPotential_abs_le {α : ℝ} {x : ℤ → ℝ} (k : ℤ)
    (hsum : Summable (fun i : ℤ ↦ |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) :
    |discreteIntRieszPotential α x k| ≤ discreteIntRieszPotential α (fun i ↦ |x i|) k := by
  rw [discreteIntRieszPotential_def, discreteIntRieszPotential_def]
  have hsum' : Summable (fun i : ℤ ↦
      if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
    refine Summable.of_norm_bounded hsum fun i ↦ ?_
    by_cases hik : i = k
    · rw [ite_eq_left hik, norm_zero]
      exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · rw [ite_eq_right hik, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have habs_eq : (fun i : ℤ ↦ ‖if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)‖) =
      fun i : ℤ ↦ if i = k then 0 else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
    ext i
    by_cases hik : i = k
    · rw [ite_eq_left hik, ite_eq_left hik, norm_zero]
    · rw [ite_eq_right hik, ite_eq_right hik, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  calc |∑' i : ℤ, if i = k then 0 else x i / ((k - i).natAbs : ℝ) ^ (1 - α)|
      = ‖∑' i : ℤ, if i = k then 0 else x i / ((k - i).natAbs : ℝ) ^ (1 - α)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' i : ℤ, ‖if i = k then 0 else x i / ((k - i).natAbs : ℝ) ^ (1 - α)‖ :=
        norm_tsum_le_tsum_norm hsum'.norm
    _ = ∑' i : ℤ, if i = k then 0 else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) :=
        congrArg tsum habs_eq

/-! ### 2. Order-Zero Specialization and Central–Noncentral Comparability -/

/-- At $\alpha = 0$, $M_0$ coincides with the discrete Hardy--Littlewood maximal operator. -/
@[simp] theorem discreteIntFractionalMaximalENorm_zero_eq (x : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximalENorm 0 x m = discreteMaximalENorm x m := by
  simp [discreteIntFractionalMaximalENorm_def, discreteMaximalENorm_def]

/-- Real-valued identification $M_0 x(m) = M x(m)$. -/
@[simp] theorem discreteIntFractionalMaximal_zero_eq (x : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximal 0 x m = discreteMaximal x m := by
  simp [discreteIntFractionalMaximal_def, discreteMaximal_def]

/-- Pointwise inequality $M_\alpha x(m) \le \overline{M}_\alpha x(m)$ in $\mathbb{R}_{\ge 0\infty}$.
-/
theorem discreteIntFractionalMaximalENorm_le_noncentral (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximalENorm α x m ≤
      noncentralDiscreteIntFractionalMaximalENorm α x m := by
  refine iSup_le fun N ↦ ?_
  exact le_iSup₂_of_le (discreteSymmInterval m N) (isDiscreteInterval_discreteSymmInterval m N)
    (le_iSup_of_le (self_mem_discreteSymmInterval m N) le_rfl)

/-- Pointwise inequality $M_\alpha x(m) \le \overline{M}_\alpha x(m)$ for $0 \le \alpha \le 1$
and summable $|x|$. -/
theorem discreteIntFractionalMaximal_le_noncentral {α : ℝ} (hα : α ≤ 1) {x : ℤ → ℝ}
    (hx : Summable (fun k ↦ |x k|)) (m : ℤ) :
    discreteIntFractionalMaximal α x m ≤ noncentralDiscreteIntFractionalMaximal α x m := by
  have hle : noncentralDiscreteIntFractionalMaximalENorm α x m ≤
      ENNReal.ofReal (∑' k : ℤ, |x k|) := by
    refine iSup_le fun J ↦ iSup_le fun hJ ↦ iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hcard1 : (1 : ℝ) ≤ (J.card : ℝ) := Nat.one_le_cast.mpr hJ.card_pos
    have hden1 : (1 : ℝ) ≤ (J.card : ℝ) ^ (1 - α) := Real.one_le_rpow hcard1 (sub_nonneg.mpr hα)
    calc (∑ k ∈ J, |x k|) / (J.card : ℝ) ^ (1 - α)
        ≤ ∑ k ∈ J, |x k| := div_le_self (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hden1
      _ ≤ ∑' k : ℤ, |x k| := hx.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)
  have hfin : noncentralDiscreteIntFractionalMaximalENorm α x m < ⊤ :=
    hle.trans_lt ENNReal.ofReal_lt_top
  exact ENNReal.toReal_mono hfin.ne (discreteIntFractionalMaximalENorm_le_noncentral α x m)

/-- Upper comparability $\overline{M}_\alpha x(m) \le 2^{1 - \alpha} M_\alpha x(m)$ for
$0 \le \alpha \le 1$ in $\mathbb{R}_{\ge 0\infty}$. -/
theorem noncentralDiscreteIntFractionalMaximalENorm_le_two_rpow_mul {α : ℝ} (hα : α ≤ 1)
    (x : ℤ → ℝ) (m : ℤ) :
    noncentralDiscreteIntFractionalMaximalENorm α x m ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * discreteIntFractionalMaximalENorm α x m := by
  refine iSup_le fun J ↦ iSup_le fun hJ ↦ iSup_le fun hmJ ↦ ?_
  rcases isDiscreteInterval_iff.mp hJ with ⟨a, b, hab, rfl⟩
  rw [Finset.mem_Icc] at hmJ
  let N : ℕ := max (m - a).toNat (b - m).toNat
  have hNa : m - a ≤ (N : ℤ) := by
    have : (m - a).toNat ≤ N := le_max_left _ _
    omega
  have hNb : b - m ≤ (N : ℤ) := by
    have : (b - m).toNat ≤ N := le_max_right _ _
    omega
  have hsub : Finset.Icc a b ⊆ discreteSymmInterval m N := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [mem_discreteSymmInterval]
    omega
  have hcard_le : ((discreteSymmInterval m N).card : ℝ) ≤ 2 * ((Finset.Icc a b).card : ℝ) := by
    rw [card_discreteSymmInterval, Int.card_Icc]
    have hNle : (N : ℤ) ≤ (m - a) + (b - m) := by
      dsimp [N]
      omega
    have hZ : ((2 * N + 1 : ℕ) : ℤ) ≤ 2 * (b + 1 - a).toNat := by omega
    exact_mod_cast hZ
  have hcardJ_pos : (0 : ℝ) < ((Finset.Icc a b).card : ℝ) :=
    Nat.cast_pos.mpr (by rw [Int.card_Icc]; omega)
  have hcardS_pos : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) := by
    rw [card_discreteSymmInterval]; positivity
  have hrpow_le : ((discreteSymmInterval m N).card : ℝ) ^ (1 - α) ≤
      (2 : ℝ) ^ (1 - α) * ((Finset.Icc a b).card : ℝ) ^ (1 - α) := by
    calc ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)
        ≤ (2 * ((Finset.Icc a b).card : ℝ)) ^ (1 - α) :=
          Real.rpow_le_rpow hcardS_pos.le hcard_le (sub_nonneg.mpr hα)
      _ = (2 : ℝ) ^ (1 - α) * ((Finset.Icc a b).card : ℝ) ^ (1 - α) :=
          Real.mul_rpow zero_le_two hcardJ_pos.le
  have hsum_le : ∑ k ∈ Finset.Icc a b, |x k| ≤ ∑ k ∈ discreteSymmInterval m N, |x k| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
  have hquot : (∑ k ∈ Finset.Icc a b, |x k|) / ((Finset.Icc a b).card : ℝ) ^ (1 - α) ≤
      (2 : ℝ) ^ (1 - α) * ((∑ k ∈ discreteSymmInterval m N, |x k|) /
        ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hcardJ_pos _)
      (Real.rpow_pos_of_pos hcardS_pos _)]
    calc (∑ k ∈ Finset.Icc a b, |x k|) * ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)
        ≤ (∑ k ∈ discreteSymmInterval m N, |x k|) *
            ((2 : ℝ) ^ (1 - α) * ((Finset.Icc a b).card : ℝ) ^ (1 - α)) :=
          mul_le_mul hsum_le hrpow_le (Real.rpow_nonneg hcardS_pos.le _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = (2 : ℝ) ^ (1 - α) * (∑ k ∈ discreteSymmInterval m N, |x k|) *
            ((Finset.Icc a b).card : ℝ) ^ (1 - α) := by ring
  calc ENNReal.ofReal ((∑ k ∈ Finset.Icc a b, |x k|) / ((Finset.Icc a b).card : ℝ) ^ (1 - α))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 - α) * ((∑ k ∈ discreteSymmInterval m N, |x k|) /
          ((discreteSymmInterval m N).card : ℝ) ^ (1 - α))) := ENNReal.ofReal_le_ofReal hquot
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
          ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |x k|) /
            ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) :=
        ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * discreteIntFractionalMaximalENorm α x m := by
        rw [discreteIntFractionalMaximalENorm_def]
        exact mul_le_mul_right
          (le_iSup (fun N ↦ ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |x k|) /
            ((discreteSymmInterval m N).card : ℝ) ^ (1 - α))) N) _

/-- Real-valued comparability $\overline{M}_\alpha x(m) \le 2^{1 - \alpha} M_\alpha x(m)$. -/
theorem noncentralDiscreteIntFractionalMaximal_le_two_rpow_mul {α : ℝ} (hα : α ≤ 1)
    {x : ℤ → ℝ} (hx : Summable (fun k ↦ |x k|)) (m : ℤ) :
    noncentralDiscreteIntFractionalMaximal α x m ≤
      (2 : ℝ) ^ (1 - α) * discreteIntFractionalMaximal α x m := by
  have hfin := discreteIntFractionalMaximalENorm_lt_top_of_summable hα hx m
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
    (noncentralDiscreteIntFractionalMaximalENorm_le_two_rpow_mul hα x m)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)] at h

/-- Two-sided comparability $M_\alpha x(m) \le \overline{M}_\alpha x(m) \le 2^{1 - \alpha}
M_\alpha x(m)$ (`Hao–Yang–Li 2024, Remark 3.2`). -/
theorem discreteIntFractionalMaximal_comparable {α : ℝ} (hα : α ≤ 1) {x : ℤ → ℝ}
    (hx : Summable (fun k ↦ |x k|)) (m : ℤ) :
    discreteIntFractionalMaximal α x m ≤ noncentralDiscreteIntFractionalMaximal α x m ∧
      noncentralDiscreteIntFractionalMaximal α x m ≤
        (2 : ℝ) ^ (1 - α) * discreteIntFractionalMaximal α x m :=
  ⟨discreteIntFractionalMaximal_le_noncentral hα hx m,
    noncentralDiscreteIntFractionalMaximal_le_two_rpow_mul hα hx m⟩

/-! ### 3. Power-Sum Bounds and Off-Diagonal Riesz Kernel Smoothness -/

private lemma alpha_mul_rpow_le_rpow_sub_rpow {α u v : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 ≤ u) (hv : 0 < v) :
    α * (v - u) * v ^ (α - 1) ≤ v ^ α - u ^ α := by
  have hy := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hα1.le) hα0.le
    zero_le_one (div_nonneg hu hv.le) (sub_add_cancel 1 α)
  rw [Real.one_rpow, one_mul, mul_one] at hy
  have hmul := mul_le_mul_of_nonneg_right hy (Real.rpow_pos_of_pos hv α).le
  rw [Real.div_rpow hu hv.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hv α).ne',
    add_mul, mul_assoc α] at hmul
  have hvα : u / v * v ^ α = u * v ^ (α - 1) := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm v⁻¹, ← div_eq_mul_inv, ← Real.rpow_sub_one hv.ne']
  rw [hvα, mul_left_comm α] at hmul
  have hvα1 : v ^ α = v * v ^ (α - 1) := by
    rw [Real.rpow_sub_one hv.ne', mul_div_cancel₀ _ hv.ne']
  rw [sub_mul, one_mul, hvα1] at hmul
  linarith

private lemma rpow_sub_rpow_le_alpha_mul {α u v : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (hv : 0 ≤ v) :
    v ^ α - u ^ α ≤ α * (v - u) * u ^ (α - 1) := by
  have h := alpha_mul_rpow_le_rpow_sub_rpow hα0 hα1 hv hu
  linarith

/-- Upper power-sum bound $\sum_{j = 1}^M j^{\alpha - 1} \le M^\alpha / \alpha$ for
$0 < \alpha < 1$. -/
theorem sum_Icc_rpow_sub_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (α - 1) ≤ (M : ℝ) ^ α / α := by
  rw [le_div_iff₀' hα0]
  have htel : ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ α - ((j - 1 : ℕ) : ℝ) ^ α) = (M : ℝ) ^ α := by
    induction M with
    | zero => simp [Real.zero_rpow hα0.ne']
    | succ n ih =>
      calc ∑ j ∈ Finset.Icc 1 (n + 1), ((j : ℝ) ^ α - ((j - 1 : ℕ) : ℝ) ^ α)
          = (((n + 1 : ℕ) : ℝ) ^ α - ((n + 1 - 1 : ℕ) : ℝ) ^ α) +
              ∑ j ∈ Finset.Icc 1 n, ((j : ℝ) ^ α - ((j - 1 : ℕ) : ℝ) ^ α) := by
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]; ring
        _ = ((n + 1 : ℝ) ^ α - (n : ℝ) ^ α) + (n : ℝ) ^ α := by
            rw [ih]; simp
        _ = ((n + 1 : ℕ) : ℝ) ^ α := by push_cast; ring
  have hstep : ∀ j ∈ Finset.Icc 1 M,
      α * (j : ℝ) ^ (α - 1) ≤ (j : ℝ) ^ α - ((j - 1 : ℕ) : ℝ) ^ α := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub1 : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hj1]; norm_num
    have h := alpha_mul_rpow_le_rpow_sub_rpow hα0 hα1 (Nat.cast_nonneg (j - 1)) hj_pos
    rwa [hsub1, mul_one] at h
  have hsum : ∑ j ∈ Finset.Icc 1 M, α * (j : ℝ) ^ (α - 1) ≤
      ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ α - ((j - 1 : ℕ) : ℝ) ^ α) :=
    Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum
  linarith

/-- Lower power-sum bound $((M + 1)^\alpha - 1) / \alpha \le \sum_{j = 1}^M j^{\alpha - 1}$ for
$0 < \alpha < 1$. -/
theorem sum_Icc_rpow_sub_one_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (M : ℕ) :
    ((M + 1 : ℝ) ^ α - 1) / α ≤ ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (α - 1) := by
  rw [div_le_iff₀' hα0]
  have htel : ∑ j ∈ Finset.Icc 1 M, (((j + 1 : ℕ) : ℝ) ^ α - (j : ℝ) ^ α) =
      (M + 1 : ℝ) ^ α - 1 := by
    induction M with
    | zero => simp
    | succ n ih =>
      calc ∑ j ∈ Finset.Icc 1 (n + 1), (((j + 1 : ℕ) : ℝ) ^ α - (j : ℝ) ^ α)
          = (((n + 1 + 1 : ℕ) : ℝ) ^ α - ((n + 1 : ℕ) : ℝ) ^ α) +
              ∑ j ∈ Finset.Icc 1 n, (((j + 1 : ℕ) : ℝ) ^ α - (j : ℝ) ^ α) := by
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]; ring
        _ = (((n + 1 + 1 : ℕ) : ℝ) ^ α - ((n + 1 : ℕ) : ℝ) ^ α) + ((n + 1 : ℝ) ^ α - 1) := by
            rw [ih]
        _ = ((n + 1 : ℕ) + 1 : ℝ) ^ α - 1 := by push_cast; ring
  have hstep : ∀ j ∈ Finset.Icc 1 M,
      ((j + 1 : ℕ) : ℝ) ^ α - (j : ℝ) ^ α ≤ α * (j : ℝ) ^ (α - 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub1 : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    have h := rpow_sub_rpow_le_alpha_mul hα0 hα1 hj_pos (Nat.cast_nonneg (j + 1))
    rwa [hsub1, mul_one] at h
  have hsum : ∑ j ∈ Finset.Icc 1 M, (((j + 1 : ℕ) : ℝ) ^ α - (j : ℝ) ^ α) ≤
      ∑ j ∈ Finset.Icc 1 M, α * (j : ℝ) ^ (α - 1) :=
    Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum
  linarith

/-- Harmonic tail bound $\sum_{\lfloor R \rfloor < j \le M} j^{-1} \le 2 + \max\{0, \log(M / R)\}$
for $R > 0$ and $M \in \mathbb{N}$. -/
theorem sum_Ioc_inv_le_log {R : ℝ} (hR : 0 < R) (M : ℕ) :
    ∑ j ∈ Finset.Ioc ⌊R⌋₊ M, (j : ℝ)⁻¹ ≤ 2 + max 0 (Real.log ((M : ℝ) / R)) := by
  by_cases hRM : M ≤ ⌊R⌋₊
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hRM), Finset.sum_empty]
    linarith [le_max_left (0 : ℝ) (Real.log ((M : ℝ) / R))]
  push Not at hRM
  let L : ℕ := max 1 ⌊R⌋₊
  have hLM : L ≤ M := max_le (by omega) hRM.le
  have htel : ∑ j ∈ Finset.Ioc L M, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) =
      Real.log (M : ℝ) - Real.log (L : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLM
    clear hRM hLM
    induction d with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ioc L (L + (k + 1)) = insert (L + k + 1) (Finset.Ioc L (L + k)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : L + k + 1 ∉ Finset.Ioc L (L + k) := by simp
      calc ∑ j ∈ Finset.Ioc L (L + (k + 1)), (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ))
          = (Real.log ((L + k + 1 : ℕ) : ℝ) - Real.log ((L + k + 1 - 1 : ℕ) : ℝ)) +
              ∑ j ∈ Finset.Ioc L (L + k), (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) := by
            rw [hsplit, Finset.sum_insert hnotmem]
        _ = (Real.log ((L + k + 1 : ℕ) : ℝ) - Real.log ((L + k : ℕ) : ℝ)) +
              (Real.log ((L + k : ℕ) : ℝ) - Real.log (L : ℝ)) := by
            rw [Nat.add_sub_cancel, ih]
        _ = Real.log ((L + (k + 1) : ℕ) : ℝ) - Real.log (L : ℝ) := by
            have heq : L + (k + 1) = L + k + 1 := by omega
            rw [heq]; ring
  have hsub : Finset.Ioc ⌊R⌋₊ M ⊆ insert 1 (Finset.Ioc L M) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_insert, Finset.mem_Ioc]
    by_cases hj1 : j = 1
    · exact Or.inl hj1
    · exact Or.inr ⟨by dsimp [L]; omega, hj.2⟩
  have hstep : ∀ j ∈ Finset.Ioc L M,
      (j : ℝ)⁻¹ ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hj2 : 2 ≤ j := by dsimp [L] at hj; omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjm_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjm_eq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]; norm_num
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hj_pos hjm_pos)
    rw [Real.log_div hj_pos.ne' hjm_pos.ne', inv_div, hjm_eq] at hlog
    have hid : 1 - ((j : ℝ) - 1) / (j : ℝ) = (j : ℝ)⁻¹ := by field_simp [hj_pos.ne']; ring
    rw [hid, ← hjm_eq] at hlog
    exact hlog
  have hlog_bound : Real.log (M : ℝ) - Real.log (L : ℝ) ≤ 1 + Real.log ((M : ℝ) / R) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by dsimp [L]; omega)
    rw [Real.log_div hM_pos.ne' hR.ne']
    have hR_le_2L : R ≤ 2 * (L : ℝ) := by
      have hfloor : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
      have h1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr (le_max_left _ _)
      have h2 : (⌊R⌋₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hlog_R : Real.log R ≤ Real.log (2 * (L : ℝ)) :=
      Real.log_le_log hR hR_le_2L
    rw [Real.log_mul two_ne_zero hL_pos.ne'] at hlog_R
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos zero_lt_two
      linarith
    linarith
  have hins_le : ∑ j ∈ insert 1 (Finset.Ioc L M), (j : ℝ)⁻¹ ≤
      (1 : ℝ)⁻¹ + ∑ j ∈ Finset.Ioc L M, (j : ℝ)⁻¹ := by
    by_cases h1 : (1 : ℕ) ∈ Finset.Ioc L M
    · rw [Finset.insert_eq_of_mem h1]; linarith [inv_nonneg.mpr (zero_le_one : (0 : ℝ) ≤ 1)]
    · rw [Finset.sum_insert h1]; simp
  calc ∑ j ∈ Finset.Ioc ⌊R⌋₊ M, (j : ℝ)⁻¹
      ≤ ∑ j ∈ insert 1 (Finset.Ioc L M), (j : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
    _ ≤ (1 : ℝ)⁻¹ + ∑ j ∈ Finset.Ioc L M, (j : ℝ)⁻¹ := hins_le
    _ ≤ 1 + (Real.log (M : ℝ) - Real.log (L : ℝ)) := by
        rw [inv_one, ← htel]; exact add_le_add_right (Finset.sum_le_sum hstep) 1
    _ ≤ 1 + (1 + max 0 (Real.log ((M : ℝ) / R))) := by
        gcongr
        exact hlog_bound.trans (add_le_add_right (le_max_right 0 _) 1)
    _ = 2 + max 0 (Real.log ((M : ℝ) / R)) := by ring

/-- Off-diagonal Lipschitz smoothness of $|k - i|^{\alpha - 1}$
(`Muckenhoupt–Wheeden 1974, p. 270`): for $0 < \alpha < 1$, $k, j \in S_{m, N}$, and
$i \notin S_{m, 2N}$,
$\bigl||k - i|^{\alpha - 1} - |j - i|^{\alpha - 1}\bigr| \le
(1 - \alpha) 3^{2 - \alpha} |S_{m, N}| \, |k - i|^{\alpha - 2}$. -/
theorem abs_rpow_sub_rpow_le_of_mem_symmInterval {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m k j i : ℤ} {N : ℕ} (hk : k ∈ discreteSymmInterval m N) (hj : j ∈ discreteSymmInterval m N)
    (hi : i ∉ discreteSymmInterval m (2 * N)) :
    |((k - i).natAbs : ℝ) ^ (α - 1) - ((j - i).natAbs : ℝ) ^ (α - 1)| ≤
      (1 - α) * (3 : ℝ) ^ (2 - α) * ((discreteSymmInterval m N).card : ℝ) *
        ((k - i).natAbs : ℝ) ^ (α - 2) := by
  rw [mem_discreteSymmInterval_iff_abs] at hk hj hi
  push Not at hi
  rw [abs_le] at hk hj
  have h1 : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
  have h2 : ((j - i).natAbs : ℤ) = |j - i| := (Int.abs_eq_natAbs _).symm
  have hki_ge : (N : ℤ) + 1 ≤ ((k - i).natAbs : ℤ) := by
    rw [h1]
    rcases lt_abs.mp hi with him | him <;> rcases le_total 0 (k - i) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hji_ge : (N : ℤ) + 1 ≤ ((j - i).natAbs : ℤ) := by
    rw [h2]
    rcases lt_abs.mp hi with him | him <;> rcases le_total 0 (j - i) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hkj_le : |((k - i).natAbs : ℝ) - ((j - i).natAbs : ℝ)| ≤
      ((discreteSymmInterval m N).card : ℝ) := by
    rw [card_discreteSymmInterval]
    have hZ : |((k - i).natAbs : ℤ) - ((j - i).natAbs : ℤ)| ≤ (2 * N + 1 : ℕ) := by
      rw [h1, h2]
      rcases le_total 0 (k - i) with hki | hki
      · rw [abs_of_nonneg hki]
        rcases le_total 0 (j - i) with hji | hji
        · rw [abs_of_nonneg hji]
          rcases le_total 0 (k - i - (j - i)) with hd | hd
          · rw [abs_of_nonneg hd]; omega
          · rw [abs_of_nonpos hd]; omega
        · rw [abs_of_nonpos hji]
          rcases le_total 0 (k - i - -(j - i)) with hd | hd
          · rw [abs_of_nonneg hd]; omega
          · rw [abs_of_nonpos hd]; omega
      · rw [abs_of_nonpos hki]
        rcases le_total 0 (j - i) with hji | hji
        · rw [abs_of_nonneg hji]
          rcases le_total 0 (-(k - i) - (j - i)) with hd | hd
          · rw [abs_of_nonneg hd]; omega
          · rw [abs_of_nonpos hd]; omega
        · rw [abs_of_nonpos hji]
          rcases le_total 0 (-(k - i) - -(j - i)) with hd | hd
          · rw [abs_of_nonneg hd]; omega
          · rw [abs_of_nonpos hd]; omega
    exact_mod_cast hZ
  have hki_le_3ji : ((k - i).natAbs : ℝ) ≤ 3 * ((j - i).natAbs : ℝ) := by
    have hZ : ((k - i).natAbs : ℤ) ≤ 3 * ((j - i).natAbs : ℤ) := by
      rw [h1, h2]
      rcases lt_abs.mp hi with him | him <;>
        rcases le_total 0 (k - i) with hki | hki <;>
        rcases le_total 0 (j - i) with hji | hji
      · rw [abs_of_nonneg hki, abs_of_nonneg hji]; omega
      · rw [abs_of_nonneg hki, abs_of_nonpos hji]; omega
      · rw [abs_of_nonpos hki, abs_of_nonneg hji]; omega
      · rw [abs_of_nonpos hki, abs_of_nonpos hji]; omega
      · rw [abs_of_nonneg hki, abs_of_nonneg hji]; omega
      · rw [abs_of_nonneg hki, abs_of_nonpos hji]; omega
      · rw [abs_of_nonpos hki, abs_of_nonneg hji]; omega
      · rw [abs_of_nonpos hki, abs_of_nonpos hji]; omega
    exact_mod_cast hZ
  have hki_pos : (0 : ℝ) < ((k - i).natAbs : ℝ) := by exact_mod_cast (by omega : 0 < (k - i).natAbs)
  have hji_pos : (0 : ℝ) < ((j - i).natAbs : ℝ) := by exact_mod_cast (by omega : 0 < (j - i).natAbs)
  set a : ℝ := min ((k - i).natAbs : ℝ) ((j - i).natAbs : ℝ)
  set b : ℝ := max ((k - i).natAbs : ℝ) ((j - i).natAbs : ℝ)
  have ha_pos : 0 < a := lt_min hki_pos hji_pos
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos min_le_max
  have ha_ge : ((k - i).natAbs : ℝ) / 3 ≤ a :=
    le_min (by linarith) (by linarith)
  have hdiff_eq : |((k - i).natAbs : ℝ) ^ (α - 1) - ((j - i).natAbs : ℝ) ^ (α - 1)| =
      a ^ (α - 1) - b ^ (α - 1) := by
    have hab_rpow : b ^ (α - 1) ≤ a ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos ha_pos min_le_max (sub_nonpos.mpr hα1.le)
    rcases le_total ((k - i).natAbs : ℝ) ((j - i).natAbs : ℝ) with hle | hle
    · have ha_eq : a = ((k - i).natAbs : ℝ) := min_eq_left hle
      have hb_eq : b = ((j - i).natAbs : ℝ) := max_eq_right hle
      rw [← ha_eq, ← hb_eq, abs_of_nonneg (sub_nonneg.mpr hab_rpow)]
    · have ha_eq : a = ((j - i).natAbs : ℝ) := min_eq_right hle
      have hb_eq : b = ((k - i).natAbs : ℝ) := max_eq_left hle
      rw [← ha_eq, ← hb_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab_rpow)]
  have hba : b - a = |((k - i).natAbs : ℝ) - ((j - i).natAbs : ℝ)| := by
    rcases le_total ((k - i).natAbs : ℝ) ((j - i).natAbs : ℝ) with hle | hle
    · dsimp [a, b]
      rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    · dsimp [a, b]
      rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hab_diff : a ^ (α - 1) - b ^ (α - 1) ≤ (1 - α) * a ^ (α - 2) * (b - a) := by
    have hγ := rpow_sub_rpow_le_alpha_mul (sub_pos.mpr hα1) (sub_lt_self 1 hα0) ha_pos hb_pos.le
    have hnum_eq : a ^ (α - 1) - b ^ (α - 1) = (b ^ (1 - α) - a ^ (1 - α)) /
        (a ^ (1 - α) * b ^ (1 - α)) := by
      have ha_ne : a ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      have hb_ne : b ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le,
        inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ ha_ne hb_ne, one_mul, mul_one]
    have hden_ge : a ^ (2 - 2 * α) ≤ a ^ (1 - α) * b ^ (1 - α) := by
      calc a ^ (2 - 2 * α) = a ^ (1 - α) * a ^ (1 - α) := by
            rw [← Real.rpow_add ha_pos]; congr 1; ring
        _ ≤ a ^ (1 - α) * b ^ (1 - α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow ha_pos.le min_le_max (sub_nonneg.mpr hα1.le))
              (Real.rpow_nonneg ha_pos.le _)
    have hnum_nonneg : 0 ≤ b ^ (1 - α) - a ^ (1 - α) :=
      sub_nonneg.mpr (Real.rpow_le_rpow ha_pos.le min_le_max (sub_nonneg.mpr hα1.le))
    calc a ^ (α - 1) - b ^ (α - 1)
        = (b ^ (1 - α) - a ^ (1 - α)) / (a ^ (1 - α) * b ^ (1 - α)) := hnum_eq
      _ ≤ (b ^ (1 - α) - a ^ (1 - α)) / a ^ (2 - 2 * α) :=
          div_le_div_of_nonneg_left hnum_nonneg (Real.rpow_pos_of_pos ha_pos _) hden_ge
      _ ≤ ((1 - α) * (b - a) * a ^ (1 - α - 1)) / a ^ (2 - 2 * α) :=
          div_le_div_of_nonneg_right hγ (Real.rpow_nonneg ha_pos.le _)
      _ = (1 - α) * (a ^ (-α) / a ^ (2 - 2 * α)) * (b - a) := by
          rw [show 1 - α - 1 = -α by ring]; ring
      _ = (1 - α) * a ^ (α - 2) * (b - a) := by
          rw [← Real.rpow_sub ha_pos, show -α - (2 - 2 * α) = α - 2 by ring]
  have harpow : a ^ (α - 2) ≤ (3 : ℝ) ^ (2 - α) * ((k - i).natAbs : ℝ) ^ (α - 2) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hki_pos (by norm_num : (0 : ℝ) < 3)) ha_ge
      (by linarith : α - 2 ≤ 0)
    rw [Real.div_rpow hki_pos.le (by norm_num : (0 : ℝ) ≤ 3), div_eq_inv_mul,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_sub] at h1
    exact h1
  calc |((k - i).natAbs : ℝ) ^ (α - 1) - ((j - i).natAbs : ℝ) ^ (α - 1)|
      = a ^ (α - 1) - b ^ (α - 1) := hdiff_eq
    _ ≤ (1 - α) * a ^ (α - 2) * (b - a) := hab_diff
    _ = (1 - α) * a ^ (α - 2) * |((k - i).natAbs : ℝ) - ((j - i).natAbs : ℝ)| := by rw [hba]
    _ ≤ (1 - α) * ((3 : ℝ) ^ (2 - α) * ((k - i).natAbs : ℝ) ^ (α - 2)) *
          ((discreteSymmInterval m N).card : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left harpow (sub_nonneg.mpr hα1.le)) hkj_le
          (abs_nonneg _) (by positivity)
    _ = (1 - α) * (3 : ℝ) ^ (2 - α) * ((discreteSymmInterval m N).card : ℝ) *
          ((k - i).natAbs : ℝ) ^ (α - 2) := by ring

/-- Center comparison $|k - i|^{\alpha - 2} \le 2^{2 - \alpha} |m - i|^{\alpha - 2}$ for
$k \in S_{m, N}$ and $i \notin S_{m, 2N}$. -/
theorem abs_rpow_le_two_rpow_mul_center_of_not_mem {α : ℝ} (hα : α ≤ 2) {m k i : ℤ} {N : ℕ}
    (hk : k ∈ discreteSymmInterval m N) (hi : i ∉ discreteSymmInterval m (2 * N)) :
    ((k - i).natAbs : ℝ) ^ (α - 2) ≤ (2 : ℝ) ^ (2 - α) * ((m - i).natAbs : ℝ) ^ (α - 2) := by
  rw [mem_discreteSymmInterval_iff_abs] at hk hi
  push Not at hi
  rw [abs_le] at hk
  have h1 : ((m - i).natAbs : ℤ) = |m - i| := (Int.abs_eq_natAbs _).symm
  have h2 : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
  have hmi_pos : (0 : ℝ) < ((m - i).natAbs : ℝ) := by
    have : (0 : ℤ) < ((m - i).natAbs : ℤ) := by
      rw [h1]; rcases lt_abs.mp hi with him | him <;> omega
    exact_mod_cast this
  have hhalf : ((m - i).natAbs : ℝ) / 2 ≤ ((k - i).natAbs : ℝ) := by
    have hZ : ((m - i).natAbs : ℤ) ≤ 2 * ((k - i).natAbs : ℤ) := by
      rw [h1, h2]
      rcases lt_abs.mp hi with him | him <;> rcases le_total 0 (k - i) with hki | hki
      · rw [abs_of_nonneg hki]; omega
      · rw [abs_of_nonpos hki]; omega
      · rw [abs_of_nonneg hki]; omega
      · rw [abs_of_nonpos hki]; omega
    have hR : ((m - i).natAbs : ℝ) ≤ 2 * ((k - i).natAbs : ℝ) := by exact_mod_cast hZ
    linarith
  have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hmi_pos zero_lt_two) hhalf (sub_nonpos.mpr hα)
  rwa [Real.div_rpow hmi_pos.le zero_le_two, div_eq_inv_mul, ← Real.rpow_neg zero_le_two,
    neg_sub] at h1

/-! ### 4. Hedberg–Welland Dyadic Splitting and Geometric-Mean Domination -/

private lemma shell_sum_le_fractionalMaximal {β : ℝ} (hβ : β ≤ 1) {x : ℤ → ℝ}
    (hx : Summable (fun i ↦ |x i|)) (k : ℤ) {r : ℝ} (hr : 1 ≤ r) (S : Finset ℤ)
    (hS : ∀ i ∈ S, ((k - i).natAbs : ℝ) ≤ r) :
    ∑ i ∈ S, |x i| ≤ (3 * r) ^ (1 - β) * discreteIntFractionalMaximal β x k := by
  let N : ℕ := ⌊r⌋₊
  have hsub : S ⊆ discreteSymmInterval k N := by
    intro i hi
    rw [mem_discreteSymmInterval_iff_abs]
    have hle := hS i hi
    have hfloor : (k - i).natAbs ≤ N := Nat.le_floor hle
    have habs : |i - k| = ((k - i).natAbs : ℤ) := by
      rw [abs_sub_comm]; exact Int.abs_eq_natAbs _
    omega
  have hcard_le : ((discreteSymmInterval k N).card : ℝ) ≤ 3 * r := by
    rw [card_discreteSymmInterval]
    have hNle : (N : ℝ) ≤ r := Nat.floor_le (zero_le_one.trans hr)
    push_cast; linarith
  have hfin := discreteIntFractionalMaximalENorm_lt_top_of_summable hβ hx k
  have hmax := sum_abs_div_rpow_le_discreteIntFractionalMaximal (α := β) hfin N
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (by rw [card_discreteSymmInterval]; positivity) _)] at hmax
  have hrpow : ((discreteSymmInterval k N).card : ℝ) ^ (1 - β) ≤ (3 * r) ^ (1 - β) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (sub_nonneg.mpr hβ)
  calc ∑ i ∈ S, |x i|
      ≤ ∑ i ∈ discreteSymmInterval k N, |x i| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    _ ≤ discreteIntFractionalMaximal β x k * ((discreteSymmInterval k N).card : ℝ) ^ (1 - β) := hmax
    _ ≤ discreteIntFractionalMaximal β x k * (3 * r) ^ (1 - β) :=
        mul_le_mul_of_nonneg_left hrpow (discreteIntFractionalMaximal_nonneg β x k)
    _ = (3 * r) ^ (1 - β) * discreteIntFractionalMaximal β x k := by ring

private lemma exists_dyadic_inner_shell {d R : ℝ} (hd1 : 1 ≤ d) (hdR : d ≤ R) :
    ∀ {J₀ : ℕ}, R < (2 : ℝ) ^ J₀ →
      ∃ j ∈ Finset.range (J₀ + 1),
        (2 : ℝ) ^ (-(j + 1 : ℤ)) * R < d ∧ d ≤ (2 : ℝ) ^ (-(j : ℤ)) * R
  | 0, hR0 => by
    simp at hR0; linarith
  | m + 1, hRm => by
    by_cases hgt : (2 : ℝ) ^ (-(1 : ℤ)) * R < d
    · refine ⟨0, Finset.mem_range.mpr (by omega), hgt, ?_⟩
      simpa using hdR
    · push Not at hgt
      have hRhalf : R / 2 < (2 : ℝ) ^ m := by
        rw [pow_succ'] at hRm; linarith
      have hdR' : d ≤ R / 2 := by
        have h21 : (2 : ℝ) ^ (-(1 : ℤ)) * R = R / 2 := by norm_num; ring
        rw [h21] at hgt
        exact hgt
      obtain ⟨j', hj', hlo, hhi⟩ := exists_dyadic_inner_shell hd1 hdR' hRhalf
      rw [Finset.mem_range] at hj'
      refine ⟨j' + 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · have hpow1 : (2 : ℝ) ^ (-((j' + 1 : ℕ) + 1 : ℤ)) * R =
            (2 : ℝ) ^ (-(j' + 1 : ℤ)) * (R / 2) := by
          have : (-((j' + 1 : ℕ) + 1 : ℤ)) = (-(j' + 1 : ℤ)) + (-1 : ℤ) := by omega
          rw [this, zpow_add₀ two_ne_zero]; norm_num; ring
        rwa [hpow1]
      · have hpow0 : (2 : ℝ) ^ (-((j' + 1 : ℕ) : ℤ)) * R =
            (2 : ℝ) ^ (-(j' : ℤ)) * (R / 2) := by
          have : (-((j' + 1 : ℕ) : ℤ)) = (-(j' : ℤ)) + (-1 : ℤ) := by omega
          rw [this, zpow_add₀ two_ne_zero]; norm_num; ring
        rwa [hpow0]

private lemma exists_dyadic_outer_shell {d R : ℝ} (hRd : R < d) :
    ∀ {M : ℕ}, d ≤ (2 : ℝ) ^ M * R →
      ∃ j ∈ Finset.Icc 1 M,
        (2 : ℝ) ^ (j - 1) * R < d ∧ d ≤ (2 : ℝ) ^ j * R
  | 0, hd0 => by
    simp at hd0; linarith
  | m + 1, hdm => by
    by_cases hgt : (2 : ℝ) ^ m * R < d
    · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hgt, hdm⟩
    · push Not at hgt
      obtain ⟨j', hj', hlo, hhi⟩ := exists_dyadic_outer_shell hRd hgt
      rw [Finset.mem_Icc] at hj'
      exact ⟨j', Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, hlo, hhi⟩

private noncomputable def rieszInnerTerm (α R : ℝ) (x : ℤ → ℝ) (k i : ℤ) : ℝ :=
  if i ≠ k ∧ ((k - i).natAbs : ℝ) ≤ R then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0

private noncomputable def rieszOuterTerm (α R : ℝ) (x : ℤ → ℝ) (k i : ℤ) : ℝ :=
  if R < ((k - i).natAbs : ℝ) then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0

private lemma rieszInner_tsum_le {α α₁ R : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁ : α₁ < α) (hα01 : α < 1) (hR : 0 < R)
    {x : ℤ → ℝ} (hx : Summable (fun i ↦ |x i|)) (k : ℤ) :
    ∑' i : ℤ, rieszInnerTerm α R x k i ≤
      (2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1)) * R ^ (α - α₁) *
        discreteIntFractionalMaximal α₁ x k := by
  have hε₁ : 0 < α - α₁ := sub_pos.mpr hα₁
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt (max R 1) one_lt_two
  have hR_lt_2J₀ : R < (2 : ℝ) ^ J₀ := (le_max_left R 1).trans_lt hJ₀
  let F_in : Finset ℤ := discreteSymmInterval k ⌊R⌋₊
  rw [tsum_eq_sum (s := F_in)]
  · let shellIn : ℕ → Finset ℤ := fun j ↦ F_in.filter fun i ↦
      i ≠ k ∧ (2 : ℝ) ^ (-(j + 1 : ℤ)) * R < ((k - i).natAbs : ℝ) ∧
        ((k - i).natAbs : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * R
    have hpart : ∀ i ∈ F_in, rieszInnerTerm α R x k i ≤ ∑ j ∈ Finset.range (J₀ + 1),
        if i ∈ shellIn j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 := by
      intro i hiF
      dsimp only [rieszInnerTerm]
      split_ifs with hcond
      · obtain ⟨hik, hiR⟩ := hcond
        have hi1 : (1 : ℝ) ≤ ((k - i).natAbs : ℝ) :=
          Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hik)))
        obtain ⟨j, hj, hlo, hhi⟩ := exists_dyadic_inner_shell hi1 hiR hR_lt_2J₀
        have hmem : i ∈ shellIn j := Finset.mem_filter.mpr ⟨hiF, hik, hlo, hhi⟩
        calc |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
            = if i ∈ shellIn j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 :=
              (ite_eq_left hmem).symm
          _ ≤ ∑ j' ∈ Finset.range (J₀ + 1),
                if i ∈ shellIn j' then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 :=
              Finset.single_le_sum (f := fun j' ↦
                if i ∈ shellIn j' then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) hj
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hshell_bd : ∀ j ∈ Finset.range (J₀ + 1),
        (∑ i ∈ F_in, if i ∈ shellIn j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0) ≤
          (12 : ℝ) ^ (1 - α₁) * R ^ (α - α₁) * discreteIntFractionalMaximal α₁ x k *
            ((2 : ℝ) ^ (-(α - α₁))) ^ j := by
      intro j _
      rw [← Finset.sum_filter, show F_in.filter (fun i ↦ i ∈ shellIn j) = shellIn j by
        ext i; simp [shellIn]]
      by_cases hempty : (shellIn j).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hempty
        have hi₀_mem := (Finset.mem_filter.mp hi₀).2
        have hr1 : 1 ≤ (2 : ℝ) ^ (-(j : ℤ)) * R := by
          have h1 : (1 : ℝ) ≤ ((k - i₀).natAbs : ℝ) :=
            Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hi₀_mem.1)))
          exact h1.trans hi₀_mem.2.2
        have hlo_pos : 0 < (2 : ℝ) ^ (-(j + 1 : ℤ)) * R := by positivity
        have hterm : ∀ i ∈ shellIn j, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) ≤
            ((2 : ℝ) ^ (-(j + 1 : ℤ)) * R) ^ (α - 1) * |x i| := by
          intro i hi
          have hhi_mem := (Finset.mem_filter.mp hi).2
          rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hlo_pos hhi_mem.2.1.le (sub_nonpos.mpr hα01.le))
            (abs_nonneg _)
        have hmax := shell_sum_le_fractionalMaximal (hα₁.trans hα01).le hx k hr1 (shellIn j)
          fun i hi ↦ (Finset.mem_filter.mp hi).2.2.2
        have h3eq : 3 * ((2 : ℝ) ^ (-(j : ℤ)) * R) = 12 * ((2 : ℝ) ^ (-(j + 2 : ℤ)) * R) := by
          have : (-(j : ℤ)) = (-(j + 2 : ℤ)) + (2 : ℤ) := by omega
          rw [this, zpow_add₀ two_ne_zero]; norm_num; ring
        rw [h3eq] at hmax
        have h2pow : ((2 : ℝ) ^ (-(j + 1 : ℤ))) ^ (α - 1) *
            ((2 : ℝ) ^ (-(j + 2 : ℤ))) ^ (1 - α₁) ≤ ((2 : ℝ) ^ (-(α - α₁))) ^ j := by
          rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_intCast (2 : ℝ),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(α - α₁))) j,
            ← Real.rpow_mul zero_le_two]
          push_cast
          have hexp : (-((j : ℝ) + 1) * (α - 1) + -((j : ℝ) + 2) * (1 - α₁)) ≤
              -(α - α₁) * (j : ℝ) := by nlinarith
          exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        calc ∑ i ∈ shellIn j, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
            ≤ ∑ i ∈ shellIn j, ((2 : ℝ) ^ (-(j + 1 : ℤ)) * R) ^ (α - 1) * |x i| :=
              Finset.sum_le_sum hterm
          _ = ((2 : ℝ) ^ (-(j + 1 : ℤ)) * R) ^ (α - 1) * ∑ i ∈ shellIn j, |x i| := by
              rw [← Finset.mul_sum]
          _ ≤ ((2 : ℝ) ^ (-(j + 1 : ℤ)) * R) ^ (α - 1) *
                ((12 * ((2 : ℝ) ^ (-(j + 2 : ℤ)) * R)) ^ (1 - α₁) *
                  discreteIntFractionalMaximal α₁ x k) :=
              mul_le_mul_of_nonneg_left hmax (by positivity)
          _ = (12 : ℝ) ^ (1 - α₁) *
                (((2 : ℝ) ^ (-(j + 1 : ℤ))) ^ (α - 1) *
                  ((2 : ℝ) ^ (-(j + 2 : ℤ))) ^ (1 - α₁)) *
                (R ^ (α - 1) * R ^ (1 - α₁)) * discreteIntFractionalMaximal α₁ x k := by
              rw [Real.mul_rpow (by positivity) hR.le,
                Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) hR.le]
              ring
          _ ≤ (12 : ℝ) ^ (1 - α₁) * ((2 : ℝ) ^ (-(α - α₁))) ^ j * R ^ (α - α₁) *
                discreteIntFractionalMaximal α₁ x k := by
              rw [← Real.rpow_add hR, show α - 1 + (1 - α₁) = α - α₁ by ring]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2pow (by positivity)) (by positivity))
                (discreteIntFractionalMaximal_nonneg _ _ _)
          _ = (12 : ℝ) ^ (1 - α₁) * R ^ (α - α₁) * discreteIntFractionalMaximal α₁ x k *
                ((2 : ℝ) ^ (-(α - α₁))) ^ j := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
        positivity [discreteIntFractionalMaximal_nonneg α₁ x k]
    have hgeom : ∑ j ∈ Finset.range (J₀ + 1), ((2 : ℝ) ^ (-(α - α₁))) ^ j ≤
        (1 - (2 : ℝ) ^ (-(α - α₁)))⁻¹ := by
      set r : ℝ := (2 : ℝ) ^ (-(α - α₁))
      have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
      have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      rw [geom_sum_eq (ne_of_lt hr_lt), ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nonneg _))
        (sub_nonneg.mpr hr_lt.le)
    have hinv_eq : (1 - (2 : ℝ) ^ (-(α - α₁)))⁻¹ =
        (2 : ℝ) ^ (α - α₁) / ((2 : ℝ) ^ (α - α₁) - 1) := by
      have hpos1 : 0 < (2 : ℝ) ^ (α - α₁) := Real.rpow_pos_of_pos zero_lt_two _
      have hgt1 : 1 < (2 : ℝ) ^ (α - α₁) := Real.one_lt_rpow one_lt_two hε₁
      rw [Real.rpow_neg zero_le_two]
      field_simp [hpos1.ne', (sub_pos.mpr hgt1).ne']
    have h2le2 : (2 : ℝ) ^ (α - α₁) ≤ 2 := by
      calc (2 : ℝ) ^ (α - α₁) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 := Real.rpow_one 2
    have hconst_le : (12 : ℝ) ^ (1 - α₁) * ((2 : ℝ) ^ (α - α₁) / ((2 : ℝ) ^ (α - α₁) - 1)) ≤
        2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1) := by
      have hden : 0 < (2 : ℝ) ^ (α - α₁) - 1 :=
        sub_pos.mpr (Real.one_lt_rpow one_lt_two hε₁)
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hden]
      calc (12 : ℝ) ^ (1 - α₁) * (2 : ℝ) ^ (α - α₁)
          ≤ (12 : ℝ) ^ (1 - α₁) * 2 := mul_le_mul_of_nonneg_left h2le2 (by positivity)
        _ = 2 * (12 : ℝ) ^ (1 - α₁) := by ring
    calc ∑ i ∈ F_in, rieszInnerTerm α R x k i
        ≤ ∑ i ∈ F_in, ∑ j ∈ Finset.range (J₀ + 1),
            if i ∈ shellIn j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 :=
          Finset.sum_le_sum hpart
      _ = ∑ j ∈ Finset.range (J₀ + 1), ∑ i ∈ F_in,
            if i ∈ shellIn j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (J₀ + 1),
            (12 : ℝ) ^ (1 - α₁) * R ^ (α - α₁) * discreteIntFractionalMaximal α₁ x k *
              ((2 : ℝ) ^ (-(α - α₁))) ^ j :=
          Finset.sum_le_sum hshell_bd
      _ = (12 : ℝ) ^ (1 - α₁) * R ^ (α - α₁) * discreteIntFractionalMaximal α₁ x k *
            ∑ j ∈ Finset.range (J₀ + 1), ((2 : ℝ) ^ (-(α - α₁))) ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (12 : ℝ) ^ (1 - α₁) * R ^ (α - α₁) * discreteIntFractionalMaximal α₁ x k *
            ((2 : ℝ) ^ (α - α₁) / ((2 : ℝ) ^ (α - α₁) - 1)) := by
          rw [← hinv_eq]
          exact mul_le_mul_of_nonneg_left hgeom
            (by positivity [discreteIntFractionalMaximal_nonneg α₁ x k])
      _ = ((12 : ℝ) ^ (1 - α₁) * ((2 : ℝ) ^ (α - α₁) / ((2 : ℝ) ^ (α - α₁) - 1))) *
            R ^ (α - α₁) * discreteIntFractionalMaximal α₁ x k := by ring
      _ ≤ (2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1)) *
            R ^ (α - α₁) * discreteIntFractionalMaximal α₁ x k := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le (by positivity))
            (discreteIntFractionalMaximal_nonneg _ _ _)
  · intro i hiF
    dsimp only [rieszInnerTerm]
    rw [ite_eq_right]
    rintro ⟨_, hiR⟩; apply hiF
    rw [mem_discreteSymmInterval_iff_abs]
    have hfloor : (k - i).natAbs ≤ ⌊R⌋₊ := Nat.le_floor hiR
    have habs : |i - k| = ((k - i).natAbs : ℤ) := by
      rw [abs_sub_comm]; exact Int.abs_eq_natAbs _
    omega

private lemma rieszOuter_tsum_le {α α₂ R : ℝ}
    (hα0 : 0 ≤ α) (hα : α < α₂) (hα₂1 : α₂ < 1) (hR : 0 < R)
    {x : ℤ → ℝ} (hx : Summable (fun i ↦ |x i|)) (k : ℤ)
    (houter_sum : Summable (rieszOuterTerm α R x k)) :
    ∑' i : ℤ, rieszOuterTerm α R x k i ≤
      (2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α)))) * R ^ (-(α₂ - α)) *
        discreteIntFractionalMaximal α₂ x k := by
  have hα01 : α < 1 := hα.trans hα₂1
  have hε₂ : 0 < α₂ - α := sub_pos.mpr hα
  refine houter_sum.tsum_le_of_sum_le fun F ↦ ?_
  let D_max : ℝ := ((F.sup (fun i ↦ (k - i).natAbs) : ℕ) : ℝ) / R
  obtain ⟨M_F, hMF⟩ := pow_unbounded_of_one_lt (max D_max 1) one_lt_two
  have hD_le : ∀ i ∈ F, ((k - i).natAbs : ℝ) ≤ (2 : ℝ) ^ M_F * R := by
    intro i hiF
    have hnat : ((k - i).natAbs : ℝ) ≤ ((F.sup (fun i ↦ (k - i).natAbs) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun i ↦ (k - i).natAbs) hiF)
    have hdiv : ((F.sup (fun i ↦ (k - i).natAbs) : ℕ) : ℝ) / R ≤ (2 : ℝ) ^ M_F :=
      (le_max_left D_max 1).trans hMF.le
    calc ((k - i).natAbs : ℝ)
        ≤ ((F.sup (fun i ↦ (k - i).natAbs) : ℕ) : ℝ) := hnat
      _ = (((F.sup (fun i ↦ (k - i).natAbs) : ℕ) : ℝ) / R) * R := by field_simp [hR.ne']
      _ ≤ (2 : ℝ) ^ M_F * R := mul_le_mul_of_nonneg_right hdiv hR.le
  let shellOut : ℕ → Finset ℤ := fun j ↦ F.filter fun i ↦
    (2 : ℝ) ^ (j - 1) * R < ((k - i).natAbs : ℝ) ∧ ((k - i).natAbs : ℝ) ≤ (2 : ℝ) ^ j * R
  have hpart_out : ∀ i ∈ F, rieszOuterTerm α R x k i ≤ ∑ j ∈ Finset.Icc 1 M_F,
      if i ∈ shellOut j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 := by
    intro i hiF
    dsimp only [rieszOuterTerm]
    split_ifs with hgt
    · obtain ⟨j, hj, hlo, hhi⟩ := exists_dyadic_outer_shell hgt (hD_le i hiF)
      have hmem : i ∈ shellOut j := Finset.mem_filter.mpr ⟨hiF, hlo, hhi⟩
      calc |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
          = if i ∈ shellOut j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 :=
            (ite_eq_left hmem).symm
        _ ≤ ∑ j' ∈ Finset.Icc 1 M_F,
              if i ∈ shellOut j' then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 :=
            Finset.single_le_sum (f := fun j' ↦
              if i ∈ shellOut j' then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) hj
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hshell_out_bd : ∀ j ∈ Finset.Icc 1 M_F,
      (∑ i ∈ F, if i ∈ shellOut j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0) ≤
        2 * (12 : ℝ) ^ (1 - α₂) * R ^ (-(α₂ - α)) * discreteIntFractionalMaximal α₂ x k *
          ((2 : ℝ) ^ (-(α₂ - α))) ^ j := by
    intro j hj
    rw [← Finset.sum_filter, show F.filter (fun i ↦ i ∈ shellOut j) = shellOut j by
      ext i; simp [shellOut]]
    by_cases hempty : (shellOut j).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hempty
      have hi₀_mem := (Finset.mem_filter.mp hi₀).2
      have hik₀ : i₀ ≠ k := by
        rintro rfl
        simp at hi₀_mem
        linarith [mul_pos (pow_pos zero_lt_two (j - 1)) hR]
      have hr1 : 1 ≤ (2 : ℝ) ^ j * R := by
        have h1 : (1 : ℝ) ≤ ((k - i₀).natAbs : ℝ) :=
          Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hik₀)))
        exact h1.trans hi₀_mem.2
      have hlo_pos : 0 < (2 : ℝ) ^ (j - 1) * R := by positivity
      have hterm : ∀ i ∈ shellOut j, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) ≤
          ((2 : ℝ) ^ (j - 1) * R) ^ (α - 1) * |x i| := by
        intro i hi
        have hhi_mem := (Finset.mem_filter.mp hi).2
        rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hlo_pos hhi_mem.1.le (sub_nonpos.mpr hα01.le))
          (abs_nonneg _)
      have hmax := shell_sum_le_fractionalMaximal hα₂1.le hx k hr1 (shellOut j)
        fun i hi ↦ (Finset.mem_filter.mp hi).2.2
      have h3eq : 3 * ((2 : ℝ) ^ j * R) = 12 * ((2 : ℝ) ^ ((j : ℤ) - 2) * R) := by
        have : (2 : ℝ) ^ j = (2 : ℝ) ^ ((j : ℤ) - 2) * (2 : ℝ) ^ (2 : ℤ) := by
          rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ two_ne_zero]; congr 1; omega
        rw [this]; norm_num; ring
      rw [h3eq] at hmax
      have h2pow : ((2 : ℝ) ^ (j - 1)) ^ (α - 1) *
          ((2 : ℝ) ^ ((j : ℤ) - 2)) ^ (1 - α₂) ≤ 2 * ((2 : ℝ) ^ (-(α₂ - α))) ^ j := by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [← Real.rpow_natCast (2 : ℝ) (j - 1), ← Real.rpow_intCast (2 : ℝ),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(α₂ - α))) j,
          ← Real.rpow_mul zero_le_two,
          show (2 : ℝ) * (2 : ℝ) ^ (-(α₂ - α) * (j : ℝ)) =
            (2 : ℝ) ^ (1 + -(α₂ - α) * (j : ℝ)) by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]]
        have hexp : (((j - 1 : ℕ) : ℝ) * (α - 1) + (((j : ℤ) - 2 : ℤ) : ℝ) * (1 - α₂)) ≤
            1 + -(α₂ - α) * (j : ℝ) := by
          rw [Nat.cast_sub hj1]
          push_cast
          nlinarith
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      calc ∑ i ∈ shellOut j, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
          ≤ ∑ i ∈ shellOut j, ((2 : ℝ) ^ (j - 1) * R) ^ (α - 1) * |x i| :=
            Finset.sum_le_sum hterm
        _ = ((2 : ℝ) ^ (j - 1) * R) ^ (α - 1) * ∑ i ∈ shellOut j, |x i| := by
            rw [← Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ (j - 1) * R) ^ (α - 1) *
              ((12 * ((2 : ℝ) ^ ((j : ℤ) - 2) * R)) ^ (1 - α₂) *
                discreteIntFractionalMaximal α₂ x k) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = (12 : ℝ) ^ (1 - α₂) *
              (((2 : ℝ) ^ (j - 1)) ^ (α - 1) * ((2 : ℝ) ^ ((j : ℤ) - 2)) ^ (1 - α₂)) *
              (R ^ (α - 1) * R ^ (1 - α₂)) * discreteIntFractionalMaximal α₂ x k := by
            rw [Real.mul_rpow (by positivity) hR.le,
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hR.le]
            ring
        _ ≤ (12 : ℝ) ^ (1 - α₂) * (2 * ((2 : ℝ) ^ (-(α₂ - α))) ^ j) * R ^ (-(α₂ - α)) *
              discreteIntFractionalMaximal α₂ x k := by
            rw [← Real.rpow_add hR, show α - 1 + (1 - α₂) = -(α₂ - α) by ring]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2pow (by positivity)) (by positivity))
              (discreteIntFractionalMaximal_nonneg _ _ _)
        _ = 2 * (12 : ℝ) ^ (1 - α₂) * R ^ (-(α₂ - α)) * discreteIntFractionalMaximal α₂ x k *
              ((2 : ℝ) ^ (-(α₂ - α))) ^ j := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
      positivity [discreteIntFractionalMaximal_nonneg α₂ x k]
  have hgeom : ∑ j ∈ Finset.Icc 1 M_F, ((2 : ℝ) ^ (-(α₂ - α))) ^ j ≤
      (1 - (2 : ℝ) ^ (-(α₂ - α)))⁻¹ := by
    set r : ℝ := (2 : ℝ) ^ (-(α₂ - α))
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
    have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    calc ∑ j ∈ Finset.Icc 1 M_F, r ^ j
        ≤ ∑ j ∈ Finset.range (M_F + 1), r ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hj).2]))
            (fun _ _ _ ↦ by positivity)
      _ ≤ (1 - r)⁻¹ := by
          rw [geom_sum_eq (ne_of_lt hr_lt), ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
          exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nonneg _))
            (sub_nonneg.mpr hr_lt.le)
  calc ∑ i ∈ F, rieszOuterTerm α R x k i
      ≤ ∑ i ∈ F, ∑ j ∈ Finset.Icc 1 M_F,
          if i ∈ shellOut j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 :=
        Finset.sum_le_sum hpart_out
    _ = ∑ j ∈ Finset.Icc 1 M_F, ∑ i ∈ F,
          if i ∈ shellOut j then |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.Icc 1 M_F,
          2 * (12 : ℝ) ^ (1 - α₂) * R ^ (-(α₂ - α)) * discreteIntFractionalMaximal α₂ x k *
            ((2 : ℝ) ^ (-(α₂ - α))) ^ j :=
        Finset.sum_le_sum hshell_out_bd
    _ = 2 * (12 : ℝ) ^ (1 - α₂) * R ^ (-(α₂ - α)) * discreteIntFractionalMaximal α₂ x k *
          ∑ j ∈ Finset.Icc 1 M_F, ((2 : ℝ) ^ (-(α₂ - α))) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (12 : ℝ) ^ (1 - α₂) * R ^ (-(α₂ - α)) * discreteIntFractionalMaximal α₂ x k *
          (1 - (2 : ℝ) ^ (-(α₂ - α)))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (by positivity [discreteIntFractionalMaximal_nonneg α₂ x k])
    _ = (2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α)))) * R ^ (-(α₂ - α)) *
          discreteIntFractionalMaximal α₂ x k := by ring

/-- **Hedberg–Welland dyadic splitting**: for `0 ≤ α₁ < α < α₂ < 1` and any splitting radius
`R > 0`, `|I_α x(k)|` is dominated by a linear combination of `R ^ (α - α₁) * M_{α₁} x(k)` and
`R ^ (-(α₂ - α)) * M_{α₂} x(k)`. -/
theorem discreteIntRieszPotential_abs_le_dyadic_split {α α₁ α₂ R : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁ : α₁ < α) (hα : α < α₂) (hα₂1 : α₂ < 1) (hR : 0 < R)
    {x : ℤ → ℝ} (hx : Summable (fun i ↦ |x i|)) (k : ℤ) :
    |discreteIntRieszPotential α x k| ≤
      (2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1)) * R ^ (α - α₁) *
        discreteIntFractionalMaximal α₁ x k +
      (2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α)))) * R ^ (-(α₂ - α)) *
        discreteIntFractionalMaximal α₂ x k := by
  have hα01 : α < 1 := hα.trans hα₂1
  have hsum_kern : Summable (fun i : ℤ ↦ |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
    refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun i ↦ ?_) hx
    by_cases hik : i = k
    · subst hik; simp [Real.zero_rpow (sub_ne_zero.mpr hα01.ne')]
    · have h1 : (1 : ℝ) ≤ ((k - i).natAbs : ℝ) :=
        Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hik)))
      exact div_le_self (abs_nonneg _) (Real.one_le_rpow h1 (sub_nonneg.mpr hα01.le))
  have habs_le := discreteIntRieszPotential_abs_le k hsum_kern
  rw [discreteIntRieszPotential_def] at habs_le ⊢
  have hsplit_eq : (fun i : ℤ ↦ if i = k then 0 else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) =
      fun i ↦ rieszInnerTerm α R x k i + rieszOuterTerm α R x k i := by
    ext i
    dsimp only [rieszInnerTerm, rieszOuterTerm]
    by_cases hik : i = k
    · subst hik
      simp [Real.zero_rpow (sub_ne_zero.mpr hα01.ne')]
    · by_cases hle : ((k - i).natAbs : ℝ) ≤ R
      · rw [ite_eq_right hik, ite_eq_left ⟨hik, hle⟩, ite_eq_right (not_lt.mpr hle), add_zero]
      · rw [ite_eq_right hik, ite_eq_right (fun h ↦ hle h.2), ite_eq_left (lt_of_not_ge hle),
          zero_add]
  have hinner_sum : Summable (rieszInnerTerm α R x k) :=
    Summable.of_nonneg_of_le
      (fun i ↦ by dsimp only [rieszInnerTerm]; split_ifs <;> positivity)
      (fun i ↦ by
        dsimp only [rieszInnerTerm]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsum_kern
  have houter_sum : Summable (rieszOuterTerm α R x k) :=
    Summable.of_nonneg_of_le
      (fun i ↦ by dsimp only [rieszOuterTerm]; split_ifs <;> positivity)
      (fun i ↦ by
        dsimp only [rieszOuterTerm]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsum_kern
  have habs_split : |∑' i : ℤ, if i = k then 0 else x i / ((k - i).natAbs : ℝ) ^ (1 - α)| ≤
      ∑' i : ℤ, (rieszInnerTerm α R x k i + rieszOuterTerm α R x k i) := by
    convert habs_le using 2
    exact (congrArg tsum hsplit_eq).symm
  calc |∑' i : ℤ, if i = k then 0 else x i / ((k - i).natAbs : ℝ) ^ (1 - α)|
      ≤ ∑' i : ℤ, (rieszInnerTerm α R x k i + rieszOuterTerm α R x k i) := habs_split
    _ = ∑' i : ℤ, rieszInnerTerm α R x k i + ∑' i : ℤ, rieszOuterTerm α R x k i :=
        hinner_sum.tsum_add houter_sum
    _ ≤ (2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1)) * R ^ (α - α₁) *
          discreteIntFractionalMaximal α₁ x k +
        (2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α)))) * R ^ (-(α₂ - α)) *
          discreteIntFractionalMaximal α₂ x k :=
        add_le_add (rieszInner_tsum_le hα₁0 hα₁ hα01 hR hx k)
          (rieszOuter_tsum_le (hα₁0.trans hα₁.le) hα hα₂1 hR hx k houter_sum)

/-- **General two-parameter Hedberg–Welland interpolation domination**: for `0 ≤ α₁ < α < α₂ < 1`,
`|I_α x(k)|` is dominated pointwise by
`C * (M_{α₁} x(k)) ^ ((α₂ - α)/(α₂ - α₁)) * (M_{α₂} x(k)) ^ ((α - α₁)/(α₂ - α₁))`. -/
theorem discreteIntRieszPotential_abs_le_interp {α α₁ α₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁ : α₁ < α) (hα : α < α₂) (hα₂1 : α₂ < 1)
    {x : ℤ → ℝ} (hx : Summable (fun i ↦ |x i|)) (k : ℤ) :
    |discreteIntRieszPotential α x k| ≤
      2 * max (2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1))
              (2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α)))) *
        (discreteIntFractionalMaximal α₁ x k) ^ ((α₂ - α) / (α₂ - α₁)) *
        (discreteIntFractionalMaximal α₂ x k) ^ ((α - α₁) / (α₂ - α₁)) := by
  set C₁ : ℝ := 2 * (12 : ℝ) ^ (1 - α₁) / ((2 : ℝ) ^ (α - α₁) - 1)
  set C₂ : ℝ := 2 * (12 : ℝ) ^ (1 - α₂) / (1 - (2 : ℝ) ^ (-(α₂ - α)))
  set A : ℝ := discreteIntFractionalMaximal α₁ x k
  set B : ℝ := discreteIntFractionalMaximal α₂ x k
  set θ₁ : ℝ := (α₂ - α) / (α₂ - α₁)
  set θ₂ : ℝ := (α - α₁) / (α₂ - α₁)
  have hε₁ : 0 < α - α₁ := sub_pos.mpr hα₁
  have hε₂ : 0 < α₂ - α := sub_pos.mpr hα
  have hε : 0 < α₂ - α₁ := sub_pos.mpr (hα₁.trans hα)
  have hθ₁ : 0 < θ₁ := div_pos hε₂ hε
  have hθ₂ : 0 < θ₂ := div_pos hε₁ hε
  have hC₁ : 0 < C₁ := by
    dsimp [C₁]
    exact div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow one_lt_two hε₁))
  have hC₂ : 0 < C₂ := by
    dsimp [C₂]
    exact div_pos (by positivity)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  have hA0 : 0 ≤ A := discreteIntFractionalMaximal_nonneg α₁ x k
  have hB0 : 0 ≤ B := discreteIntFractionalMaximal_nonneg α₂ x k
  by_cases hA_eq : A = 0
  · rw [hA_eq, Real.zero_rpow hθ₁.ne']
    simp only [mul_zero, zero_mul]
    by_cases hB_eq : B = 0
    · have h1 := discreteIntRieszPotential_abs_le_dyadic_split hα₁0 hα₁ hα hα₂1 zero_lt_one hx k
      change |discreteIntRieszPotential α x k| ≤ C₁ * (1 : ℝ) ^ (α - α₁) * A +
        C₂ * (1 : ℝ) ^ (-(α₂ - α)) * B at h1
      rw [hA_eq, hB_eq] at h1
      linarith [abs_nonneg (discreteIntRieszPotential α x k)]
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_eq)
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max ((C₂ * B / δ) ^ (1 / (α₂ - α))) 1) one_lt_two
      set R : ℝ := (2 : ℝ) ^ N
      have hR : 0 < R := pow_pos zero_lt_two N
      have hsplit := discreteIntRieszPotential_abs_le_dyadic_split hα₁0 hα₁ hα hα₂1 hR hx k
      change |discreteIntRieszPotential α x k| ≤ C₁ * R ^ (α - α₁) * A +
        C₂ * R ^ (-(α₂ - α)) * B at hsplit
      rw [hA_eq, mul_zero, zero_add] at hsplit
      have hR_gt : (C₂ * B / δ) ^ (1 / (α₂ - α)) < R := (le_max_left _ _).trans_lt hN
      have hR_pow : C₂ * B / δ < R ^ (α₂ - α) := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hR_gt hε₂
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε₂.ne', Real.rpow_one] at h1
      have hterm_lt : C₂ * R ^ (-(α₂ - α)) * B ≤ δ := by
        rw [Real.rpow_neg hR.le, mul_comm C₂, mul_assoc, ← div_eq_inv_mul,
          div_le_iff₀ (Real.rpow_pos_of_pos hR _)]
        rw [div_lt_iff₀ hδ] at hR_pow
        linarith
      linarith
  · by_cases hB_eq : B = 0
    · rw [hB_eq, Real.zero_rpow hθ₂.ne']
      simp only [mul_zero]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max ((C₁ * A / δ) ^ (1 / (α - α₁))) 1) one_lt_two
      set R : ℝ := ((2 : ℝ) ^ N)⁻¹
      have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two N)
      have hsplit := discreteIntRieszPotential_abs_le_dyadic_split hα₁0 hα₁ hα hα₂1 hR hx k
      change |discreteIntRieszPotential α x k| ≤ C₁ * R ^ (α - α₁) * A +
        C₂ * R ^ (-(α₂ - α)) * B at hsplit
      rw [hB_eq, mul_zero, add_zero] at hsplit
      have h2N_gt : (C₁ * A / δ) ^ (1 / (α - α₁)) < (2 : ℝ) ^ N := (le_max_left _ _).trans_lt hN
      have h2N_pow : C₁ * A / δ < ((2 : ℝ) ^ N) ^ (α - α₁) := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h2N_gt hε₁
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε₁.ne', Real.rpow_one] at h1
      have hterm_lt : C₁ * R ^ (α - α₁) * A ≤ δ := by
        dsimp [R]
        rw [Real.inv_rpow (by positivity), mul_comm C₁, mul_assoc, ← div_eq_inv_mul,
          div_le_iff₀ (Real.rpow_pos_of_pos (pow_pos zero_lt_two N) _)]
        rw [div_lt_iff₀ hδ] at h2N_pow
        linarith
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
      have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_eq)
      set R : ℝ := (B / A) ^ (α₂ - α₁)⁻¹
      have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
      have hsplit := discreteIntRieszPotential_abs_le_dyadic_split hα₁0 hα₁ hα hα₂1 hR hx k
      change |discreteIntRieszPotential α x k| ≤ C₁ * R ^ (α - α₁) * A +
        C₂ * R ^ (-(α₂ - α)) * B at hsplit
      have hterm1 : R ^ (α - α₁) * A = A ^ θ₁ * B ^ θ₂ := by
        calc R ^ (α - α₁) * A
            = (B / A) ^ θ₂ * A := by
              dsimp [R, θ₂]
              rw [← Real.rpow_mul (div_pos hB_pos hA_pos).le, inv_mul_eq_div]
          _ = B ^ θ₂ * (A ^ (1 : ℝ) * A ^ (-θ₂)) := by
              rw [Real.div_rpow hB0 hA0, div_eq_mul_inv, ← Real.rpow_neg hA0, Real.rpow_one]
              ring
          _ = B ^ θ₂ * A ^ (1 + -θ₂) := by rw [← Real.rpow_add hA_pos]
          _ = A ^ θ₁ * B ^ θ₂ := by
              have h1t : 1 + -θ₂ = θ₁ := by dsimp [θ₁, θ₂]; field_simp [hε.ne']; ring
              rw [h1t, mul_comm]
      have hterm2 : R ^ (-(α₂ - α)) * B = A ^ θ₁ * B ^ θ₂ := by
        calc R ^ (-(α₂ - α)) * B
            = (B / A) ^ (-θ₁) * B := by
              dsimp [R, θ₁]
              rw [← Real.rpow_mul (div_pos hB_pos hA_pos).le]
              congr 1; field_simp [hε.ne']
          _ = A ^ θ₁ * (B ^ (1 : ℝ) * B ^ (-θ₁)) := by
              rw [Real.div_rpow hB0 hA0, div_eq_mul_inv, Real.rpow_neg hB0, Real.rpow_neg hA0,
                inv_inv, Real.rpow_one]
              ring
          _ = A ^ θ₁ * B ^ (1 + -θ₁) := by rw [← Real.rpow_add hB_pos]
          _ = A ^ θ₁ * B ^ θ₂ := by
              have h1t : 1 + -θ₁ = θ₂ := by dsimp [θ₁, θ₂]; field_simp [hε.ne']; ring
              rw [h1t]
      calc |discreteIntRieszPotential α x k|
          ≤ C₁ * (R ^ (α - α₁) * A) + C₂ * (R ^ (-(α₂ - α)) * B) := by
            linarith [hsplit]
        _ = (C₁ + C₂) * (A ^ θ₁ * B ^ θ₂) := by rw [hterm1, hterm2]; ring
        _ ≤ (2 * max C₁ C₂) * (A ^ θ₁ * B ^ θ₂) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]
        _ = 2 * max C₁ C₂ * A ^ θ₁ * B ^ θ₂ := by ring

/-- **Hedberg–Welland symmetric geometric-mean domination**: for `0 < α < 1` and
`0 < ε < min α (1 - α)`, `|I_α x(k)|` ≤ `C_{α, ε} * (M_{α - ε} x(k) * M_{α + ε} x(k)) ^ (1 / 2)`. -/
theorem discreteIntRieszPotential_abs_le_geom_mean {α ε : ℝ}
    (hε0 : 0 < ε) (hε_lo : ε ≤ α) (hε_hi : α + ε < 1)
    {x : ℤ → ℝ} (hx : Summable (fun i ↦ |x i|)) (k : ℤ) :
    |discreteIntRieszPotential α x k| ≤
      2 * max (2 * (12 : ℝ) ^ (1 - (α - ε)) / ((2 : ℝ) ^ ε - 1))
              (2 * (12 : ℝ) ^ (1 - (α + ε)) / (1 - (2 : ℝ) ^ (-ε))) *
        (discreteIntFractionalMaximal (α - ε) x k * discreteIntFractionalMaximal (α + ε) x k) ^
          ((1 : ℝ) / 2) := by
  have h := discreteIntRieszPotential_abs_le_interp (sub_nonneg.mpr hε_lo)
    (sub_lt_self α hε0) (lt_add_of_pos_right α hε0) hε_hi hx k
  have hexp1 : ((α + ε) - α) / ((α + ε) - (α - ε)) = (1 : ℝ) / 2 := by
    field_simp [(two_pos.trans_le (by linarith : (2 : ℝ) ≤ 2) : (0 : ℝ) < 2).ne', hε0.ne']
    ring
  have hexp2 : (α - (α - ε)) / ((α + ε) - (α - ε)) = (1 : ℝ) / 2 := by
    field_simp [hε0.ne']
    ring
  have hsub1 : α - (α - ε) = ε := by ring
  have hsub2 : (α + ε) - α = ε := by ring
  rw [hexp1, hexp2, hsub1, hsub2, mul_assoc,
    ← Real.mul_rpow (discreteIntFractionalMaximal_nonneg _ _ _)
      (discreteIntFractionalMaximal_nonneg _ _ _)] at h
  exact h

end MeasureTheory

