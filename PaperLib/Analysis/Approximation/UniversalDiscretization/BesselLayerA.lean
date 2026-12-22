module

public import PaperLib.Analysis.Approximation.UniversalDiscretization.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Analysis.Approximation.UniversalDiscretization.EmpiricalChaining

/-!
# Layer A: Bessel Nikolskii Inequalities and Random $L_2$-Universal Discretization

This module proves the Dai–Temlyakov random $L_p$-universal discretization theorem ($1 \le p \le 2$)
for finite measurable uniformly bounded Bessel systems on probability spaces directly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without any `megatheorem` assumptions.

## Main results

* `PaperLib.Analysis.Approximation.UniversalDiscretization.bessel_sum_norm_le`:
  $\ell_1$-coefficient bound for $u$-sparse combinations of a Bessel system.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.bessel_sup_norm_le_l2`: pointwise
  $L_2$ Nikolskii inequality for $u$-sparse combinations of a uniformly bounded Bessel system.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.lpNorm_rpow_eq_integral_sparse`:
  integral representation $\|f\|_{L_p(\mu)}^p = \int |f|^p \, d\mu$ on $\Sigma_u(\mathcal{D})$.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.bessel_sup_norm_le_lp`: pointwise
  $L_p$ Nikolskii inequality ($1 \le p \le 2$) for $u$-sparse combinations of a uniformly bounded
  Bessel system.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.log_eight_mul_le_of_threshold`:
  elementary comparison converting the Dai–Temlyakov sample threshold into the Maurey logarithmic
  budget.
* `PaperLib.Analysis.Approximation.UniversalDiscretization.layerA_l2_random_discretization`:
  Layer A random $L_2$-universal discretization with failure probability at most
  $\exp(-c_2 m / (K u))$.

## References

* F. Dai and V. Temlyakov, *Random points are good for universal discretization*,
  J. Math. Anal. Appl. **529** (2024), no. 1, 127570, Theorem 1.2
  (DOI: `10.1016/j.jmaa.2023.127570`).
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018
  (DOI: `10.1017/9781108231596`).
-/

public section

noncomputable section

open MeasureTheory PaperLib.MeasureTheory

namespace PaperLib.Analysis.Approximation.UniversalDiscretization

open scoped ENNReal

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma measurable_finset_sup' {α β : Type*} [MeasurableSpace α]
    {s : Finset β} (hs : s.Nonempty) {f : β → α → ℝ}
    (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun x ↦ s.sup' hs (fun b ↦ f b x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun b ↦ f b x)) =
        fun x ↦ f a x ⊔ s.sup' hs (fun b ↦ f b x) := by
      ext x
      refine le_antisymm (Finset.sup'_le _ _ fun b hb ↦ ?_)
        (sup_le (Finset.le_sup' (fun b ↦ f b x) (Finset.mem_cons_self a s))
          (Finset.sup'_le _ _ fun b hb ↦
            Finset.le_sup' (fun b ↦ f b x) (Finset.mem_cons_of_mem hb)))
      rcases Finset.mem_cons.mp hb with rfl | hb
      · exact le_sup_left
      · exact (Finset.le_sup' (fun b ↦ f b x) hb).trans le_sup_right
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma le_finset_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : f a ≤ s.sup' hs f :=
  Finset.le_sup' f ha

private lemma sup'_congr_fun {α : Type*} {s : Finset α} (hs : s.Nonempty) {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : s.sup' hs f = s.sup' hs g :=
  le_antisymm (Finset.sup'_le hs _ fun a ha ↦ (h a ha).le.trans (le_finset_sup' hs g ha))
    (Finset.sup'_le hs _ fun a ha ↦ (h a ha).symm.le.trans (le_finset_sup' hs f ha))

/-! ### 1. Bessel Nikolskii inequalities and sample threshold bounds -/

/-- $\ell_1$-coefficient bound for $u$-sparse linear combinations of a Bessel system. -/
theorem bessel_sum_norm_le {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : I → Ω → ℂ} {K : ℝ} (hB : IsBesselSystem μ D K)
    {J : Finset I} {u : ℕ} (hJ : J.card ≤ u) (a : I → ℂ) :
    ∑ j ∈ J, ‖a j‖ ≤ Real.sqrt (K * (u : ℝ)) * lpNorm (∑ j ∈ J, a j • D j) 2 μ := by
  have hcs : (∑ j ∈ J, ‖a j‖) ^ 2 ≤ (J.card : ℝ) * ∑ j ∈ J, ‖a j‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq J (fun j ↦ ‖a j‖)
  have hsq : (∑ j ∈ J, ‖a j‖) ^ 2 ≤
      (Real.sqrt (K * (u : ℝ)) * lpNorm (∑ j ∈ J, a j • D j) 2 μ) ^ 2 := by
    have hJ_r : (J.card : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hJ
    have hB_j := hB.2 J a
    have hKu : 0 ≤ K * (u : ℝ) := mul_nonneg hB.1.le (Nat.cast_nonneg u)
    calc
      (∑ j ∈ J, ‖a j‖) ^ 2
        ≤ (J.card : ℝ) * ∑ j ∈ J, ‖a j‖ ^ 2 := hcs
      _ ≤ (u : ℝ) * (K * lpNorm (∑ j ∈ J, a j • D j) 2 μ ^ 2) :=
          mul_le_mul hJ_r hB_j (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg u)
      _ = (K * (u : ℝ)) * lpNorm (∑ j ∈ J, a j • D j) 2 μ ^ 2 := by ring
      _ = (Real.sqrt (K * (u : ℝ)) * lpNorm (∑ j ∈ J, a j • D j) 2 μ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hKu]
  have hnn : 0 ≤ Real.sqrt (K * (u : ℝ)) * lpNorm (∑ j ∈ J, a j • D j) 2 μ :=
    mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hnn)

/-- Pointwise $L_2$ Nikolskii inequality for $u$-sparse combinations of a uniformly bounded
Bessel system. -/
theorem bessel_sup_norm_le_l2 {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : I → Ω → ℂ} (hD : IsUniformlyBoundedSystem D) {K : ℝ} (hB : IsBesselSystem μ D K)
    {u : ℕ} {f : Ω → ℂ} (hf : f ∈ sparseSet D u) (x : Ω) :
    ‖f x‖ ≤ Real.sqrt (K * (u : ℝ)) * lpNorm f 2 μ := by
  rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, a, hJ, rfl⟩
  calc
    ‖(∑ j ∈ J, a j • D j) x‖
      = ‖∑ j ∈ J, a j * D j x‖ := by simp [Finset.sum_apply]
    _ ≤ ∑ j ∈ J, ‖a j * D j x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, ‖a j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hD j x)
    _ ≤ Real.sqrt (K * (u : ℝ)) * lpNorm (∑ j ∈ J, a j • D j) 2 μ :=
        bessel_sum_norm_le hB hJ a

/-- Every $u$-sparse combination of measurable dictionary atoms is measurable. -/
lemma measurable_of_mem_sparseSet {Ω I : Type*} [MeasurableSpace Ω]
    {D : I → Ω → ℂ} (hD_meas : ∀ i, Measurable (D i)) {u : ℕ} {f : Ω → ℂ}
    (hf : f ∈ sparseSet D u) : Measurable f := by
  rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, a, _, rfl⟩
  have hfun : (∑ j ∈ J, a j • D j) = fun x ↦ ∑ j ∈ J, a j * D j x := by
    ext x; simp [Finset.sum_apply]
  rw [hfun]
  exact Finset.measurable_sum J fun j _ ↦ measurable_const.mul (hD_meas j)

/-- Integral representation $\|f\|_{L_p(\mu)}^p = \int |f|^p \, d\mu$ for $u$-sparse combinations
of a measurable system on a measure space (`0 < p`). -/
theorem lpNorm_rpow_eq_integral_sparse {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) {p : ℝ} (hp : 0 < p)
    {u : ℕ} {f : Ω → ℂ} (hf : f ∈ sparseSet D u) :
    lpNorm f (ENNReal.ofReal p) μ ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hf_meas : Measurable f := measurable_of_mem_sparseSet hD_meas hf
  have hlp := lpNorm_eq_integral_norm_rpow_toReal (μ := μ)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le] at hlp
  rw [hlp, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Pointwise $L_p$ Nikolskii inequality ($1 \le p \le 2$) for $u$-sparse combinations of a
measurable uniformly bounded Bessel system on a probability space. -/
theorem bessel_sup_norm_le_lp {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) (hD_ub : IsUniformlyBoundedSystem D)
    {K : ℝ} (hK : 1 ≤ K) (hB : IsBesselSystem μ D K)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {u : ℕ} (hu : 1 ≤ u)
    {f : Ω → ℂ} (hf : f ∈ sparseSet D u) (x : Ω) :
    ‖f x‖ ≤ (K * (u : ℝ)) ^ (1 / p) * lpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hKu_pos : 0 < K * (u : ℝ) := by
    have : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu; nlinarith
  set B : ℝ := Real.sqrt (K * (u : ℝ)) * lpNorm f 2 μ
  have hB_bound : ∀ y, ‖f y‖ ≤ B := bessel_sup_norm_le_l2 hD_ub hB hf
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
  rcases eq_or_lt_of_le (lpNorm_nonneg (f := f) (p := 2) (μ := μ)) with hl2_zero | hl2_pos
  · have hfx0 : ‖f x‖ ≤ 0 := by simpa [B, ← hl2_zero] using hB_bound x
    exact hfx0.trans (mul_nonneg (Real.rpow_nonneg hKu_pos.le _) lpNorm_nonneg)
  · have hpt : ∀ y, ‖f y‖ ^ (2 : ℝ) ≤ B ^ (2 - p) * ‖f y‖ ^ p := by
      intro y
      rcases eq_or_lt_of_le (norm_nonneg (f y)) with hy0 | hy_pos
      · rw [← hy0, Real.zero_rpow (by norm_num), Real.zero_rpow hp0.ne', mul_zero]
      · have hsplit : (2 : ℝ) = (2 - p) + p := by ring
        conv_lhs => rw [hsplit, Real.rpow_add hy_pos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hy_pos.le (hB_bound y) (sub_nonneg.mpr hp2))
          (Real.rpow_nonneg hy_pos.le p)
    have hf_meas : Measurable f := measurable_of_mem_sparseSet hD_meas hf
    have hint2 : Integrable (fun y ↦ ‖f y‖ ^ (2 : ℝ)) μ :=
      Integrable.of_bound (hf_meas.norm.pow_const 2).aestronglyMeasurable (B ^ (2 : ℝ))
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hB_bound y) (by norm_num))
    have hintp : Integrable (fun y ↦ ‖f y‖ ^ p) μ :=
      Integrable.of_bound (hf_meas.norm.pow_const p).aestronglyMeasurable (B ^ p)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hB_bound y) hp0.le)
    have hl2_eq : lpNorm f 2 μ ^ (2 : ℝ) = ∫ y, ‖f y‖ ^ (2 : ℝ) ∂μ := by
      have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
      simpa [htwo] using lpNorm_rpow_eq_integral_sparse hD_meas (p := 2) (by norm_num) hf
    have hlp_eq : lpNorm f (ENNReal.ofReal p) μ ^ p = ∫ y, ‖f y‖ ^ p ∂μ :=
      lpNorm_rpow_eq_integral_sparse hD_meas hp0 hf
    have hint_le : lpNorm f 2 μ ^ (2 : ℝ) ≤ B ^ (2 - p) * lpNorm f (ENNReal.ofReal p) μ ^ p := by
      rw [hl2_eq, hlp_eq, ← integral_const_mul]
      exact integral_mono hint2 (hintp.const_mul _) hpt
    have hB_pow : B ^ (2 - p) = (K * (u : ℝ)) ^ ((2 - p) / 2) * lpNorm f 2 μ ^ (2 - p) := by
      dsimp [B]
      rw [Real.mul_rpow (Real.sqrt_nonneg _) lpNorm_nonneg, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hKu_pos.le]
      ring_nf
    have hl2_split : lpNorm f 2 μ ^ (2 : ℝ) = lpNorm f 2 μ ^ (2 - p) * lpNorm f 2 μ ^ p := by
      rw [← Real.rpow_add hl2_pos]; congr 1; ring
    rw [hB_pow, hl2_split] at hint_le
    have hpow_le : lpNorm f 2 μ ^ p ≤
        (K * (u : ℝ)) ^ ((2 - p) / 2) * lpNorm f (ENNReal.ofReal p) μ ^ p := by
      have hpos : 0 < lpNorm f 2 μ ^ (2 - p) := Real.rpow_pos_of_pos hl2_pos _
      have hmul : lpNorm f 2 μ ^ (2 - p) * lpNorm f 2 μ ^ p ≤
          lpNorm f 2 μ ^ (2 - p) *
            ((K * (u : ℝ)) ^ ((2 - p) / 2) * lpNorm f (ENNReal.ofReal p) μ ^ p) := by
        linarith
      exact le_of_mul_le_mul_left hmul hpos
    have hl2_le : lpNorm f 2 μ ≤
        (K * (u : ℝ)) ^ ((2 - p) / (2 * p)) * lpNorm f (ENNReal.ofReal p) μ := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hl2_pos.le p) hpow_le
        (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul hl2_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg hKu_pos.le _) (Real.rpow_nonneg lpNorm_nonneg p),
        ← Real.rpow_mul hKu_pos.le, ← Real.rpow_mul lpNorm_nonneg,
        mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
      refine hr.trans_eq ?_
      congr 2; ring
    calc
      ‖f x‖ ≤ Real.sqrt (K * (u : ℝ)) * lpNorm f 2 μ := hB_bound x
      _ ≤ (K * (u : ℝ)) ^ ((1 : ℝ) / 2) *
            ((K * (u : ℝ)) ^ ((2 - p) / (2 * p)) * lpNorm f (ENNReal.ofReal p) μ) := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left hl2_le (Real.rpow_nonneg hKu_pos.le _)
      _ = (K * (u : ℝ)) ^ (1 / p) * lpNorm f (ENNReal.ofReal p) μ := by
          rw [← mul_assoc, ← Real.rpow_add hKu_pos]
          congr 2; field_simp [hp0.ne']; ring

/-- Lower bound `1 / 2 < Real.log 2`. -/
lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hlt

/-- Upper bound `Real.log (4 * N + 1) ≤ 4 * max 1 (Real.log N)` for `N ≥ 1`. -/
lemma log_four_card_add_one_le {N : ℕ} (hN : 1 ≤ N) :
    Real.log (4 * (N : ℝ) + 1) ≤ 4 * max 1 (Real.log (N : ℝ)) := by
  have hN_r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h5_le : 4 * (N : ℝ) + 1 ≤ 5 * (N : ℝ) := by linarith
  have hlog5 : Real.log 5 ≤ 3 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he3 : (5 : ℝ) ≤ Real.exp 3 := by
      have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow ⊢; linarith
    rw [← Real.log_exp 3]
    exact Real.log_le_log (by norm_num) he3
  calc
    Real.log (4 * (N : ℝ) + 1)
      ≤ Real.log (5 * (N : ℝ)) := Real.log_le_log (by positivity) h5_le
    _ = Real.log 5 + Real.log (N : ℝ) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 3 * max 1 (Real.log (N : ℝ)) + max 1 (Real.log (N : ℝ)) :=
        add_le_add (by linarith [le_max_left (1 : ℝ) (Real.log (N : ℝ))]) (le_max_right _ _)
    _ = 4 * max 1 (Real.log (N : ℝ)) := by ring

/-- Logarithmic sample-threshold comparison converting the Dai–Temlyakov sample budget into the
Maurey $\log(8 m)$ budget. -/
theorem log_eight_mul_le_of_threshold {C₀ K : ℝ} {u N m : ℕ}
    (hC₀ : 1 ≤ C₀) (hK : 1 ≤ K) (hu1 : 1 ≤ u) (hm1 : 1 ≤ m)
    (hthresh : 70 * C₀ ^ 2 *
      (K * (u : ℝ) * max 1 (Real.log (N : ℝ)) * (Real.log (2 * K * (u : ℝ))) ^ 2) *
      (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (N : ℝ)))) ≤ (m : ℝ)) :
    C₀ * (K * (u : ℝ) * max 1 (Real.log (N : ℝ)) * (Real.log (2 * K * (u : ℝ))) ^ 2) *
      Real.log (8 * (m : ℝ)) ≤ (m : ℝ) := by
  have hu_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set M : ℝ := max 1 (Real.log (N : ℝ))
  have hM1 : 1 ≤ M := le_max_left _ _
  set L : ℝ := Real.log (2 * K * (u : ℝ))
  have hL_ge : (1 / 2 : ℝ) ≤ L :=
    log_two_gt_half.le.trans (Real.log_le_log zero_lt_two (by nlinarith))
  have hL_le : L ≤ 2 * K * (u : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * K * (u : ℝ) by nlinarith)]
  set A : ℝ := K * (u : ℝ) * M * L ^ 2
  set B : ℝ := L + Real.log M
  have hA_pos : 0 < A := by positivity
  have hB_ge : (1 / 2 : ℝ) ≤ B := by linarith [Real.log_nonneg hM1]
  have hA_le : A ≤ (2 * K * (u : ℝ)) ^ 3 * M := by
    have hKu : K * (u : ℝ) ≤ 2 * K * (u : ℝ) := by nlinarith
    have hL2 : L ^ 2 ≤ (2 * K * (u : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hL_le 2
    have h1 : K * (u : ℝ) * L ^ 2 ≤ (2 * K * (u : ℝ)) ^ 3 := by
      have := mul_le_mul hKu hL2 (sq_nonneg L) (by nlinarith)
      linarith
    have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ M)
    linarith
  have hlogA : Real.log A ≤ 3 * B := by
    have h2Ku : 0 < 2 * K * (u : ℝ) := by nlinarith
    calc
      Real.log A ≤ Real.log ((2 * K * (u : ℝ)) ^ 3 * M) := Real.log_le_log hA_pos hA_le
      _ = Real.log ((2 * K * (u : ℝ)) ^ 3) + Real.log M :=
          Real.log_mul (pow_pos h2Ku 3).ne' (by linarith)
      _ = 3 * L + Real.log M := by rw [Real.log_pow]; norm_num; rfl
      _ ≤ 3 * B := by linarith [Real.log_nonneg hM1]
  set Y : ℝ := 16 * C₀ * A
  have hY_pos : 0 < Y := by positivity
  have hlog8m : Real.log (8 * (m : ℝ)) ≤ 8 * (m : ℝ) / Y + Real.log Y := by
    have hdiv : Real.log (8 * (m : ℝ) / Y) ≤ 8 * (m : ℝ) / Y := by
      linarith [Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 8 * (m : ℝ)) hY_pos)]
    rw [Real.log_div (by positivity) hY_pos.ne'] at hdiv
    linarith
  have hlogY : Real.log Y ≤ 35 * C₀ * B := by
    have h16 : Real.log (16 * C₀) ≤ 16 * C₀ := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 16 * C₀ by linarith)]
    rw [show Y = (16 * C₀) * A by ring, Real.log_mul (by positivity) hA_pos.ne']
    nlinarith
  have hterm1 : C₀ * A * (8 * (m : ℝ) / Y) = (m : ℝ) / 2 := by
    dsimp [Y]; field_simp [hA_pos.ne', (show (0 : ℝ) < C₀ by linarith).ne']; ring
  calc
    C₀ * A * Real.log (8 * (m : ℝ))
      ≤ C₀ * A * (8 * (m : ℝ) / Y + Real.log Y) :=
        mul_le_mul_of_nonneg_left hlog8m (by positivity)
    _ = (m : ℝ) / 2 + C₀ * A * Real.log Y := by rw [mul_add, hterm1]
    _ ≤ (m : ℝ) / 2 + C₀ * A * (35 * C₀ * B) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogY (by positivity))
    _ = (m : ℝ) / 2 + (70 * C₀ ^ 2 * A * B) / 2 := by ring
    _ ≤ (m : ℝ) := by linarith

/-! ### 2. Shared probability helpers: $L_q$-Minkowski, Markov, and countable exhaustion -/

/-- Binary $L_q$-Minkowski inequality for nonnegative bounded measurable functions on a
probability space (`1 ≤ q`). -/
lemma integral_add_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q)
    {f g : Ω → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {Mf Mg : ℝ} (hMf : ∀ x, f x ≤ Mf) (hMg : ∀ x, g x ≤ Mg) :
    (∫ x, (f x + g x) ^ q ∂μ) ^ (1 / q) ≤
      (∫ x, (f x) ^ q ∂μ) ^ (1 / q) + (∫ x, (g x) ^ q ∂μ) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hint_f : Integrable (fun x ↦ (f x) ^ q) μ :=
    Integrable.of_bound (hf_m.pow_const q).aestronglyMeasurable ((max Mf 0) ^ q)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) q)]
        exact Real.rpow_le_rpow (hf0 x) ((hMf x).trans (le_max_left _ _)) hq0.le)
  have hint_g : Integrable (fun x ↦ (g x) ^ q) μ :=
    Integrable.of_bound (hg_m.pow_const q).aestronglyMeasurable ((max Mg 0) ^ q)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg0 x) q)]
        exact Real.rpow_le_rpow (hg0 x) ((hMg x).trans (le_max_left _ _)) hq0.le)
  have hint_fg : Integrable (fun x ↦ (f x + g x) ^ q) μ :=
    Integrable.of_bound ((hf_m.add hg_m).pow_const q).aestronglyMeasurable
      ((max Mf 0 + max Mg 0) ^ q)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (hf0 x) (hg0 x)) q)]
        exact Real.rpow_le_rpow (add_nonneg (hf0 x) (hg0 x))
          (add_le_add ((hMf x).trans (le_max_left _ _)) ((hMg x).trans (le_max_left _ _))) hq0.le)
  set A : ℝ := (∫ x, (f x) ^ q ∂μ) ^ (1 / q)
  set B : ℝ := (∫ x, (g x) ^ q ∂μ) ^ (1 / q)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hf0 x) q) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hg0 x) q) _
  have hAq : A ^ q = ∫ x, (f x) ^ q ∂μ := by
    dsimp [A]
    rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (hf0 x) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hBq : B ^ q = ∫ x, (g x) ^ q ∂μ := by
    dsimp [B]
    rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (hg0 x) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  rcases eq_or_lt_of_le hA0 with hA_zero | hA_pos
  · have hfq0 : ∫ x, (f x) ^ q ∂μ = 0 := by
      rw [← hAq, ← hA_zero, Real.zero_rpow hq0.ne']
    have hae : (fun x ↦ (f x) ^ q) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hf0 x) q) hint_f).mp hfq0
    have heq : (fun x ↦ (f x + g x) ^ q) =ᵐ[μ] (fun x ↦ (g x) ^ q) := by
      filter_upwards [hae] with x hx
      have hfx : f x = 0 := by
        by_contra hne
        have hpos : 0 < (f x) ^ q := Real.rpow_pos_of_pos (lt_of_le_of_ne (hf0 x) (Ne.symm hne)) q
        exact hpos.ne' hx
      simp [hfx]
    rw [integral_congr_ae heq, ← hA_zero, zero_add]
  · rcases eq_or_lt_of_le hB0 with hB_zero | hB_pos
    · have hgq0 : ∫ x, (g x) ^ q ∂μ = 0 := by
        rw [← hBq, ← hB_zero, Real.zero_rpow hq0.ne']
      have hae : (fun x ↦ (g x) ^ q) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hg0 x) q) hint_g).mp hgq0
      have heq : (fun x ↦ (f x + g x) ^ q) =ᵐ[μ] (fun x ↦ (f x) ^ q) := by
        filter_upwards [hae] with x hx
        have hgx : g x = 0 := by
          by_contra hne
          have hpos : 0 < (g x) ^ q :=
            Real.rpow_pos_of_pos (lt_of_le_of_ne (hg0 x) (Ne.symm hne)) q
          exact hpos.ne' hx
        simp [hgx]
      rw [integral_congr_ae heq, ← hB_zero, add_zero]
    · set t : ℝ := A / (A + B)
      have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
      have ht0 : 0 ≤ t := by positivity
      have h1mt : 1 - t = B / (A + B) := by
        dsimp [t]; field_simp [hAB_pos.ne']; ring
      have h1mt0 : 0 ≤ 1 - t := by rw [h1mt]; positivity
      have hpt : ∀ x, ((f x + g x) / (A + B)) ^ q ≤
          t * (f x / A) ^ q + (1 - t) * (g x / B) ^ q := fun x ↦ by
        have hcomb : t * (f x / A) + (1 - t) * (g x / B) = (f x + g x) / (A + B) := by
          rw [h1mt]; dsimp [t]; field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
        have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.mpr (div_nonneg (hf0 x) hA_pos.le))
          (Set.mem_Ici.mpr (div_nonneg (hg0 x) hB_pos.le)) ht0 h1mt0 (add_sub_cancel t 1)
        simpa [smul_eq_mul, hcomb] using hconv
      have hdiv_int : ∫ x, ((f x + g x) / (A + B)) ^ q ∂μ ≤ 1 := by
        have hint_lhs : Integrable (fun x ↦ ((f x + g x) / (A + B)) ^ q) μ := by
          have : (fun x ↦ ((f x + g x) / (A + B)) ^ q) =
              fun x ↦ (f x + g x) ^ q / (A + B) ^ q := by
            ext x; exact Real.div_rpow (add_nonneg (hf0 x) (hg0 x)) hAB_pos.le q
          rw [this]; exact hint_fg.div_const _
        have hint_r1 : Integrable (fun x ↦ t * (f x / A) ^ q) μ := by
          have : (fun x ↦ t * (f x / A) ^ q) = fun x ↦ (t / A ^ q) * (f x) ^ q := by
            ext x; rw [Real.div_rpow (hf0 x) hA_pos.le q]; ring
          rw [this]; exact hint_f.const_mul _
        have hint_r2 : Integrable (fun x ↦ (1 - t) * (g x / B) ^ q) μ := by
          have : (fun x ↦ (1 - t) * (g x / B) ^ q) = fun x ↦ ((1 - t) / B ^ q) * (g x) ^ q := by
            ext x; rw [Real.div_rpow (hg0 x) hB_pos.le q]; ring
          rw [this]; exact hint_g.const_mul _
        calc
          ∫ x, ((f x + g x) / (A + B)) ^ q ∂μ
            ≤ ∫ x, (t * (f x / A) ^ q + (1 - t) * (g x / B) ^ q) ∂μ :=
              integral_mono hint_lhs (hint_r1.add hint_r2) hpt
          _ = t * ((∫ x, (f x) ^ q ∂μ) / A ^ q) + (1 - t) * ((∫ x, (g x) ^ q ∂μ) / B ^ q) := by
              rw [integral_add hint_r1 hint_r2]
              have h1 : ∫ x, t * (f x / A) ^ q ∂μ = t * ((∫ x, (f x) ^ q ∂μ) / A ^ q) := by
                have he : (fun x ↦ t * (f x / A) ^ q) = fun x ↦ (t / A ^ q) * (f x) ^ q := by
                  ext x; rw [Real.div_rpow (hf0 x) hA_pos.le q]; ring
                rw [he, integral_const_mul]; ring
              have h2 : ∫ x, (1 - t) * (g x / B) ^ q ∂μ =
                  (1 - t) * ((∫ x, (g x) ^ q ∂μ) / B ^ q) := by
                have he : (fun x ↦ (1 - t) * (g x / B) ^ q) =
                    fun x ↦ ((1 - t) / B ^ q) * (g x) ^ q := by
                  ext x; rw [Real.div_rpow (hg0 x) hB_pos.le q]; ring
                rw [he, integral_const_mul]; ring
              rw [h1, h2]
          _ = 1 := by
              rw [← hAq, ← hBq, div_self (Real.rpow_pos_of_pos hA_pos q).ne',
                div_self (Real.rpow_pos_of_pos hB_pos q).ne']; ring
      have hq_le : ∫ x, (f x + g x) ^ q ∂μ ≤ (A + B) ^ q := by
        have hrew : ∫ x, ((f x + g x) / (A + B)) ^ q ∂μ =
            (∫ x, (f x + g x) ^ q ∂μ) / (A + B) ^ q := by
          have he : (fun x ↦ ((f x + g x) / (A + B)) ^ q) =
              fun x ↦ (f x + g x) ^ q / (A + B) ^ q := by
            ext x; exact Real.div_rpow (add_nonneg (hf0 x) (hg0 x)) hAB_pos.le q
          rw [he, integral_div]
        rw [hrew, div_le_one (Real.rpow_pos_of_pos hAB_pos q)] at hdiv_int
        exact hdiv_int
      have hr := Real.rpow_le_rpow
        (integral_nonneg fun x ↦ Real.rpow_nonneg (add_nonneg (hf0 x) (hg0 x)) q)
        hq_le (one_div_nonneg.mpr hq0.le)
      rwa [← Real.rpow_mul hAB_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one] at hr

/-- $L_q$-Markov inequality on a probability space (`0 < q`, `0 < t`). -/
lemma markov_lq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q t C : ℝ} (hq : 0 < q) (ht : 0 < t) (hC : 0 ≤ C)
    {Z : Ω → ℝ} (hZ_m : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    {M : ℝ} (hM : ∀ x, Z x ≤ M)
    (hLq : (∫ x, (Z x) ^ q ∂μ) ^ (1 / q) ≤ C) :
    μ {x | t < Z x} ≤ ENNReal.ofReal ((C / t) ^ q) := by
  have hint : Integrable (fun x ↦ (Z x) ^ q) μ :=
    Integrable.of_bound (hZ_m.pow_const q).aestronglyMeasurable ((max M 0) ^ q)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ0 x) q)]
        exact Real.rpow_le_rpow (hZ0 x) ((hM x).trans (le_max_left _ _)) hq.le)
  have hZq_le : ∫ x, (Z x) ^ q ∂μ ≤ C ^ q := by
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hZ0 x) q) _) hLq hq.le
    rwa [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (hZ0 x) q),
      one_div_mul_cancel hq.ne', Real.rpow_one] at hpow
  set E : Set Ω := {x | t < Z x}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hZ_m
  have hind_le : ∀ x, E.indicator (fun _ ↦ t ^ q) x ≤ (Z x) ^ q := fun x ↦ by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_le_rpow ht.le hx.le hq.le
    · rw [Set.indicator_of_notMem hx]; exact Real.rpow_nonneg (hZ0 x) q
  have hreal_le : μ.real E * t ^ q ≤ C ^ q := by
    have h1 : ∫ x, E.indicator (fun _ ↦ t ^ q) x ∂μ ≤ ∫ x, (Z x) ^ q ∂μ :=
      integral_mono ((integrable_const _).indicator hE_meas) hint hind_le
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul] at h1
    exact h1.trans hZq_le
  have hreal_div : μ.real E ≤ (C / t) ^ q := by
    rw [Real.div_rpow hC ht.le, le_div_iff₀ (Real.rpow_pos_of_pos ht q)]
    exact hreal_le
  have hfin : μ E ≠ ⊤ := measure_ne_top μ E
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal_div

private lemma exists_rat_complex_approx (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ × ℚ, ‖((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) - z‖ < δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  rcases exists_rat_btwn (sub_lt_self z.re hδ2) with ⟨q₁, hq₁_lo, hq₁_hi⟩
  rcases exists_rat_btwn (sub_lt_self z.im hδ2) with ⟨q₂, hq₂_lo, hq₂_hi⟩
  refine ⟨(q₁, q₂), ?_⟩
  have hre : |(((q₁ : ℂ) + Complex.I * (q₂ : ℂ)) - z).re| < δ / 2 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ratCast_im, zero_mul, mul_zero, sub_zero,
      add_zero]
    rw [abs_lt]; constructor <;> linarith
  have him : |(((q₁ : ℂ) + Complex.I * (q₂ : ℂ)) - z).im| < δ / 2 := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ratCast_re, one_mul, zero_mul, zero_add]
    rw [abs_lt]; constructor <;> linarith
  have hnorm := Complex.norm_le_abs_re_add_abs_im (((q₁ : ℂ) + Complex.I * (q₂ : ℂ)) - z)
  linarith

/-- Countable rational exhaustion: a uniform tail bound over all finite subsets of the
$u$-sparse $L_p$-unit sphere yields a measurable $L_p$-universal discretization event with the
same tail bound (`1 ≤ p ≤ 2`). -/
lemma countable_exhaustion_discretization {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Finite I]
    {D : I → Ω → ℂ} (hD_meas : ∀ i, Measurable (D i)) (hD_ub : IsUniformlyBoundedSystem D)
    {K : ℝ} (hK : 1 ≤ K) (hB : IsBesselSystem μ D K)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {u m : ℕ} (hu1 : 1 ≤ u) (hm1 : 1 ≤ m) {δ : ℝ}
    (hfin : ∀ (F : Finset (Ω → ℂ)) (hF : F.Nonempty),
      (∀ f ∈ F, f ∈ sparseSet D u ∧ lpNorm f (ENNReal.ofReal p) μ = 1) →
      (Measure.pi fun _ : Fin m ↦ μ)
        {ξ : Fin m → Ω | (1 / 2 : ℝ) <
          F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p - 1|} ≤
        ENNReal.ofReal δ) :
    ∃ G : Set (Fin m → Ω), MeasurableSet G ∧
      G ⊆ {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D u ξ} ∧
      (Measure.pi fun _ : Fin m ↦ μ) Gᶜ ≤ ENNReal.ofReal δ := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let ν : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  let toC : ℚ × ℚ → ℂ := fun q ↦ (q.1 : ℂ) + Complex.I * (q.2 : ℂ)
  let gFun : (I → ℚ × ℚ) → Ω → ℂ := fun a ↦
    ∑ i ∈ Finset.univ.filter (fun i : I ↦ a i ≠ (0, 0)), toC (a i) • D i
  let Raw : Set (I → ℚ × ℚ) :=
    {a | (Finset.univ.filter fun i : I ↦ a i ≠ (0, 0)).card ≤ u}
  have hg_mem : ∀ a ∈ Raw, gFun a ∈ sparseSet D u := fun a ha ↦
    sum_smul_mem_sparseSet ha (fun i ↦ toC (a i))
  let Good : Set (I → ℚ × ℚ) := {a | a ∈ Raw ∧ lpNorm (gFun a) (ENNReal.ofReal p) μ ≠ 0}
  have happrox : ∀ (f : Ω → ℂ), f ∈ sparseSet D u → ∀ ε : ℝ, 0 < ε →
      ∃ a ∈ Raw, ∀ x : Ω, ‖gFun a x - f x‖ < ε := by
    intro f hf ε hε
    rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, c, hJ, rfl⟩
    have hstep : ∀ i : I, ∃ q : ℚ × ℚ,
        (i ∉ J → q = (0, 0)) ∧ (i ∈ J → ‖toC q - c i‖ < ε / ((J.card : ℝ) + 1)) := by
      intro i
      by_cases hi : i ∈ J
      · rcases exists_rat_complex_approx (c i)
          (div_pos hε (by positivity : (0 : ℝ) < (J.card : ℝ) + 1)) with ⟨q, hq⟩
        exact ⟨q, fun hni ↦ (hni hi).elim, fun _ ↦ hq⟩
      · exact ⟨(0, 0), fun _ ↦ rfl, fun h ↦ (hi h).elim⟩
    choose a ha_out ha_in using hstep
    have hsupp : Finset.univ.filter (fun i : I ↦ a i ≠ (0, 0)) ⊆ J := by
      intro i hi
      by_contra hni
      exact (Finset.mem_filter.mp hi).2 (ha_out i hni)
    refine ⟨a, (Finset.card_le_card hsupp).trans hJ, fun x ↦ ?_⟩
    have hga_eq : gFun a x = ∑ i ∈ J, toC (a i) * D i x := by
      have hsum_sub : ∑ i ∈ Finset.univ.filter (fun i : I ↦ a i ≠ (0, 0)), toC (a i) • D i =
          ∑ i ∈ J, toC (a i) • D i :=
        Finset.sum_subset hsupp fun i _ hi ↦ by
          have hai : a i = (0, 0) := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hai, toC]
      rw [show gFun a = ∑ i ∈ J, toC (a i) • D i from hsum_sub]
      simp [Finset.sum_apply]
    rw [hga_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      ← sub_mul]
    calc
      ‖∑ i ∈ J, (toC (a i) - c i) * D i x‖
        ≤ ∑ i ∈ J, ‖(toC (a i) - c i) * D i x‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ J, ‖toC (a i) - c i‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hD_ub i x)
      _ ≤ ∑ _i ∈ J, (ε / ((J.card : ℝ) + 1)) :=
          Finset.sum_le_sum fun i hi ↦ (ha_in i hi).le
      _ = (J.card : ℝ) * (ε / ((J.card : ℝ) + 1)) := by simp
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (J.card : ℝ) + 1)]
          nlinarith
  by_cases hGood : Good.Nonempty
  · have _ : Nonempty Good := hGood.to_subtype
    rcases exists_surjective_nat Good with ⟨e, he_surj⟩
    let unitFun : Good → Ω → ℂ := fun a ↦
      (((lpNorm (gFun a.val) (ENNReal.ofReal p) μ)⁻¹ : ℝ) : ℂ) • gFun a.val
    have hunit_mem : ∀ a : Good, unitFun a ∈ sparseSet D u ∧
        lpNorm (unitFun a) (ENNReal.ofReal p) μ = 1 := by
      intro a
      refine ⟨smul_mem_sparseSet _ (hg_mem a.val a.property.1), ?_⟩
      have hpos : 0 < lpNorm (gFun a.val) (ENNReal.ofReal p) μ :=
        lt_of_le_of_ne lpNorm_nonneg (Ne.symm a.property.2)
      rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    let F : ℕ → Finset (Ω → ℂ) := fun n ↦ (Finset.range (n + 1)).image (fun k ↦ unitFun (e k))
    have hF_ne : ∀ n, (F n).Nonempty := fun n ↦
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)).image _
    have hF_prop : ∀ n, ∀ f ∈ F n,
        f ∈ sparseSet D u ∧ lpNorm f (ENNReal.ofReal p) μ = 1 := fun n f hf ↦ by
      rcases Finset.mem_image.mp hf with ⟨k, _, rfl⟩
      exact hunit_mem (e k)
    let E : ℕ → Set (Fin m → Ω) := fun n ↦
      {ξ : Fin m → Ω | (1 / 2 : ℝ) <
        (F n).sup' (hF_ne n) fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p - 1|}
    have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
      refine measurableSet_lt measurable_const ?_
      refine measurable_finset_sup' (hF_ne n) fun f hf ↦ ?_
      have hfm : Measurable f := measurable_of_mem_sparseSet hD_meas (hF_prop n f hf).1
      exact continuous_abs.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          (hfm.comp (measurable_pi_apply j)).norm.pow_const p)).sub measurable_const)
    have hE_mono : Monotone E := by
      intro n₁ n₂ hle ξ hξ
      have hsub : F n₁ ⊆ F n₂ :=
        Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hle))
      have hξ' : (1 / 2 : ℝ) < (F n₁).sup' (hF_ne n₁)
          fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p - 1| := hξ
      exact lt_of_lt_of_le hξ' (Finset.sup'_le (hF_ne n₁) _ fun f hf ↦
        le_finset_sup' (hF_ne n₂)
          (fun g ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖g (ξ j)‖ ^ p - 1|) (hsub hf))
    refine ⟨(⋃ n, E n)ᶜ, (MeasurableSet.iUnion hE_meas).compl, ?_, ?_⟩
    · intro ξ hξ
      refine ⟨by omega, fun f hf ↦ ?_⟩
      rcases eq_or_lt_of_le (lpNorm_nonneg (f := f) (p := ENNReal.ofReal p) (μ := μ)) with
        hlp0 | hlp_pos
      · have hf0 : ∀ x, f x = 0 := fun x ↦ by
          have hle := bessel_sup_norm_le_lp hD_meas hD_ub hK hB hp1 hp2 hu1 hf x
          rw [← hlp0, mul_zero] at hle
          exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        simp [← hlp0, hf0, Real.zero_rpow hp0.ne']
      · set L : ℝ := lpNorm f (ENNReal.ofReal p) μ ^ p
        set S : ℝ := (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p
        have hL_pos : 0 < L := Real.rpow_pos_of_pos hlp_pos p
        have hM_f : ∀ x, ‖f x‖ ≤ (K * (u : ℝ)) ^ (1 / p) * lpNorm f (ENNReal.ofReal p) μ :=
          bessel_sup_norm_le_lp hD_meas hD_ub hK hB hp1 hp2 hu1 hf
        set M : ℝ := (K * (u : ℝ)) ^ (1 / p) * lpNorm f (ENNReal.ofReal p) μ + 1
        have hM_pos : 0 < M := by positivity
        have heps_bound : ∀ ε : ℝ, 0 < ε → ε < L / 2 →
            (1 / 2 : ℝ) * L - 2 * ε ≤ S ∧ S ≤ (3 / 2 : ℝ) * L + 3 * ε := by
          intro ε hε hεL
          set δ₀ : ℝ := min 1 ((ε ^ 2 / (8 * M ^ p)) ^ (1 / p))
          have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
          rcases happrox f hf δ₀ hδ₀_pos with ⟨a, haRaw, ha_unif⟩
          have hpt_rpow : ∀ x : Ω, |‖gFun a x‖ ^ p - ‖f x‖ ^ p| ≤ ε := by
            intro x
            have hfx_le : ‖f x‖ ≤ M := by linarith [hM_f x]
            have hgx_le : ‖gFun a x‖ ≤ M := by
              have htri : ‖gFun a x‖ ≤ ‖gFun a x - f x‖ + ‖f x‖ := by
                simpa using norm_add_le (gFun a x - f x) (f x)
              have h1 : ‖gFun a x - f x‖ ≤ 1 := (ha_unif x).le.trans (min_le_left _ _)
              linarith [hM_f x]
            have hsq := abs_rpow_sub_rpow_sq_le hp1 hp2 (gFun a x) (f x)
            have hsum_le : ‖gFun a x‖ ^ p + ‖f x‖ ^ p ≤ 2 * M ^ p := by
              have h1 := Real.rpow_le_rpow (norm_nonneg _) hgx_le hp0.le
              have h2 := Real.rpow_le_rpow (norm_nonneg _) hfx_le hp0.le
              linarith
            have hdiff_p : ‖gFun a x - f x‖ ^ p ≤ ε ^ 2 / (8 * M ^ p) := by
              have h1 : ‖gFun a x - f x‖ ≤ (ε ^ 2 / (8 * M ^ p)) ^ (1 / p) :=
                (ha_unif x).le.trans (min_le_right _ _)
              have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
              rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne',
                Real.rpow_one] at h2
            have hp2_le : p ^ 2 ≤ 4 := by nlinarith
            have hsq_le : |‖gFun a x‖ ^ p - ‖f x‖ ^ p| ^ 2 ≤ ε ^ 2 := by
              calc
                |‖gFun a x‖ ^ p - ‖f x‖ ^ p| ^ 2
                  ≤ p ^ 2 * (‖gFun a x‖ ^ p + ‖f x‖ ^ p) * ‖gFun a x - f x‖ ^ p := hsq
                _ ≤ 4 * (2 * M ^ p) * (ε ^ 2 / (8 * M ^ p)) := by
                    have h1 : p ^ 2 * (‖gFun a x‖ ^ p + ‖f x‖ ^ p) ≤ 4 * (2 * M ^ p) :=
                      mul_le_mul hp2_le hsum_le (by positivity) (by norm_num)
                    exact mul_le_mul h1 hdiff_p (Real.rpow_nonneg (norm_nonneg _) p) (by positivity)
                _ = ε ^ 2 := by field_simp [(Real.rpow_pos_of_pos hM_pos p).ne']; ring
            simpa [abs_abs] using abs_le_of_sq_le_sq hsq_le hε.le
          have hL_diff : |lpNorm (gFun a) (ENNReal.ofReal p) μ ^ p - L| ≤ ε := by
            rw [lpNorm_rpow_eq_integral_sparse hD_meas hp0 (hg_mem a haRaw),
              show L = ∫ x, ‖f x‖ ^ p ∂μ from lpNorm_rpow_eq_integral_sparse hD_meas hp0 hf]
            have hgm : Measurable (gFun a) := measurable_of_mem_sparseSet hD_meas (hg_mem a haRaw)
            have hfm : Measurable f := measurable_of_mem_sparseSet hD_meas hf
            have hg_int : Integrable (fun x ↦ ‖gFun a x‖ ^ p) μ :=
              Integrable.of_bound (hgm.norm.pow_const p).aestronglyMeasurable (M ^ p)
                (Filter.Eventually.of_forall fun x ↦ by
                  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
                  have htri : ‖gFun a x‖ ≤ ‖gFun a x - f x‖ + ‖f x‖ := by
                    simpa using norm_add_le (gFun a x - f x) (f x)
                  have hle : ‖gFun a x‖ ≤ M := by
                    linarith [(ha_unif x).le.trans (min_le_left _ _), hM_f x]
                  exact Real.rpow_le_rpow (norm_nonneg _) hle hp0.le)
            have hf_int : Integrable (fun x ↦ ‖f x‖ ^ p) μ :=
              Integrable.of_bound (hfm.norm.pow_const p).aestronglyMeasurable (M ^ p)
                (Filter.Eventually.of_forall fun x ↦ by
                  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
                  exact Real.rpow_le_rpow (norm_nonneg _) (by linarith [hM_f x]) hp0.le)
            rw [← integral_sub hg_int hf_int]
            calc
              |∫ x, (‖gFun a x‖ ^ p - ‖f x‖ ^ p) ∂μ|
                ≤ ∫ x, |‖gFun a x‖ ^ p - ‖f x‖ ^ p| ∂μ := abs_integral_le_integral_abs
              _ ≤ ∫ _x, ε ∂μ :=
                  integral_mono (hg_int.sub hf_int).abs (integrable_const ε) hpt_rpow
              _ = ε := by simp
          have hS_diff : |(1 / (m : ℝ)) * ∑ j : Fin m, ‖gFun a (ξ j)‖ ^ p - S| ≤ ε := by
            dsimp [S]
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
              abs_of_pos (one_div_pos.mpr hm_pos)]
            calc
              (1 / (m : ℝ)) * |∑ j : Fin m, (‖gFun a (ξ j)‖ ^ p - ‖f (ξ j)‖ ^ p)|
                ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |‖gFun a (ξ j)‖ ^ p - ‖f (ξ j)‖ ^ p| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, ε :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt_rpow (ξ j))
                    (by positivity)
              _ = ε := by simp [one_div, inv_mul_cancel_left₀ hm_pos.ne']
          have hga_pos : 0 < lpNorm (gFun a) (ENNReal.ofReal p) μ ^ p := by
            linarith [(abs_le.mp hL_diff).1]
          have hga_ne : lpNorm (gFun a) (ENNReal.ofReal p) μ ≠ 0 := by
            intro h0; rw [h0, Real.zero_rpow hp0.ne'] at hga_pos; exact lt_irrefl 0 hga_pos
          have haGood : a ∈ Good := ⟨haRaw, hga_ne⟩
          rcases he_surj ⟨a, haGood⟩ with ⟨k, hk⟩
          have hnotEk : ξ ∉ E k := fun hmem ↦ hξ (Set.mem_iUnion.mpr ⟨k, hmem⟩)
          have hmemFk : unitFun ⟨a, haGood⟩ ∈ F k := by
            rw [← hk]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k))
          have hsup_le : (F k).sup' (hF_ne k)
              (fun g ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖g (ξ j)‖ ^ p - 1|) ≤ 1 / 2 := by
            simpa only [E, Set.mem_ofPred_eq, not_lt] using hnotEk
          have hunit_le : |(1 / (m : ℝ)) * ∑ j : Fin m, ‖unitFun ⟨a, haGood⟩ (ξ j)‖ ^ p - 1| ≤
              1 / 2 :=
            (le_finset_sup' (hF_ne k)
              (fun g ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖g (ξ j)‖ ^ p - 1|) hmemFk).trans hsup_le
          have hga_n_pos : 0 < lpNorm (gFun a) (ENNReal.ofReal p) μ :=
            lt_of_le_of_ne lpNorm_nonneg (Ne.symm hga_ne)
          have hscale : (1 / (m : ℝ)) * ∑ j : Fin m, ‖unitFun ⟨a, haGood⟩ (ξ j)‖ ^ p =
              ((1 / (m : ℝ)) * ∑ j : Fin m, ‖gFun a (ξ j)‖ ^ p) /
                (lpNorm (gFun a) (ENNReal.ofReal p) μ ^ p) := by
            have hpt : ∀ j : Fin m, ‖unitFun ⟨a, haGood⟩ (ξ j)‖ ^ p =
                (lpNorm (gFun a) (ENNReal.ofReal p) μ ^ p)⁻¹ * ‖gFun a (ξ j)‖ ^ p := fun j ↦ by
              simp only [unitFun, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr hga_n_pos.le),
                Real.mul_rpow (inv_nonneg.mpr hga_n_pos.le) (norm_nonneg _),
                Real.inv_rpow hga_n_pos.le]
            simp_rw [hpt, ← Finset.mul_sum]; ring
          rw [hscale, abs_le] at hunit_le
          have hga_lo : (1 / 2 : ℝ) * lpNorm (gFun a) (ENNReal.ofReal p) μ ^ p ≤
              (1 / (m : ℝ)) * ∑ j : Fin m, ‖gFun a (ξ j)‖ ^ p :=
            (le_div_iff₀ hga_pos).mp (by linarith [hunit_le.1])
          have hga_hi : (1 / (m : ℝ)) * ∑ j : Fin m, ‖gFun a (ξ j)‖ ^ p ≤
              (3 / 2 : ℝ) * lpNorm (gFun a) (ENNReal.ofReal p) μ ^ p :=
            (div_le_iff₀ hga_pos).mp (by linarith [hunit_le.2])
          have hLd := abs_le.mp hL_diff; have hSd := abs_le.mp hS_diff
          exact ⟨by linarith, by linarith⟩
        refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          set ε : ℝ := min (L / 4) (((1 / 2 : ℝ) * L - S) / 4)
          have h1 := (heps_bound ε (lt_min (by linarith) (by linarith))
            (lt_of_le_of_lt (min_le_left _ _) (by linarith))).1
          linarith [min_le_right (L / 4) (((1 / 2 : ℝ) * L - S) / 4)]
        · by_contra hlt; push Not at hlt
          set ε : ℝ := min (L / 4) ((S - (3 / 2 : ℝ) * L) / 6)
          have h1 := (heps_bound ε (lt_min (by linarith) (by linarith))
            (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2
          linarith [min_le_right (L / 4) ((S - (3 / 2 : ℝ) * L) / 6)]
    · rw [compl_compl, hE_mono.measure_iUnion]
      exact iSup_le fun n ↦ hfin (F n) (hF_ne n) (hF_prop n)
  · refine ⟨Set.univ, MeasurableSet.univ, fun ξ _ ↦ ⟨by omega, fun f hf ↦ ?_⟩, by simp⟩
    have hf0 : ∀ x, f x = 0 := fun x ↦ by
      by_contra hne
      rcases happrox f hf (‖f x‖ / 2) (half_pos (norm_pos_iff.mpr hne)) with ⟨a, haRaw, ha_unif⟩
      have hga_lp0 : lpNorm (gFun a) (ENNReal.ofReal p) μ = 0 := by
        by_contra hga_ne; exact hGood ⟨a, haRaw, hga_ne⟩
      have hga0 : gFun a x = 0 := by
        have hle := bessel_sup_norm_le_lp hD_meas hD_ub hK hB hp1 hp2 hu1 (hg_mem a haRaw) x
        rw [hga_lp0, mul_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hlt := ha_unif x; rw [hga0, zero_sub, norm_neg] at hlt; linarith [norm_nonneg (f x)]
    have hlp0 : lpNorm f (ENNReal.ofReal p) μ = 0 := by rw [show f = 0 from funext hf0, lpNorm_zero]
    simp [hlp0, hf0, Real.zero_rpow hp0.ne']

/-! ### 3. Layer A: Random $L_2$-universal discretization for Bessel systems -/

/-- Finite geometric series upper bound `∑ k : Fin L, r ^ k ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
lemma geom_sum_fin_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ k : Fin L, r ^ (k : ℕ) ≤ 1 / (1 - r) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ r ^ k), geom_sum_eq hr1.ne]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  rw [show (r ^ L - 1) / (r - 1) = (1 - r ^ L) / (1 - r) by
    field_simp [h1mr.ne', (sub_ne_zero.mpr hr1.ne)]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 L]) h1mr.le

private lemma layerA_chaining_sum_bound {K M2 q : ℝ} {Ncard u m L : ℕ}
    (hK : 1 ≤ K) (hM2 : 1 ≤ M2) (hu1 : 1 ≤ u) (huN : u ≤ Ncard) (hm1 : 1 ≤ m)
    (hL_le : (L : ℝ) ≤ 20 * Real.log (2 * K * (u : ℝ)))
    (hlog8m_budget : (11520000 : ℝ) ^ 2 * (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
      (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) ≤ (m : ℝ))
    (hq_eq : q = (1 / (16000 : ℝ) ^ 2) * (m : ℝ) / (K * (u : ℝ)))
    (c : Fin (L + 1) → ℕ) (hc_pos : ∀ k, 0 < c k)
    (hc_le : ∀ k : Fin (L + 1), c k ≤ (4 * Ncard + 1) ^
      (Nat.floor (256 * (4 : ℝ) ^ k.val * Real.log (8 * (m : ℝ))) + 1)) :
    (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * (5 * Real.sqrt M2 * (Real.sqrt (K * (u : ℝ)) /
        (2 : ℝ) ^ k.val)) *
      (Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) + Real.sqrt q)) ≤
      (1 / 100 : ℝ) * Real.sqrt M2 := by
  have hu_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hN1 : 1 ≤ Ncard := hu1.trans huN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hKu_ge1 : 1 ≤ K * (u : ℝ) := by nlinarith
  have hKu_pos : 0 < K * (u : ℝ) := by positivity
  have hM1 : 1 ≤ max 1 (Real.log (Ncard : ℝ)) := le_max_left _ _
  have hlog2Ku_ge : (1 / 2 : ℝ) ≤ Real.log (2 * K * (u : ℝ)) :=
    log_two_gt_half.le.trans (Real.log_le_log zero_lt_two (by nlinarith))
  have hlog8m_ge1 : 1 ≤ Real.log (8 * (m : ℝ)) := by
    have h8m : Real.exp 1 ≤ 8 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1; linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h8m
  let σ : Fin L → ℝ := fun k ↦ 5 * Real.sqrt M2 * (Real.sqrt (K * (u : ℝ)) / (2 : ℝ) ^ k.val)
  have hσ0 : ∀ k : Fin L, 0 ≤ σ k := fun k ↦ by positivity
  have hterm_log : ∀ k : Fin L,
      Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) ≤
        72 * (2 : ℝ) ^ k.val *
          Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) := fun k ↦ by
    have hbase_ge2 : (2 : ℝ) ≤ (4 * Ncard + 1 : ℝ) := by
      have : (1 : ℝ) ≤ Ncard := Nat.one_le_cast.mpr hN1; linarith
    set e0 : ℕ := Nat.floor (256 * (4 : ℝ) ^ k.val * Real.log (8 * (m : ℝ))) + 1
    set e1 : ℕ := Nat.floor (256 * (4 : ℝ) ^ (k.val + 1) * Real.log (8 * (m : ℝ))) + 1
    have hcard_prod : 2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)) ≤
        (4 * (Ncard : ℝ) + 1) ^ (1 + e0 + e1) := by
      have hc0 : (c k.castSucc : ℝ) ≤ (4 * (Ncard : ℝ) + 1) ^ e0 := by
        simpa only [Fin.val_castSucc, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one] using Nat.cast_le (α := ℝ).mpr (hc_le k.castSucc)
      have hc1 : (c k.succ : ℝ) ≤ (4 * (Ncard : ℝ) + 1) ^ e1 := by
        simpa only [Fin.val_succ, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one] using Nat.cast_le (α := ℝ).mpr (hc_le k.succ)
      have hb0 : (0 : ℝ) ≤ 4 * (Ncard : ℝ) + 1 := by linarith
      calc
        2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ))
          ≤ (4 * (Ncard : ℝ) + 1) ^ 1 *
              ((4 * (Ncard : ℝ) + 1) ^ e0 * (4 * (Ncard : ℝ) + 1) ^ e1) := by
            rw [pow_one]
            exact mul_le_mul hbase_ge2
              (mul_le_mul hc0 hc1 (Nat.cast_nonneg _) (pow_nonneg hb0 e0))
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hb0
        _ = (4 * (Ncard : ℝ) + 1) ^ (1 + e0 + e1) := by rw [pow_add, pow_add]; ring
    have hpos_card : 0 < 2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)) :=
      mul_pos zero_lt_two (mul_pos (Nat.cast_pos.mpr (hc_pos k.castSucc))
        (Nat.cast_pos.mpr (hc_pos k.succ)))
    have he_sum : ((1 + e0 + e1 : ℕ) : ℝ) ≤
        1286 * (4 : ℝ) ^ k.val * Real.log (8 * (m : ℝ)) := by
      have he0_le : (e0 : ℝ) ≤ 256 * (4 : ℝ) ^ k.val * Real.log (8 * (m : ℝ)) + 1 := by
        dsimp [e0]; push_cast; linarith [Nat.floor_le (by positivity :
          0 ≤ 256 * (4 : ℝ) ^ k.val * Real.log (8 * (m : ℝ)))]
      have he1_le : (e1 : ℝ) ≤ 256 * (4 : ℝ) ^ (k.val + 1) * Real.log (8 * (m : ℝ)) + 1 := by
        dsimp [e1]; push_cast; linarith [Nat.floor_le (by positivity :
          0 ≤ 256 * (4 : ℝ) ^ (k.val + 1) * Real.log (8 * (m : ℝ)))]
      have h4k_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k.val := one_le_pow₀ (by norm_num)
      have hpow1 : (4 : ℝ) ^ (k.val + 1) = 4 * (4 : ℝ) ^ k.val := by rw [pow_succ]; ring
      push_cast; nlinarith [hpow1]
    have hlog_le : Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ))) ≤
        (72 * (2 : ℝ) ^ k.val *
          Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)))) ^ 2 := by
      calc
        Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))
          ≤ Real.log ((4 * (Ncard : ℝ) + 1) ^ (1 + e0 + e1)) :=
            Real.log_le_log hpos_card hcard_prod
        _ = ((1 + e0 + e1 : ℕ) : ℝ) * Real.log (4 * (Ncard : ℝ) + 1) := Real.log_pow _ _
        _ ≤ (1286 * (4 : ℝ) ^ k.val * Real.log (8 * (m : ℝ))) *
              (4 * max 1 (Real.log (Ncard : ℝ))) :=
            mul_le_mul he_sum (log_four_card_add_one_le hN1)
              (Real.log_nonneg (by linarith)) (by positivity)
        _ ≤ 5184 * ((2 : ℝ) ^ k.val) ^ 2 *
              (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) := by
            have h4 : (4 : ℝ) ^ k.val = ((2 : ℝ) ^ k.val) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have hnn : 0 ≤ ((2 : ℝ) ^ k.val) ^ 2 *
                (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) := by positivity
            have hrew : (1286 * ((2 : ℝ) ^ k.val) ^ 2 * Real.log (8 * (m : ℝ))) *
                (4 * max 1 (Real.log (Ncard : ℝ))) =
                5144 * (((2 : ℝ) ^ k.val) ^ 2 *
                  (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)))) := by ring
            rw [h4, hrew]; linarith
        _ = (72 * (2 : ℝ) ^ k.val *
              Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsum_split : ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
      (Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) + Real.sqrt q) =
      (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
        Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ))))) +
      (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k * Real.sqrt q) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  change ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
    (Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) + Real.sqrt q) ≤ _
  rw [hsum_split]
  have hpart1 : ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
      Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) ≤
      (1 / 200 : ℝ) * Real.sqrt M2 := by
    have hterm1 : ∀ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
        Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) ≤
        2880 * Real.sqrt M2 *
          Real.sqrt (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
            Real.log (8 * (m : ℝ)) / (m : ℝ)) := fun k ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hterm_log k)
        (show 0 ≤ (8 / Real.sqrt (m : ℝ)) * σ k by have := hσ0 k; positivity)
      refine h1.trans_eq ?_
      dsimp [σ]
      have h2k : (2 : ℝ) ^ k.val ≠ 0 := (pow_pos (zero_lt_two (α := ℝ)) k.val).ne'
      have hfac : K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)) =
          (K * (u : ℝ)) * (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) := by ring
      rw [hfac, Real.sqrt_div (by positivity), Real.sqrt_mul hKu_pos.le]
      field_simp [h2k, (Real.sqrt_pos.mpr hm_pos).ne']; ring
    set T : ℝ := 2880 * Real.sqrt M2 * Real.sqrt
      (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)) / (m : ℝ))
    calc
      ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
          Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ))))
        ≤ ∑ _k : Fin L, T := Finset.sum_le_sum fun k _ ↦ hterm1 k
      _ = (L : ℝ) * T := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (20 * Real.log (2 * K * (u : ℝ))) * T := mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = (1 / 200 : ℝ) * Real.sqrt M2 *
            Real.sqrt ((11520000 : ℝ) ^ 2 * (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
              (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) / (m : ℝ)) := by
          have heq : (11520000 : ℝ) ^ 2 * (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
              (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) / (m : ℝ) =
              (11520000 * Real.log (2 * K * (u : ℝ))) ^ 2 *
                (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)) / (m : ℝ)) :=
            by ring
          rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; dsimp [T]; ring
      _ ≤ (1 / 200 : ℝ) * Real.sqrt M2 * 1 := mul_le_mul_of_nonneg_left
            ((Real.sqrt_le_one).mpr ((div_le_one hm_pos).mpr hlog8m_budget)) (by positivity)
      _ = (1 / 200 : ℝ) * Real.sqrt M2 := mul_one _
  have hpart2 : ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k * Real.sqrt q ≤
      (1 / 200 : ℝ) * Real.sqrt M2 := by
    have hfac : ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k * Real.sqrt q =
        (40 * Real.sqrt M2 * (Real.sqrt (K * (u : ℝ)) * Real.sqrt q / Real.sqrt (m : ℝ))) *
          ∑ k : Fin L, (1 / 2 : ℝ) ^ (k : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [σ]; rw [one_div_pow]; ring
    have hgeom : ∑ k : Fin L, (1 / 2 : ℝ) ^ (k : ℕ) ≤ 2 :=
      (geom_sum_fin_le (r := 1 / 2) (by norm_num) (by norm_num) L).trans_eq (by norm_num)
    have hRq : Real.sqrt (K * (u : ℝ)) * Real.sqrt q / Real.sqrt (m : ℝ) = 1 / 16000 := by
      rw [hq_eq, ← Real.sqrt_mul hKu_pos.le, ← Real.sqrt_div (by positivity),
        show K * (u : ℝ) * (1 / (16000 : ℝ) ^ 2 * (m : ℝ) / (K * (u : ℝ))) / (m : ℝ) =
          (1 / 16000 : ℝ) ^ 2 by field_simp [hKu_pos.ne', hm_pos.ne'],
        Real.sqrt_sq (by norm_num)]
    rw [hfac, hRq]
    linarith [mul_le_mul_of_nonneg_left hgeom
      (show 0 ≤ 40 * Real.sqrt M2 * (1 / 16000 : ℝ) by positivity)]
  linarith

private lemma layerA_rademacher_chaining {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] {D : I → Ω → ℂ} (hD_ub : IsUniformlyBoundedSystem D)
    {K : ℝ} (hK : 1 ≤ K) (hB : IsBesselSystem μ D K)
    {u m : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ Fintype.card I) (hm1 : 1 ≤ m)
    (hlog8m_budget : (11520000 : ℝ) ^ 2 * (K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
      (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) ≤ (m : ℝ))
    {q : ℝ} (hq1 : 1 ≤ q) (hq_eq : q = (1 / (16000 : ℝ) ^ 2) * (m : ℝ) / (K * (u : ℝ)))
    (F : Finset (Ω → ℂ)) (hF : F.Nonempty)
    (hF_prop : ∀ f ∈ F, f ∈ sparseSet D u ∧ lpNorm f 2 μ = 1) (ξ : Fin m → Ω) :
    (rademacherAvg (fun ε : Fin m → Bool ↦
      (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) *
        ‖f (ξ j)‖ ^ (2 : ℝ)|) ^ q)) ^ (1 / q) ≤
      (1 / 50 : ℝ) * Real.sqrt
        (1 + F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ (2 : ℝ) - 1|) := by
  classical
  have hu_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hKu_ge1 : 1 ≤ K * (u : ℝ) := by nlinarith
  have hKu_pos : 0 < K * (u : ℝ) := by positivity
  set R : ℝ := Real.sqrt (K * (u : ℝ))
  have hR_ge1 : 1 ≤ R := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hKu_ge1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  let h : (Ω → ℂ) → Ω → ℝ := fun f x ↦ ‖f x‖ ^ (2 : ℝ)
  set Zξ : ℝ := F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ (2 : ℝ) - 1|
  have hZ0 : 0 ≤ Zξ :=
    (abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ (2 : ℝ) - 1|) hF.choose_spec)
  set M2 : ℝ := max 1 (F.sup' hF fun f ↦ (1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j))
  have hM2_ge1 : 1 ≤ M2 := le_max_left _ _
  have hM2_le : M2 ≤ 1 + Zξ := by
    refine max_le (by linarith) (Finset.sup'_le hF _ fun f hf ↦ ?_)
    have h1 : |(1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j) - 1| ≤ Zξ := by
      dsimp only [h]
      exact le_finset_sup' hF
        (fun g ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖g (ξ j)‖ ^ (2 : ℝ) - 1|) hf
    linarith [(abs_le.mp h1).2]
  have hemp_le_M2 : ∀ f, (f = 0 ∨ f ∈ F) → (1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j) ≤ M2 := by
    intro f hf
    rcases hf with rfl | hf
    · simp [h]; linarith
    · exact (le_finset_sup' hF (fun g ↦ (1 / (m : ℝ)) * ∑ j : Fin m, h g (ξ j)) hf).trans
        (le_max_right _ _)
  let L : ℕ := Nat.clog 2 (Nat.ceil (200 * R)) + 1
  have hL_ge2 : 2 ≤ L := by
    have hceil : 1 < Nat.ceil (200 * R) := Nat.lt_ceil.mpr (by norm_num; linarith)
    have hclog : 1 ≤ Nat.clog 2 (Nat.ceil (200 * R)) := Nat.clog_pos one_lt_two hceil
    omega
  have hL_le : (L : ℝ) ≤ 20 * Real.log (2 * K * (u : ℝ)) := by
    have hpow_lt : (2 : ℕ) ^ (L - 2) < Nat.ceil (200 * R) := by
      by_contra hle; push Not at hle
      have h1 : Nat.clog 2 (Nat.ceil (200 * R)) ≤ L - 2 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
      omega
    have hpow_lt_r : (2 : ℝ) ^ (L - 2) < 201 * R := by
      have h1 : ((2 : ℕ) ^ (L - 2) : ℝ) < (Nat.ceil (200 * R) : ℝ) := by exact_mod_cast hpow_lt
      have h2 : (Nat.ceil (200 * R) : ℝ) < 200 * R + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast at h1; linarith
    have hlog_lt : ((L - 2 : ℕ) : ℝ) * Real.log 2 < Real.log (201 * R) := by
      have h := Real.log_lt_log (by positivity) hpow_lt_r; rwa [Real.log_pow] at h
    have hlog201 : Real.log 201 ≤ 8 * Real.log 2 := by
      have h := Real.log_le_log (by norm_num) (show (201 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num)
      rwa [Real.log_pow] at h
    have hlogR : Real.log R = (1 / 2 : ℝ) * Real.log (K * (u : ℝ)) := by
      dsimp [R]; rw [Real.log_sqrt hKu_pos.le]; ring
    have hsplit : Real.log (201 * R) = Real.log 201 + Real.log R :=
      Real.log_mul (by norm_num) hR_pos.ne'
    have hLm2 : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub hL_ge2]; norm_num
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2Ku_split : Real.log (2 * K * (u : ℝ)) = Real.log 2 + Real.log (K * (u : ℝ)) := by
      rw [mul_assoc, Real.log_mul two_ne_zero hKu_pos.ne']
    have hlogKu0 : 0 ≤ Real.log (K * (u : ℝ)) := Real.log_nonneg hKu_ge1
    rw [hLm2, hsplit, hlogR] at hlog_lt
    have hL_lt : (L : ℝ) < 10 + Real.log (K * (u : ℝ)) / (2 * Real.log 2) := by
      have h1 : ((L : ℝ) - 2) * Real.log 2 < 8 * Real.log 2 + (1 / 2) * Real.log (K * (u : ℝ)) :=
        by linarith
      have h2 : (L : ℝ) - 2 < (8 * Real.log 2 + (1 / 2) * Real.log (K * (u : ℝ))) / Real.log 2 :=
        (lt_div_iff₀ hlog2_pos).mpr h1
      have h3 : (8 * Real.log 2 + (1 / 2) * Real.log (K * (u : ℝ))) / Real.log 2 =
          8 + Real.log (K * (u : ℝ)) / (2 * Real.log 2) := by field_simp [hlog2_pos.ne']
      linarith
    have hdiv_le : Real.log (K * (u : ℝ)) / (2 * Real.log 2) ≤ Real.log (K * (u : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [log_two_gt_half]
    rw [hlog2Ku_split]; nlinarith [log_two_gt_half]
  let s : ℕ → ℝ := fun k ↦ R / (2 : ℝ) ^ k
  have hs_pos : ∀ k, 0 < s k := fun k ↦ div_pos hR_pos (by positivity)
  have hsL_le : s L ≤ 1 / 200 := by
    have h1 : (200 * R) ≤ (2 : ℝ) ^ (L - 1) := by
      have hc : Nat.ceil (200 * R) ≤ 2 ^ Nat.clog 2 (Nat.ceil (200 * R)) :=
        Nat.le_pow_clog one_lt_two _
      have hc_r : (Nat.ceil (200 * R) : ℝ) ≤ (2 : ℝ) ^ (L - 1) := by
        have : L - 1 = Nat.clog 2 (Nat.ceil (200 * R)) := by omega
        rw [this]; exact_mod_cast hc
      exact (Nat.le_ceil _).trans hc_r
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    dsimp [s]; rw [h2, div_le_iff₀ (by positivity)]; linarith
  have hnet_exists : ∀ k : ℕ, ∃ Nk : Finset (Ω → ℂ),
      (k = 0 → Nk = {0}) ∧ (k ≠ 0 → Nk ⊆ F) ∧
      Nk.card ≤ (4 * Fintype.card I + 1) ^
        (Nat.floor (256 * (4 : ℝ) ^ k * Real.log (8 * (m : ℝ))) + 1) ∧
      ∀ f ∈ F, ∃ g ∈ Nk, ∀ j : Fin m, ‖f (ξ j) - g (ξ j)‖ ≤ s k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨{0}, fun _ ↦ rfl, fun h ↦ (h rfl).elim, ?_, fun f hf ↦ ⟨0, by simp, fun j ↦ ?_⟩⟩
      · rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (by omega)
      · simp only [Pi.zero_apply, sub_zero, s, pow_zero, div_one]
        have hsup := bessel_sup_norm_le_l2 hD_ub hB (hF_prop f hf).1 (ξ j)
        rwa [(hF_prop f hf).2, mul_one] at hsup
    · rcases maurey_linf_covering hm1 (fun i j ↦ D i (ξ j)) (fun i j ↦ hD_ub i (ξ j))
          hR_pos (half_pos (hs_pos k)) with ⟨𝒜, h𝒜_card, h𝒜_cov⟩
      have hF_cov : ∀ f ∈ F, ∃ y ∈ 𝒜, ∀ j : Fin m, ‖f (ξ j) - y j‖ ≤ s k / 2 := by
        intro f hf
        rcases mem_sparseSet_iff_exists_sum.mp (hF_prop f hf).1 with ⟨J, a, hJ, hsum⟩
        let a' : I → ℂ := fun i ↦ if i ∈ J then a i else 0
        have ha'_sum : ∑ i : I, ‖a' i‖ ≤ R := by
          have h1 : ∑ i : I, ‖a' i‖ = ∑ j ∈ J, ‖a j‖ := by
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · exact Finset.sum_congr rfl fun i hi ↦ by simp [a', hi]
            · intro i _ hi; simp [a', hi]
          rw [h1]
          have h2 := bessel_sum_norm_le hB hJ a
          rwa [hsum, (hF_prop f hf).2, mul_one] at h2
        rcases h𝒜_cov a' ha'_sum with ⟨y, hy𝒜, hy⟩
        refine ⟨y, hy𝒜, fun j ↦ ?_⟩
        have hf_eq : f (ξ j) = ∑ i : I, a' i * D i (ξ j) := by
          rw [← hsum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.sum_subset (Finset.subset_univ J)]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [a', hi]
          · intro i _ hi; simp [a', hi]
        rw [hf_eq]; exact hy j
      rcases net_subset_of_ambient_net F (fun f j ↦ f (ξ j)) 𝒜 hF_cov with
        ⟨Nk, hNk_sub, hNk_card, hNk_cov⟩
      have hexp_eq : 64 * R ^ 2 * Real.log (8 * (m : ℝ)) / (s k / 2) ^ 2 =
          256 * (4 : ℝ) ^ k * Real.log (8 * (m : ℝ)) := by
        dsimp [s]
        have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := (pow_pos (zero_lt_two (α := ℝ)) k).ne'
        rw [div_pow, div_pow, h4k]; field_simp [hR_pos.ne', h2k_ne]; ring
      refine ⟨Nk, fun h0 ↦ (hk0 h0).elim, fun _ ↦ hNk_sub, ?_, hNk_cov⟩
      exact hNk_card.trans (hexp_eq ▸ h𝒜_card)
  choose Nraw hN0 hNsub hNcard hNcov using hnet_exists
  let N : Fin (L + 1) → Finset (Ω → ℂ) := fun k ↦ Nraw k.val
  let π : Fin (L + 1) → (Ω → ℂ) → (Ω → ℂ) := fun k f ↦
    if hf : f ∈ F then (hNcov k.val f hf).choose else 0
  have hπ_mem : ∀ k : Fin (L + 1), ∀ f ∈ F, π k f ∈ N k := fun k f hf ↦ by
    simp only [π, hf, ↓reduceDIte, N]; exact (hNcov k.val f hf).choose_spec.1
  have hπ_dist : ∀ k : Fin (L + 1), ∀ f ∈ F, ∀ j : Fin m, ‖f (ξ j) - π k f (ξ j)‖ ≤ s k.val :=
    fun k f hf j ↦ by simp only [π, hf, ↓reduceDIte]; exact (hNcov k.val f hf).choose_spec.2 j
  have hπ_or : ∀ k : Fin (L + 1), ∀ f ∈ F, π k f = 0 ∨ π k f ∈ F := fun k f hf ↦ by
    by_cases hk : k.val = 0
    · left; exact Finset.mem_singleton.mp ((hN0 k.val hk) ▸ hπ_mem k f hf)
    · right; exact hNsub k.val hk (hπ_mem k f hf)
  let σ : Fin L → ℝ := fun k ↦ 5 * Real.sqrt M2 * s k.val
  have hσ0 : ∀ k : Fin L, 0 ≤ σ k := fun k ↦ by positivity
  have hlink : ∀ k : Fin L, ∀ f ∈ F,
      (1 / (m : ℝ)) * ∑ j : Fin m,
        (h (π k.succ f) (ξ j) - h (π k.castSucc f) (ξ j)) ^ 2 ≤ (σ k) ^ 2 := by
    intro k f hf
    have hdiff_j : ∀ j : Fin m,
        ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ≤ (3 / 2) * s k.val := by
      intro j
      have h1 : ‖f (ξ j) - π k.succ f (ξ j)‖ ≤ s (k.val + 1) := hπ_dist k.succ f hf j
      have h2 : ‖f (ξ j) - π k.castSucc f (ξ j)‖ ≤ s k.val := hπ_dist k.castSucc f hf j
      have hs_half : s (k.val + 1) = s k.val / 2 := by dsimp [s]; rw [pow_succ]; ring
      have htri : ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ≤
          ‖f (ξ j) - π k.succ f (ξ j)‖ + ‖f (ξ j) - π k.castSucc f (ξ j)‖ := by
        have heq : π k.succ f (ξ j) - π k.castSucc f (ξ j) =
            -(f (ξ j) - π k.succ f (ξ j)) + (f (ξ j) - π k.castSucc f (ξ j)) := by ring
        rw [heq]
        exact (norm_add_le (-(f (ξ j) - π k.succ f (ξ j)))
          (f (ξ j) - π k.castSucc f (ξ j))).trans_eq (by rw [norm_neg])
      linarith
    have hpt_j : ∀ j : Fin m,
        (h (π k.succ f) (ξ j) - h (π k.castSucc f) (ξ j)) ^ 2 ≤
          9 * (s k.val) ^ 2 * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) := fun j ↦ by
      have h1 := abs_rpow_sub_rpow_sq_le (p := 2) (by norm_num) le_rfl
        (π k.succ f (ξ j)) (π k.castSucc f (ξ j))
      rw [sq_abs] at h1
      have h2 : ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ^ (2 : ℝ) ≤
          ((3 / 2) * s k.val) ^ 2 := by
        rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (hdiff_j j) 2
      calc
        (h (π k.succ f) (ξ j) - h (π k.castSucc f) (ξ j)) ^ 2
          ≤ (2 : ℝ) ^ 2 * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) *
              ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ^ (2 : ℝ) := h1
        _ ≤ 4 * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) * ((3 / 2) * s k.val) ^ 2 := by
            have hnn : 0 ≤ h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j) :=
              add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
            have := mul_le_mul_of_nonneg_left h2
              (show 0 ≤ 4 * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) by positivity)
            linarith
        _ = 9 * (s k.val) ^ 2 * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) := by ring
    calc
      (1 / (m : ℝ)) * ∑ j : Fin m, (h (π k.succ f) (ξ j) - h (π k.castSucc f) (ξ j)) ^ 2
        ≤ (1 / (m : ℝ)) * ∑ j : Fin m,
            (9 * (s k.val) ^ 2 * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt_j j) (by positivity)
      _ = 9 * (s k.val) ^ 2 *
            (((1 / (m : ℝ)) * ∑ j : Fin m, h (π k.succ f) (ξ j)) +
             ((1 / (m : ℝ)) * ∑ j : Fin m, h (π k.castSucc f) (ξ j))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ ≤ 9 * (s k.val) ^ 2 * (M2 + M2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hemp_le_M2 _ (hπ_or k.succ f hf))
              (hemp_le_M2 _ (hπ_or k.castSucc f hf))) (by positivity)
      _ ≤ (σ k) ^ 2 := by
          dsimp [σ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
          nlinarith [sq_nonneg (s k.val)]
  let τ : ℝ := (1 / 100 : ℝ) * Real.sqrt M2
  have htail : ∀ f ∈ F,
      (1 / (m : ℝ)) * ∑ j : Fin m, |h f (ξ j) - h (π (Fin.last L) f) (ξ j)| ≤ τ := by
    intro f hf
    set g := π (Fin.last L) f
    have hg_or : g = 0 ∨ g ∈ F := hπ_or (Fin.last L) f hf
    have hpt : ∀ j : Fin m, |h f (ξ j) - h g (ξ j)| ≤ s L * (‖f (ξ j)‖ + ‖g (ξ j)‖) := fun j ↦ by
      have hsq : h f (ξ j) - h g (ξ j) = (‖f (ξ j)‖ - ‖g (ξ j)‖) * (‖f (ξ j)‖ + ‖g (ξ j)‖) := by
        simp only [h, Real.rpow_two]; ring
      rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        ((abs_norm_sub_norm_le _ _).trans (hπ_dist (Fin.last L) f hf j))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs : ∀ v : Ω → ℂ, (v = 0 ∨ v ∈ F) →
        (1 / (m : ℝ)) * ∑ j : Fin m, ‖v (ξ j)‖ ≤ Real.sqrt M2 := fun v hv ↦ by
      have hsq := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m)) (fun j ↦ ‖v (ξ j)‖)
      simp only [Finset.card_univ, Fintype.card_fin] at hsq
      have havg_sq : ((1 / (m : ℝ)) * ∑ j : Fin m, ‖v (ξ j)‖) ^ 2 ≤ M2 := by
        calc
          ((1 / (m : ℝ)) * ∑ j : Fin m, ‖v (ξ j)‖) ^ 2
            = (1 / (m : ℝ) ^ 2) * (∑ j : Fin m, ‖v (ξ j)‖) ^ 2 := by ring
          _ ≤ (1 / (m : ℝ) ^ 2) * ((m : ℝ) * ∑ j : Fin m, ‖v (ξ j)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (1 / (m : ℝ)) * ∑ j : Fin m, h v (ξ j) := by
              simp only [h, Real.rpow_two]; field_simp [hm_pos.ne']
          _ ≤ M2 := hemp_le_M2 v hv
      exact (le_abs_self _).trans
        (abs_le_of_sq_le_sq (havg_sq.trans_eq (Real.sq_sqrt (by linarith)).symm)
          (Real.sqrt_nonneg _))
    calc
      (1 / (m : ℝ)) * ∑ j : Fin m, |h f (ξ j) - h g (ξ j)|
        ≤ (1 / (m : ℝ)) * ∑ j : Fin m, s L * (‖f (ξ j)‖ + ‖g (ξ j)‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
      _ = s L * (((1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖) +
            ((1 / (m : ℝ)) * ∑ j : Fin m, ‖g (ξ j)‖)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ ≤ (1 / 200 : ℝ) * (Real.sqrt M2 + Real.sqrt M2) :=
          mul_le_mul hsL_le (add_le_add (hcs f (Or.inr hf)) (hcs g hg_or))
            (by positivity) (by norm_num)
      _ = τ := by dsimp [τ]; ring
  have hchain := rademacher_chaining_lq hm1 hq1 (by positivity : 0 ≤ τ) F hF
    (fun f j ↦ h f (ξ j)) N π hπ_mem (fun f hf j ↦ by
      have hm0 : π 0 f ∈ ({0} : Finset (Ω → ℂ)) := (hN0 0 rfl) ▸ hπ_mem 0 f hf
      rw [Finset.mem_singleton.mp hm0]; simp [h])
    σ hσ0 hlink htail
  have hsum_bound : (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
      (Real.sqrt (Real.log (2 * ((N k.castSucc).card * (N k.succ).card : ℝ))) +
        Real.sqrt q)) ≤ (1 / 100 : ℝ) * Real.sqrt M2 :=
    layerA_chaining_sum_bound hK hM2_ge1 hu1 huN hm1 hL_le hlog8m_budget hq_eq
      (fun k ↦ (N k).card)
      (fun k ↦ Finset.Nonempty.card_pos ⟨π k hF.choose, hπ_mem k hF.choose hF.choose_spec⟩)
      (fun k ↦ hNcard k.val)
  calc
    (rademacherAvg (fun ε : Fin m → Bool ↦
        (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) *
          ‖f (ξ j)‖ ^ (2 : ℝ)|) ^ q)) ^ (1 / q)
      ≤ (1 / 100 : ℝ) * Real.sqrt M2 + τ := hchain.trans (add_le_add hsum_bound le_rfl)
    _ = (1 / 50 : ℝ) * Real.sqrt M2 := by dsimp [τ]; ring
    _ ≤ (1 / 50 : ℝ) * Real.sqrt (1 + Zξ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM2_le) (by norm_num)

/-- **Layer A (Random $L_2$-universal discretization for uniformly bounded Bessel systems)**:
there exist universal constants $C_2 > 1$ and $c_2 > 0$ such that under the Dai–Temlyakov
sample threshold there is a measurable event $G \subseteq \Omega^m$ of sparse $L_2$-universal
discretization tuples with $\mu^{\otimes m}(G^c) \le \exp(-c_2 m / (K u))$. -/
theorem layerA_l2_random_discretization.{w₁, w₂} :
    ∃ C₂ c₂ : ℝ, 1 < C₂ ∧ 0 < c₂ ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        (∀ i, Measurable (D i)) →
        IsUniformlyBoundedSystem D →
        ∀ {K : ℝ}, 1 ≤ K → IsBesselSystem μ D K →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I → 1 ≤ m →
          C₂ * K * (u : ℝ) * max 1 (Real.log (Fintype.card I)) *
            (Real.log (2 * K * (u : ℝ))) ^ 2 *
            (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I)))) ≤
              (m : ℝ) →
          ∃ G : Set (Fin m → Ω), MeasurableSet G ∧
            G ⊆ {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ 2 D u ξ} ∧
            (Measure.pi fun _ : Fin m ↦ μ) Gᶜ ≤
              ENNReal.ofReal (Real.exp (-(c₂ * (m : ℝ)) / (K * (u : ℝ)))) := by
  let C₀ : ℝ := (11520000 : ℝ) ^ 2
  let C₂ : ℝ := 70 * C₀ ^ 2
  let c₂ : ℝ := 1 / (16000 : ℝ) ^ 2
  refine ⟨C₂, c₂, by norm_num [C₂, C₀], by positivity, ?_⟩
  intro Ω _ μ _ I _ D hD_meas hD_ub K hK hB u m hu1 huN hm1 hthresh
  have hu_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hKu_ge1 : 1 ≤ K * (u : ℝ) := by nlinarith
  have hKu_pos : 0 < K * (u : ℝ) := by positivity
  have hlog2Ku_ge : (1 / 2 : ℝ) ≤ Real.log (2 * K * (u : ℝ)) :=
    log_two_gt_half.le.trans (Real.log_le_log zero_lt_two (by nlinarith))
  have hM1 : 1 ≤ max 1 (Real.log (Fintype.card I : ℝ)) := le_max_left _ _
  have hlog8m_budget : C₀ * (K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
      (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) ≤ (m : ℝ) := by
    refine log_eight_mul_le_of_threshold (by norm_num [C₀]) hK hu1 hm1 ?_
    simpa only [C₂, mul_assoc] using hthresh
  set q : ℝ := c₂ * (m : ℝ) / (K * (u : ℝ))
  have hq1 : 1 ≤ q := by
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (2 * K * (u : ℝ))) ^ 2 := by nlinarith
    have hB_ge : (1 / 2 : ℝ) ≤ Real.log (2 * K * (u : ℝ)) +
        Real.log (max 1 (Real.log (Fintype.card I : ℝ))) := by linarith [Real.log_nonneg hM1]
    have h1 : (1 / 4 : ℝ) ≤ max 1 (Real.log (Fintype.card I : ℝ)) *
        (Real.log (2 * K * (u : ℝ))) ^ 2 := by nlinarith
    have h2 : (1 / 8 : ℝ) ≤ max 1 (Real.log (Fintype.card I : ℝ)) *
        (Real.log (2 * K * (u : ℝ))) ^ 2 *
        (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) := by
      nlinarith
    have hAB_ge : K * (u : ℝ) / 8 ≤ K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
        (Real.log (2 * K * (u : ℝ))) ^ 2 *
        (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) := by
      nlinarith
    have hC₂_pos : 0 ≤ C₂ := by norm_num [C₂, C₀]
    have hm_ge : C₂ * (K * (u : ℝ) / 8) ≤ (m : ℝ) := (by nlinarith : C₂ * (K * (u : ℝ) / 8) ≤
      C₂ * K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) * (Real.log (2 * K * (u : ℝ))) ^ 2 *
      (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ))))).trans hthresh
    dsimp [q]; rw [one_le_div hKu_pos]
    have hconst : (1 : ℝ) ≤ c₂ * C₂ / 8 := by norm_num [c₂, C₂, C₀]
    have hc₂_pos : (0 : ℝ) < c₂ := by norm_num [c₂]
    calc
      K * (u : ℝ) = 1 * (K * (u : ℝ)) := (one_mul _).symm
      _ ≤ (c₂ * C₂ / 8) * (K * (u : ℝ)) := mul_le_mul_of_nonneg_right hconst hKu_pos.le
      _ = c₂ * (C₂ * (K * (u : ℝ) / 8)) := by ring
      _ ≤ c₂ * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge hc₂_pos.le
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  refine countable_exhaustion_discretization hD_meas hD_ub hK hB
    (p := 2) (by norm_num) le_rfl hu1 hm1 ?_
  intro F hF hF_prop
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hF_l2 : ∀ f ∈ F, lpNorm f 2 μ = 1 := fun f hf ↦ by simpa [htwo] using (hF_prop f hf).2
  let h : (Ω → ℂ) → Ω → ℝ := fun f x ↦ ‖f x‖ ^ (2 : ℝ)
  have hh_meas : ∀ f ∈ F, Measurable (h f) := fun f hf ↦
    (measurable_of_mem_sparseSet hD_meas (hF_prop f hf).1).norm.pow_const 2
  have hh_bdd : ∀ f ∈ F, ∀ x, 0 ≤ h f x ∧ h f x ≤ K * (u : ℝ) := fun f hf x ↦ by
    refine ⟨Real.rpow_nonneg (norm_nonneg _) _, ?_⟩
    have hsup := bessel_sup_norm_le_l2 hD_ub hB (hF_prop f hf).1 x
    rw [hF_l2 f hf, mul_one] at hsup
    rw [show h f x = ‖f x‖ ^ 2 by simp [h]]
    exact (pow_le_pow_left₀ (norm_nonneg _) hsup 2).trans_eq (Real.sq_sqrt hKu_pos.le)
  have hh_mean : ∀ f ∈ F, ∫ x, h f x ∂μ = 1 := fun f hf ↦ by
    have hlp := lpNorm_rpow_eq_integral_sparse (μ := μ) hD_meas (p := 2) (by norm_num)
      (hF_prop f hf).1
    rw [htwo, hF_l2 f hf, Real.one_rpow] at hlp; exact hlp.symm
  let ν : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  let Z : (Fin m → Ω) → ℝ := fun ξ ↦
    F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - 1)|
  have hZ_eq : ∀ ξ, Z ξ =
      F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ (2 : ℝ) - 1| := fun ξ ↦
    sup'_congr_fun hF fun f _ ↦ by
      simp [h, Finset.sum_sub_distrib, mul_sub, one_div, inv_mul_cancel₀ hm_pos.ne']
  have hZ_meas : Measurable Z :=
    measurable_finset_sup' hF fun f hf ↦ continuous_abs.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        ((hh_meas f hf).comp (measurable_pi_apply j)).sub measurable_const))
  have hZ0 : ∀ ξ, 0 ≤ Z ξ := fun ξ ↦
    (abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - 1)|) hF.choose_spec)
  have hZ_bdd : ∀ ξ, Z ξ ≤ K * (u : ℝ) + 1 := fun ξ ↦ by
    refine Finset.sup'_le hF _ fun f hf ↦ ?_
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
    calc
      (1 / (m : ℝ)) * |∑ j : Fin m, (h f (ξ j) - 1)|
        ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |h f (ξ j) - 1| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, (K * (u : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_le]; constructor <;> linarith [(hh_bdd f hf (ξ j)).1, (hh_bdd f hf (ξ j)).2])
            (by positivity)
      _ = K * (u : ℝ) + 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  let W : (Fin m → Ω) → ℝ := fun ξ ↦
    (rademacherAvg (fun ε : Fin m → Bool ↦
      (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ^ q)) ^
      (1 / q)
  have hW_cond : ∀ ξ : Fin m → Ω, W ξ ≤ (1 / 50 : ℝ) * Real.sqrt (1 + Z ξ) := fun ξ ↦ by
    rw [hZ_eq ξ]
    exact layerA_rademacher_chaining hD_ub hK hB hu1 huN hm1 hlog8m_budget hq1 rfl F hF
      (fun f hf ↦ ⟨(hF_prop f hf).1, hF_l2 f hf⟩) ξ
  have hsym := gine_zinn_lq_symmetrization μ F hF h hh_meas
    ⟨K * (u : ℝ), fun f hf x ↦ by rw [abs_of_nonneg (hh_bdd f hf x).1]; exact (hh_bdd f hf x).2⟩
    hm1 hq1
  have hWq_eq : (fun ξ ↦ (W ξ) ^ q) = fun ξ ↦
      rademacherAvg (fun ε : Fin m → Bool ↦
        (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ^
          q) := by
    ext ξ; dsimp [W]
    rw [← Real.rpow_mul (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg
      ((abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
        |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) hF.choose_spec)) q),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hsym_Z : ∫ ξ, (Z ξ) ^ q ∂ν ≤ (2 : ℝ) ^ q * ∫ ξ, (W ξ) ^ q ∂ν := by
    have hL_eq : (fun ξ ↦ (Z ξ) ^ q) = fun ξ ↦
        (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - ∫ x, h f x ∂μ)|) ^ q := by
      ext ξ; congr 1; exact sup'_congr_fun hF fun f hf ↦ by rw [hh_mean f hf]
    rw [hL_eq, hWq_eq]; exact hsym
  have hW0 : ∀ ξ, 0 ≤ W ξ := fun ξ ↦ Real.rpow_nonneg (rademacherAvg_nonneg fun ε ↦
    Real.rpow_nonneg ((abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) hF.choose_spec)) q) _
  have hWq_int : Integrable (fun ξ ↦ (W ξ) ^ q) ν := by
    rw [hWq_eq]
    have hm_W : Measurable (fun ξ : Fin m → Ω ↦ rademacherAvg (fun ε : Fin m → Bool ↦
        (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ^
          q)) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun ε _ ↦
        (measurable_finset_sup' hF fun f hf ↦ continuous_abs.measurable.comp
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul ((hh_meas f hf).comp (measurable_pi_apply j))))).pow_const q)
    refine Integrable.of_bound hm_W.aestronglyMeasurable
      (((1 / 50 : ℝ) * Real.sqrt (1 + (K * (u : ℝ) + 1))) ^ q)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [← congrFun hWq_eq ξ, Real.norm_of_nonneg (Real.rpow_nonneg (hW0 ξ) q)]
    exact Real.rpow_le_rpow (hW0 ξ) ((hW_cond ξ).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add le_rfl (hZ_bdd ξ))) (by norm_num))) hq0.le
  have h1Z_int : Integrable (fun ξ ↦ ((1 / 50 : ℝ) * Real.sqrt (1 + Z ξ)) ^ q) ν :=
    Integrable.of_bound
      ((measurable_const.mul
        ((measurable_const.add hZ_meas).sqrt)).pow_const q).aestronglyMeasurable
      (((1 / 50 : ℝ) * Real.sqrt (1 + (K * (u : ℝ) + 1))) ^ q)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) q)]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl (hZ_bdd ξ)))
            (by norm_num)) hq0.le)
  have hW_int_le : ∫ ξ, (W ξ) ^ q ∂ν ≤
      (1 / 50 : ℝ) ^ q * ∫ ξ, (Real.sqrt (1 + Z ξ)) ^ q ∂ν := by
    have h1 := integral_mono hWq_int h1Z_int fun ξ ↦ Real.rpow_le_rpow (hW0 ξ) (hW_cond ξ) hq0.le
    have h2 : (fun ξ ↦ ((1 / 50 : ℝ) * Real.sqrt (1 + Z ξ)) ^ q) =
        fun ξ ↦ (1 / 50 : ℝ) ^ q * (Real.sqrt (1 + Z ξ)) ^ q := by
      ext ξ; exact Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)
    rwa [h2, integral_const_mul] at h1
  set Zq : ℝ := (∫ ξ, (Z ξ) ^ q ∂ν) ^ (1 / q)
  have hZq0 : 0 ≤ Zq := Real.rpow_nonneg (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hZ0 ξ) q) _
  have hJensen : (∫ ξ, (Real.sqrt (1 + Z ξ)) ^ q ∂ν) ^ 2 ≤ ∫ ξ, (1 + Z ξ) ^ q ∂ν := by
    let φ : (Fin m → Ω) → ℝ := fun ξ ↦ (Real.sqrt (1 + Z ξ)) ^ q
    set μφ : ℝ := ∫ ξ, φ ξ ∂ν
    have hφ_int : Integrable φ ν :=
      Integrable.of_bound (((measurable_const.add hZ_meas).sqrt).pow_const q).aestronglyMeasurable
        ((Real.sqrt (1 + (K * (u : ℝ) + 1))) ^ q) (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) q)]
          exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
            (Real.sqrt_le_sqrt (add_le_add le_rfl (hZ_bdd ξ))) hq0.le)
    have hφ2_eq : ∀ ξ, (φ ξ) ^ 2 = (1 + Z ξ) ^ q := fun ξ ↦ by
      dsimp [φ]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by linarith [hZ0 ξ])]
      congr 1; ring
    have hφ2_int : Integrable (fun ξ ↦ (φ ξ) ^ 2) ν := by
      simp_rw [hφ2_eq]
      exact Integrable.of_bound ((measurable_const.add hZ_meas).pow_const q).aestronglyMeasurable
        ((1 + (K * (u : ℝ) + 1)) ^ q) (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hZ0 ξ]) q)]
          exact Real.rpow_le_rpow (by linarith [hZ0 ξ]) (add_le_add le_rfl (hZ_bdd ξ)) hq0.le)
    have hvar : 0 ≤ ∫ ξ, (φ ξ - μφ) ^ 2 ∂ν := integral_nonneg fun ξ ↦ sq_nonneg _
    have hexp : ∫ ξ, (φ ξ - μφ) ^ 2 ∂ν = (∫ ξ, (φ ξ) ^ 2 ∂ν) - μφ ^ 2 := by
      have hsub : (fun ξ ↦ (φ ξ - μφ) ^ 2) = fun ξ ↦ ((φ ξ) ^ 2 - 2 * μφ * φ ξ) + μφ ^ 2 := by
        ext ξ; ring
      have h1 : Integrable (fun ξ ↦ (φ ξ) ^ 2 - 2 * μφ * φ ξ) ν :=
        hφ2_int.sub (hφ_int.const_mul (2 * μφ))
      rw [hsub, integral_add h1 (integrable_const _),
        integral_sub hφ2_int (hφ_int.const_mul (2 * μφ)), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      ring
    simp_rw [hφ2_eq] at hexp; linarith
  have hMink : (∫ ξ, (1 + Z ξ) ^ q ∂ν) ^ (1 / q) ≤ 1 + Zq := by
    have h1 := integral_add_rpow_le (μ := ν) hq1 measurable_const hZ_meas
      (fun _ ↦ zero_le_one) hZ0 (Mf := 1) (fun _ ↦ le_rfl) hZ_bdd
    rw [show (∫ _ : Fin m → Ω, (1 : ℝ) ^ q ∂ν) ^ (1 / q) = 1 by
      rw [Real.one_rpow, integral_const, probReal_univ, one_smul, Real.one_rpow]] at h1
    exact h1
  have hZq_self : Zq ≤ (1 / 25 : ℝ) * Real.sqrt (1 + Zq) := by
    have h1 : ∫ ξ, (Z ξ) ^ q ∂ν ≤ (1 / 25 : ℝ) ^ q * ∫ ξ, (Real.sqrt (1 + Z ξ)) ^ q ∂ν := by
      have h25 : (2 : ℝ) ^ q * (1 / 50 : ℝ) ^ q = (1 / 25 : ℝ) ^ q := by
        rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
      exact (hsym_Z.trans (mul_le_mul_of_nonneg_left hW_int_le
        (Real.rpow_nonneg zero_le_two q))).trans_eq (by rw [← mul_assoc, h25])
    have h2 := Real.rpow_le_rpow (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hZ0 ξ) q) h1
      (one_div_nonneg.mpr hq0.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) q)
        (integral_nonneg fun ξ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) q),
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hq0.ne', Real.rpow_one] at h2
    have h3 : (∫ ξ, (Real.sqrt (1 + Z ξ)) ^ q ∂ν) ^ (1 / q) ≤ Real.sqrt (1 + Zq) := by
      have hnn : 0 ≤ ∫ ξ, (Real.sqrt (1 + Z ξ)) ^ q ∂ν :=
        integral_nonneg fun ξ ↦ Real.rpow_nonneg (Real.sqrt_nonneg (1 + Z ξ)) q
      have hsq := Real.sqrt_le_sqrt hJensen
      rw [Real.sqrt_sq hnn] at hsq
      have hr := Real.rpow_le_rpow hnn hsq (one_div_nonneg.mpr hq0.le)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun ξ ↦
        Real.rpow_nonneg (by linarith [hZ0 ξ]) q), mul_comm ((1 : ℝ) / 2),
        Real.rpow_mul (integral_nonneg fun ξ ↦ Real.rpow_nonneg (by linarith [hZ0 ξ]) q),
        ← Real.sqrt_eq_rpow] at hr
      exact hr.trans (Real.sqrt_le_sqrt hMink)
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  have hZq_le : Zq ≤ 1 / 12 := by
    have hsq := pow_le_pow_left₀ hZq0 hZq_self 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq; nlinarith
  have hmarkov := markov_lq_le (μ := ν) hq0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    hZ_meas hZ0 hZ_bdd hZq_le
  have hset_eq : {ξ : Fin m → Ω | (1 / 2 : ℝ) <
      F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ (2 : ℝ) - 1|} =
      {ξ | (1 / 2 : ℝ) < Z ξ} := by ext ξ; simp [hZ_eq ξ]
  rw [hset_eq]
  refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
  have h6e : ((1 / 12 : ℝ) / (1 / 2 : ℝ)) ^ q ≤ Real.exp (-q) := by
    have hbase : (1 / 12 : ℝ) / (1 / 2 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, show (1 / 12 : ℝ) / (1 / 2 : ℝ) = 1 / 6 by norm_num, one_div,
        inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have hr := Real.rpow_le_rpow (by norm_num) hbase hq0.le
    rwa [← Real.exp_mul, neg_one_mul] at hr
  simpa [q, neg_div] using h6e

end PaperLib.Analysis.Approximation.UniversalDiscretization

end
