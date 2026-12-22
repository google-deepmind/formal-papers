/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import Mathlib.Analysis.Complex.Poisson

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Weighted Dirichlet-Type Integrals, Poisson Weights, and Parseval Expansion

Foundational analytic infrastructure for higher-order weighted Dirichlet spaces on `ball (0 : ℂ) 1`:

1. `Complex.diskTaylorCoeff` API: linearity on holomorphic functions, Taylor series representation,
   termwise `iteratedDeriv` shift, and circle-average Parseval identity.
2. `Complex.ePoissonIntegral` / `Complex.poissonIntegral`: kernel bounds on
   `ball 0 1 ×ˢ sphere 0 1`, Dirac and `unitCircleMeasure` values, measurability, and finiteness.
3. `Complex.weightedDirichletAreaMeasure`, `Complex.eWeightedDirichletIntegral`, and
   `Complex.weightedDirichletIntegral`: Hardy radial `iSup` at `m = 0` and weighted area integral at
   `1 ≤ m`; Dirac-kernel Tonelli formula, total area mass `μ (sphere 0 1) / m`, Bergman `L^2`
   domination, general-`μ` monomial formulas, Parseval expansion for `unitCircleMeasure`, and
   Hardy/order-reduction inequalities.

## Main declarations

* `Complex.hasSum_diskTaylorCoeff_mul_pow`,
  `Complex.diskTaylorCoeff_iteratedDeriv`, `Complex.circleAverage_norm_sq_eq_tsum_diskTaylorCoeff`.
* `Complex.ePoissonIntegral`, `Complex.poissonIntegral`, `Complex.ePoissonIntegral_dirac`,
  `Complex.ePoissonIntegral_unitCircleMeasure`, `Complex.measurable_ePoissonIntegral`.
* `Complex.weightedDirichletAreaMeasure`, `Complex.eWeightedDirichletIntegral`,
  `Complex.weightedDirichletIntegral`, `Complex.eWeightedDirichletIntegral_eq_lintegral_dirac`,
  `Complex.weightedDirichletIntegral_eq_setIntegral_dirac`,
  `Complex.mul_lintegral_iteratedDeriv_weightedDiskAreaMeasure_le`,
  `Complex.eWeightedDirichletIntegral_pow`, `Complex.weightedDirichletIntegral_pow`.
* `Complex.eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum`,
  `Complex.weightedDirichletIntegral_unitCircleMeasure_eq_tsum`,
  `Complex.weightedDirichletIntegral_unitCircleMeasure_pow`,
  `Complex.eWeightedDirichletIntegral_unitCircleMeasure_pred_le`,
  `Complex.eWeightedDirichletIntegral_unitCircleMeasure_zero_le_pred`.

## References

* Li He, Yuanhao Yan, *Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces*,
  arXiv:2510.26133 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Taylor Coefficients and Circle Parseval Identity -/

section TaylorCoeff

@[simp]
theorem diskTaylorCoeff_const (c : ℂ) (n : ℕ) :
    diskTaylorCoeff (fun _ : ℂ ↦ c) n = if n = 0 then c else 0 := by
  rw [diskTaylorCoeff_def, iteratedDeriv_const]
  split_ifs with h <;> simp [h]

@[simp]
theorem diskTaylorCoeff_fun_zero (n : ℕ) : diskTaylorCoeff (0 : ℂ → ℂ) n = 0 := by
  change diskTaylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) n = 0; simp

@[simp]
theorem diskTaylorCoeff_pow (k n : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ z ^ k) n = if n = k then 1 else 0 := by
  rw [diskTaylorCoeff_def, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp

@[simp]
theorem diskTaylorCoeff_id (n : ℕ) : diskTaylorCoeff id n = if n = 1 then 1 else 0 := by
  change diskTaylorCoeff (fun z : ℂ ↦ z) n = if n = 1 then 1 else 0
  rw [diskTaylorCoeff_def, iteratedDeriv_fun_id_zero]
  split_ifs with h <;> simp [h]

/-- Complex scalar multiplication commutes with `Complex.diskTaylorCoeff`. -/
theorem diskTaylorCoeff_smul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    diskTaylorCoeff (c • f) n = c * diskTaylorCoeff f n := by
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def, iteratedDeriv_const_smul_field, smul_eq_mul]; ring

/-- Negation commutes with `Complex.diskTaylorCoeff`. -/
theorem diskTaylorCoeff_neg (f : ℂ → ℂ) (n : ℕ) :
    diskTaylorCoeff (-f) n = -diskTaylorCoeff f n := by
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def, iteratedDeriv_neg, neg_div]

private lemma contDiffAt_zero_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (n : ℕ) : ContDiffAt ℂ n f 0 :=
  (hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt.of_le le_top

/-- Additivity of `Complex.diskTaylorCoeff` on `DifferentiableOn ℂ _ (ball 0 1)`. -/
theorem diskTaylorCoeff_add {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) :
    diskTaylorCoeff (f + g) n = diskTaylorCoeff f n + diskTaylorCoeff g n := by
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def, diskTaylorCoeff_def, iteratedDeriv_add
    (contDiffAt_zero_of_differentiableOn hf n) (contDiffAt_zero_of_differentiableOn hg n), add_div]

/-- Subtraction linearity of `Complex.diskTaylorCoeff` on `DifferentiableOn ℂ _ (ball 0 1)`. -/
theorem diskTaylorCoeff_sub {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) :
    diskTaylorCoeff (f - g) n = diskTaylorCoeff f n - diskTaylorCoeff g n := by
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def, diskTaylorCoeff_def, iteratedDeriv_sub
    (contDiffAt_zero_of_differentiableOn hf n) (contDiffAt_zero_of_differentiableOn hg n), sub_div]

/-- Finite-sum linearity of `Complex.diskTaylorCoeff` on `DifferentiableOn ℂ _ (ball 0 1)`. -/
theorem diskTaylorCoeff_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) (ball (0 : ℂ) 1)) (n : ℕ) :
    diskTaylorCoeff (∑ i ∈ s, f i) n = ∑ i ∈ s, diskTaylorCoeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, DifferentiableOn ℂ (f i) (ball (0 : ℂ) 1) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : DifferentiableOn ℂ (∑ i ∈ s, f i) (ball (0 : ℂ) 1) := fun z hz ↦
      (DifferentiableWithinAt.fun_sum fun i hi ↦ hfs i hi z hz).congr (fun _ _ ↦ by simp) (by simp)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      diskTaylorCoeff_add (hf a (Finset.mem_insert_self a s)) hsum, ih hfs]

/-- Taylor series representation on `Metric.ball (0 : ℂ) 1` using `Complex.diskTaylorCoeff`. -/
theorem hasSum_diskTaylorCoeff_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ diskTaylorCoeff f n * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ by
    simp only [diskTaylorCoeff_def, sub_zero, smul_eq_mul]; ring

/-- Identity theorem in terms of `Complex.diskTaylorCoeff`. -/
theorem ext_of_diskTaylorCoeff_eq {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (h : ∀ n : ℕ, diskTaylorCoeff f n = diskTaylorCoeff g n) :
    Set.EqOn f g (ball (0 : ℂ) 1) := fun _ hz ↦
  (hasSum_diskTaylorCoeff_mul_pow hf hz).unique
    (by simpa [h] using hasSum_diskTaylorCoeff_mul_pow hg hz)

/-- Holomorphicity on `Metric.ball (0 : ℂ) 1` is preserved by `iteratedDeriv m`. -/
theorem differentiableOn_iteratedDeriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (m : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball

/-- Termwise shift formula `diskTaylorCoeff (iteratedDeriv m f) n = m! * C(n + m, m) * a_{n+m}`. -/
theorem diskTaylorCoeff_iteratedDeriv (f : ℂ → ℂ) (m n : ℕ) :
    diskTaylorCoeff (iteratedDeriv m f) n =
      (m.factorial : ℂ) * (Nat.choose (n + m) m : ℂ) * diskTaylorCoeff f (n + m) := by
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
  have hcombN := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m n)
  rw [Nat.add_sub_cancel] at hcombN
  have hcomb : ((n + m).factorial : ℂ) =
      (Nat.choose (n + m) m : ℂ) * (m.factorial : ℂ) * (n.factorial : ℂ) := by
    exact_mod_cast hcombN.symm
  have hch : (Nat.choose (n + m) m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m n)).ne'
  rw [hcomb]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), hch]

/-- Taylor series representation of `iteratedDeriv m f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_iteratedDeriv_diskTaylorCoeff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        (m.factorial : ℂ) * (Nat.choose (n + m) m : ℂ) * diskTaylorCoeff f (n + m) * z ^ n)
      (iteratedDeriv m f z) :=
  (hasSum_diskTaylorCoeff_mul_pow (differentiableOn_iteratedDeriv hf m) hz).congr_fun fun n ↦ by
    rw [diskTaylorCoeff_iteratedDeriv]

private lemma summable_norm_diskTaylorCoeff_mul_pow {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖diskTaylorCoeff g k * (r : ℂ) ^ k‖) := by
  let R : ℝ := (r + 1) / 2
  have hR_gt : r < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := hr0.trans_lt hR_gt
  have hR_mem : (R : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hR_pos.le]; dsimp [R]; linarith
  have hlim : Tendsto (fun k : ℕ ↦ ‖diskTaylorCoeff g k * (R : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa using (hasSum_diskTaylorCoeff_mul_pow hg hR_mem).summable.tendsto_atTop_zero.norm
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M : ℝ := max 1 (Finset.sup' (Finset.range (B + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun k ↦ ‖diskTaylorCoeff g k * (R : ℂ) ^ k‖)
  have hbd : ∀ k : ℕ, ‖diskTaylorCoeff g k * (R : ℂ) ^ k‖ ≤ M := fun k ↦ by
    by_cases hk : B ≤ k
    · have := hB k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
      exact this.le.trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun j ↦ ‖diskTaylorCoeff g j * (R : ℂ) ^ j‖)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hgeom : Summable (fun k : ℕ ↦ M * (r / R) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hR_pos.le)
      ((div_lt_one hR_pos).mpr hR_gt)).mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  have hbd' := hbd k
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hR_pos.le] at hbd'
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0]
  nth_rw 1 [(mul_div_cancel₀ r hR_pos.ne').symm]
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbd' (by positivity)

private lemma hasSum_fourier_circleSeries (a : ℕ → ℂ) (g : ℂ → ℂ)
    (hg_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (g z))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : AddCircle (1 : ℝ)) :
    let c : ℤ → ℂ := fun n ↦ if 0 ≤ n then a n.toNat * (r : ℂ) ^ n.toNat else 0
    HasSum (fun n : ℤ ↦ AddCircle.fourier n t • c n)
      (g ((r : ℂ) * (AddCircle.toCircle t : ℂ))) := by
  intro c
  have hz : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
    exact hr1
  have hnat : HasSum (fun k : ℕ ↦ AddCircle.fourier (k : ℤ) t • c (k : ℤ))
      (g ((r : ℂ) * (AddCircle.toCircle t : ℂ))) := by
    refine (hg_sum _ hz).congr_fun fun k ↦ ?_
    have hc_k : c (k : ℤ) = a k * (r : ℂ) ^ k := by simp [c]
    rw [hc_k, smul_eq_mul, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow,
      zpow_natCast, mul_pow]
    ring
  have hc_neg : ∀ k : ℕ, c (-(k + 1 : ℤ)) = 0 := fun k ↦ by
    dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hneg : HasSum (fun k : ℕ ↦ AddCircle.fourier (-(k + 1 : ℤ)) t • c (-(k + 1 : ℤ))) 0 := by
    have h0 : (fun k : ℕ ↦ AddCircle.fourier (-(k + 1 : ℤ)) t • c (-(k + 1 : ℤ))) =
        fun _ ↦ (0 : ℂ) := by
      ext k; rw [hc_neg k, smul_zero]
    rw [h0]; exact hasSum_zero
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ AddCircle.fourier n t • c n) hnat hneg
  rwa [add_zero] at h

private lemma circleAverage_norm_sq_of_hasSum_powerSeries (a : ℕ → ℂ) (g : ℂ → ℂ)
    (hg_cont : ContinuousOn g (ball (0 : ℂ) 1))
    (hg_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (g z))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hsum_norm : Summable (fun k : ℕ ↦ ‖a k * (r : ℂ) ^ k‖)) :
    HasSum (fun k : ℕ ↦ ‖a k‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let c : ℤ → ℂ := fun n ↦ if 0 ≤ n then a n.toNat * (r : ℂ) ^ n.toNat else 0
  have hc_neg : ∀ k : ℕ, c (-(k + 1 : ℤ)) = 0 := fun k ↦ by
    dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hc_norm : Summable (fun n : ℤ ↦ ‖c n‖) := by
    refine Summable.of_nat_of_neg_add_one (f := fun n : ℤ ↦ ‖c n‖) (by simpa [c] using hsum_norm)
      ?_
    have h0 : (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ))‖) = fun _ ↦ (0 : ℝ) := by
      ext k; rw [hc_neg k, norm_zero]
    rw [h0]; exact summable_zero
  let φ : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun t ↦ g ((r : ℂ) * (AddCircle.toCircle t : ℂ)),
      hg_cont.comp_continuous (continuous_const.mul
        (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
        exact hr1⟩
  have hfc : AddCircle.fourierCoeff (φ : AddCircle (1 : ℝ) → ℂ) = c :=
    AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm
      (fun t ↦ hasSum_fourier_circleSeries a g hg_sum hr0 hr1 t) hc_norm
  have hparseval := AddCircle.hasSum_sq_fourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ φ)
  have hint : (∫ t : AddCircle (1 : ℝ),
      ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ φ :
        AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r := by
    calc (∫ t : AddCircle (1 : ℝ),
          ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ φ :
            AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle)
        = ∫ t : AddCircle (1 : ℝ), ‖φ t‖ ^ 2 ∂AddCircle.haarAddCircle := by
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle)
            (𝕜 := ℂ) φ] with t ht; rw [ht]
      _ = Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r := by
          simpa [φ] using AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
            (fun z ↦ ‖g z‖ ^ 2) 0 r
  have hparseval' : HasSum (fun n : ℤ ↦ ‖c n‖ ^ 2)
      (Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r) := by
    rw [hint] at hparseval
    exact hparseval.congr_fun fun n ↦ by rw [AddCircle.fourierCoeff_toLp, hfc]
  have hnat_sq : Summable (fun k : ℕ ↦ ‖c (k : ℤ)‖ ^ 2) :=
    hparseval'.summable.comp_injective Nat.cast_injective
  have hneg_sq : HasSum (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ))‖ ^ 2) 0 := by
    have h0 : (fun k : ℕ ↦ ‖c (-(k + 1 : ℤ))‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext k; rw [hc_neg k, norm_zero, sq, mul_zero]
    rw [h0]; exact hasSum_zero
  have hsum_z := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ ‖c n‖ ^ 2) hnat_sq.hasSum hneg_sq
  rw [add_zero] at hsum_z
  rw [hparseval'.unique hsum_z]
  refine hnat_sq.hasSum.congr_fun fun k ↦ ?_
  have hc_k : c (k : ℤ) = a k * (r : ℂ) ^ k := by simp [c]
  rw [hc_k, norm_mul, norm_pow, Complex.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm k 2]

/-- **Circle Parseval identity for holomorphic functions on `Metric.ball (0 : ℂ) 1`**:
`Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r = ∑' k, ‖diskTaylorCoeff g k‖ ^ 2 * r ^ (2 * k)`. -/
theorem circleAverage_norm_sq_eq_tsum_diskTaylorCoeff {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ ‖diskTaylorCoeff g k‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r) :=
  circleAverage_norm_sq_of_hasSum_powerSeries (diskTaylorCoeff g) g hg.continuousOn
    (fun _ hz ↦ hasSum_diskTaylorCoeff_mul_pow hg hz) hr0 hr1
    (summable_norm_diskTaylorCoeff_mul_pow hg hr0 hr1)

/-- Equation form of `Complex.circleAverage_norm_sq_eq_tsum_diskTaylorCoeff`. -/
theorem circleAverage_norm_sq_eq_tsum_diskTaylorCoeff_eq {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r =
      ∑' k : ℕ, ‖diskTaylorCoeff g k‖ ^ 2 * r ^ (2 * k) :=
  (circleAverage_norm_sq_eq_tsum_diskTaylorCoeff hg hr0 hr1).tsum_eq.symm

end TaylorCoeff

/-! ### Poisson Integrals of Boundary Measures -/

section PoissonIntegral

/-- Extended `ℝ≥0∞`-valued Poisson integral of `μ` on `Metric.sphere (0 : ℂ) 1`. -/
def ePoissonIntegral (μ : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) ∂μ

/-- Real-valued Poisson integral of `μ` on `Metric.sphere (0 : ℂ) 1`. -/
def poissonIntegral (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ ζ in sphere (0 : ℂ) 1, _root_.poissonKernel 0 z ζ ∂μ

/-- Definitional expansion of `Complex.ePoissonIntegral`. -/
theorem ePoissonIntegral_def (μ : Measure ℂ) (z : ℂ) :
    ePoissonIntegral μ z =
      ∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) ∂μ := rfl

/-- Definitional expansion of `Complex.poissonIntegral`. -/
theorem poissonIntegral_def (μ : Measure ℂ) (z : ℂ) :
    poissonIntegral μ z = ∫ ζ in sphere (0 : ℂ) 1, _root_.poissonKernel 0 z ζ ∂μ := rfl

/-- Global integral form of `Complex.ePoissonIntegral` when `μ (sphere 0 1)ᶜ = 0`. -/
theorem ePoissonIntegral_eq_lintegral_of_compl_null {μ : Measure ℂ}
    (hμ : μ (sphere (0 : ℂ) 1)ᶜ = 0) (z : ℂ) :
    ePoissonIntegral μ z = ∫⁻ ζ, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) ∂μ := by
  rw [ePoissonIntegral_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]

/-- Global integral form of `Complex.poissonIntegral` when `μ (sphere 0 1)ᶜ = 0`. -/
theorem poissonIntegral_eq_integral_of_compl_null {μ : Measure ℂ}
    (hμ : μ (sphere (0 : ℂ) 1)ᶜ = 0) (z : ℂ) :
    poissonIntegral μ z = ∫ ζ, _root_.poissonKernel 0 z ζ ∂μ := by
  rw [poissonIntegral_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]

/-- Sharp lower bound `(1 - ‖z‖ ^ 2) / 4 ≤ poissonKernel 0 z ζ`. -/
theorem one_sub_norm_sq_div_four_le_poissonKernel {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) / 4 ≤ _root_.poissonKernel 0 z ζ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hsub_pos : 0 < ‖ζ - z‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : ζ = z := sub_eq_zero.mp h0; rw [this] at hζ1; linarith
  have hsub_le : ‖ζ - z‖ ≤ 2 := (norm_sub_le ζ z).trans (by linarith)
  rw [_root_.poissonKernel_def, sub_zero, sub_zero, hζ1, one_pow]
  exact div_le_div_of_nonneg_left (by nlinarith [norm_nonneg z]) (sq_pos_of_pos hsub_pos)
    (by nlinarith)

/-- Radial lower bound `(1 - ‖z‖) / (1 + ‖z‖) ≤ poissonKernel 0 z ζ`. -/
theorem one_sub_norm_div_one_add_norm_le_poissonKernel {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ _root_.poissonKernel 0 z ζ := by
  rw [_root_.poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    _root_.herglotzRieszKernel_def]
  simpa using _root_.le_re_herglotzRieszKernel hζ hz

/-- Radial upper bound `poissonKernel 0 z ζ ≤ (1 + ‖z‖) / (1 - ‖z‖)`. -/
theorem poissonKernel_le_one_add_norm_div_one_sub_norm {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    _root_.poissonKernel 0 z ζ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  rw [_root_.poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    _root_.herglotzRieszKernel_def]
  simpa using _root_.re_herglotzRieszKernel_le hζ hz

private lemma dirac_compl_sphere_null {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    Measure.dirac ζ (sphere (0 : ℂ) 1)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ isClosed_sphere.measurableSet.compl]
  simp [mem_sphere_zero_iff_norm.mp hζ]

/-- Extended Poisson integral of a Dirac measure on `Metric.sphere (0 : ℂ) 1`. -/
theorem ePoissonIntegral_dirac {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (z : ℂ) :
    ePoissonIntegral (Measure.dirac ζ) z = ENNReal.ofReal (_root_.poissonKernel 0 z ζ) := by
  rw [ePoissonIntegral_eq_lintegral_of_compl_null (dirac_compl_sphere_null hζ), lintegral_dirac]

/-- Real Poisson integral of a Dirac measure on `Metric.sphere (0 : ℂ) 1`. -/
theorem poissonIntegral_dirac {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (z : ℂ) :
    poissonIntegral (Measure.dirac ζ) z = _root_.poissonKernel 0 z ζ := by
  rw [poissonIntegral_eq_integral_of_compl_null (dirac_compl_sphere_null hζ), integral_dirac]

private lemma ae_compl_sphere_null_unitCircleMeasure :
    unitCircleMeasure (sphere (0 : ℂ) 1)ᶜ = 0 :=
  ae_iff.mp (by simpa [unitCircleSet_def] using ae_mem_unitCircleSet)

private lemma poissonKernel_nonneg_unit {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) : 0 ≤ _root_.poissonKernel 0 z ζ :=
  TauCeti.poissonKernel_nonneg (by
    simpa [sub_zero] using (mem_ball_zero_iff.mp hz).le.trans (mem_sphere_zero_iff_norm.mp hζ).ge)

private lemma integrable_poissonKernel_unitCircleMeasure {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ ↦ _root_.poissonKernel 0 z ζ) unitCircleMeasure := by
  rw [integrable_unitCircleMeasure_iff]
  have hcont : Continuous (fun θ : ℝ ↦ _root_.poissonKernel 0 z (unitCircleParam θ)) :=
    (TauCeti.continuousOn_poissonKernel
      (Set.disjoint_right.mp sphere_disjoint_ball hz)).comp_continuous
      continuous_unitCircleParam fun θ ↦ by
        rw [← unitCircleSet_def]; exact unitCircleParam_mem_unitCircleSet θ
  exact hcont.integrableOn_Ioc

/-- The Poisson integral of `Complex.unitCircleMeasure` equals `1` on `Metric.ball (0 : ℂ) 1`. -/
theorem poissonIntegral_unitCircleMeasure {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    poissonIntegral unitCircleMeasure z = 1 := by
  rw [poissonIntegral_eq_integral_of_compl_null ae_compl_sphere_null_unitCircleMeasure,
    integral_unitCircleMeasure_eq, smul_eq_mul,
    show (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), _root_.poissonKernel 0 z (unitCircleParam θ) =
        Real.circleAverage (_root_.poissonKernel 0 z) 0 1 by
      rw [Real.circleAverage_def, smul_eq_mul]; congr 2; ext θ; rw [unitCircleParam_eq_circleMap]]
  exact TauCeti.circleAverage_poissonKernel (by simpa using hz)

/-- The extended Poisson integral of `Complex.unitCircleMeasure` equals `1` on `ball 0 1`. -/
theorem ePoissonIntegral_unitCircleMeasure {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ePoissonIntegral unitCircleMeasure z = 1 := by
  have hnn : 0 ≤ᵐ[unitCircleMeasure] fun ζ ↦ _root_.poissonKernel 0 z ζ :=
    ae_mem_unitCircleSet.mono fun _ hζ ↦
      poissonKernel_nonneg_unit hz (by simpa [unitCircleSet_def] using hζ)
  rw [ePoissonIntegral_eq_lintegral_of_compl_null ae_compl_sphere_null_unitCircleMeasure,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernel_unitCircleMeasure hz) hnn]
  simpa [poissonIntegral_eq_integral_of_compl_null ae_compl_sphere_null_unitCircleMeasure,
    ENNReal.ofReal_one] using poissonIntegral_unitCircleMeasure hz

/-- Additivity of `Complex.ePoissonIntegral` in the boundary measure. -/
theorem ePoissonIntegral_add (μ ν : Measure ℂ) (z : ℂ) :
    ePoissonIntegral (μ + ν) z = ePoissonIntegral μ z + ePoissonIntegral ν z := by
  rw [ePoissonIntegral_def, ePoissonIntegral_def, ePoissonIntegral_def, Measure.restrict_add,
    lintegral_add_measure]

/-- Scaling of `Complex.ePoissonIntegral` in the boundary measure. -/
theorem ePoissonIntegral_smul (c : ℝ≥0∞) (μ : Measure ℂ) (z : ℂ) :
    ePoissonIntegral (c • μ) z = c * ePoissonIntegral μ z := by
  rw [ePoissonIntegral_def, ePoissonIntegral_def, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul]

@[simp]
theorem ePoissonIntegral_zero_measure (z : ℂ) : ePoissonIntegral 0 z = 0 := by
  simp [ePoissonIntegral_def]

private lemma measurable_ennreal_poissonKernel_prod :
    Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (_root_.poissonKernel 0 p.1 p.2)) := by
  refine Measurable.ennreal_ofReal ?_
  simp_rw [_root_.poissonKernel_def, sub_zero]
  exact (((continuous_norm.comp continuous_snd).pow 2).sub
    ((continuous_norm.comp continuous_fst).pow 2)).measurable.div
    (((continuous_norm.comp (continuous_snd.sub continuous_fst)).pow 2).measurable)

/-- Measurability of `z ↦ ePoissonIntegral μ z` for any `SFinite` measure `μ`. -/
theorem measurable_ePoissonIntegral (μ : Measure ℂ) [SFinite μ] :
    Measurable (ePoissonIntegral μ) :=
  measurable_ennreal_poissonKernel_prod.lintegral_prod_right

/-- Lower bound for `ePoissonIntegral μ z` on `Metric.ball (0 : ℂ) 1`. -/
theorem ePoissonIntegral_ge_of_mem_ball (μ : Measure ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) / 4) * μ (sphere (0 : ℂ) 1) ≤ ePoissonIntegral μ z := by
  rw [ePoissonIntegral_def, ← setLIntegral_const (sphere (0 : ℂ) 1)]
  exact setLIntegral_mono_ae' isClosed_sphere.measurableSet
    (Eventually.of_forall fun _ hζ ↦ ENNReal.ofReal_le_ofReal
      (one_sub_norm_sq_div_four_le_poissonKernel hz hζ))

/-- Upper bound for `ePoissonIntegral μ z` on `Metric.ball (0 : ℂ) 1`. -/
theorem ePoissonIntegral_le_of_mem_ball (μ : Measure ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ePoissonIntegral μ z ≤ ENNReal.ofReal ((1 + ‖z‖) / (1 - ‖z‖)) * μ (sphere (0 : ℂ) 1) := by
  rw [ePoissonIntegral_def, ← setLIntegral_const (sphere (0 : ℂ) 1)]
  exact setLIntegral_mono_ae' isClosed_sphere.measurableSet
    (Eventually.of_forall fun _ hζ ↦ ENNReal.ofReal_le_ofReal
      (poissonKernel_le_one_add_norm_div_one_sub_norm hz hζ))

/-- Finiteness of `ePoissonIntegral μ z` for finite measures `μ` and `z ∈ ball 0 1`. -/
theorem ePoissonIntegral_ne_top (μ : Measure ℂ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ePoissonIntegral μ z ≠ ⊤ :=
  ((ePoissonIntegral_le_of_mem_ball μ hz).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))).ne

/-- Exact agreement between `(ePoissonIntegral μ z).toReal` and `poissonIntegral μ z`. -/
theorem toReal_ePoissonIntegral_eq_poissonIntegral (μ : Measure ℂ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (ePoissonIntegral μ z).toReal = poissonIntegral μ z := by
  have hcont : ContinuousOn (_root_.poissonKernel 0 z) (sphere (0 : ℂ) 1) :=
    TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball hz)
  have hint : IntegrableOn (_root_.poissonKernel 0 z) (sphere (0 : ℂ) 1) μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ _)
      (hcont.aestronglyMeasurable isClosed_sphere.measurableSet) ((1 + ‖z‖) / (1 - ‖z‖)) ?_
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with ζ hζ
    rw [Real.norm_of_nonneg (poissonKernel_nonneg_unit hz hζ)]
    exact poissonKernel_le_one_add_norm_div_one_sub_norm hz hζ
  have hnn : 0 ≤ᵐ[μ.restrict (sphere (0 : ℂ) 1)] _root_.poissonKernel 0 z :=
    (ae_restrict_mem isClosed_sphere.measurableSet).mono fun _ hζ ↦
      poissonKernel_nonneg_unit hz hζ
  rw [ePoissonIntegral_def, poissonIntegral_def, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg isClosed_sphere.measurableSet fun _ hζ ↦
    poissonKernel_nonneg_unit hz hζ)

/-- Nonnegativity of `Complex.poissonIntegral` on `Metric.ball (0 : ℂ) 1`. -/
theorem poissonIntegral_nonneg (μ : Measure ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ poissonIntegral μ z :=
  setIntegral_nonneg isClosed_sphere.measurableSet fun _ hζ ↦ poissonKernel_nonneg_unit hz hζ

end PoissonIntegral

/-! ### Weighted Dirichlet Area Measure, Dirichlet Integrals, and Tonelli Formula -/

section WeightedDirichletIntegral

/-- Weighted area measure `P_μ(z) (1 - |z|^2)^{m - 1} dA(z)` on `ball 0 1` (`1 ≤ m`). -/
def weightedDirichletAreaMeasure (μ : Measure ℂ) (m : ℕ) : Measure ℂ :=
  (weightedDiskAreaMeasure ((m : ℝ) - 1)).withDensity (fun z ↦ ePoissonIntegral μ z)

/-- Extended `ℝ≥0∞`-valued weighted Dirichlet-type integral of order `m`:
Hardy radial `iSup` at `m = 0`, and `(m!(m - 1)!)⁻¹ ∫_𝔻 |f^{(m)}|^2 P_μ (1 - |z|^2)^{m - 1} dA`
for `1 ≤ m`. -/
def eWeightedDirichletIntegral (μ : Measure ℂ) : ℕ → (ℂ → ℂ) → ℝ≥0∞
  | 0, f => ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
      ∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (‖f ((r.val : ℂ) * ζ)‖ ^ 2) ∂μ
  | m + 1, f =>
      ENNReal.ofReal (((m + 1).factorial * m.factorial : ℝ)⁻¹) *
        ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv (m + 1) f z‖ ^ 2)
          ∂weightedDirichletAreaMeasure μ (m + 1)

/-- Real-valued weighted Dirichlet-type integral of order `m`. -/
def weightedDirichletIntegral (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ) : ℝ :=
  (eWeightedDirichletIntegral μ m f).toReal

/-- Definitional expansion of `Complex.weightedDirichletAreaMeasure`. -/
theorem weightedDirichletAreaMeasure_def (μ : Measure ℂ) (m : ℕ) :
    weightedDirichletAreaMeasure μ m =
      (weightedDiskAreaMeasure ((m : ℝ) - 1)).withDensity (fun z ↦ ePoissonIntegral μ z) := rfl

/-- Definitional expansion of `Complex.eWeightedDirichletIntegral` at order `0`. -/
theorem eWeightedDirichletIntegral_zero (μ : Measure ℂ) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral μ 0 f = ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
      ∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (‖f ((r.val : ℂ) * ζ)‖ ^ 2) ∂μ := rfl

/-- Definitional expansion of `Complex.eWeightedDirichletIntegral` at order `m + 1`. -/
theorem eWeightedDirichletIntegral_succ (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral μ (m + 1) f =
      ENNReal.ofReal (((m + 1).factorial * m.factorial : ℝ)⁻¹) *
        ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv (m + 1) f z‖ ^ 2)
          ∂weightedDirichletAreaMeasure μ (m + 1) := rfl

/-- Area-integral expansion of `Complex.eWeightedDirichletIntegral` for `1 ≤ m`. -/
theorem eWeightedDirichletIntegral_of_one_le (μ : Measure ℂ) {m : ℕ} (hm : 1 ≤ m) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral μ m f =
      ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹) *
        ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDirichletAreaMeasure μ m := by
  cases m with | zero => omega | succ m => rfl

/-- Definitional expansion of `Complex.weightedDirichletIntegral`. -/
theorem weightedDirichletIntegral_def (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ) :
    weightedDirichletIntegral μ m f = (eWeightedDirichletIntegral μ m f).toReal := rfl

/-- `Complex.weightedDirichletIntegral` is always nonnegative. -/
theorem weightedDirichletIntegral_nonneg (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ) :
    0 ≤ weightedDirichletIntegral μ m f := ENNReal.toReal_nonneg

/-- `Complex.weightedDirichletAreaMeasure μ m` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_weightedDirichletAreaMeasure (μ : Measure ℂ) (m : ℕ) :
    ∀ᵐ z ∂weightedDirichletAreaMeasure μ m, z ∈ ball (0 : ℂ) 1 := by
  rw [weightedDirichletAreaMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_mem_ball_weightedDiskAreaMeasure ((m : ℝ) - 1))

private lemma fact_neg_one_lt_nat_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Fact ((-1 : ℝ) < (m : ℝ) - 1) :=
  ⟨by linarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm]⟩

/-- `Complex.weightedDirichletAreaMeasure unitCircleMeasure m` equals
`Complex.weightedDiskAreaMeasure ((m : ℝ) - 1)`. -/
theorem weightedDirichletAreaMeasure_unitCircleMeasure (m : ℕ) :
    weightedDirichletAreaMeasure unitCircleMeasure m = weightedDiskAreaMeasure ((m : ℝ) - 1) := by
  rw [weightedDirichletAreaMeasure_def]
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs,
    setLIntegral_congr_fun_ae hs ((ae_mem_ball_weightedDiskAreaMeasure ((m : ℝ) - 1)).mono
      fun _ hz _ ↦ ePoissonIntegral_unitCircleMeasure hz)]
  simp

/-- For `1 ≤ m` and `μ = unitCircleMeasure`, `eWeightedDirichletIntegral` reduces to the weighted
area integral against `weightedDiskAreaMeasure ((m : ℝ) - 1)`. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_eq {m : ℕ} (hm : 1 ≤ m) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral unitCircleMeasure m f =
      ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹) *
        ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2)
          ∂weightedDiskAreaMeasure ((m : ℝ) - 1) := by
  rw [eWeightedDirichletIntegral_of_one_le _ hm, weightedDirichletAreaMeasure_unitCircleMeasure]

/-- Congruence of `eWeightedDirichletIntegral` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem eWeightedDirichletIntegral_congr (μ : Measure ℂ) (m : ℕ) {f g : ℂ → ℂ}
    (hfg : Set.EqOn f g (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral μ m f = eWeightedDirichletIntegral μ m g := by
  cases m with
  | zero =>
    rw [eWeightedDirichletIntegral_zero, eWeightedDirichletIntegral_zero]
    refine iSup_congr fun r ↦ setLIntegral_congr_fun_ae isClosed_sphere.measurableSet
      (Eventually.of_forall fun ζ hζ ↦ ?_)
    have hmem : (r.val : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg r.property.1,
        mem_sphere_zero_iff_norm.mp hζ, mul_one]; exact r.property.2
    rw [hfg hmem]
  | succ m =>
    rw [eWeightedDirichletIntegral_succ, eWeightedDirichletIntegral_succ]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_ball_weightedDirichletAreaMeasure μ (m + 1)] with z hz
    rw [hfg.iteratedDeriv_of_isOpen isOpen_ball (m + 1) hz]

/-- Congruence of `weightedDirichletIntegral` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem weightedDirichletIntegral_congr (μ : Measure ℂ) (m : ℕ) {f g : ℂ → ℂ}
    (hfg : Set.EqOn f g (ball (0 : ℂ) 1)) :
    weightedDirichletIntegral μ m f = weightedDirichletIntegral μ m g := by
  rw [weightedDirichletIntegral_def, weightedDirichletIntegral_def,
    eWeightedDirichletIntegral_congr μ m hfg]

/-- Measure additivity of `Complex.weightedDirichletAreaMeasure`. -/
theorem weightedDirichletAreaMeasure_add (μ ν : Measure ℂ) [SFinite μ] (m : ℕ) :
    weightedDirichletAreaMeasure (μ + ν) m =
      weightedDirichletAreaMeasure μ m + weightedDirichletAreaMeasure ν m := by
  rw [weightedDirichletAreaMeasure_def, weightedDirichletAreaMeasure_def,
    weightedDirichletAreaMeasure_def,
    show (fun z ↦ ePoissonIntegral (μ + ν) z) =
        (fun z ↦ ePoissonIntegral μ z) + (fun z ↦ ePoissonIntegral ν z) from
      funext fun z ↦ ePoissonIntegral_add μ ν z,
    withDensity_add_left (measurable_ePoissonIntegral μ)]

/-- Measure scaling of `Complex.weightedDirichletAreaMeasure`. -/
theorem weightedDirichletAreaMeasure_smul (c : ℝ≥0∞) (μ : Measure ℂ) [SFinite μ] (m : ℕ) :
    weightedDirichletAreaMeasure (c • μ) m = c • weightedDirichletAreaMeasure μ m := by
  rw [weightedDirichletAreaMeasure_def, weightedDirichletAreaMeasure_def,
    show (fun z ↦ ePoissonIntegral (c • μ) z) = c • (fun z ↦ ePoissonIntegral μ z) from
      funext fun z ↦ ePoissonIntegral_smul c μ z,
    withDensity_smul c (measurable_ePoissonIntegral μ)]

@[simp]
theorem weightedDirichletAreaMeasure_zero (m : ℕ) :
    weightedDirichletAreaMeasure 0 m = 0 := by simp [weightedDirichletAreaMeasure_def]

/-- Measure additivity of `Complex.eWeightedDirichletIntegral` for `1 ≤ m`. -/
theorem eWeightedDirichletIntegral_add_measure (μ ν : Measure ℂ) [SFinite μ]
    {m : ℕ} (hm : 1 ≤ m) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral (μ + ν) m f =
      eWeightedDirichletIntegral μ m f + eWeightedDirichletIntegral ν m f := by
  rw [eWeightedDirichletIntegral_of_one_le _ hm, eWeightedDirichletIntegral_of_one_le _ hm,
    eWeightedDirichletIntegral_of_one_le _ hm, weightedDirichletAreaMeasure_add μ ν m,
    lintegral_add_measure, mul_add]

/-- Measure scaling of `Complex.eWeightedDirichletIntegral` for all `m : ℕ`. -/
theorem eWeightedDirichletIntegral_smul_measure (c : ℝ≥0∞) (μ : Measure ℂ) [SFinite μ]
    (m : ℕ) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral (c • μ) m f = c * eWeightedDirichletIntegral μ m f := by
  cases m with
  | zero =>
    rw [eWeightedDirichletIntegral_zero, eWeightedDirichletIntegral_zero, ENNReal.mul_iSup]
    refine iSup_congr fun r ↦ by rw [setLIntegral_smul_measure, smul_eq_mul]
  | succ m =>
    rw [eWeightedDirichletIntegral_succ, eWeightedDirichletIntegral_succ,
      weightedDirichletAreaMeasure_smul c μ (m + 1), lintegral_smul_measure, smul_eq_mul,
      mul_left_comm]

@[simp]
theorem eWeightedDirichletIntegral_zero_measure (m : ℕ) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral 0 m f = 0 := by
  cases m with
  | zero => simp [eWeightedDirichletIntegral_zero]
  | succ m => simp [eWeightedDirichletIntegral_succ]

@[simp]
theorem weightedDirichletIntegral_zero_measure (m : ℕ) (f : ℂ → ℂ) :
    weightedDirichletIntegral 0 m f = 0 := by simp [weightedDirichletIntegral_def]

/-- Measure additivity of `Complex.weightedDirichletIntegral` for `1 ≤ m`. -/
theorem weightedDirichletIntegral_add_measure {μ ν : Measure ℂ} [SFinite μ] {m : ℕ} (hm : 1 ≤ m)
    {f : ℂ → ℂ} (hμ : eWeightedDirichletIntegral μ m f ≠ ⊤)
    (hν : eWeightedDirichletIntegral ν m f ≠ ⊤) :
    weightedDirichletIntegral (μ + ν) m f =
      weightedDirichletIntegral μ m f + weightedDirichletIntegral ν m f := by
  rw [weightedDirichletIntegral_def, weightedDirichletIntegral_def,
    weightedDirichletIntegral_def, eWeightedDirichletIntegral_add_measure μ ν hm,
    ENNReal.toReal_add hμ hν]

/-- Nonnegative scaling of `Complex.weightedDirichletIntegral`. -/
theorem weightedDirichletIntegral_smul_measure {c : ℝ} (hc : 0 ≤ c) (μ : Measure ℂ) [SFinite μ]
    (m : ℕ) (f : ℂ → ℂ) :
    weightedDirichletIntegral (ENNReal.ofReal c • μ) m f = c * weightedDirichletIntegral μ m f := by
  rw [weightedDirichletIntegral_def, weightedDirichletIntegral_def,
    eWeightedDirichletIntegral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

private lemma measurable_indicator_ball_of_continuousOn {φ : ℂ → ℝ≥0∞}
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator φ) := by
  have hs : MeasurableSet (ball (0 : ℂ) 1) := isOpen_ball.measurableSet
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have heq : (ball (0 : ℂ) 1).domRestrict ((ball (0 : ℂ) 1).indicator φ) =
        (ball (0 : ℂ) 1).domRestrict φ := by ext z; exact indicator_of_mem z.property _
    rw [heq]; exact (continuousOn_iff_continuous_domRestrict.mp hφ).measurable
  · have h0 : (ball (0 : ℂ) 1)ᶜ.domRestrict ((ball (0 : ℂ) 1).indicator φ) = fun _ ↦ 0 := by
      ext z; exact indicator_of_notMem z.property _
    rw [h0]; exact measurable_const

private lemma measurable_indicator_ball_ofReal_iteratedDeriv_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (m : ℕ) :
    Measurable ((ball (0 : ℂ) 1).indicator
      (fun z ↦ ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2))) :=
  measurable_indicator_ball_of_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((differentiableOn_iteratedDeriv hf m).continuousOn.norm.pow 2))

private lemma measurable_kernel_mul_indicator {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (m : ℕ) :
    Measurable (Function.uncurry fun z ζ : ℂ ↦
      ENNReal.ofReal (_root_.poissonKernel 0 z ζ) *
        (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2)) z) :=
  measurable_ennreal_poissonKernel_prod.mul
    ((measurable_indicator_ball_ofReal_iteratedDeriv_sq hf m).comp measurable_fst)

private lemma lintegral_weightedDirichletAreaMeasure_eq {μ : Measure ℂ} [SFinite μ]
    {m : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDirichletAreaMeasure μ m =
      ∫⁻ z, ePoissonIntegral μ z *
        (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2)) z
        ∂weightedDiskAreaMeasure ((m : ℝ) - 1) := by
  have heq : ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDirichletAreaMeasure μ m =
      ∫⁻ z, (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2)) z
        ∂weightedDirichletAreaMeasure μ m :=
    lintegral_congr_ae ((ae_mem_ball_weightedDirichletAreaMeasure μ m).mono fun z hz ↦ by
      simp [hz])
  rw [heq, weightedDirichletAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul _
    (measurable_ePoissonIntegral μ) (measurable_indicator_ball_ofReal_iteratedDeriv_sq hf m)]
  simp only [Pi.mul_apply]

private lemma eWeightedDirichletIntegral_dirac_kernel_eq {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m f =
      ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹) *
        ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) *
          (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2)) z
          ∂weightedDiskAreaMeasure ((m : ℝ) - 1) := by
  rw [eWeightedDirichletIntegral_of_one_le _ hm, lintegral_weightedDirichletAreaMeasure_eq hf]
  congr 1; refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [ePoissonIntegral_dirac hζ z]

/-- **Dirac-kernel Tonelli theorem for extended weighted Dirichlet integrals** (`1 ≤ m`). -/
theorem eWeightedDirichletIntegral_eq_lintegral_dirac (μ : Measure ℂ) [SFinite μ]
    {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral μ m f =
      ∫⁻ ζ in sphere (0 : ℂ) 1, eWeightedDirichletIntegral (Measure.dirac ζ) m f ∂μ := by
  have : Fact ((-1 : ℝ) < (m : ℝ) - 1) := fact_neg_one_lt_nat_sub_one hm
  let Ψ : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2))
  let K : ℂ → ℂ → ℝ≥0∞ := fun z ζ ↦ ENNReal.ofReal (_root_.poissonKernel 0 z ζ) * Ψ z
  have hΨ_ne_top : ∀ z : ℂ, Ψ z ≠ ⊤ := fun z ↦ by
    dsimp [Ψ]; by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz]; exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hz]; exact ENNReal.zero_ne_top
  have hswap : ∫⁻ z, ePoissonIntegral μ z * Ψ z ∂weightedDiskAreaMeasure ((m : ℝ) - 1) =
      ∫⁻ ζ in sphere (0 : ℂ) 1, ∫⁻ z, K z ζ ∂weightedDiskAreaMeasure ((m : ℝ) - 1) ∂μ := by
    rw [show (fun z ↦ ePoissonIntegral μ z * Ψ z) =
        fun z ↦ ∫⁻ ζ in sphere (0 : ℂ) 1, K z ζ ∂μ from funext fun z ↦ by
      rw [ePoissonIntegral_def, lintegral_mul_const' _ _ (hΨ_ne_top z)]]
    exact lintegral_lintegral_swap (measurable_kernel_mul_indicator hf m).aemeasurable
  rw [eWeightedDirichletIntegral_of_one_le _ hm, lintegral_weightedDirichletAreaMeasure_eq hf,
    hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun isClosed_sphere.measurableSet fun ζ hζ ↦
    (eWeightedDirichletIntegral_dirac_kernel_eq hm hf hζ).symm

private lemma aemeasurable_eWeightedDirichletIntegral_dirac (μ : Measure ℂ) {m : ℕ} (hm : 1 ≤ m)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    AEMeasurable (fun ζ ↦ eWeightedDirichletIntegral (Measure.dirac ζ) m f)
      (μ.restrict (sphere (0 : ℂ) 1)) := by
  have : Fact ((-1 : ℝ) < (m : ℝ) - 1) := fact_neg_one_lt_nat_sub_one hm
  have hmeas : Measurable (fun ζ ↦ ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹) *
      ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) *
        (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m f w‖ ^ 2)) z
        ∂weightedDiskAreaMeasure ((m : ℝ) - 1)) :=
    measurable_const.mul (measurable_kernel_mul_indicator hf m).lintegral_prod_left
  exact hmeas.aemeasurable.congr ((ae_restrict_mem isClosed_sphere.measurableSet).mono
    fun _ hζ ↦ (eWeightedDirichletIntegral_dirac_kernel_eq hm hf hζ).symm)

/-- Integrability of `ζ ↦ weightedDirichletIntegral (Measure.dirac ζ) m f` on `sphere 0 1`
for `1 ≤ m` when `eWeightedDirichletIntegral μ m f ≠ ⊤`. -/
theorem integrableOn_weightedDirichletIntegral_dirac_of_ne_top {μ : Measure ℂ} [SFinite μ]
    {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤) :
    IntegrableOn (fun ζ ↦ weightedDirichletIntegral (Measure.dirac ζ) m f)
      (sphere (0 : ℂ) 1) μ :=
  integrable_toReal_of_lintegral_ne_top (aemeasurable_eWeightedDirichletIntegral_dirac μ hm hf)
    (by rwa [← eWeightedDirichletIntegral_eq_lintegral_dirac μ hm hf])

/-- **Dirac-kernel Tonelli theorem for real weighted Dirichlet integrals** (`1 ≤ m`). -/
theorem weightedDirichletIntegral_eq_setIntegral_dirac {μ : Measure ℂ} [SFinite μ] {m : ℕ}
    (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤) :
    weightedDirichletIntegral μ m f =
      ∫ ζ in sphere (0 : ℂ) 1,
        weightedDirichletIntegral (Measure.dirac ζ) m f ∂μ := by
  have hae_meas := aemeasurable_eWeightedDirichletIntegral_dirac μ hm hf
  have hlt : ∫⁻ ζ in sphere (0 : ℂ) 1,
      eWeightedDirichletIntegral (Measure.dirac ζ) m f ∂μ ≠ ⊤ := by
    rwa [← eWeightedDirichletIntegral_eq_lintegral_dirac μ hm hf]
  have hae_fin : ∀ᵐ ζ ∂μ.restrict (sphere (0 : ℂ) 1),
      eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤ :=
    (ae_lt_top' hae_meas hlt).mono fun _ h ↦ h.ne
  have hint : IntegrableOn (fun ζ ↦ weightedDirichletIntegral (Measure.dirac ζ) m f)
      (sphere (0 : ℂ) 1) μ := integrable_toReal_of_lintegral_ne_top hae_meas hlt
  have hofReal : ENNReal.ofReal
      (∫ ζ in sphere (0 : ℂ) 1, weightedDirichletIntegral (Measure.dirac ζ) m f ∂μ) =
      eWeightedDirichletIntegral μ m f := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ weightedDirichletIntegral_nonneg _ _ _),
      eWeightedDirichletIntegral_eq_lintegral_dirac μ hm hf]
    exact lintegral_congr_ae (hae_fin.mono fun _ h ↦ ENNReal.ofReal_toReal h)
  rw [weightedDirichletIntegral_def, ← hofReal, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦
    weightedDirichletIntegral_nonneg _ _ _

end WeightedDirichletIntegral

/-! ### Area Mass, Bergman Domination, and Parseval Expansion -/

section BergmanAndParseval

private lemma lintegral_weightedDiskAreaMeasure_of_continuousOn {α : ℝ}
    {g : ℂ → ℝ} (hg : ContinuousOn g (ball (0 : ℂ) 1)) (hgnn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) :
    ∫⁻ z, ENNReal.ofReal (g z) ∂weightedDiskAreaMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * Real.circleAverage g 0 r) := by
  let Φ : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α * g z))
  let Ψ : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (g z))
  have hΨ_meas : Measurable Ψ :=
    measurable_indicator_ball_of_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn hg)
  have hΦ_meas : Measurable Φ := by
    refine measurable_indicator_ball_of_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ ?_).mul hg))
    left; have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have hl1 : ∫⁻ z, ENNReal.ofReal (g z) ∂weightedDiskAreaMeasure α =
      ∫⁻ z, Ψ z ∂weightedDiskAreaMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by simp [Ψ, hz])
  have hl2 : ∫⁻ z, Ψ z ∂weightedDiskAreaMeasure α = ∫⁻ z, Φ z ∂diskAreaMeasure := by
    rw [weightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop : Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) hΨ_meas]
    refine lintegral_congr_ae ((ae_mem_ball_diskAreaMeasure).mono fun z hz ↦ ?_)
    have hnn : 0 ≤ (1 - ‖z‖ ^ 2) ^ α :=
      Real.rpow_nonneg (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) α
    simp only [Pi.mul_apply, Ψ, Φ, indicator_of_mem hz, ← ENNReal.ofReal_mul hnn]
  rw [hl1, hl2, lintegral_diskAreaMeasure_eq_polar Φ hΦ_meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
  have h1r : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith) α
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hθ_int : ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 r θ) =
      ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (2 * π * Real.circleAverage g 0 r) := by
    have hcongr : ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 r θ) = ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (g (circleMap 0 r θ)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
        simp only [Φ, indicator_of_mem (hmem θ), norm_circleMap_zero, sq_abs,
          ← ENNReal.ofReal_mul h1r]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
    have hint : IntegrableOn (fun θ : ℝ ↦ g (circleMap 0 r θ)) (Ioo (-π) π) volume :=
      (hg.comp_continuous (continuous_circleMap 0 r) hmem).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun θ ↦ hgnn _ (hmem θ))]
    have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * π) := fun θ ↦
      congrArg g (periodic_circleMap 0 r θ)
    have hshift := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at hshift
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      hshift, Real.circleAverage_def, smul_eq_mul]
    congr 1; field_simp [Real.pi_pos.ne']
  rw [hθ_int, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_pos.ne']

private lemma circleAverage_monomial_two_sq {α : ℝ} (h2 : Fact ((1 : ℝ) ≤ 2)) [Fact (-1 < α)]
    (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖(DiskWeightedBergmanSpace.monomial 2 α k) z‖ ^ (2 : ℝ)) 0 r =
      r ^ (2 * k) := by
  have := h2
  have hcongr : Real.circleAverage
      (fun z ↦ ‖(DiskWeightedBergmanSpace.monomial 2 α k) z‖ ^ (2 : ℝ)) 0 r =
      Real.circleAverage (fun _ : ℂ ↦ r ^ (2 * k)) 0 r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
    have hzm : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hr1
    rw [DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hzm, Real.rpow_two, norm_pow, hzn,
      ← pow_mul, mul_comm k 2]
  rw [hcongr, Real.circleAverage_const]

private lemma lintegral_radial_pow_eq_norm_monomial_sq (α : ℝ) (h2 : Fact ((1 : ℝ) ≤ 2))
    [Fact (-1 < α)] (k : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * r ^ (2 * k)) =
      ENNReal.ofReal (‖DiskWeightedBergmanSpace.monomial 2 α k‖ ^ (2 : ℝ)) := by
  have hint_r := integrableOn_radial_circleAverage_weighted
    (DiskWeightedBergmanSpace.monomial 2 α k).integrable_norm_rpow
  have hval : ‖DiskWeightedBergmanSpace.monomial 2 α k‖ ^ (2 : ℝ) =
      ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * r ^ (2 * k) := by
    rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
        (DiskWeightedBergmanSpace.monomial 2 α k).integrable_norm_rpow]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [circleAverage_monomial_two_sq h2 k hr.1 hr.2]
  have hint2 : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * r ^ (2 * k))
      (Ioo (0 : ℝ) 1) volume :=
    hint_r.congr_fun (fun r hr ↦ by dsimp only; rw [circleAverage_monomial_two_sq h2 k hr.1 hr.2])
      measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * r ^ (2 * k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.1.le)
      (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α)) (pow_nonneg hr.1.le _)
  rw [hval, ofReal_integral_eq_lintegral_ofReal hint2 hnn]

private lemma norm_monomial_two_nat_sub_one {m : ℕ} (hm : 1 ≤ m) (h2 : Fact ((1 : ℝ) ≤ 2))
    [Fact (-1 < (m : ℝ) - 1)] (k : ℕ) :
    ‖DiskWeightedBergmanSpace.monomial 2 ((m : ℝ) - 1) k‖ ^ (2 : ℝ) =
      (k.factorial * (m - 1).factorial : ℝ) / ((k + m).factorial : ℝ) := by
  have := h2
  have hnorm := DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := (m : ℝ) - 1) k
  have hm1 : ((m : ℝ) - 1 + 1) = ((m - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hnorm, show (k : ℝ) * 2 / 2 + 1 = (k : ℝ) + 1 by ring, hm1,
    show (k : ℝ) * 2 / 2 + ((m : ℝ) - 1) + 2 = ((k + m : ℕ) : ℝ) + 1 by rw [Nat.cast_add]; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

private lemma circleAverage_poissonKernel_swap {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ _root_.poissonKernel 0 z ζ) 0 r = 1 := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hrz : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, hζ1, mul_one]; exact hr1
  have hcongr : Real.circleAverage (fun z ↦ _root_.poissonKernel 0 z ζ) 0 r =
      Real.circleAverage (_root_.poissonKernel 0 ((r : ℂ) * ζ)) 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def]; congr 2; ext θ
    rw [show circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ by simp [circleMap]]
    set u : ℂ := circleMap 0 1 θ
    have hu1 : ‖u‖ = 1 := by simp [u]
    have hnormsq_eq : ‖ζ - (r : ℂ) * u‖ ^ 2 = ‖u - (r : ℂ) * ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      simp only [norm_mul, Complex.norm_of_nonneg hr0, hζ1, hu1, mul_one, one_pow]
      have hre : (ζ * (starRingEnd ℂ) ((r : ℂ) * u)).re =
          (u * (starRingEnd ℂ) ((r : ℂ) * ζ)).re := by
        simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
      linarith
    rw [_root_.poissonKernel_def, _root_.poissonKernel_def, sub_zero, sub_zero, sub_zero, sub_zero,
      hζ1, hu1, one_pow, norm_mul, norm_mul, Complex.norm_of_nonneg hr0, hζ1, hu1, mul_one,
      hnormsq_eq]
  rw [hcongr]; exact TauCeti.circleAverage_poissonKernel (by simpa using hrz)

private lemma continuousOn_poissonKernel_left {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ContinuousOn (_root_.poissonKernel 0 · ζ) (ball (0 : ℂ) 1) := by
  simp_rw [_root_.poissonKernel_def, sub_zero]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz h0 ↦ ?_
  have hze : ζ = z := sub_eq_zero.mp (norm_eq_zero.mp (by simpa using h0))
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  rw [hze] at hζ1; linarith

/-- Total area mass of `Complex.weightedDirichletAreaMeasure μ m` for `1 ≤ m`. -/
theorem weightedDirichletAreaMeasure_univ (μ : Measure ℂ) [SFinite μ] {m : ℕ} (hm : 1 ≤ m) :
    weightedDirichletAreaMeasure μ m univ = ENNReal.ofReal (m : ℝ)⁻¹ * μ (sphere (0 : ℂ) 1) := by
  have h2 : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((-1 : ℝ) < (m : ℝ) - 1) := fact_neg_one_lt_nat_sub_one hm
  have hswap : ∫⁻ z, ePoissonIntegral μ z ∂weightedDiskAreaMeasure ((m : ℝ) - 1) =
      ∫⁻ ζ in sphere (0 : ℂ) 1, ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z ζ)
        ∂weightedDiskAreaMeasure ((m : ℝ) - 1) ∂μ := by
    have h1 : (fun z ↦ ePoissonIntegral μ z) =
        fun z ↦ ∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) ∂μ :=
      funext fun z ↦ ePoissonIntegral_def μ z
    rw [h1]; exact lintegral_lintegral_swap measurable_ennreal_poissonKernel_prod.aemeasurable
  rw [weightedDirichletAreaMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, hswap]
  have hdirac : ∀ ζ ∈ sphere (0 : ℂ) 1,
      ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z ζ)
        ∂weightedDiskAreaMeasure ((m : ℝ) - 1) = ENNReal.ofReal (m : ℝ)⁻¹ := fun ζ hζ ↦ by
    rw [lintegral_weightedDiskAreaMeasure_of_continuousOn (continuousOn_poissonKernel_left hζ)
      (fun z hz ↦ poissonKernel_nonneg_unit hz hζ)]
    have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ ((m : ℝ) - 1) *
          Real.circleAverage (fun z ↦ _root_.poissonKernel 0 z ζ) 0 r) =
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ ((m : ℝ) - 1) * r ^ (2 * 0)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [circleAverage_poissonKernel_swap hζ hr.1.le hr.2, mul_zero, pow_zero]
    rw [hcongr, lintegral_radial_pow_eq_norm_monomial_sq ((m : ℝ) - 1) h2 0,
      norm_monomial_two_nat_sub_one hm h2 0, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm_fact : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      cases m with | zero => omega | succ k => simp [Nat.factorial_succ]
    have hmf : ((m - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
    rw [hm_fact]; congr 1; field_simp [hm_pos.ne', hmf]
  rw [setLIntegral_congr_fun isClosed_sphere.measurableSet hdirac, setLIntegral_const]

/-- For `1 ≤ m` and finite `μ`, `Complex.weightedDirichletAreaMeasure μ m` is a finite measure. -/
theorem isFiniteMeasure_weightedDirichletAreaMeasure (μ : Measure ℂ) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) : IsFiniteMeasure (weightedDirichletAreaMeasure μ m) := by
  refine ⟨?_⟩
  rw [weightedDirichletAreaMeasure_univ μ hm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)

/-- Domination of the `DiskWeightedBergmanSpace 2 (m : ℝ)` integral of `iteratedDeriv m f` by
`eWeightedDirichletIntegral μ m f` for `1 ≤ m`. -/
theorem mul_lintegral_iteratedDeriv_weightedDiskAreaMeasure_le (μ : Measure ℂ) [SFinite μ]
    {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ENNReal.ofReal ((4 * (m.factorial * (m - 1).factorial : ℝ))⁻¹) * μ (sphere (0 : ℂ) 1) *
        ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDiskAreaMeasure (m : ℝ) ≤
      eWeightedDirichletIntegral μ m f := by
  have : Fact ((-1 : ℝ) < (m : ℝ) - 1) := fact_neg_one_lt_nat_sub_one hm
  have : Fact ((-1 : ℝ) < (m : ℝ)) := ⟨by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]⟩
  let Ψ : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2))
  have hΨ_meas : Measurable Ψ := measurable_indicator_ball_ofReal_iteratedDeriv_sq hf m
  have hΨ1_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2) * Ψ z) :=
    (by fun_prop : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2)).mul hΨ_meas
  have hcongr_m : ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2)
        ∂weightedDiskAreaMeasure (m : ℝ) =
      ∫⁻ z, ENNReal.ofReal (1 - ‖z‖ ^ 2) * Ψ z ∂weightedDiskAreaMeasure ((m : ℝ) - 1) := by
    have hae1 : ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDiskAreaMeasure (m : ℝ) =
        ∫⁻ z, Ψ z ∂weightedDiskAreaMeasure (m : ℝ) :=
      lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure (m : ℝ)).mono fun _ hz ↦ by
        simp [Ψ, hz])
    rw [hae1, weightedDiskAreaMeasure_def, weightedDiskAreaMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΨ_meas,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΨ1_meas]
    refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hrpow : (1 - ‖z‖ ^ 2) ^ (m : ℝ) = (1 - ‖z‖ ^ 2) ^ ((m : ℝ) - 1) * (1 - ‖z‖ ^ 2) := by
      calc (1 - ‖z‖ ^ 2) ^ (m : ℝ) = (1 - ‖z‖ ^ 2) ^ (((m : ℝ) - 1) + 1) := by ring_nf
        _ = (1 - ‖z‖ ^ 2) ^ ((m : ℝ) - 1) * (1 - ‖z‖ ^ 2) := by
            rw [Real.rpow_add hpos, Real.rpow_one]
    simp only [Pi.mul_apply, Ψ, indicator_of_mem hz]
    rw [hrpow, ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), mul_assoc]
  have hle : ENNReal.ofReal (4⁻¹) * μ (sphere (0 : ℂ) 1) *
      ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDiskAreaMeasure (m : ℝ) ≤
      ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDirichletAreaMeasure μ m := by
    rw [hcongr_m, mul_assoc, ← lintegral_const_mul _ hΨ1_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_weightedDirichletAreaMeasure_eq hf]
    refine lintegral_mono_ae
      ((ae_mem_ball_weightedDiskAreaMeasure ((m : ℝ) - 1)).mono fun z hz ↦ ?_)
    have hnn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    calc ENNReal.ofReal 4⁻¹ * (μ (sphere (0 : ℂ) 1) * (ENNReal.ofReal (1 - ‖z‖ ^ 2) * Ψ z))
        = (ENNReal.ofReal ((1 - ‖z‖ ^ 2) / 4) * μ (sphere (0 : ℂ) 1)) * Ψ z := by
          rw [div_eq_mul_inv, mul_comm (1 - ‖z‖ ^ 2) 4⁻¹, ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ ePoissonIntegral μ z * Ψ z := by
          have := ePoissonIntegral_ge_of_mem_ball μ hz; gcongr
  let c : ℝ≥0∞ := ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹)
  calc ENNReal.ofReal ((4 * (m.factorial * (m - 1).factorial : ℝ))⁻¹) * μ (sphere (0 : ℂ) 1) *
        ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDiskAreaMeasure (m : ℝ)
      = c * (ENNReal.ofReal (4⁻¹) * μ (sphere (0 : ℂ) 1) *
          ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDiskAreaMeasure (m : ℝ)) := by
        rw [show (4 * (m.factorial * (m - 1).factorial : ℝ))⁻¹ =
            (m.factorial * (m - 1).factorial : ℝ)⁻¹ * 4⁻¹ by ring,
          ENNReal.ofReal_mul (by positivity)]
        simp only [c, mul_assoc]
    _ ≤ c * ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDirichletAreaMeasure μ m := by
        gcongr
    _ = eWeightedDirichletIntegral μ m f := (eWeightedDirichletIntegral_of_one_le _ hm f).symm

private lemma memLp_two_of_lintegral_ofReal_sq_lt_top {ν : Measure ℂ} {h : ℂ → ℂ}
    (hm : AEStronglyMeasurable h ν) (hlt : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ∂ν < ⊤) :
    MemLp h (ENNReal.ofReal 2) ν := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by simp) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal zero_le_two]
  have heq : ∫⁻ z, ‖h z‖ₑ ^ (2 : ℝ) ∂ν = ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ∂ν :=
    lintegral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)])
  rwa [heq]

/-- If `1 ≤ m`, `μ (sphere 0 1) > 0`, and `eWeightedDirichletIntegral μ m f ≠ ⊤`, then
`iteratedDeriv m f` belongs to `L^2(weightedDiskAreaMeasure (m : ℝ))`. -/
theorem memLp_iteratedDeriv_weightedDiskAreaMeasure_of_ne_top {μ : Measure ℂ} [SFinite μ]
    {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hμ : 0 < μ (sphere (0 : ℂ) 1)) (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤) :
    MemLp (iteratedDeriv m f) (ENNReal.ofReal 2) (weightedDiskAreaMeasure (m : ℝ)) := by
  have : Fact ((-1 : ℝ) < (m : ℝ)) := ⟨by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]⟩
  have hlt := (mul_lintegral_iteratedDeriv_weightedDiskAreaMeasure_le μ hm hf).trans_lt hfin.lt_top
  have hpos : ENNReal.ofReal ((4 * (m.factorial * (m - 1).factorial : ℝ))⁻¹) *
      μ (sphere (0 : ℂ) 1) ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hμ.ne').ne'
  refine memLp_two_of_lintegral_ofReal_sq_lt_top
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_iteratedDeriv hf m).continuousOn) ?_
  by_contra htop
  rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hpos] at hlt; exact lt_irrefl ⊤ hlt

/-- If `1 ≤ m` and `eWeightedDirichletIntegral unitCircleMeasure m f ≠ ⊤`, then
`iteratedDeriv m f` belongs to `L^2(weightedDiskAreaMeasure ((m : ℝ) - 1))`. -/
theorem memLp_iteratedDeriv_weightedDiskAreaMeasure_unitCircleMeasure_of_ne_top
    {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral unitCircleMeasure m f ≠ ⊤) :
    MemLp (iteratedDeriv m f) (ENNReal.ofReal 2) (weightedDiskAreaMeasure ((m : ℝ) - 1)) := by
  have : Fact ((-1 : ℝ) < (m : ℝ) - 1) := fact_neg_one_lt_nat_sub_one hm
  rw [eWeightedDirichletIntegral_unitCircleMeasure_eq hm] at hfin
  have hpos : ENNReal.ofReal ((m.factorial * (m - 1).factorial : ℝ)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine memLp_two_of_lintegral_ofReal_sq_lt_top
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_iteratedDeriv hf m).continuousOn) ?_
  by_contra htop
  rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hpos] at hfin; exact hfin rfl

private lemma lintegral_unitCircleMeasure_rad_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (‖f ((r : ℂ) * ζ)‖ ^ 2) ∂unitCircleMeasure =
      ∑' k : ℕ, ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2 * r ^ (2 * k)) := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ae_compl_sphere_null_unitCircleMeasure)]
  have hint : Integrable (fun ζ ↦ ‖f ((r : ℂ) * ζ)‖ ^ 2) unitCircleMeasure := by
    rw [integrable_unitCircleMeasure_iff]
    have hcont : Continuous (fun θ : ℝ ↦ ‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2) := by
      refine (hf.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam)
        fun θ ↦ ?_).norm.pow 2
      have h1 : ‖unitCircleParam θ‖ = 1 := by simp
      rw [mem_ball_zero_iff]
      change ‖(r : ℂ) * unitCircleParam θ‖ < 1
      rw [norm_mul, Complex.norm_of_nonneg hr0, h1, mul_one]; exact hr1
    exact hcont.integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
    integral_unitCircleMeasure_eq, smul_eq_mul]
  have havg : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f ((r : ℂ) * unitCircleParam θ)‖ ^ 2 =
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r := by
    rw [Real.circleAverage_def, smul_eq_mul]; congr 2; ext θ
    rw [unitCircleParam_eq_circleMap]; simp [circleMap]
  have hsum := circleAverage_norm_sq_eq_tsum_diskTaylorCoeff hf hr0 hr1
  rw [havg, ← hsum.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))
    hsum.summable

/-- **Parseval theorem for `D_{σ, m}` (`eWeightedDirichletIntegral` wrt `unitCircleMeasure`)**. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral unitCircleMeasure m f =
      ∑' k : ℕ, ENNReal.ofReal ((Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2) := by
  cases m with
  | zero =>
    rw [eWeightedDirichletIntegral_zero]
    have heq : ∀ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
        (∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (‖f ((r.val : ℂ) * ζ)‖ ^ 2) ∂unitCircleMeasure) =
          ∑' k : ℕ, ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2 * r.val ^ (2 * k)) := fun r ↦
      lintegral_unitCircleMeasure_rad_sq hf r.property.1 r.property.2
    simp_rw [heq, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun r ↦ tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ r.property.1 r.property.2.le))
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      let rSeq : ℕ → {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := fun n ↦
        ⟨1 - (n + 2 : ℝ)⁻¹,
          ⟨by have : (2 : ℝ) ≤ n + 2 := by exact_mod_cast Nat.le_add_left 2 n
              exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)),
           sub_lt_self 1 (inv_pos.mpr (by positivity))⟩⟩
      have hr_tendsto : Tendsto (fun n : ℕ ↦ (rSeq n).val) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [rSeq] using tendsto_const_nhds.sub hinv
      have hfin_tendsto : Tendsto (fun n : ℕ ↦
          ∑ k ∈ s, ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2 * (rSeq n).val ^ (2 * k)))
          atTop (𝓝 (∑ k ∈ s, ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2))) := by
        have h1 : ∀ n : ℕ, (∑ k ∈ s,
            ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2 * (rSeq n).val ^ (2 * k))) =
            ENNReal.ofReal (∑ k ∈ s, ‖diskTaylorCoeff f k‖ ^ 2 * (rSeq n).val ^ (2 * k)) :=
          fun n ↦ (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
            mul_nonneg (sq_nonneg _) (pow_nonneg (rSeq n).property.1 _)).symm
        simp_rw [h1, ← (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _)]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_finsetSum s fun k _ ↦ ?_)
        simpa using tendsto_const_nhds.mul (hr_tendsto.pow (2 * k))
      exact le_of_tendsto' hfin_tendsto fun n ↦
        (CompleteLattice.summable.sum_le_tsum s fun _ _ ↦ by positivity).trans
          (le_iSup (fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
            ∑' k : ℕ, ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2 * r.val ^ (2 * k))) (rSeq n))
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have h2 : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
    have : Fact ((-1 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1) := fact_neg_one_lt_nat_sub_one hm
    rw [eWeightedDirichletIntegral_unitCircleMeasure_eq hm]
    let g : ℂ → ℂ := iteratedDeriv (m + 1) f
    have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := differentiableOn_iteratedDeriv hf (m + 1)
    have hcont_g : ContinuousOn (fun z ↦ ‖g z‖ ^ 2) (ball (0 : ℂ) 1) :=
      hg.continuousOn.norm.pow 2
    rw [lintegral_weightedDiskAreaMeasure_of_continuousOn hcont_g (fun _ _ ↦ sq_nonneg _)]
    have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (((m + 1 : ℕ) : ℝ) - 1) *
          Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ∑' k : ℕ, ENNReal.ofReal (‖diskTaylorCoeff g k‖ ^ 2) *
          ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (((m + 1 : ℕ) : ℝ) - 1) * r ^ (2 * k)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have h1r : 0 ≤ (1 - r ^ 2) ^ (((m + 1 : ℕ) : ℝ) - 1) :=
        Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _
      have havg := circleAverage_norm_sq_eq_tsum_diskTaylorCoeff hg hr.1.le hr.2
      rw [← havg.tsum_eq,
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hr.1.le) h1r),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
          havg.summable, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hr.1.le) h1r),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    rw [hcongr, lintegral_tsum (fun _ ↦ (by fun_prop : Measurable _).aemeasurable),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_radial_pow_eq_norm_monomial_sq (((m + 1 : ℕ) : ℝ) - 1) h2 k,
      norm_monomial_two_nat_sub_one hm h2 k]
    simp only [Nat.add_sub_cancel]
    have hcoeff : ‖diskTaylorCoeff g k‖ ^ 2 = ((m + 1).factorial : ℝ) ^ 2 *
        (Nat.choose (k + (m + 1)) (m + 1) : ℝ) ^ 2 * ‖diskTaylorCoeff f (k + (m + 1))‖ ^ 2 := by
      dsimp only [g]
      rw [diskTaylorCoeff_iteratedDeriv, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast]; ring
    rw [hcoeff, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hcombN := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m + 1) k)
    rw [Nat.add_sub_cancel] at hcombN
    have hcomb : ((k + (m + 1)).factorial : ℝ) =
        (Nat.choose (k + (m + 1)) (m + 1) : ℝ) * ((m + 1).factorial : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast hcombN.symm
    have hch : (Nat.choose (k + (m + 1)) (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
    rw [hcomb]; field_simp [hch]

/-- Index-indicator form of `Complex.eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum`. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum_ite (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral unitCircleMeasure m f =
      ∑' k : ℕ, if m ≤ k then
        ENNReal.ofReal ((Nat.choose k m : ℝ) * ‖diskTaylorCoeff f k‖ ^ 2) else 0 := by
  rw [eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum m hf]
  let e : ℕ ≃ {k : ℕ // m ≤ k} :=
    ⟨fun k ↦ ⟨k + m, Nat.le_add_left m k⟩, fun k ↦ k.val - m,
      fun k ↦ by simp, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.property)⟩
  let G : ℕ → ℝ≥0∞ := fun k ↦ if m ≤ k then
    ENNReal.ofReal ((Nat.choose k m : ℝ) * ‖diskTaylorCoeff f k‖ ^ 2) else 0
  have hsub : (∑' k : {k : ℕ // m ≤ k}, G k.val) = ∑' k : ℕ, G k :=
    tsum_subtype_eq_of_support_subset (s := {k : ℕ | m ≤ k}) fun k hk ↦ by
      rw [Function.mem_support] at hk
      by_contra hmk; have hm_lt : ¬(m ≤ k) := hmk; simp [G, hm_lt] at hk
  rw [← hsub, ← e.tsum_eq]
  exact tsum_congr fun k ↦ by simp [e, G]

/-- Finiteness of `D_{σ, m}(f)` is equivalent to summability of the weighted Taylor series. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral unitCircleMeasure m f ≠ ⊤ ↔
      Summable (fun k : ℕ ↦ (Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2) := by
  rw [eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum m hf]
  let u : ℕ → ℝ≥0 := fun k ↦ ⟨(Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2,
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)⟩
  have hcoe : (fun k : ℕ ↦ ENNReal.ofReal ((Nat.choose (k + m) m : ℝ) *
      ‖diskTaylorCoeff f (k + m)‖ ^ 2)) = fun k : ℕ ↦ (u k : ℝ≥0∞) :=
    funext fun k ↦ ENNReal.ofReal_eq_coe_nnreal (u k).val_nonneg
  rw [hcoe, ENNReal.tsum_coe_ne_top_iff_summable_coe]; rfl

/-- `HasSum` Parseval formula for `weightedDirichletIntegral unitCircleMeasure m f`. -/
theorem hasSum_weightedDirichletIntegral_unitCircleMeasure {m : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral unitCircleMeasure m f ≠ ⊤) :
    HasSum (fun k : ℕ ↦ (Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2)
      (weightedDirichletIntegral unitCircleMeasure m f) := by
  have hsum := (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m hf).mp hfin
  have htsum : ENNReal.ofReal
      (∑' k : ℕ, (Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2) =
      eWeightedDirichletIntegral unitCircleMeasure m f := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
      eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum m hf]
  rw [weightedDirichletIntegral_def, ← htsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  exact hsum.hasSum

/-- **Real Parseval theorem for `D_{σ, m}`** when `D_{σ, m}(f) < ∞`. -/
theorem weightedDirichletIntegral_unitCircleMeasure_eq_tsum {m : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral unitCircleMeasure m f ≠ ⊤) :
    weightedDirichletIntegral unitCircleMeasure m f =
      ∑' k : ℕ, (Nat.choose (k + m) m : ℝ) * ‖diskTaylorCoeff f (k + m)‖ ^ 2 :=
  (hasSum_weightedDirichletIntegral_unitCircleMeasure hf hfin).tsum_eq.symm

/-- Monomial formula: `D_{σ, m}(z^k) = C(k, m)` for `m ≤ k` and `0` for `k < m`. -/
theorem weightedDirichletIntegral_unitCircleMeasure_pow (m k : ℕ) :
    weightedDirichletIntegral unitCircleMeasure m (fun z : ℂ ↦ z ^ k) =
      if m ≤ k then (Nat.choose k m : ℝ) else 0 := by
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k) (ball (0 : ℂ) 1) := by fun_prop
  have he : eWeightedDirichletIntegral unitCircleMeasure m (fun z : ℂ ↦ z ^ k) =
      ENNReal.ofReal (if m ≤ k then (Nat.choose k m : ℝ) else 0) := by
    rw [eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum_ite m hf]
    have hterm : (fun j : ℕ ↦ if m ≤ j then
        ENNReal.ofReal ((Nat.choose j m : ℝ) * ‖diskTaylorCoeff (fun z : ℂ ↦ z ^ k) j‖ ^ 2)
        else 0) = fun j : ℕ ↦ if j = k then
          ENNReal.ofReal (if m ≤ k then (Nat.choose k m : ℝ) else 0) else 0 := by
      ext j; by_cases hjk : j = k
      · subst hjk; by_cases hmk : m ≤ j <;> simp [hmk]
      · simp [hjk]
    rw [hterm, tsum_ite_eq]
  rw [weightedDirichletIntegral_def, he, ENNReal.toReal_ofReal]; split_ifs <;> positivity

@[simp]
theorem eWeightedDirichletIntegral_unitCircleMeasure_const {m : ℕ} (hm : 1 ≤ m) (c : ℂ) :
    eWeightedDirichletIntegral unitCircleMeasure m (fun _ : ℂ ↦ c) = 0 := by
  rw [eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum m (differentiableOn_const c)]
  have hzero : (fun k : ℕ ↦ ENNReal.ofReal ((Nat.choose (k + m) m : ℝ) *
      ‖diskTaylorCoeff (fun _ : ℂ ↦ c) (k + m)‖ ^ 2)) = fun _ ↦ 0 := by
    ext k; rw [diskTaylorCoeff_const, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; simp
  rw [hzero, tsum_zero]

@[simp]
theorem weightedDirichletIntegral_unitCircleMeasure_const {m : ℕ} (hm : 1 ≤ m) (c : ℂ) :
    weightedDirichletIntegral unitCircleMeasure m (fun _ : ℂ ↦ c) = 0 := by
  simp [weightedDirichletIntegral_def, hm]

/-- Order-reduction inequality `D_{σ, m - 1}(f) ≤ |a_{m - 1}|^2 + m * D_{σ, m}(f)` for `1 ≤ m`. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_pred_le {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral unitCircleMeasure (m - 1) f ≤
      ENNReal.ofReal (‖diskTaylorCoeff f (m - 1)‖ ^ 2) +
        ENNReal.ofReal (m : ℝ) * eWeightedDirichletIntegral unitCircleMeasure m f := by
  rw [eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum (m - 1) hf,
    eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum m hf,
    tsum_eq_zero_add' CompleteLattice.summable, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    ← ENNReal.tsum_mul_left]
  gcongr with k
  have hkm : k + 1 + (m - 1) = k + m := by omega
  rw [hkm, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m - 1) (k + 1))
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
  rw [Nat.add_sub_cancel] at h1 h2
  have hm_fact : m.factorial = m * (m - 1).factorial := by
    cases m with | zero => omega | succ p => simp [Nat.factorial_succ]
  have hfac_eq : ((k + m).choose (m - 1) * (k + 1)) * ((m - 1).factorial * k.factorial) =
      (m * (k + m).choose m) * ((m - 1).factorial * k.factorial) := by
    calc ((k + m).choose (m - 1) * (k + 1)) * ((m - 1).factorial * k.factorial)
        = (k + m).choose (m - 1) * (m - 1).factorial * ((k + 1) * k.factorial) := by ring
      _ = (k + m).factorial := by simpa [hkm, Nat.factorial_succ] using h1
      _ = (k + m).choose m * (m * (m - 1).factorial) * k.factorial := by
          simpa [hm_fact] using h2.symm
      _ = (m * (k + m).choose m) * ((m - 1).factorial * k.factorial) := by ring
  have hnat_eq : (k + m).choose (m - 1) * (k + 1) = m * (k + m).choose m :=
    Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hfac_eq
  have hreal_le : ((k + m).choose (m - 1) : ℝ) ≤ (m : ℝ) * ((k + m).choose m : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans_eq hnat_eq
  exact (mul_le_mul_of_nonneg_right hreal_le (sq_nonneg _)).trans_eq (by ring)

/-- Extended general-measure monomial formula: `D_{μ, m}(z^k) = μ(S^1) * C(k, m)` (`1 ≤ m`). -/
theorem eWeightedDirichletIntegral_pow (μ : Measure ℂ) [SFinite μ] {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    eWeightedDirichletIntegral μ m (fun z : ℂ ↦ z ^ k) =
      μ (sphere (0 : ℂ) 1) * ENNReal.ofReal (if m ≤ k then (Nat.choose k m : ℝ) else 0) := by
  have h2 : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((-1 : ℝ) < (m : ℝ) - 1) := fact_neg_one_lt_nat_sub_one hm
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k) (ball (0 : ℂ) 1) := by fun_prop
  rw [eWeightedDirichletIntegral_eq_lintegral_dirac μ hm hf]
  have hdirac : ∀ ζ ∈ sphere (0 : ℂ) 1,
      eWeightedDirichletIntegral (Measure.dirac ζ) m (fun z : ℂ ↦ z ^ k) =
        ENNReal.ofReal (if m ≤ k then (Nat.choose k m : ℝ) else 0) := fun ζ hζ ↦ by
    rw [eWeightedDirichletIntegral_dirac_kernel_eq hm hf hζ]
    by_cases hmk : m ≤ k
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hmk h]
      let g : ℂ → ℝ := fun z ↦
        _root_.poissonKernel 0 z ζ * ((k.descFactorial m : ℝ) ^ 2 * ‖z‖ ^ (2 * (k - m)))
      have hg_cont : ContinuousOn g (ball (0 : ℂ) 1) :=
        (continuousOn_poissonKernel_left hζ).mul (by fun_prop)
      have hg_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z := fun z hz ↦
        mul_nonneg (poissonKernel_nonneg_unit hz hζ) (by positivity)
      have heq_int : ∫⁻ z, ENNReal.ofReal (_root_.poissonKernel 0 z ζ) *
          (ball (0 : ℂ) 1).indicator
            (fun w ↦ ENNReal.ofReal (‖iteratedDeriv m (fun z : ℂ ↦ z ^ k) w‖ ^ 2)) z
          ∂weightedDiskAreaMeasure ((m : ℝ) - 1) =
          ∫⁻ z, ENNReal.ofReal (g z) ∂weightedDiskAreaMeasure ((m : ℝ) - 1) := by
        refine lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure ((m : ℝ) - 1)).mono
          fun z hz ↦ ?_)
        dsimp only
        rw [indicator_of_mem hz, ← ENNReal.ofReal_mul (poissonKernel_nonneg_unit hz hζ)]
        congr 1; dsimp only [g]; congr 1
        rw [iteratedDeriv_pow, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul,
          mul_comm (k - m) 2]
      have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
          Real.circleAverage g 0 r = (k.descFactorial m : ℝ) ^ 2 * r ^ (2 * (k - m)) := by
        intro r hr
        have hsph : Real.circleAverage g 0 r = Real.circleAverage
            (fun z ↦ ((k.descFactorial m : ℝ) ^ 2 * r ^ (2 * (k - m))) •
              _root_.poissonKernel 0 z ζ) 0 r :=
          Real.circleAverage_congr_sphere fun z hz ↦ by
            have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz
            dsimp only [g]; rw [hzn, smul_eq_mul]; ring
        rw [hsph, Real.circleAverage_fun_smul, smul_eq_mul,
          circleAverage_poissonKernel_swap hζ hr.1.le hr.2, mul_one]
      have hcongr_r : ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ ((m : ℝ) - 1) * Real.circleAverage g 0 r) =
          ENNReal.ofReal ((k.descFactorial m : ℝ) ^ 2) *
            ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ ((m : ℝ) - 1) * r ^ (2 * (k - m))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          rw [havg r hr, ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
      rw [heq_int, lintegral_weightedDiskAreaMeasure_of_continuousOn hg_cont hg_nn, hcongr_r,
        lintegral_radial_pow_eq_norm_monomial_sq ((m : ℝ) - 1) h2 (k - m),
        norm_monomial_two_nat_sub_one hm h2 (k - m), Nat.sub_add_cancel hmk, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hdesc : (k.descFactorial m : ℝ) = (m.factorial : ℝ) * (Nat.choose k m : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k m
      have hcomb : (k.factorial : ℝ) =
          (Nat.choose k m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hmk).symm
      have hch : (Nat.choose k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmk).ne'
      congr 1; rw [hdesc, hcomb]; field_simp [hch]
    · have h0 : ∀ w : ℂ, iteratedDeriv m (fun z : ℂ ↦ z ^ k) w = 0 := fun w ↦ by
        rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hmk)]; simp
      simp [hmk, h0]
  rw [setLIntegral_congr_fun isClosed_sphere.measurableSet hdirac, setLIntegral_const, mul_comm]

/-- Real general-measure monomial formula:
`weightedDirichletIntegral μ m (z^k) = μ.real (sphere 0 1) * (if m ≤ k then C(k, m) else 0)`. -/
theorem weightedDirichletIntegral_pow (μ : Measure ℂ) [IsFiniteMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    weightedDirichletIntegral μ m (fun z : ℂ ↦ z ^ k) =
      μ.real (sphere (0 : ℂ) 1) * (if m ≤ k then (Nat.choose k m : ℝ) else 0) := by
  rw [weightedDirichletIntegral_def, eWeightedDirichletIntegral_pow μ hm k, ENNReal.toReal_mul,
    measureReal_def, ENNReal.toReal_ofReal]
  split_ifs <;> positivity

/-- Hardy order inclusion: `D_{σ, 0}(f) ≤ ∑_{k < m - 1} |a_k|^2 + D_{σ, m - 1}(f)` for `1 ≤ m`. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_zero_le_pred {m : ℕ} (hm : 1 ≤ m)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral unitCircleMeasure 0 f ≤
      (∑ k ∈ Finset.range (m - 1), ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2)) +
        eWeightedDirichletIntegral unitCircleMeasure (m - 1) f := by
  have := hm
  rw [eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum 0 hf,
    eWeightedDirichletIntegral_unitCircleMeasure_eq_tsum (m - 1) hf]
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [← (CompleteLattice.summable : Summable fun n : ℕ ↦
      ENNReal.ofReal (‖diskTaylorCoeff f (n + (m - 1))‖ ^ 2)).sum_add_tsum_nat_add'
    (f := fun n : ℕ ↦ ENNReal.ofReal (‖diskTaylorCoeff f n‖ ^ 2)) (k := m - 1)]
  gcongr with k
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  exact_mod_cast Nat.choose_pos (Nat.le_add_left (m - 1) k)

/-- Finiteness of `D_{σ, m}(f)` propagates to `D_{σ, m - 1}(f)` for `1 ≤ m`. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_pred_ne_top {m : ℕ} (hm : 1 ≤ m)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral unitCircleMeasure m f ≠ ⊤) :
    eWeightedDirichletIntegral unitCircleMeasure (m - 1) f ≠ ⊤ :=
  ((eWeightedDirichletIntegral_unitCircleMeasure_pred_le hm hf).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top⟩)).ne

/-- Finiteness of `D_{σ, m}(f)` implies Hardy finiteness `D_{σ, 0}(f) < ∞` for `1 ≤ m`. -/
theorem eWeightedDirichletIntegral_unitCircleMeasure_zero_ne_top {m : ℕ} (hm : 1 ≤ m)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral unitCircleMeasure m f ≠ ⊤) :
    eWeightedDirichletIntegral unitCircleMeasure 0 f ≠ ⊤ :=
  ((eWeightedDirichletIntegral_unitCircleMeasure_zero_le_pred hm hf).trans_lt
    (ENNReal.add_lt_top.mpr
      ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top,
       (eWeightedDirichletIntegral_unitCircleMeasure_pred_ne_top hm hf hfin).lt_top⟩)).ne

end BergmanAndParseval

end Complex
