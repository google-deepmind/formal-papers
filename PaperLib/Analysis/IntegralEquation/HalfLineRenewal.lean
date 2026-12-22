module

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Half-Line Causal Renewal Equations and Subcritical Envelope Bounds

Real iterated causal half-line convolution powers $f^{*(n+1)}$ on $[0, \infty)$, simplex factorial
bounds and extended-real bridges on compact intervals, pointwise Neumann-series convergence to
`halfLineResolvent` without global $L^1([0, \infty))$ assumptions, unique locally bounded
solvability and monotone resolvent comparison for inhomogeneous causal renewal equations
$u(x) = g(x) + (u * f)(x)$, exponential tilting, antitone factorial and exponential lower bounds,
Banerjee--Burdzy subcritical antitone envelope and power-capped resolvent bounds, and constant
kernel witnesses active outside $L^1([0, \infty))$.

## Main declarations

`halfLineConvPow`, `halfLineConvPow_eq_zero_of_neg`, `halfLineConvPow_nonneg`,
`measurable_halfLineConvPow`, `halfLineConvPow_le_pow_mul_pow_div_factorial`,
`ofReal_halfLineConvPow_eq`, `halfLineConvPow_mono`, `summable_halfLineConvPow`,
`hasSum_halfLineConvPow_halfLineResolvent`, `IsHalfLineRenewalSolution`,
`isHalfLineRenewalSolution_self_iff_resolvent`, `halfLineRenewalSeries`,
`hasSum_halfLineConv_halfLineConvPow`, `halfLineRenewalSeries_eq_add_tsum`,
`isHalfLineRenewalSolution_halfLineRenewalSeries`,
`IsHalfLineRenewalSolution.eq_halfLineRenewalSeries`, `halfLineRenewalSeries_le_halfLineResolvent`,
`halfLineConv_exp_mul`, `halfLineConvPow_exp_mul`, `halfLineResolvent_exp_mul`,
`pow_div_factorial_le_setIntegral_halfLineConvPow`, `exp_mul_le_halfLineRenewalSeries`,
`halfLineConvPow_le_banerjee_sum`, `halfLineResolvent_le_banerjee_tsum`,
`exists_halfLineResolvent_le_div_min_rpow`, `halfLineConvPow_const`, `halfLineResolvent_const`,
`halfLineRenewalSeries_one_const`, `isHalfLineRenewalSolution_one_const_exp`,
`exists_isHalfLineRenewalSolution_and_not_integrableOn`, `not_isHalfLineRenewalSolution_one_zero`,
`exists_not_isHalfLineRenewalSolution`.

## References

* Federico Sau, *Concentration and local smoothness of the averaging process*, arXiv:2311.14176
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Real Iterated Convolution Powers and Pointwise Neumann Resolvent Convergence -/

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma setIntegral_Icc_const_div_factorial_mul_pow (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∫ y in Set.Icc 0 x, (a / (n.factorial : ℝ)) * y ^ n) =
      a * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [integral_const_mul, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hx, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hn1]

private lemma integrableOn_Icc_of_measurable_abs_le (h : ℝ → ℝ) (hh : Measurable h)
    {x B : ℝ} (hB : ∀ y ∈ Set.Icc 0 x, |h y| ≤ B) : IntegrableOn h (Set.Icc 0 x) :=
  (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' hh.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ (Real.norm_eq_abs _).trans_le (hB y hy))

private lemma integrableOn_Icc_of_nonneg_le (h : ℝ → ℝ) (hh : Measurable h) {x B : ℝ}
    (hh₀ : ∀ y ∈ Set.Icc 0 x, 0 ≤ h y) (hB : ∀ y ∈ Set.Icc 0 x, h y ≤ B) :
    IntegrableOn h (Set.Icc 0 x) :=
  integrableOn_Icc_of_measurable_abs_le h hh fun y hy ↦
    (abs_of_nonneg (hh₀ y hy)).trans_le (hB y hy)

private lemma integrableOn_abs_le_mul_sub {v f : ℝ → ℝ} (hv : Measurable v) (hf : Measurable f)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) {T Mv Mf x : ℝ} (hx : x ∈ Set.Icc 0 T)
    (hMv : ∀ y ∈ Set.Icc 0 T, |v y| ≤ Mv) (hMf : ∀ y ∈ Set.Icc 0 T, f y ≤ Mf) :
    IntegrableOn (fun y ↦ v y * f (x - y)) (Set.Icc 0 x) :=
  integrableOn_Icc_of_measurable_abs_le (fun y ↦ v y * f (x - y))
    (hv.mul (hf.comp (measurable_const.sub measurable_id))) (B := Mv * Mf) fun y hy ↦ by
      rw [abs_mul, abs_of_nonneg (hf₀ (x - y) (sub_nonneg.mpr hy.2))]
      exact mul_le_mul (hMv y ⟨hy.1, hy.2.trans hx.2⟩)
        (hMf (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩)
        (hf₀ (x - y) (sub_nonneg.mpr hy.2)) ((abs_nonneg _).trans (hMv 0 ⟨le_rfl, hx.1.trans hx.2⟩))

private lemma integrableOn_mul_sub_of_nonneg_le {u v : ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) (hu₀ : ∀ x ≥ 0, 0 ≤ u x) (hv₀ : ∀ x ≥ 0, 0 ≤ v x) {x Mu Mv : ℝ}
    (hMu : ∀ y ∈ Set.Icc 0 x, u y ≤ Mu) (hMv : ∀ y ∈ Set.Icc 0 x, v y ≤ Mv) :
    IntegrableOn (fun y ↦ u y * v (x - y)) (Set.Icc 0 x) :=
  integrableOn_Icc_of_nonneg_le _ (hu.mul (hv.comp (measurable_const.sub measurable_id)))
    (fun y hy ↦ mul_nonneg (hu₀ y hy.1) (hv₀ (x - y) (sub_nonneg.mpr hy.2))) fun y hy ↦
      mul_le_mul (hMu y hy) (hMv (x - y) ⟨sub_nonneg.mpr hy.2, sub_le_self x hy.1⟩)
        (hv₀ (x - y) (sub_nonneg.mpr hy.2)) ((hu₀ 0 le_rfl).trans (hMu 0 ⟨le_rfl, hy.1.trans hy.2⟩))

private lemma ofReal_halfLineConv_eq {u v : ℝ → ℝ} (hu₀ : ∀ x ≥ 0, 0 ≤ u x) (hv₀ : ∀ x ≥ 0, 0 ≤ v x)
    {x : ℝ} (hint : IntegrableOn (fun y ↦ u y * v (x - y)) (Set.Icc 0 x)) :
    ENNReal.ofReal (halfLineConv u v x) =
      halfLineConvENN (fun y ↦ ENNReal.ofReal (u y)) (fun y ↦ ENNReal.ofReal (v y)) x := by
  rw [halfLineConv_apply, halfLineConvENN_apply, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
      mul_nonneg (hu₀ y hy.1) (hv₀ (x - y) (sub_nonneg.mpr hy.2)))]
  exact setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ENNReal.ofReal_mul (hu₀ y hy.1)

private lemma halfLineConvENN_assoc {F G H : ℝ → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) (x : ℝ) :
    halfLineConvENN (halfLineConvENN F G) H x = halfLineConvENN F (halfLineConvENN G H) x := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x}
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
  let K : ℝ → ℝ → ℝ≥0∞ := fun y z ↦ S.indicator (fun p ↦ F p.2 * G (p.1 - p.2) * H (x - p.1)) (y, z)
  have hK : Measurable (Function.uncurry K) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ F p.2 * G (p.1 - p.2) * H (x - p.1)).indicator hS
  have hLHS : halfLineConvENN (halfLineConvENN F G) H x = ∫⁻ y, ∫⁻ z, K y z := by
    rw [halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ Set.Icc (0 : ℝ) x
    · rw [Set.indicator_of_mem hy, halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc,
        ← lintegral_mul_const _
          ((by fun_prop : Measurable fun z ↦ F z * G (y - z)).indicator measurableSet_Icc)]
      exact lintegral_congr fun z ↦ by by_cases hz : 0 ≤ z ∧ z ≤ y <;> simp [K, S, hy.2, hz]
    · rw [Set.indicator_of_notMem hy]; symm
      exact (lintegral_eq_zero_iff (by fun_prop : Measurable fun z ↦ K y z)).mpr
        (Eventually.of_forall fun z ↦
          Set.indicator_of_notMem (show (y, z) ∉ S from fun h ↦ hy ⟨h.1.trans h.2.1, h.2.2⟩) _)
  have hRHS : (∫⁻ z, ∫⁻ y, K y z) = halfLineConvENN F (halfLineConvENN G H) x := by
    rw [halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun z ↦ ?_; by_cases hz : z ∈ Set.Icc (0 : ℝ) x
    · rw [Set.indicator_of_mem hz, halfLineConvENN_apply,
        ← lintegral_const_mul _ (by fun_prop : Measurable fun u ↦ G u * H (x - z - u)),
        ← lintegral_indicator measurableSet_Icc, ← lintegral_add_left_eq_self (fun y ↦ K y z) z]
      refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ Set.Icc (0 : ℝ) (x - z)
      · have hm : (z + u, z) ∈ S := ⟨hz.1, le_add_of_nonneg_right hu.1, by linarith [hu.2]⟩
        simp [K, Set.indicator_of_mem hu, Set.indicator_of_mem hm, mul_assoc, sub_add_eq_sub_sub]
      · have hnot : (z + u, z) ∉ S := fun h ↦ hu ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
        simp [K, Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
    · rw [Set.indicator_of_notMem hz]
      exact (lintegral_eq_zero_iff (by fun_prop : Measurable fun y ↦ K y z)).mpr
        (Eventually.of_forall fun y ↦
          Set.indicator_of_notMem (show (y, z) ∉ S from fun h ↦ hz ⟨h.1, h.2.1.trans h.2.2⟩) _)
  rw [hLHS, lintegral_lintegral_swap hK.aemeasurable, hRHS]

/-- Iterated real causal half-line convolution powers $f^{*(n + 1)}$ on $[0, \infty)$. -/
def halfLineConvPow (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => (Set.Ici (0 : ℝ)).indicator f x
  | n + 1, x => halfLineConv (halfLineConvPow f n) f x

/-- Definitional unfolding of `MeasureTheory.halfLineConvPow`. -/
theorem halfLineConvPow_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    halfLineConvPow f n x = match n with
      | 0 => (Set.Ici (0 : ℝ)).indicator f x
      | n + 1 => halfLineConv (halfLineConvPow f n) f x := by cases n <;> rfl

@[simp, grind =] theorem halfLineConvPow_zero (f : ℝ → ℝ) (x : ℝ) :
    halfLineConvPow f 0 x = (Set.Ici (0 : ℝ)).indicator f x := by rfl

@[simp, grind =] theorem halfLineConvPow_succ (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    halfLineConvPow f (n + 1) x = halfLineConv (halfLineConvPow f n) f x := by rfl

/-- Every iterated real convolution power vanishes on $(-\infty, 0)$. -/
theorem halfLineConvPow_eq_zero_of_neg {f : ℝ → ℝ} :
    ∀ (n : ℕ) {x : ℝ}, x < 0 → halfLineConvPow f n x = 0
  | 0, _, hx => Set.indicator_of_notMem (not_le.mpr hx) f
  | _ + 1, _, hx => halfLineConv_eq_zero_of_nonpos hx.le

/-- Pointwise nonnegativity of `halfLineConvPow` when $f$ is nonnegative on $[0, \infty)$. -/
theorem halfLineConvPow_nonneg {f : ℝ → ℝ} (hf : ∀ x ≥ 0, 0 ≤ f x) :
    ∀ (n : ℕ) (x : ℝ), 0 ≤ halfLineConvPow f n x
  | 0, x => by by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx, hf]
  | n + 1, x => halfLineConv_nonneg (fun y _ ↦ halfLineConvPow_nonneg hf n y) hf x

/-- Every iterated real convolution power of a measurable function is measurable. -/
theorem measurable_halfLineConvPow {f : ℝ → ℝ} (hf : Measurable f) :
    ∀ n : ℕ, Measurable (halfLineConvPow f n)
  | 0 => hf.indicator measurableSet_Ici
  | n + 1 => measurable_halfLineConv (measurable_halfLineConvPow hf n) hf

/-- Simplex factorial bound on `halfLineConvPow` over any compact interval $[0, T]$. -/
theorem halfLineConvPow_le_pow_mul_pow_div_factorial {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) {T M : ℝ} (hfM : ∀ y ∈ Set.Icc 0 T, f y ≤ M) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Icc 0 T →
      halfLineConvPow f n x ≤ M ^ (n + 1) * x ^ n / (n.factorial : ℝ)
  | 0, x, hx => by
      rw [halfLineConvPow_zero, Set.indicator_of_mem hx.1, pow_one, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]; exact hfM x hx
  | n + 1, x, hx => by
      have hM₀ : 0 ≤ M := (hf₀ 0 le_rfl).trans (hfM 0 ⟨le_rfl, hx.1.trans hx.2⟩); have hdom :
          ∀ y ∈ Set.Icc 0 x, halfLineConvPow f n y * f (x - y) ≤
            (M ^ (n + 2) / (n.factorial : ℝ)) * y ^ n := fun y hy ↦ by
        have hy₀ : 0 ≤ y := hy.1
        exact (mul_le_mul (halfLineConvPow_le_pow_mul_pow_div_factorial hf hf₀ hfM n
          ⟨hy.1, hy.2.trans hx.2⟩)
          (hfM (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩)
          (hf₀ (x - y) (sub_nonneg.mpr hy.2)) (by positivity)).trans_eq (by ring)
      have hint₁ := integrableOn_Icc_of_nonneg_le _
        ((measurable_halfLineConvPow hf n).mul (hf.comp (measurable_const.sub measurable_id)))
        (fun y hy ↦ mul_nonneg (halfLineConvPow_nonneg hf₀ n y)
          (hf₀ (x - y) (sub_nonneg.mpr hy.2))) fun y hy ↦
            (hdom y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 n)
              (by positivity))
      rw [halfLineConvPow_succ, halfLineConv_apply]
      exact (setIntegral_mono_on hint₁ (Continuous.integrableOn_Icc (by fun_prop))
        measurableSet_Icc hdom).trans_eq
        (setIntegral_Icc_const_div_factorial_mul_pow (M ^ (n + 2)) hx.1 n)

private lemma halfLineConvPow_le_on_Icc {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x ≥ 0, 0 ≤ f x)
    {x M : ℝ} (hM : ∀ y ∈ Set.Icc 0 x, f y ≤ M) (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 x) :
    halfLineConvPow f n y ≤ M ^ (n + 1) * x ^ n / (n.factorial : ℝ) := by
  have hM₀ : 0 ≤ M := (hf₀ 0 le_rfl).trans (hM 0 ⟨le_rfl, hy.1.trans hy.2⟩)
  exact (halfLineConvPow_le_pow_mul_pow_div_factorial hf hf₀ hM n hy).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 n)
      (by positivity)) (Nat.cast_nonneg _))

private lemma integrableOn_halfLineConvPow_Icc {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) {x M : ℝ} (hM : ∀ y ∈ Set.Icc 0 x, f y ≤ M) (n : ℕ) :
    IntegrableOn (halfLineConvPow f n) (Set.Icc 0 x) :=
  integrableOn_Icc_of_nonneg_le _ (measurable_halfLineConvPow hf n)
    (fun y _ ↦ halfLineConvPow_nonneg hf₀ n y) fun _ hy ↦ halfLineConvPow_le_on_Icc hf hf₀ hM n hy

private lemma integrableOn_mul_halfLineConvPow_sub {g f : ℝ → ℝ} (hg : Measurable g)
    (hf : Measurable f) (hg₀ : ∀ x ≥ 0, 0 ≤ g x) (hf₀ : ∀ x ≥ 0, 0 ≤ f x) {x Mg Mf : ℝ}
    (hMg : ∀ y ∈ Set.Icc 0 x, g y ≤ Mg) (hMf : ∀ y ∈ Set.Icc 0 x, f y ≤ Mf) (n : ℕ) :
    IntegrableOn (fun y ↦ g y * halfLineConvPow f n (x - y)) (Set.Icc 0 x) :=
  integrableOn_mul_sub_of_nonneg_le hg (measurable_halfLineConvPow hf n) hg₀
    (fun y _ ↦ halfLineConvPow_nonneg hf₀ n y) hMg fun _ hy ↦
      halfLineConvPow_le_on_Icc hf hf₀ hMf n hy

private lemma integrableOn_halfLineConvPow_mul_sub {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf₀ : ∀ x ≥ 0, 0 ≤ f x) (hg₀ : ∀ x ≥ 0, 0 ≤ g x) {x Mf Mg : ℝ}
    (hMf : ∀ y ∈ Set.Icc 0 x, f y ≤ Mf) (hMg : ∀ y ∈ Set.Icc 0 x, g y ≤ Mg) (n : ℕ) :
    IntegrableOn (fun y ↦ halfLineConvPow f n y * g (x - y)) (Set.Icc 0 x) :=
  integrableOn_mul_sub_of_nonneg_le (measurable_halfLineConvPow hf n) hg
    (fun y _ ↦ halfLineConvPow_nonneg hf₀ n y) hg₀
    (fun _ hy ↦ halfLineConvPow_le_on_Icc hf hf₀ hMf n hy) hMg

/-- Extended-real bridge equating `ENNReal.ofReal (halfLineConvPow f n x)` with
`halfLineConvPowENN` for locally bounded nonnegative measurable functions on $[0, \infty)$. -/
theorem ofReal_halfLineConvPow_eq {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x ≥ 0, 0 ≤ f x)
    (hfb : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, f x ≤ M) :
    ∀ (n : ℕ) (x : ℝ), ENNReal.ofReal (halfLineConvPow f n x) =
      halfLineConvPowENN (fun y ↦ ENNReal.ofReal (f y)) n x
  | 0, x => by by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx]
  | n + 1, x => by
      by_cases hx : 0 ≤ x
      · obtain ⟨M, hM⟩ := hfb x hx; rw [halfLineConvPow_succ, halfLineConvPowENN_succ,
          ofReal_halfLineConv_eq (fun y _ ↦ halfLineConvPow_nonneg hf₀ n y) hf₀
            (integrableOn_halfLineConvPow_mul_sub hf hf hf₀ hf₀ hM hM n),
          halfLineConvENN_apply, halfLineConvENN_apply]
        exact setLIntegral_congr_fun measurableSet_Icc fun y _ ↦ by
          rw [ofReal_halfLineConvPow_eq hf hf₀ hfb n y]
      · have hlt : x < 0 := not_le.mp hx; rw [halfLineConvPow_eq_zero_of_neg (n + 1) hlt,
          ENNReal.ofReal_zero, halfLineConvPowENN_eq_zero_of_neg (n + 1) hlt]

private lemma halfLineConvPowENN_mono {Φ Ψ : ℝ → ℝ≥0∞} (h : ∀ x ≥ 0, Φ x ≤ Ψ x) :
    ∀ (n : ℕ) (x : ℝ), halfLineConvPowENN Φ n x ≤ halfLineConvPowENN Ψ n x
  | 0, x => by by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx, h]
  | n + 1, x => by
      rw [halfLineConvPowENN_succ, halfLineConvPowENN_succ, halfLineConvENN_apply,
        halfLineConvENN_apply]
      exact setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun y hy ↦
        mul_le_mul' (halfLineConvPowENN_mono h n y) (h (x - y) (sub_nonneg.mpr hy.2)))

/-- Monotonicity of `halfLineConvPow` for locally bounded nonnegative measurable kernels. -/
theorem halfLineConvPow_mono {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) (hfg : ∀ x ≥ 0, f x ≤ g x)
    (hgb : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, g x ≤ M) (n : ℕ) (x : ℝ) :
    halfLineConvPow f n x ≤ halfLineConvPow g n x := by
  have hg₀ : ∀ y ≥ 0, 0 ≤ g y := fun y hy ↦ (hf₀ y hy).trans (hfg y hy)
  have hfb : ∀ T ≥ 0, ∃ M, ∀ y ∈ Set.Icc 0 T, f y ≤ M := fun T hT ↦
    let ⟨M, hM⟩ := hgb T hT; ⟨M, fun y hy ↦ (hfg y hy.1).trans (hM y hy)⟩
  apply (ENNReal.ofReal_le_ofReal_iff (halfLineConvPow_nonneg hg₀ n x)).mp
  rw [ofReal_halfLineConvPow_eq hf hf₀ hfb n x, ofReal_halfLineConvPow_eq hg hg₀ hgb n x]
  exact halfLineConvPowENN_mono (fun y hy ↦ ENNReal.ofReal_le_ofReal (hfg y hy)) n x

/-- Pointwise summability of `halfLineConvPow f · x` without global $L^1([0, \infty))$ bounds. -/
theorem summable_halfLineConvPow {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x ≥ 0, 0 ≤ f x)
    (hfb : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, f x ≤ M) (x : ℝ) :
    Summable fun n ↦ halfLineConvPow f n x := by
  by_cases hx : 0 ≤ x
  · obtain ⟨M, hM⟩ := hfb x hx
    refine Summable.of_nonneg_of_le (fun n ↦ halfLineConvPow_nonneg hf₀ n x)
      (fun n ↦ (halfLineConvPow_le_pow_mul_pow_div_factorial hf hf₀ hM n ⟨hx, le_rfl⟩).trans_eq
        (by rw [pow_succ', mul_pow]; ring)) ((Real.summable_pow_div_factorial (M * x)).mul_left M)
  · exact summable_zero.congr fun n ↦ (halfLineConvPow_eq_zero_of_neg n (not_le.mp hx)).symm

/-- Pointwise convergence of $\sum_{n = 0}^\infty f^{*(n + 1)}(x)$ to `halfLineResolvent f x` for
any locally bounded nonnegative measurable function $f$. -/
theorem hasSum_halfLineConvPow_halfLineResolvent {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) (hfb : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, f x ≤ M) (x : ℝ) :
    HasSum (fun n ↦ halfLineConvPow f n x) (halfLineResolvent f x) := by
  have hsum := summable_halfLineConvPow hf hf₀ hfb x; have heq :
      halfLineResolvent f x = ∑' n : ℕ, halfLineConvPow f n x := by
    rw [halfLineResolvent_apply]; simp_rw [← ofReal_halfLineConvPow_eq hf hf₀ hfb _ x]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ halfLineConvPow_nonneg hf₀ n x) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ halfLineConvPow_nonneg hf₀ n x)]
  exact heq ▸ hsum.hasSum

private lemma ofReal_halfLineResolvent_eq {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) (hfb : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, f x ≤ M) (y : ℝ) :
    ENNReal.ofReal (halfLineResolvent f y) =
      ∑' n : ℕ, halfLineConvPowENN (fun z ↦ ENNReal.ofReal (f z)) n y := by
  have hs := hasSum_halfLineConvPow_halfLineResolvent hf hf₀ hfb y; rw [← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ halfLineConvPow_nonneg hf₀ n y) hs.summable]
  exact tsum_congr fun n ↦ ofReal_halfLineConvPow_eq hf hf₀ hfb n y

private lemma halfLineResolvent_le_mul_exp {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) {T M : ℝ} (hfb : ∀ R ≥ 0, ∃ B, ∀ x ∈ Set.Icc 0 R, f x ≤ B)
    (hfM : ∀ y ∈ Set.Icc 0 T, f y ≤ M) {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    halfLineResolvent f x ≤ M * Real.exp (M * x) := by
  have h2 : HasSum (fun n : ℕ ↦ M * ((M * x) ^ n / (n.factorial : ℝ))) (M * Real.exp (M * x)) := by
    rw [← tsum_pow_div_factorial_eq_exp]
    exact (Real.summable_pow_div_factorial (M * x)).hasSum.mul_left M
  exact hasSum_le (fun n ↦ (halfLineConvPow_le_pow_mul_pow_div_factorial hf hf₀ hfM n hx).trans_eq
    (by rw [pow_succ', mul_pow]; ring)) (hasSum_halfLineConvPow_halfLineResolvent hf hf₀ hfb x) h2

/-! ### 2. Causal Half-Line Renewal Equation and Neumann Renewal Series -/

/-- Predicate stating that $u$ solves $u(x) = g(x) + (u * f)(x)$ at every $x \ge 0$. -/
def IsHalfLineRenewalSolution (g f u : ℝ → ℝ) : Prop := ∀ x ≥ 0, u x = g x + halfLineConv u f x

/-- Definitional unfolding of `MeasureTheory.IsHalfLineRenewalSolution`. -/
theorem isHalfLineRenewalSolution_def (g f u : ℝ → ℝ) :
    IsHalfLineRenewalSolution g f u = (∀ x ≥ 0, u x = g x + halfLineConv u f x) := by rfl

theorem isHalfLineRenewalSolution_iff {g f u : ℝ → ℝ} :
    IsHalfLineRenewalSolution g f u ↔ ∀ x ≥ 0, u x = g x + halfLineConv u f x := Iff.rfl

/-- For $g = f$, `IsHalfLineRenewalSolution` coincides with `IsHalfLineVolterraResolvent`. -/
theorem isHalfLineRenewalSolution_self_iff_resolvent (f u : ℝ → ℝ) :
    IsHalfLineRenewalSolution f f u ↔ IsHalfLineVolterraResolvent f u := by
  rw [isHalfLineRenewalSolution_iff, isHalfLineVolterraResolvent_iff]

/-- Half-line Neumann renewal series $u_{g, f}(x) = \mathbf{1}_{[0, \infty)}(x)\,g(x) +
(g * \psi_f)(x)$ built from `halfLineResolvent f`. -/
def halfLineRenewalSeries (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Set.Ici (0 : ℝ)).indicator g x + halfLineConv g (halfLineResolvent f) x

/-- Definitional unfolding of `MeasureTheory.halfLineRenewalSeries`. -/
theorem halfLineRenewalSeries_def (g f : ℝ → ℝ) : halfLineRenewalSeries g f =
    fun x ↦ (Set.Ici (0 : ℝ)).indicator g x + halfLineConv g (halfLineResolvent f) x := by rfl

@[simp, grind =] theorem halfLineRenewalSeries_apply (g f : ℝ → ℝ) (x : ℝ) :
    halfLineRenewalSeries g f x =
      (Set.Ici (0 : ℝ)).indicator g x + halfLineConv g (halfLineResolvent f) x := by rfl

/-- Evaluation of `halfLineRenewalSeries` on $[0, \infty)$. -/
theorem halfLineRenewalSeries_eq_of_nonneg (g f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineRenewalSeries g f x = g x + halfLineConv g (halfLineResolvent f) x := by
  rw [halfLineRenewalSeries_apply, Set.indicator_of_mem hx]

/-- `halfLineRenewalSeries` is pointwise nonnegative when $g \ge 0$ on $[0, \infty)$. -/
theorem halfLineRenewalSeries_nonneg {g : ℝ → ℝ} (hg : ∀ x ≥ 0, 0 ≤ g x) (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ halfLineRenewalSeries g f x := by
  rw [halfLineRenewalSeries_apply]
  refine add_nonneg ?_ (halfLineConv_nonneg hg (fun y _ ↦ halfLineResolvent_nonneg f y) x)
  by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx, hg]

/-- `halfLineRenewalSeries` vanishes identically on $(-\infty, 0)$. -/
theorem halfLineRenewalSeries_eq_zero_of_neg (g f : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    halfLineRenewalSeries g f x = 0 := by
  rw [halfLineRenewalSeries_apply, Set.indicator_of_notMem (not_le.mpr hx),
    halfLineConv_eq_zero_of_nonpos hx.le, add_zero]

/-- `halfLineRenewalSeries` preserves measurability. -/
theorem measurable_halfLineRenewalSeries {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f) :
    Measurable (halfLineRenewalSeries g f) :=
  (hg.indicator measurableSet_Ici).add
    (measurable_halfLineConv hg (measurable_halfLineResolvent hf))

/-! ### 3. Locally Bounded Renewal Solvability, Uniqueness, and Monotone Comparison -/

section LocallyBounded
variable {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
  (hg₀ : ∀ x ≥ 0, 0 ≤ g x) (hf₀ : ∀ x ≥ 0, 0 ≤ f x)
  (hgb : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, g x ≤ M)
  (hfb : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, f x ≤ M)
include hg hf hg₀ hf₀ hgb hfb

omit hgb in
private lemma integrableOn_and_le_halfLineConv_resolvent {T Mg Mf : ℝ}
    (hMg : ∀ y ∈ Set.Icc 0 T, g y ≤ Mg) (hMf : ∀ y ∈ Set.Icc 0 T, f y ≤ Mf)
    {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    IntegrableOn (fun y ↦ g y * halfLineResolvent f (x - y)) (Set.Icc 0 x) ∧
      halfLineConv g (halfLineResolvent f) x ≤ T * Mg * (Mf * Real.exp (Mf * T)) := by
  have hMg₀ : 0 ≤ Mg := (hg₀ 0 le_rfl).trans (hMg 0 ⟨le_rfl, hx.1.trans hx.2⟩)
  have hMf₀ : 0 ≤ Mf := (hf₀ 0 le_rfl).trans (hMf 0 ⟨le_rfl, hx.1.trans hx.2⟩)
  have hres : ∀ z ∈ Set.Icc 0 x, halfLineResolvent f z ≤ Mf * Real.exp (Mf * T) := fun z hz ↦
    (halfLineResolvent_le_mul_exp hf hf₀ hfb hMf ⟨hz.1, hz.2.trans hx.2⟩).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hz.2.trans hx.2) hMf₀)) hMf₀)
  have hint := integrableOn_mul_sub_of_nonneg_le hg (measurable_halfLineResolvent hf) hg₀
    (fun z _ ↦ halfLineResolvent_nonneg f z) (fun y hy ↦ hMg y ⟨hy.1, hy.2.trans hx.2⟩) hres
  refine ⟨hint, ?_⟩; rw [halfLineConv_apply]; refine (setIntegral_mono_on hint
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun y hy ↦ mul_le_mul
      (hMg y ⟨hy.1, hy.2.trans hx.2⟩) (hres (x - y) ⟨sub_nonneg.mpr hy.2, sub_le_self x hy.1⟩)
      (halfLineResolvent_nonneg f (x - y)) hMg₀).trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hx.1]; have hpos : 0 ≤ Mg * (Mf * Real.exp (Mf * T)) := by positivity
  linarith [mul_le_mul_of_nonneg_right hx.2 hpos]

private lemma ofReal_halfLineConv_halfLineResolvent_eq {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (halfLineConv g (halfLineResolvent f) x) =
      halfLineConvENN (fun y ↦ ENNReal.ofReal (g y))
        (fun y ↦ ∑' n : ℕ, halfLineConvPowENN (fun z ↦ ENNReal.ofReal (f z)) n y) x := by
  obtain ⟨Mg, hMg⟩ := hgb x hx; obtain ⟨Mf, hMf⟩ := hfb x hx
  rw [ofReal_halfLineConv_eq hg₀ (fun y _ ↦ halfLineResolvent_nonneg f y)
    (integrableOn_and_le_halfLineConv_resolvent hg hf hg₀ hf₀ hfb hMg hMf ⟨hx, le_rfl⟩).1,
    halfLineConvENN_apply, halfLineConvENN_apply]
  exact setLIntegral_congr_fun measurableSet_Icc fun y _ ↦ by
    rw [ofReal_halfLineResolvent_eq hf hf₀ hfb (x - y)]

/-- Termwise convolution expansion $\sum_{n = 0}^\infty (g * f^{*(n + 1)})(x) = (g * \psi_f)(x)$
for locally bounded nonnegative measurable functions $g, f$ on $[0, \infty)$. -/
theorem hasSum_halfLineConv_halfLineConvPow {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n ↦ halfLineConv g (halfLineConvPow f n) x)
      (halfLineConv g (halfLineResolvent f) x) := by
  obtain ⟨Mg, hMg⟩ := hgb x hx; obtain ⟨Mf, hMf⟩ := hfb x hx
  have hMg₀ : 0 ≤ Mg := (hg₀ 0 le_rfl).trans (hMg 0 ⟨le_rfl, hx⟩)
  have hnn : ∀ n : ℕ, 0 ≤ halfLineConv g (halfLineConvPow f n) x :=
    fun n ↦ halfLineConv_nonneg hg₀ (fun y _ ↦ halfLineConvPow_nonneg hf₀ n y) x
  have hsum : Summable fun n ↦ halfLineConv g (halfLineConvPow f n) x := by
    refine Summable.of_nonneg_of_le hnn (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Mf * x)).mul_left (Mg * Mf * x)); rw [halfLineConv_apply]
    refine (setIntegral_mono_on (integrableOn_mul_halfLineConvPow_sub hg hf hg₀ hf₀ hMg hMf n)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun y hy ↦
        mul_le_mul (hMg y hy)
          (halfLineConvPow_le_on_Icc hf hf₀ hMf n ⟨sub_nonneg.mpr hy.2, sub_le_self x hy.1⟩)
          (halfLineConvPow_nonneg hf₀ n (x - y)) hMg₀).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hx, pow_succ', mul_pow]; ring
  have heq : halfLineConv g (halfLineResolvent f) x =
      ∑' n : ℕ, halfLineConv g (halfLineConvPow f n) x := by
    apply (ENNReal.ofReal_eq_ofReal_iff
      (halfLineConv_nonneg hg₀ (fun y _ ↦ halfLineResolvent_nonneg f y) x) (tsum_nonneg hnn)).mp
    rw [ofReal_halfLineConv_halfLineResolvent_eq hg hf hg₀ hf₀ hgb hfb hx,
      ENNReal.ofReal_tsum_of_nonneg hnn hsum, halfLineConvENN_apply,
      setLIntegral_congr_fun measurableSet_Icc fun y _ ↦ ENNReal.tsum_mul_left.symm,
      lintegral_tsum (f := fun i y ↦
        ENNReal.ofReal (g y) * halfLineConvPowENN (fun z ↦ ENNReal.ofReal (f z)) i (x - y))
        fun n ↦ ((ENNReal.measurable_ofReal.comp hg).mul
          ((measurable_halfLineConvPowENN (ENNReal.measurable_ofReal.comp hf) n).comp
            (measurable_const.sub measurable_id))).aemeasurable]
    refine tsum_congr fun n ↦ ?_; rw [ofReal_halfLineConv_eq hg₀
      (fun y _ ↦ halfLineConvPow_nonneg hf₀ n y)
      (integrableOn_mul_halfLineConvPow_sub hg hf hg₀ hf₀ hMg hMf n), halfLineConvENN_apply]
    exact setLIntegral_congr_fun measurableSet_Icc fun y _ ↦ by
      rw [ofReal_halfLineConvPow_eq hf hf₀ hfb n (x - y)]
  exact heq ▸ hsum.hasSum

/-- Series representation $u_{g, f}(x) = g(x) + \sum_{n = 0}^\infty (g * f^{*(n + 1)})(x)$ for
$x \ge 0$. -/
theorem halfLineRenewalSeries_eq_add_tsum {x : ℝ} (hx : 0 ≤ x) :
    halfLineRenewalSeries g f x = g x + ∑' n : ℕ, halfLineConv g (halfLineConvPow f n) x := by
  rw [halfLineRenewalSeries_eq_of_nonneg g f hx,
    (hasSum_halfLineConv_halfLineConvPow hg hf hg₀ hf₀ hgb hfb hx).tsum_eq]

/-- For locally bounded nonnegative measurable $g, f$ on $[0, \infty)$, `halfLineRenewalSeries g f`
solves the causal renewal equation $u(x) = g(x) + (u * f)(x)$ at every $x \ge 0$. -/
theorem isHalfLineRenewalSolution_halfLineRenewalSeries :
    IsHalfLineRenewalSolution g f (halfLineRenewalSeries g f) := by
  intro x hx; obtain ⟨Mg, hMg⟩ := hgb x hx; obtain ⟨Mf, hMf⟩ := hfb x hx
  let G : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
  let F : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f y)
  let R : ℝ → ℝ≥0∞ := fun y ↦ ∑' n : ℕ, halfLineConvPowENN F n y
  have hG : Measurable G := by fun_prop
  have hF : Measurable F := by fun_prop
  have hR : Measurable R := Measurable.tsum fun n ↦ measurable_halfLineConvPowENN hF n
  have hR_eq : ∀ z ≥ 0, R z = F z + halfLineConvENN R F z := fun z hz ↦ by
    dsimp only [R]; rw [tsum_eq_zero_add' CompleteLattice.summable, halfLineConvPowENN_zero,
      Set.indicator_of_mem hz]; congr 1; simp_rw [halfLineConvPowENN_succ, halfLineConvENN_apply]
    rw [← lintegral_tsum (f := fun n y ↦ halfLineConvPowENN F n y * F (z - y)) fun n ↦
      ((measurable_halfLineConvPowENN hF n).mul
        (hF.comp (measurable_const.sub measurable_id))).aemeasurable]
    exact setLIntegral_congr_fun measurableSet_Icc fun _ _ ↦ ENNReal.tsum_mul_right
  have hconv_enn : halfLineConvENN G R x =
      halfLineConvENN G F x + halfLineConvENN (halfLineConvENN G R) F x := by
    rw [halfLineConvENN_assoc hG hR hF x, halfLineConvENN_apply, halfLineConvENN_apply,
      halfLineConvENN_apply, ← lintegral_add_left (f := fun y ↦ G y * F (x - y)) (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [hR_eq (x - y) (sub_nonneg.mpr hy.2), mul_add]
  have hgr_nn : ∀ y ≥ 0, 0 ≤ halfLineConv g (halfLineResolvent f) y :=
    fun y _ ↦ halfLineConv_nonneg hg₀ (fun _ _ ↦ halfLineResolvent_nonneg f _) y
  have hgf_int := integrableOn_mul_sub_of_nonneg_le hg hf hg₀ hf₀ hMg hMf
  have hgrf_int := integrableOn_mul_sub_of_nonneg_le
    (measurable_halfLineConv hg (measurable_halfLineResolvent hf)) hf hgr_nn hf₀
    (fun y hy ↦ (integrableOn_and_le_halfLineConv_resolvent hg hf hg₀ hf₀ hfb hMg hMf hy).2) hMf
  have hkey : halfLineConv g (halfLineResolvent f) x =
      halfLineConv g f x + halfLineConv (halfLineConv g (halfLineResolvent f)) f x := by
    apply (ENNReal.ofReal_eq_ofReal_iff (hgr_nn x hx)
      (add_nonneg (halfLineConv_nonneg hg₀ hf₀ x) (halfLineConv_nonneg hgr_nn hf₀ x))).mp
    rw [ofReal_halfLineConv_halfLineResolvent_eq hg hf hg₀ hf₀ hgb hfb hx, hconv_enn,
      ENNReal.ofReal_add (halfLineConv_nonneg hg₀ hf₀ x) (halfLineConv_nonneg hgr_nn hf₀ x),
      ofReal_halfLineConv_eq hg₀ hf₀ hgf_int, ofReal_halfLineConv_eq hgr_nn hf₀ hgrf_int]
    congr 1; rw [halfLineConvENN_apply, halfLineConvENN_apply]
    exact setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [ofReal_halfLineConv_halfLineResolvent_eq hg hf hg₀ hf₀ hgb hfb hy.1]
  rw [halfLineRenewalSeries_eq_of_nonneg g f hx, hkey, ← halfLineConv_add_left hgf_int hgrf_int]
  congr 1; exact (halfLineConv_congr (fun y hy ↦ halfLineRenewalSeries_eq_of_nonneg g f hy)
    (fun _ _ ↦ rfl) x).symm

/-- Uniqueness of locally bounded measurable solutions of $u = g + u * f$ on $[0, \infty)$. -/
theorem IsHalfLineRenewalSolution.eq_halfLineRenewalSeries {u : ℝ → ℝ}
    (hu_sol : IsHalfLineRenewalSolution g f u) (hu : Measurable u)
    (hub : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, |u x| ≤ M) :
    ∀ x ≥ 0, u x = halfLineRenewalSeries g f x := by
  let u₀ := halfLineRenewalSeries g f
  have hu₀_sol : ∀ x ≥ 0, u₀ x = g x + halfLineConv u₀ f x :=
    isHalfLineRenewalSolution_halfLineRenewalSeries hg hf hg₀ hf₀ hgb hfb
  have hu₀_m : Measurable u₀ := measurable_halfLineRenewalSeries hg hf
  intro T hT; obtain ⟨Mu, hMu⟩ := hub T hT
  obtain ⟨Mg, hMg⟩ := hgb T hT; obtain ⟨Mf, hMf⟩ := hfb T hT
  have hMf₀ : 0 ≤ Mf := (hf₀ 0 le_rfl).trans (hMf 0 ⟨le_rfl, hT⟩)
  set Mu₀ : ℝ := Mg + T * Mg * (Mf * Real.exp (Mf * T))
  have hMu₀ : ∀ x ∈ Set.Icc 0 T, |u₀ x| ≤ Mu₀ := fun x hx ↦ by
    rw [abs_of_nonneg (halfLineRenewalSeries_nonneg hg₀ f x)]
    linarith [(integrableOn_and_le_halfLineConv_resolvent hg hf hg₀ hf₀ hfb hMg hMf hx).2,
      halfLineRenewalSeries_eq_of_nonneg g f hx.1, hMg x hx]
  let w : ℝ → ℝ := fun y ↦ |u y - u₀ y|; set Mw : ℝ := Mu + Mu₀
  have hw_m : Measurable w := continuous_abs.measurable.comp (hu.sub hu₀_m)
  have hMw : ∀ y ∈ Set.Icc 0 T, w y ≤ Mw :=
    fun y hy ↦ (abs_sub _ _).trans (add_le_add (hMu y hy) (hMu₀ y hy))
  have hMw₀ : 0 ≤ Mw := (abs_nonneg _).trans (hMw 0 ⟨le_rfl, hT⟩)
  have hw_step : ∀ x ∈ Set.Icc 0 T, w x ≤ halfLineConv w f x := fun x hx ↦ by
    have hdiff : u x - u₀ x = ∫ y in Set.Icc 0 x, (u y - u₀ y) * f (x - y) := by
      rw [hu_sol x hx.1, hu₀_sol x hx.1, add_sub_add_left_eq_sub, halfLineConv_apply,
        halfLineConv_apply, ← integral_sub (integrableOn_abs_le_mul_sub hu hf hf₀ hx hMu hMf)
          (integrableOn_abs_le_mul_sub hu₀_m hf hf₀ hx hMu₀ hMf)]
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
    refine (congrArg abs hdiff ▸ abs_integral_le_integral_abs).trans_eq ?_; rw [halfLineConv_apply]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [abs_mul, abs_of_nonneg (hf₀ (x - y) (sub_nonneg.mpr hy.2))]
  have hw_iter : ∀ n : ℕ, ∀ x ∈ Set.Icc 0 T, w x ≤ Mw * ((Mf * x) ^ n / (n.factorial : ℝ)) := by
    intro n; induction n with
    | zero => intro x hx; simpa using hMw x hx
    | succ n ih =>
        intro x hx; refine (hw_step x hx).trans ?_; rw [halfLineConv_apply]
        refine (setIntegral_mono_on
          (integrableOn_mul_sub_of_nonneg_le hw_m hf (fun _ _ ↦ abs_nonneg _) hf₀
            (fun y hy ↦ hMw y ⟨hy.1, hy.2.trans hx.2⟩) (fun y hy ↦ hMf y ⟨hy.1, hy.2.trans hx.2⟩))
          (Continuous.integrableOn_Icc (f := fun y ↦ ((Mw * Mf ^ (n + 1)) / (n.factorial : ℝ)) *
            y ^ n) (by fun_prop)) measurableSet_Icc fun y hy ↦ ?_).trans_eq
          ((setIntegral_Icc_const_div_factorial_mul_pow (Mw * Mf ^ (n + 1)) hx.1 n).trans
            (by rw [mul_pow]; ring))
        have hy₀ : 0 ≤ y := hy.1; exact (mul_le_mul (ih y ⟨hy.1, hy.2.trans hx.2⟩)
          (hMf (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩)
          (hf₀ (x - y) (sub_nonneg.mpr hy.2)) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have htend : Tendsto (fun n : ℕ ↦ Mw * ((Mf * T) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.summable_pow_div_factorial (Mf * T)).tendsto_atTop_zero.const_mul Mw
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto htend (Eventually.of_forall fun n ↦ hw_iter n T ⟨hT, le_rfl⟩)) (abs_nonneg _)))
end LocallyBounded

/-- Monotone comparison with `halfLineResolvent` when $0 \le g, f \le \varphi$ on $[0, \infty)$. -/
theorem halfLineRenewalSeries_le_halfLineResolvent {g f φ : ℝ → ℝ}
    (hg : Measurable g) (hf : Measurable f) (hφ : Measurable φ)
    (hg₀ : ∀ x ≥ 0, 0 ≤ g x) (hf₀ : ∀ x ≥ 0, 0 ≤ f x)
    (hgφ : ∀ x ≥ 0, g x ≤ φ x) (hfφ : ∀ x ≥ 0, f x ≤ φ x)
    (hφb : ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, φ x ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    halfLineRenewalSeries g f x ≤ halfLineResolvent φ x := by
  have hφ₀ : ∀ y ≥ 0, 0 ≤ φ y := fun y hy ↦ (hg₀ y hy).trans (hgφ y hy)
  have hgb : ∀ T ≥ 0, ∃ M, ∀ y ∈ Set.Icc 0 T, g y ≤ M := fun T hT ↦
    let ⟨M, hM⟩ := hφb T hT; ⟨M, fun y hy ↦ (hgφ y hy.1).trans (hM y hy)⟩
  have hfb : ∀ T ≥ 0, ∃ M, ∀ y ∈ Set.Icc 0 T, f y ≤ M := fun T hT ↦
    let ⟨M, hM⟩ := hφb T hT; ⟨M, fun y hy ↦ (hfφ y hy.1).trans (hM y hy)⟩
  obtain ⟨M, hM⟩ := hφb x hx
  have hMg : ∀ y ∈ Set.Icc 0 x, g y ≤ M := fun y hy ↦ (hgφ y hy.1).trans (hM y hy)
  have hMf : ∀ y ∈ Set.Icc 0 x, f y ≤ M := fun y hy ↦ (hfφ y hy.1).trans (hM y hy)
  have hshift : HasSum (fun n ↦ halfLineConvPow φ (n + 1) x) (halfLineResolvent φ x - φ x) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_halfLineConvPow_halfLineResolvent hφ hφ₀ hφb x)
    rwa [Finset.sum_range_one, halfLineConvPow_zero, Set.indicator_of_mem hx] at h
  have hterm : ∀ n : ℕ, halfLineConv g (halfLineConvPow f n) x ≤
      halfLineConvPow φ (n + 1) x := fun n ↦ by
    rw [halfLineConvPow_succ, ← halfLineConv_comm φ, halfLineConv_apply, halfLineConv_apply]
    exact setIntegral_mono_on (integrableOn_mul_halfLineConvPow_sub hg hf hg₀ hf₀ hMg hMf n)
      (integrableOn_mul_halfLineConvPow_sub hφ hφ hφ₀ hφ₀ hM hM n) measurableSet_Icc fun y hy ↦
        mul_le_mul (hgφ y hy.1) (halfLineConvPow_mono hf hφ hf₀ hfφ hφb n (x - y))
          (halfLineConvPow_nonneg hf₀ n (x - y)) (hφ₀ y hy.1)
  rw [halfLineRenewalSeries_eq_of_nonneg g f hx]
  linarith [hgφ x hx,
    hasSum_le hterm (hasSum_halfLineConv_halfLineConvPow hg hf hg₀ hf₀ hgb hfb hx) hshift]

/-! ### 4. Exponential Tilting of Convolution, Iterated Powers, and Resolvent -/

/-- Exponential tilting $y \mapsto e^{c y}$ commutes with `halfLineConv`. -/
theorem halfLineConv_exp_mul (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv (fun y ↦ Real.exp (c * y) * f y) (fun y ↦ Real.exp (c * y) * g y) x =
      Real.exp (c * x) * halfLineConv f g x := by
  rw [halfLineConv_apply, halfLineConv_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  have hexp : Real.exp (c * y) * Real.exp (c * (x - y)) = Real.exp (c * x) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination f y * g (x - y) * hexp

/-- Exponential tilting $y \mapsto e^{c y}$ commutes with `halfLineConvPow`. -/
theorem halfLineConvPow_exp_mul (c : ℝ) (f : ℝ → ℝ) :
    ∀ (n : ℕ) (x : ℝ), halfLineConvPow (fun y ↦ Real.exp (c * y) * f y) n x =
      Real.exp (c * x) * halfLineConvPow f n x
  | 0, x => by by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx]
  | n + 1, x => by rw [halfLineConvPow_succ, halfLineConvPow_succ,
      halfLineConv_congr (fun y _ ↦ halfLineConvPow_exp_mul c f n y) (fun _ _ ↦ rfl),
      halfLineConv_exp_mul]

private lemma halfLineConvPowENN_exp_mul (c : ℝ) (f : ℝ → ℝ) : ∀ (n : ℕ) (x : ℝ),
    halfLineConvPowENN (fun y ↦ ENNReal.ofReal (Real.exp (c * y) * f y)) n x =
      ENNReal.ofReal (Real.exp (c * x)) * halfLineConvPowENN (fun y ↦ ENNReal.ofReal (f y)) n x
  | 0, x => by
      rw [halfLineConvPowENN_zero, halfLineConvPowENN_zero]; by_cases hx : x ∈ Set.Ici (0 : ℝ)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  | n + 1, x => by
      rw [halfLineConvPowENN_succ, halfLineConvPowENN_succ, halfLineConvENN_apply,
        halfLineConvENN_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      rw [halfLineConvPowENN_exp_mul c f n y, ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hexp : ENNReal.ofReal (Real.exp (c * y)) * ENNReal.ofReal (Real.exp (c * (x - y))) =
          ENNReal.ofReal (Real.exp (c * x)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      rw [← hexp]; ring

/-- Exponential tilting $y \mapsto e^{c y}$ commutes unconditionally with `halfLineResolvent`. -/
theorem halfLineResolvent_exp_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    halfLineResolvent (fun y ↦ Real.exp (c * y) * f y) x =
      Real.exp (c * x) * halfLineResolvent f x := by
  rw [halfLineResolvent_apply, halfLineResolvent_apply]
  simp_rw [halfLineConvPowENN_exp_mul c f _ x]
  rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-! ### 5. Antitone Factorial and Exponential Renewal Lower Bounds -/

private lemma bdd_of_antitoneOn_Ici {f : ℝ → ℝ} (hfa : AntitoneOn f (Set.Ici 0)) :
    ∀ T ≥ 0, ∃ M, ∀ x ∈ Set.Icc 0 T, f x ≤ M :=
  fun _ _ ↦ ⟨f 0, fun _ hx ↦ hfa (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.1 hx.1⟩

private lemma pow_mul_pow_div_factorial_le_halfLineConvPow {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) (hfa : AntitoneOn f (Set.Ici 0)) : ∀ (n : ℕ) {y : ℝ}, 0 ≤ y →
      f y ^ (n + 1) * y ^ n / (n.factorial : ℝ) ≤ halfLineConvPow f n y
  | 0, y, hy => by rw [halfLineConvPow_zero, Set.indicator_of_mem hy, pow_one, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
  | n + 1, y, hy => by
      have hM : ∀ z ∈ Set.Icc 0 y, f z ≤ f 0 :=
        fun _ hz ↦ hfa (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hz.1 hz.1
      rw [halfLineConvPow_succ, halfLineConv_apply,
        ← setIntegral_Icc_const_div_factorial_mul_pow (f y ^ (n + 2)) hy n]
      refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
        (integrableOn_halfLineConvPow_mul_sub hf hf hf₀ hf₀ hM hM n) measurableSet_Icc fun z hz ↦ ?_
      have h1 : f y ^ (n + 1) * z ^ n / (n.factorial : ℝ) ≤ halfLineConvPow f n z :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf₀ y hy)
          (hfa hz.1 hy hz.2) (n + 1)) (pow_nonneg hz.1 n)) (Nat.cast_nonneg _)).trans
          (pow_mul_pow_div_factorial_le_halfLineConvPow hf hf₀ hfa n hz.1)
      exact le_of_eq_of_le (by ring) (mul_le_mul h1
        (hfa (sub_nonneg.mpr hz.2) hy (sub_le_self y hz.1)) (hf₀ y hy)
        (halfLineConvPow_nonneg hf₀ n z))

/-- Factorial integral lower bound for `halfLineConvPow` of a nonnegative measurable antitone
kernel on $[0, \infty)$. -/
theorem pow_div_factorial_le_setIntegral_halfLineConvPow {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x ≥ 0, 0 ≤ f x) (hfa : AntitoneOn f (Set.Ici 0)) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (t * f t) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ ∫ y in Set.Icc 0 t, halfLineConvPow f n y := by
  have hM : ∀ y ∈ Set.Icc 0 t, f y ≤ f 0 := fun _ hy ↦ hfa (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy.1 hy.1
  have heq : (t * f t) ^ (n + 1) / ((n + 1).factorial : ℝ) =
      ∫ y in Set.Icc 0 t, (f t ^ (n + 1) / (n.factorial : ℝ)) * y ^ n := by
    rw [setIntegral_Icc_const_div_factorial_mul_pow (f t ^ (n + 1)) ht n, mul_pow, mul_comm]
  rw [heq]; refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
    (integrableOn_halfLineConvPow_Icc hf hf₀ hM n) measurableSet_Icc fun y hy ↦ ?_
  exact (le_of_eq_of_le (div_mul_eq_mul_div _ _ _) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf₀ t ht) (hfa hy.1 ht hy.2) (n + 1))
      (pow_nonneg hy.1 n)) (Nat.cast_nonneg _))).trans
    (pow_mul_pow_div_factorial_le_halfLineConvPow hf hf₀ hfa n hy.1)

/-- Exponential lower bound $u_{g, f}(t) \ge \exp(s\,f(s))\,g(t)$ for $0 \le s \le t$ when both
$g$ and $f$ are measurable, nonnegative, and antitone on $[0, \infty)$. -/
theorem exp_mul_le_halfLineRenewalSeries {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (hg₀ : ∀ x ≥ 0, 0 ≤ g x) (hf₀ : ∀ x ≥ 0, 0 ≤ f x)
    (hga : AntitoneOn g (Set.Ici 0)) (hfa : AntitoneOn f (Set.Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (s * f s) * g t ≤ halfLineRenewalSeries g f t := by
  have ht : 0 ≤ t := hs.trans hst
  have hsum_gf := hasSum_halfLineConv_halfLineConvPow hg hf hg₀ hf₀
    (bdd_of_antitoneOn_Ici hga) (bdd_of_antitoneOn_Ici hfa) ht
  have hexp_shift : HasSum (fun n : ℕ ↦ g t * ((s * f s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (g t * (Real.exp (s * f s) - 1)) := by
    have h0 : HasSum (fun k : ℕ ↦ (s * f s) ^ k / (k.factorial : ℝ)) (Real.exp (s * f s)) := by
      rw [← tsum_pow_div_factorial_eq_exp]; exact (Real.summable_pow_div_factorial (s * f s)).hasSum
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    exact h1.mul_left (g t)
  have hterm : ∀ n : ℕ, g t * ((s * f s) ^ (n + 1) / ((n + 1).factorial : ℝ)) ≤
      halfLineConv g (halfLineConvPow f n) t := fun n ↦ by
    have hMf : ∀ y ∈ Set.Icc 0 t, f y ≤ f 0 :=
      fun _ hy ↦ hfa (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy.1 hy.1
    have hMg : ∀ y ∈ Set.Icc 0 t, g y ≤ g 0 :=
      fun _ hy ↦ hga (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy.1 hy.1
    have hint_full := integrableOn_halfLineConvPow_mul_sub hf hg hf₀ hg₀ hMf hMg n
    have hint_pow := integrableOn_halfLineConvPow_Icc hf hf₀
      (fun z hz ↦ hMf z ⟨hz.1, hz.2.trans hst⟩) n
    have hsub : Set.Icc 0 s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hst
    rw [halfLineConv_comm, halfLineConv_apply]; refine ((mul_le_mul_of_nonneg_left
      (pow_div_factorial_le_setIntegral_halfLineConvPow hf hf₀ hfa n hs) (hg₀ t ht)).trans_eq
      (integral_const_mul _ _).symm).trans ((setIntegral_mono_on (hint_pow.const_mul (g t))
      (hint_full.mono_set hsub) measurableSet_Icc fun y hy ↦ by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left
          (hga (sub_nonneg.mpr (hy.2.trans hst)) ht (sub_le_self t hy.1))
          (halfLineConvPow_nonneg hf₀ n y)).trans
      (setIntegral_mono_set hint_full (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
        mul_nonneg (halfLineConvPow_nonneg hf₀ n y) (hg₀ (t - y) (sub_nonneg.mpr hy.2)))
        (Eventually.of_forall hsub)))
  rw [halfLineRenewalSeries_eq_of_nonneg g f ht]; linarith [hasSum_le hterm hexp_shift hsum_gf]

/-! ### 6. Banerjee--Burdzy Subcritical Envelope and Power-Capped Bounds -/

private lemma integrableOn_halfLineConvPow_Ici {h : ℝ → ℝ} (hh : Measurable h)
    (hh₀ : ∀ x ≥ 0, 0 ≤ h x) (hhi : IntegrableOn h (Set.Ici 0)) :
    ∀ n : ℕ, IntegrableOn (halfLineConvPow h n) (Set.Ici 0)
  | 0 => hhi.congr_fun (fun _ hx ↦ (Set.indicator_of_mem hx h).symm) measurableSet_Ici
  | n + 1 => integrableOn_halfLineConv_Ici (measurable_halfLineConvPow hh n) hh
      (fun y _ ↦ halfLineConvPow_nonneg hh₀ n y) hh₀
      (integrableOn_halfLineConvPow_Ici hh hh₀ hhi n) hhi

private lemma setIntegral_Ici_halfLineConvPow {h : ℝ → ℝ} (hh : Measurable h)
    (hh₀ : ∀ x ≥ 0, 0 ≤ h x) (hhi : IntegrableOn h (Set.Ici 0)) :
    ∀ n : ℕ, ∫ x in Set.Ici 0, halfLineConvPow h n x = (∫ x in Set.Ici 0, h x) ^ (n + 1)
  | 0 => (setIntegral_congr_fun measurableSet_Ici fun x hx ↦ Set.indicator_of_mem hx h).trans
      (pow_one _).symm
  | n + 1 => by
      rw [show halfLineConvPow h (n + 1) = halfLineConv (halfLineConvPow h n) h from rfl,
        setIntegral_Ici_halfLineConv (measurable_halfLineConvPow hh n) hh
          (fun y _ ↦ halfLineConvPow_nonneg hh₀ n y) hh₀
          (integrableOn_halfLineConvPow_Ici hh hh₀ hhi n) hhi,
        setIntegral_Ici_halfLineConvPow hh hh₀ hhi n, ← pow_succ]

/-- Banerjee--Burdzy inductive envelope bound on `halfLineConvPow h n t` for a subcritical kernel
$h$ dominated on $(0, \infty)$ by an antitone envelope `hTilde`. -/
theorem halfLineConvPow_le_banerjee_sum {h hTilde : ℝ → ℝ} {θ aStar : ℝ} {a : ℕ → ℝ}
    (hh : Measurable h) (hh₀ : ∀ x ≥ 0, 0 ≤ h x) (hhb : ∀ T ≥ 0, ∃ B, ∀ x ∈ Set.Icc 0 T, h x ≤ B)
    (hhi : IntegrableOn h (Set.Ici 0)) (hh_int : ∫ x in Set.Ici 0, h x ≤ θ)
    (hh_le : ∀ t > 0, h t ≤ hTilde t) (hhTilde_anti : AntitoneOn hTilde (Set.Ioi 0))
    (ha₀ : ∀ m, 0 < a m) (ha₁ : ∀ m, a m < 1) (haStar : 0 < aStar)
    (hprod : ∀ m n, m ≤ n → aStar ≤ ∏ j ∈ Finset.Ico m n, (1 - a (j + 1)))
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    halfLineConvPow h n t ≤ θ ^ n * ∑ m ∈ Finset.range (n + 1), hTilde (t * aStar * a m) := by
  have hθ₀ : 0 ≤ θ := (setIntegral_nonneg measurableSet_Ici hh₀).trans hh_int
  have hhTilde₀ : ∀ s > 0, 0 ≤ hTilde s := fun s hs ↦ (hh₀ s hs.le).trans (hh_le s hs)
  let P : ℕ → ℕ → ℝ := fun m k ↦ ∏ j ∈ Finset.Ico m k, (1 - a (j + 1))
  have hP_pos : ∀ m k, 0 < P m k := fun m k ↦ Finset.prod_pos fun j _ ↦ sub_pos.mpr (ha₁ (j + 1))
  have hP_diag : ∀ k, P k k = 1 := fun k ↦ by simp [P]
  have hP_succ : ∀ m k, m ≤ k → P m (k + 1) = P m k * (1 - a (k + 1)) := fun m k hmk ↦ by
    simp only [P, Finset.prod_Ico_succ_top hmk]
  have hind : ∀ k : ℕ, ∀ s > 0,
      halfLineConvPow h k s ≤ θ ^ k * ∑ m ∈ Finset.range (k + 1), hTilde (s * P m k * a m) := by
    intro k; induction k with
    | zero =>
        intro s hs; rw [halfLineConvPow_zero, Set.indicator_of_mem hs.le, pow_zero, one_mul,
          Finset.sum_range_one, hP_diag 0, mul_one]
        exact (hh_le s hs).trans
          (hhTilde_anti (mul_pos hs (ha₀ 0)) hs (mul_le_of_le_one_right hs.le (ha₁ 0).le))
    | succ k ih =>
        intro s hs; obtain ⟨B, hB⟩ := hhb s hs.le; set c : ℝ := a (k + 1) * s
        have hc₀ : 0 < c := mul_pos (ha₀ (k + 1)) hs
        have hcs : c < s := (mul_lt_mul_of_pos_right (ha₁ (k + 1)) hs).trans_eq (one_mul s)
        have hint := integrableOn_mul_halfLineConvPow_sub hh hh hh₀ hh₀ hB hB k
        have hsub₁ : Set.Icc 0 c ⊆ Set.Icc 0 s := Set.Icc_subset_Icc_right hcs.le
        have hsub₂ : Set.Ioc c s ⊆ Set.Icc 0 s :=
          Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hc₀.le)
        have hdisj : Disjoint (Set.Icc 0 c) (Set.Ioc c s) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
        rw [halfLineConvPow_succ, ← halfLineConv_comm h, halfLineConv_apply,
          ← Set.Icc_union_Ioc_eq_Icc hc₀.le hcs.le,
          setIntegral_union hdisj measurableSet_Ioc (hint.mono_set hsub₁) (hint.mono_set hsub₂)]
        set S₁ : ℝ := ∑ m ∈ Finset.range (k + 1), hTilde (s * P m (k + 1) * a m)
        have hS₁₀ : 0 ≤ S₁ := Finset.sum_nonneg fun m _ ↦
          hhTilde₀ _ (mul_pos (mul_pos hs (hP_pos m (k + 1))) (ha₀ m))
        have hJ₁ : ∫ y in Set.Icc 0 c, h y * halfLineConvPow h k (s - y) ≤ θ ^ (k + 1) * S₁ := by
          have hdom₁ : ∀ y ∈ Set.Icc 0 c, h y * halfLineConvPow h k (s - y) ≤
              h y * (θ ^ k * S₁) := fun y hy ↦ by
            have hsy : s * (1 - a (k + 1)) ≤ s - y := by linarith [hy.2]
            have hsy_pos : 0 < s - y := (mul_pos hs (sub_pos.mpr (ha₁ (k + 1)))).trans_le hsy
            refine mul_le_mul_of_nonneg_left ((ih (s - y) hsy_pos).trans ?_) (hh₀ y hy.1)
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_) (pow_nonneg hθ₀ k)
            have harg_le : s * P m (k + 1) * a m ≤ (s - y) * P m k * a m := by
              rw [hP_succ m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
              exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsy (hP_pos m k).le) (ha₀ m).le)
            exact hhTilde_anti (mul_pos (mul_pos hs (hP_pos m (k + 1))) (ha₀ m))
              (mul_pos (mul_pos hsy_pos (hP_pos m k)) (ha₀ m)) harg_le
          refine ((setIntegral_mono_on (hint.mono_set hsub₁)
            ((hhi.mono_set Set.Icc_subset_Ici_self).mul_const _) measurableSet_Icc hdom₁).trans_eq
            (integral_mul_const _ _)).trans ?_
          exact (mul_le_mul_of_nonneg_right ((setIntegral_mono_set hhi
            (ae_restrict_of_forall_mem measurableSet_Ici hh₀)
            (Eventually.of_forall Set.Icc_subset_Ici_self)).trans hh_int)
            (by positivity)).trans_eq (by rw [pow_succ']; ring)
        have hJ₂ : ∫ y in Set.Ioc c s, h y * halfLineConvPow h k (s - y) ≤
            θ ^ (k + 1) * hTilde (s * P (k + 1) (k + 1) * a (k + 1)) := by
          set E : ℝ := hTilde (s * P (k + 1) (k + 1) * a (k + 1))
          have hE_eq : E = hTilde c := by simp [E, c, hP_diag (k + 1), mul_comm]
          have hE₀ : 0 ≤ E := hE_eq ▸ hhTilde₀ c hc₀
          have hpow_sub_int : IntegrableOn (fun y ↦ halfLineConvPow h k (s - y)) (Set.Ioc c s) := by
            simpa only [one_mul] using
              (integrableOn_mul_halfLineConvPow_sub (g := fun _ ↦ 1) measurable_const hh
                (fun _ _ ↦ zero_le_one) hh₀ (fun _ _ ↦ le_rfl) hB k).mono_set hsub₂
          have hrefl : ∫ y in Set.Ioc c s, halfLineConvPow h k (s - y) =
              ∫ z in Set.Ioc 0 (s - c), halfLineConvPow h k z := by
            rw [← intervalIntegral.integral_of_le hcs.le,
              intervalIntegral.integral_comp_sub_left (fun z ↦ halfLineConvPow h k z) s,
              sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hcs.le)]
          have hint_pow_le : ∫ y in Set.Ioc c s, halfLineConvPow h k (s - y) ≤ θ ^ (k + 1) := by
            rw [hrefl]
            exact ((setIntegral_mono_set (integrableOn_halfLineConvPow_Ici hh hh₀ hhi k)
              (ae_restrict_of_forall_mem measurableSet_Ici fun z _ ↦ halfLineConvPow_nonneg hh₀ k z)
              (Eventually.of_forall (Set.Ioc_subset_Ioi_self.trans
                Set.Ioi_subset_Ici_self))).trans_eq
              (setIntegral_Ici_halfLineConvPow hh hh₀ hhi k)).trans
              (pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ici hh₀) hh_int (k + 1))
          refine ((setIntegral_mono_on (hint.mono_set hsub₂) (hpow_sub_int.const_mul E)
            measurableSet_Ioc fun y hy ↦ mul_le_mul_of_nonneg_right
              (hE_eq ▸ (hh_le y (hc₀.trans hy.1)).trans
                (hhTilde_anti hc₀ (hc₀.trans hy.1) hy.1.le))
              (halfLineConvPow_nonneg hh₀ k (s - y))).trans_eq (integral_const_mul _ _)).trans ?_
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hint_pow_le hE₀
        rw [Finset.sum_range_succ, mul_add]; exact add_le_add hJ₁ hJ₂
  refine (hind n t ht).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_)
    (pow_nonneg hθ₀ n))
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact hhTilde_anti (mul_pos (mul_pos ht haStar) (ha₀ m))
    (mul_pos (mul_pos ht (hP_pos m n)) (ha₀ m))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprod m n hmn) ht.le) (ha₀ m).le)

/-- Banerjee--Burdzy subcritical Volterra resolvent bound. -/
theorem halfLineResolvent_le_banerjee_tsum {h hTilde : ℝ → ℝ} {θ aStar : ℝ} {a : ℕ → ℝ}
    (hh : Measurable h) (hh₀ : ∀ x ≥ 0, 0 ≤ h x) (hhb : ∀ T ≥ 0, ∃ B, ∀ x ∈ Set.Icc 0 T, h x ≤ B)
    (hhi : IntegrableOn h (Set.Ici 0)) (hh_int : ∫ x in Set.Ici 0, h x ≤ θ) (hθ₁ : θ < 1)
    (hh_le : ∀ t > 0, h t ≤ hTilde t) (hhTilde_anti : AntitoneOn hTilde (Set.Ioi 0))
    (ha₀ : ∀ m, 0 < a m) (ha₁ : ∀ m, a m < 1) (haStar : 0 < aStar)
    (hprod : ∀ m n, m ≤ n → aStar ≤ ∏ j ∈ Finset.Ico m n, (1 - a (j + 1)))
    {t : ℝ} (ht : 0 < t) (hsum : Summable fun m ↦ θ ^ m * hTilde (t * aStar * a m)) :
    halfLineResolvent h t ≤ (1 / (1 - θ)) * ∑' m : ℕ, θ ^ m * hTilde (t * aStar * a m) := by
  have hθ₀ : 0 ≤ θ := (setIntegral_nonneg measurableSet_Ici hh₀).trans hh_int
  have hhTilde₀ : ∀ s > 0, 0 ≤ hTilde s := fun s hs ↦ (hh₀ s hs.le).trans (hh_le s hs)
  let F : ℕ → ℝ := fun m ↦ θ ^ m * hTilde (t * aStar * a m); let G : ℕ → ℝ := fun k ↦ θ ^ k
  have hG_sum : HasSum G (1 / (1 - θ)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hθ₀ hθ₁
  have hcauchy := hasSum_sum_range_mul_of_summable_norm (hsum.congr fun m ↦ (Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg hθ₀ m) (hhTilde₀ _ (mul_pos (mul_pos ht haStar) (ha₀ m))))).symm)
    (hG_sum.summable.congr fun k ↦ (Real.norm_of_nonneg (pow_nonneg hθ₀ k)).symm)
  have hcauchy' : HasSum (fun n ↦ θ ^ n * ∑ m ∈ Finset.range (n + 1), hTilde (t * aStar * a m))
      ((1 / (1 - θ)) * ∑' m : ℕ, F m) := by
    rw [hG_sum.tsum_eq, mul_comm (∑' m, F m)] at hcauchy; refine hcauchy.congr_fun fun n ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_; symm
    rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  exact hasSum_le (fun n ↦ halfLineConvPow_le_banerjee_sum hh hh₀ hhb hhi hh_int hh_le
      hhTilde_anti ha₀ ha₁ haStar hprod n ht)
    (hasSum_halfLineConvPow_halfLineResolvent hh hh₀ hhb t) hcauchy'

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    nlinarith [mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 1 - x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * x)).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero,
    mul_one] at h2

private lemma pow_mul_inv_add_eq (θ C' A σ M : ℝ) (hA : A ≠ 0) (hσ : σ ≠ 0) (hM : M ≠ 0)
    (m : ℕ) : θ ^ m * (C' * ((A * σ ^ m)⁻¹ + M⁻¹)) =
      (C' / A) * (θ / σ) ^ m + (C' / M) * θ ^ m := by
  have hσm : σ ^ m ≠ 0 := pow_ne_zero m hσ; rw [div_pow]; field_simp [hA, hσm, hM]

/-- Power-capped subcritical resolvent theorem: for every $\theta \in [0, 1)$ and $\alpha > 0$,
there exists $C = C(\theta, \alpha) > 0$ such that any locally bounded nonnegative measurable
kernel $h$ with $\int_0^\infty h \le \theta$ and $h(t) \le C' / \min(t^\alpha, M)$ ($t > 0$)
satisfies `halfLineResolvent h t ≤ C * C' / min (t ^ α) M` for all $t > 0$. -/
theorem exists_halfLineResolvent_le_div_min_rpow {θ α : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hα : 0 < α) : ∃ C > 0, ∀ {M C' : ℝ}, 0 < M → 0 ≤ C' → ∀ {h : ℝ → ℝ},
      Measurable h → (∀ x ≥ 0, 0 ≤ h x) → (∀ T ≥ 0, ∃ B, ∀ x ∈ Set.Icc 0 T, h x ≤ B) →
      IntegrableOn h (Set.Ici 0) → ∫ x in Set.Ici 0, h x ≤ θ →
      (∀ t > 0, h t ≤ C' / min (t ^ α) M) →
      ∀ t > 0, halfLineResolvent h t ≤ C * C' / min (t ^ α) M := by
  let σ : ℝ := (1 + θ) / 2
  have hθσ : θ < σ := by dsimp [σ]; linarith
  have hσ₁ : σ < 1 := by dsimp [σ]; linarith
  have hσ₀ : 0 < σ := hθ₀.trans_lt hθσ
  let r : ℝ := σ ^ (1 / α); have hr₀ : 0 < r := Real.rpow_pos_of_pos hσ₀ (1 / α)
  have hr₁ : r < 1 := Real.rpow_lt_one hσ₀.le hσ₁ (one_div_pos.mpr hα); have hrα : r ^ α = σ := by
    dsimp [r]; rw [← Real.rpow_mul hσ₀.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  let a : ℕ → ℝ := fun m ↦ ((1 - r) / 2) * r ^ m; have ha₀ : ∀ m, 0 < a m := fun m ↦
    mul_pos (by linarith) (pow_pos hr₀ m); have ha_half : ∀ m, a m ≤ 1 / 2 := fun m ↦
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hr₀.le hr₁.le) (by linarith)).trans (by linarith)
  have ha₁ : ∀ m, a m < 1 := fun m ↦ (ha_half m).trans_lt (by norm_num)
  let aStar : ℝ := Real.exp (-1); have haStar : 0 < aStar := Real.exp_pos (-1)
  have hsum_a : HasSum a (1 / 2) := by
    have hg := (hasSum_geometric_of_lt_one hr₀.le hr₁).mul_left ((1 - r) / 2)
    have hval : ((1 - r) / 2) * (1 - r)⁻¹ = 1 / 2 := by
      have hne : 1 - r ≠ 0 := (sub_pos.mpr hr₁).ne'; field_simp [hne]
    exact hval ▸ hg
  have hprod : ∀ m n, m ≤ n → aStar ≤ ∏ j ∈ Finset.Ico m n, (1 - a (j + 1)) := fun m n _ ↦ by
    have hfin_le : ∑ j ∈ Finset.Ico m n, a (j + 1) ≤ 1 / 2 := by
      rw [← Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
      exact sum_le_hasSum _ (fun k _ ↦ (ha₀ k).le) hsum_a
    refine (Real.exp_le_exp.mpr (by linarith : -1 ≤ -2 * ∑ j ∈ Finset.Ico m n, a (j + 1))).trans ?_
    rw [Finset.mul_sum, Real.exp_sum]; gcongr with j _
    exact exp_neg_two_mul_le_one_sub (ha₀ (j + 1)).le (ha_half (j + 1))
  let c₀ : ℝ := aStar * ((1 - r) / 2); have hc₀ : 0 < c₀ := mul_pos haStar (by linarith)
  have hc₀α : 0 < c₀ ^ α := Real.rpow_pos_of_pos hc₀ α
  have hq₀ : 0 ≤ θ / σ := div_nonneg hθ₀ hσ₀.le; have hq₁ : θ / σ < 1 := (div_lt_one hσ₀).mpr hθσ
  set K₁ : ℝ := (c₀ ^ α)⁻¹ * (1 - θ / σ)⁻¹; set K₂ : ℝ := (1 - θ)⁻¹
  have hK₁ : 0 < K₁ := mul_pos (inv_pos.mpr hc₀α) (inv_pos.mpr (sub_pos.mpr hq₁))
  have hK₂ : 0 < K₂ := inv_pos.mpr (sub_pos.mpr hθ₁); refine ⟨K₂ * (K₁ + K₂),
    mul_pos hK₂ (add_pos hK₁ hK₂), fun {M C'} hM hC' {h} hh hh₀ hhb hhi hh_int hh_le t ht ↦ ?_⟩
  let hTilde : ℝ → ℝ := fun s ↦ C' / min (s ^ α) M; have hhTilde_anti :
      AntitoneOn hTilde (Set.Ioi 0) := fun s₁ hs₁ _ _ hs₁₂ ↦ div_le_div_of_nonneg_left hC'
    (lt_min (Real.rpow_pos_of_pos hs₁ α) hM) (min_le_min_right M
      (Real.rpow_le_rpow (LT.lt.le hs₁) hs₁₂ hα.le))
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α; have hmin_t : 0 < min (t ^ α) M :=
    lt_min htα hM; have hmaj_sum : HasSum
      (fun m : ℕ ↦ (C' / (c₀ ^ α * t ^ α)) * (θ / σ) ^ m + (C' / M) * θ ^ m)
      ((C' / (c₀ ^ α * t ^ α)) * (1 - θ / σ)⁻¹ + (C' / M) * (1 - θ)⁻¹) :=
    ((hasSum_geometric_of_lt_one hq₀ hq₁).mul_left _).add
      ((hasSum_geometric_of_lt_one hθ₀ hθ₁).mul_left _)
  have hterm_le : ∀ m : ℕ, θ ^ m * hTilde (t * aStar * a m) ≤
      (C' / (c₀ ^ α * t ^ α)) * (θ / σ) ^ m + (C' / M) * θ ^ m := fun m ↦ by
    have hsm_eq : t * aStar * a m = t * c₀ * r ^ m := by dsimp [a, c₀]; ring
    have hsm_rpow : (t * aStar * a m) ^ α = (c₀ ^ α * t ^ α) * σ ^ m := by
      rw [hsm_eq, Real.mul_rpow (mul_pos ht hc₀).le (pow_nonneg hr₀.le m),
        Real.mul_rpow ht.le hc₀.le, ← Real.rpow_natCast r m, ← Real.rpow_mul hr₀.le,
        mul_comm (m : ℝ) α, Real.rpow_mul hr₀.le, hrα, Real.rpow_natCast, mul_comm (t ^ α)]
    have hx_pos : 0 < (t * aStar * a m) ^ α :=
      hsm_rpow ▸ mul_pos (mul_pos hc₀α htα) (pow_pos hσ₀ m)
    have hinv_min : (min ((t * aStar * a m) ^ α) M)⁻¹ ≤ ((t * aStar * a m) ^ α)⁻¹ + M⁻¹ := by
      rcases le_total ((t * aStar * a m) ^ α) M with hle | hle
      · rw [min_eq_left hle]; exact le_add_of_nonneg_right (inv_nonneg.mpr hM.le)
      · rw [min_eq_right hle]; exact le_add_of_nonneg_left (inv_nonneg.mpr hx_pos.le)
    exact (le_of_eq_of_le (by simp [hTilde, div_eq_mul_inv])
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_min hC')
        (pow_nonneg hθ₀ m))).trans_eq (hsm_rpow ▸
        pow_mul_inv_add_eq θ C' (c₀ ^ α * t ^ α) σ M (mul_pos hc₀α htα).ne' hσ₀.ne' hM.ne' m)
  have hsum_term : Summable fun m ↦ θ ^ m * hTilde (t * aStar * a m) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (pow_nonneg hθ₀ m)
      ((hh₀ _ (mul_pos (mul_pos ht haStar) (ha₀ m)).le).trans
        (hh_le _ (mul_pos (mul_pos ht haStar) (ha₀ m))))) hterm_le hmaj_sum.summable
  have htsum_le : (∑' m : ℕ, θ ^ m * hTilde (t * aStar * a m)) ≤
      (K₁ + K₂) * (C' / min (t ^ α) M) := by
    calc (∑' m : ℕ, θ ^ m * hTilde (t * aStar * a m))
        ≤ (C' / (c₀ ^ α * t ^ α)) * (1 - θ / σ)⁻¹ + (C' / M) * (1 - θ)⁻¹ :=
          hasSum_le hterm_le hsum_term.hasSum hmaj_sum
      _ = K₁ * (C' / t ^ α) + K₂ * (C' / M) := by
          dsimp only [K₁, K₂]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (K₁ + K₂) * (C' / min (t ^ α) M) := (add_le_add
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC' hmin_t (min_le_left _ _))
            hK₁.le)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC' hmin_t (min_le_right _ _))
            hK₂.le)).trans_eq (by ring)
  refine (halfLineResolvent_le_banerjee_tsum hh hh₀ hhb hhi hh_int hθ₁ hh_le hhTilde_anti
    ha₀ ha₁ haStar hprod ht hsum_term).trans ?_
  rw [one_div]; exact (mul_le_mul_of_nonneg_left htsum_le hK₂.le).trans_eq (by ring)

/-! ### 7. Constant-Kernel Witnesses, Non-$L^1$ Sharpness, and Separation -/

/-- Closed-form iterated convolution powers of a constant kernel $x \mapsto c$ on $[0, \infty)$. -/
theorem halfLineConvPow_const (c : ℝ) : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
    halfLineConvPow (fun _ ↦ c) n t = c ^ (n + 1) * t ^ n / (n.factorial : ℝ)
  | 0, t, ht => by rw [halfLineConvPow_zero, Set.indicator_of_mem ht, pow_one, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
  | n + 1, t, ht => by rw [halfLineConvPow_succ, halfLineConv_apply,
      setIntegral_congr_fun measurableSet_Icc (g := fun y ↦ (c ^ (n + 2) / (n.factorial : ℝ)) *
        y ^ n) fun y hy ↦ by rw [halfLineConvPow_const c n hy.1]; ring,
      setIntegral_Icc_const_div_factorial_mul_pow (c ^ (n + 2)) ht n]

/-- Closed-form evaluation `halfLineResolvent (fun _ ↦ c) t = c * Real.exp (c * t)` for
$c \ge 0$ and $t \ge 0$. -/
theorem halfLineResolvent_const {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    halfLineResolvent (fun _ ↦ c) t = c * Real.exp (c * t) := by
  have h2 : HasSum (fun n : ℕ ↦ c * ((c * t) ^ n / (n.factorial : ℝ))) (c * Real.exp (c * t)) := by
    rw [← tsum_pow_div_factorial_eq_exp]
    exact (Real.summable_pow_div_factorial (c * t)).hasSum.mul_left c
  refine (hasSum_halfLineConvPow_halfLineResolvent measurable_const (fun _ _ ↦ hc)
    (fun _ _ ↦ ⟨c, fun _ _ ↦ le_rfl⟩) t).unique (h2.congr_fun fun n ↦ ?_)
  rw [halfLineConvPow_const c n ht, pow_succ', mul_pow]; ring

private lemma intervalIntegral_const_mul_exp (c t : ℝ) :
    ∫ y in (0 : ℝ)..t, c * Real.exp (c * y) = Real.exp (c * t) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ Real.exp (c * y)) (fun y _ ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ c * y) c y := by simpa using (hasDerivAt_id y).const_mul c
      simpa [mul_comm] using hd.exp)
    (Continuous.intervalIntegrable (by fun_prop) 0 t), mul_zero, Real.exp_zero]

/-- Closed-form evaluation `halfLineRenewalSeries (fun _ ↦ 1) (fun _ ↦ c) t = Real.exp (c * t)`
for $c \ge 0$ and $t \ge 0$. -/
theorem halfLineRenewalSeries_one_const {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    halfLineRenewalSeries (fun _ ↦ 1) (fun _ ↦ c) t = Real.exp (c * t) := by
  rw [halfLineRenewalSeries_eq_of_nonneg _ _ ht, halfLineConv_comm, halfLineConv_apply,
    setIntegral_congr_fun measurableSet_Icc (g := fun y ↦ c * Real.exp (c * y)) fun y hy ↦ by
      rw [halfLineResolvent_const hc hy.1, mul_one],
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral_const_mul_exp]; ring

/-- Positive witness: $t \mapsto e^{c t}$ solves $u = 1 + u * c$ on $[0, \infty)$ for all $c$. -/
theorem isHalfLineRenewalSolution_one_const_exp (c : ℝ) :
    IsHalfLineRenewalSolution (fun _ ↦ 1) (fun _ ↦ c) (fun t ↦ Real.exp (c * t)) := by
  intro t ht; rw [halfLineConv_eq_intervalIntegral _ _ ht,
    intervalIntegral.integral_congr (g := fun y ↦ c * Real.exp (c * y)) fun y _ ↦ by ring,
    intervalIntegral_const_mul_exp]; ring

/-- Active non-$L^1$ renewal witness: for every $c > 0$, the constant kernel $x \mapsto c$ is not
integrable on $[0, \infty)$, yet $u = 1 + u * c$ admits the solution $t \mapsto e^{c t}$. -/
theorem exists_isHalfLineRenewalSolution_and_not_integrableOn {c : ℝ} (hc : 0 < c) :
    ∃ u : ℝ → ℝ, IsHalfLineRenewalSolution (fun _ ↦ 1) (fun _ ↦ c) u ∧
      ¬ IntegrableOn (fun _ : ℝ ↦ c) (Set.Ici 0) :=
  ⟨fun t ↦ Real.exp (c * t), isHalfLineRenewalSolution_one_const_exp c, by simp [hc.ne']⟩

/-- Negative witness: $u \equiv 0$ fails to solve $u = 1 + u * f$ on $[0, \infty)$. -/
theorem not_isHalfLineRenewalSolution_one_zero (f : ℝ → ℝ) :
    ¬ IsHalfLineRenewalSolution (fun _ ↦ 1) f 0 := fun h ↦ by
  have h0 := h 0 le_rfl; rw [Pi.zero_apply, halfLineConv_eq_zero_of_nonpos le_rfl, add_zero] at h0
  norm_num at h0

/-- Non-tautology witness: for every $f$, some $u$ fails `IsHalfLineRenewalSolution 1 f u`. -/
theorem exists_not_isHalfLineRenewalSolution (f : ℝ → ℝ) :
    ∃ u : ℝ → ℝ, ¬ IsHalfLineRenewalSolution (fun _ ↦ 1) f u :=
  ⟨0, not_isHalfLineRenewalSolution_one_zero f⟩
end MeasureTheory
