module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Layer-Cake Expectation Identities and Weighted Laplace Moments

This module develops reusable integration-by-parts and layer-cake expectation formulas for
probability measures on $[0, \infty)$ (including truncated polynomial moments and rational/max
power kernels), together with smoothness, differentiation under the integral sign, tail-integral
representations, and monotonicity/positivity properties of weighted Laplace moments
$u \mapsto \int x^k \mathrm{e}^{-u x}\,\mathrm{d}\mu(x)$ on $(0, \infty)$.

## Main declarations

- **Integration-by-parts / layer-cake expectation formulas**:
  `ProbabilityTheory.integral_eq_integral_deriv_mul_measureReal_Ioi`,
  `ProbabilityTheory.one_sub_integral_exp_neg_mul_eq`,
  `ProbabilityTheory.integral_pow_mul_exp_neg_mul_eq`,
  `ProbabilityTheory.setIntegral_Iic_pow_eq`,
  `ProbabilityTheory.setIntegral_Iic_id_eq`,
  `ProbabilityTheory.setIntegral_Iic_sq_eq`,
  `ProbabilityTheory.integral_div_add_rpow_eq`,
  `ProbabilityTheory.integral_div_max_rpow_eq`.
- **Weighted Laplace moment regularity, derivatives, and antitone properties on $(0, \infty)$**:
  `ProbabilityTheory.integrable_pow_mul_exp_neg_mul_of_pos`,
  `ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_neg_mul`,
  `ProbabilityTheory.integral_pow_mul_exp_neg_mul_eq_integral_Ioi`,
  `ProbabilityTheory.antitoneOn_integral_pow_mul_exp_neg_mul`,
  `ProbabilityTheory.integral_pow_mul_exp_neg_mul_pos`.

## Formalization notes

None.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Nat

namespace ProbabilityTheory

/-! ### 1. Integration-by-Parts and Layer-Cake Expectation Formulas -/

private lemma ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hneg : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  simpa [ae_iff, Iio_def] using hneg

private lemma antitone_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (fun t : ℝ ↦ μ.real (Ioi t)) :=
  fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)

private lemma locallyIntegrableOn_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    LocallyIntegrableOn (fun t : ℝ ↦ μ.real (Ioi t)) (Ici 0) volume :=
  (antitone_measureReal_Ioi μ).locallyIntegrable.locallyIntegrableOn _

private lemma measureReal_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : Set ℝ) :
    μ.real s ≤ 1 := by
  calc μ.real s ≤ μ.real univ := measureReal_mono (subset_univ s)
    _ = 1 := probReal_univ

private lemma integrable_pow_mul_exp_neg_mul_aux {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Iio 0) = 0) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-u * x)) μ := by
  let C : ℝ := (k ! : ℝ) / u ^ k
  refine (integrable_const C).mono'
    ((continuous_pow k).mul ((continuous_const.mul continuous_id).rexp)).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hneg] with x hx
  have h1 : (u * x) ^ k / (k ! : ℝ) ≤ Real.exp (u * x) :=
    Real.pow_div_factorial_le_exp (u * x) (mul_nonneg hu.le hx) k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx k) (Real.exp_nonneg _)),
    neg_mul, Real.exp_neg]
  have hfac : (0 : ℝ) < (k ! : ℝ) := by positivity
  have huk : (0 : ℝ) < u ^ k := pow_pos hu k
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h3 : (u * x) ^ k ≤ Real.exp (u * x) * (k ! : ℝ) := (div_le_iff₀ hfac).mp h1
  rw [mul_pow] at h3
  dsimp only [C]
  rw [div_mul_eq_mul_div, le_div_iff₀ huk]
  linarith

/-- General integration-by-parts / layer-cake expectation formula on $[0, \infty)$: for a
probability measure $\mu$ on $\mathbb{R}$ with $\mu((-\infty, 0)) = 0$ and functions $f, f'$ such
that $f(x) = \int_0^x f'(t)\,\mathrm{d}t$ for all $x \ge 0$ (in particular $f(0) = 0$) with $f'$
interval integrable on $[0, x]$, and $t \mapsto f'(t) \mu((t, \infty))$ integrable on
$(0, \infty)$, $f$ is $\mu$-integrable and
$\int f\,\mathrm{d}\mu = \int_0^\infty f'(t) \mu((t, \infty))\,\mathrm{d}t$. -/
theorem integral_eq_integral_deriv_mul_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {f f' : ℝ → ℝ}
    (hftc : ∀ x ≥ 0, f x = ∫ t in (0 : ℝ)..x, f' t)
    (hint_iv : ∀ x ≥ 0, IntervalIntegrable f' volume 0 x)
    (hint_prod : IntegrableOn (fun t ↦ f' t * μ.real (Ioi t)) (Ioi 0) volume) :
    Integrable f μ ∧
      ∫ x, f x ∂μ = ∫ t in Ioi (0 : ℝ), f' t * μ.real (Ioi t) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let g : ℝ → ℝ → ℝ := fun t x ↦ if t < x then f' t else 0
  have hf'_aem : AEStronglyMeasurable f' ν :=
    (show LocallyIntegrableOn f' (Ioi 0) volume from fun x (hx : 0 < x) ↦
      ⟨Ioo 0 (x + 1), mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨hx, by linarith⟩),
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ x + 1)).mp
          (hint_iv (x + 1) (by linarith))).mono_set Ioo_subset_Ioc_self⟩).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (ν.prod μ) := by
    rw [show Function.uncurry g = T.indicator (fun p ↦ f' p.1) by
      ext ⟨t, x⟩; by_cases h : t < x <;> simp [g, T, h]]
    exact hf'_aem.comp_fst.indicator (measurableSet_lt measurable_fst measurable_snd)
  have h_sec_x (t : ℝ) : (fun x : ℝ ↦ g t x) = (Ioi t).indicator (fun _ ↦ f' t) := by
    ext x; by_cases h : t < x <;> simp [g, h]
  have h_sec_t (x : ℝ) : (fun t : ℝ ↦ g t x) = (Iio x).indicator f' := by
    ext t; by_cases h : t < x <;> simp [g, h]
  have hg_int : Integrable (Function.uncurry g) (ν.prod μ) := by
    refine (integrable_prod_iff hg_meas).mpr ⟨ae_of_all _ fun t ↦ ?_,
      hint_prod.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_)⟩
    · dsimp only [Function.uncurry]; rw [h_sec_x t]
      exact (integrable_const (f' t)).indicator measurableSet_Ioi
    · change ‖f' t * μ.real (Ioi t)‖ = ∫ x, ‖g t x‖ ∂μ
      rw [show (fun x : ℝ ↦ ‖g t x‖) = (Ioi t).indicator (fun _ ↦ |f' t|) by
          ext x; by_cases h : t < x <;> simp [g, h],
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
  have h_inner_x (t : ℝ) : ∫ x, g t x ∂μ = f' t * μ.real (Ioi t) := by
    rw [h_sec_x t, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
  have h_inner_t : ∀ᵐ x ∂μ, ∫ t, g t x ∂ν = f x :=
    (ae_nonneg_of_measure_Iio_zero hneg).mono fun x hx ↦ by
      rw [h_sec_t x, integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hx, ← hftc x hx]
  refine ⟨hg_int.integral_prod_right.congr h_inner_t, ?_⟩
  have hswap := integral_integral_swap hg_int
  rw [integral_congr_ae (ae_of_all _ h_inner_x), integral_congr_ae h_inner_t] at hswap
  exact hswap.symm

/-- Real Laplace transform tail identity: for a probability measure $\mu$ on $[0, \infty)$ and
$u > 0$, $1 - \int \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) =
u \int_0^\infty \mathrm{e}^{-u t} \mu((t, \infty))\,\mathrm{d}t$. -/
theorem one_sub_integral_exp_neg_mul_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {u : ℝ} (hu : 0 < u) :
    1 - ∫ x, Real.exp (-u * x) ∂μ =
      u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * μ.real (Ioi t) := by
  have h := Measure.setIntegral_Ioi_exp_neg_mul_measureReal_Ioi (μ := μ) hneg hu
  rw [h, mul_div_cancel₀ _ hu.ne']

private lemma integrableOn_mul_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} {s : Set ℝ} (hh : IntegrableOn h s volume) :
    IntegrableOn (fun t ↦ h t * μ.real (Ioi t)) s volume := by
  refine hh.norm.mono' (hh.aestronglyMeasurable.mul
    (antitone_measureReal_Ioi μ).measurable.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (measureReal_le_one μ _)

/-- Integration-by-parts formula for weighted Laplace moments: for a probability measure $\mu$ on
$[0, \infty)$, $u > 0$, and $k \ge 1$,
$\int x^k \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) =
\int_0^\infty (k t^{k-1} - u t^k) \mathrm{e}^{-u t} \mu((t, \infty))\,\mathrm{d}t$. -/
theorem integral_pow_mul_exp_neg_mul_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, x ^ k * Real.exp (-u * x) ∂μ =
      ∫ t in Ioi (0 : ℝ),
        ((k : ℝ) * t ^ (k - 1) - u * t ^ k) * Real.exp (-u * t) * μ.real (Ioi t) := by
  let f : ℝ → ℝ := fun x ↦ x ^ k * Real.exp (-u * x)
  let f' : ℝ → ℝ := fun t ↦ ((k : ℝ) * t ^ (k - 1) - u * t ^ k) * Real.exp (-u * t)
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [zero_pow (by omega : k ≠ 0), zero_mul]
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-u * x)) ((-u) * Real.exp (-u * t)) t := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id t).const_mul (-u) :
        HasDerivAt (fun x : ℝ ↦ -u * x) (-u) t).exp
    convert (hasDerivAt_pow k t).mul h2 using 1; dsimp only [f']; ring
  have hf'_cont : Continuous f' := by fun_prop
  have hftc : ∀ x ≥ 0, f x = ∫ t in (0 : ℝ)..x, f' t := fun x _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hf'_cont.intervalIntegrable _ _), hf0, sub_zero]
  have hint_f' : IntegrableOn f' (Ioi 0) volume := by
    have h_term : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-u * t)) (Ioi 0) volume :=
      fun m ↦ (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1)
        (by positivity) hu).congr_fun
        (fun t _ ↦ by simp only [add_sub_cancel_right, Real.rpow_natCast, neg_mul])
        measurableSet_Ioi
    have h_sub : IntegrableOn
        (fun t : ℝ ↦ (k : ℝ) * (t ^ (k - 1) * Real.exp (-u * t)) -
          u * (t ^ k * Real.exp (-u * t))) (Ioi 0) volume :=
      Integrable.sub ((h_term (k - 1)).const_mul (k : ℝ)) ((h_term k).const_mul u)
    exact h_sub.congr_fun (fun t _ ↦ by dsimp only [f']; ring) measurableSet_Ioi
  exact (integral_eq_integral_deriv_mul_measureReal_Ioi hneg hftc
    (fun x _ ↦ hf'_cont.intervalIntegrable _ _) (integrableOn_mul_measureReal_Ioi hint_f')).2

/-- Truncated $n$-th moment formula: for a probability measure $\mu$ on $[0, \infty)$, $T \ge 0$,
and $n \ge 1$,
$\int_{(-\infty, T]} x^n\,\mathrm{d}\mu(x) =
\int_0^T n t^{n - 1} \mu((t, \infty))\,\mathrm{d}t - T^n \mu((T, \infty))$. -/
theorem setIntegral_Iic_pow_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Iic T, x ^ n ∂μ =
      (∫ t in (0 : ℝ)..T, (n : ℝ) * t ^ (n - 1) * μ.real (Ioi t)) - T ^ n * μ.real (Ioi T) := by
  let f : ℝ → ℝ := fun x ↦ (min x T) ^ n
  let h : ℝ → ℝ := fun t ↦ (n : ℝ) * t ^ (n - 1)
  let f' : ℝ → ℝ := (Ioc (0 : ℝ) T).indicator h
  have hh_cont : Continuous h := by fun_prop
  have hint_iv : ∀ x ≥ 0, IntervalIntegrable f' volume 0 x := fun x hx ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr <| by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc]
      exact (hh_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := T)).mono_set
        (inter_subset_left.trans Ioc_subset_Icc_self)
  have hftc : ∀ x ≥ 0, f x = ∫ t in (0 : ℝ)..x, f' t := fun x hx ↦ by
    rw [intervalIntegral.integral_of_le hx]; dsimp only [f, f']
    rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self,
      ← intervalIntegral.integral_of_le (le_min hx hT),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ n)
        (fun t _ ↦ hasDerivAt_pow n t) (hh_cont.intervalIntegrable _ _),
      zero_pow (by omega : n ≠ 0), sub_zero]
  have hint_prod : IntegrableOn (fun t ↦ f' t * μ.real (Ioi t)) (Ioi 0) volume := by
    have hloc := integrableOn_mul_measureReal_Ioi (μ := μ)
      ((hh_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := T)).mono_set Ioc_subset_Icc_self)
    have hind : IntegrableOn ((Ioc (0 : ℝ) T).indicator (fun t ↦ h t * μ.real (Ioi t)))
        (Ioi 0) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
      exact hloc
    exact hind.congr_fun (fun t _ ↦ by
      dsimp only [f']; by_cases hm : t ∈ Ioc (0 : ℝ) T <;> simp [hm]) measurableSet_Ioi
  have hmain := integral_eq_integral_deriv_mul_measureReal_Ioi hneg hftc hint_iv hint_prod
  have hrhs : ∫ t in Ioi (0 : ℝ), f' t * μ.real (Ioi t) =
      ∫ t in (0 : ℝ)..T, h t * μ.real (Ioi t) := by
    rw [intervalIntegral.integral_of_le hT,
      setIntegral_congr_fun measurableSet_Ioi
        (g := (Ioc (0 : ℝ) T).indicator (fun t ↦ h t * μ.real (Ioi t)))
        (fun t _ ↦ by dsimp only [f']; by_cases hm : t ∈ Ioc (0 : ℝ) T <;> simp [hm]),
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  have hsplit : ∫ x, f x ∂μ = (∫ x in Iic T, x ^ n ∂μ) + T ^ n * μ.real (Ioi T) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := T),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hmain.1.integrableOn hmain.1.integrableOn,
      setIntegral_congr_fun measurableSet_Iic (g := fun x ↦ x ^ n)
        (fun x hx ↦ by dsimp only [f]; rw [min_eq_left hx]),
      setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ T ^ n)
        (fun x hx ↦ by dsimp only [f]; rw [min_eq_right (le_of_lt hx)]),
      setIntegral_const, smul_eq_mul, mul_comm]
  linarith [hmain.2]

/-- Truncated first moment formula: for a probability measure $\mu$ on $[0, \infty)$ and $T \ge 0$,
$\int_{(-\infty, T]} x\,\mathrm{d}\mu(x) = \int_0^T \mu((t, \infty))\,\mathrm{d}t -
T \mu((T, \infty))$. -/
theorem setIntegral_Iic_id_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in Iic T, x ∂μ = (∫ t in (0 : ℝ)..T, μ.real (Ioi t)) - T * μ.real (Ioi T) := by
  simpa using setIntegral_Iic_pow_eq hneg hT (n := 1) le_rfl

/-- Truncated second moment formula: for a probability measure $\mu$ on $[0, \infty)$ and $T \ge 0$,
$\int_{(-\infty, T]} x^2\,\mathrm{d}\mu(x) = \int_0^T 2 t \mu((t, \infty))\,\mathrm{d}t -
T^2 \mu((T, \infty))$. -/
theorem setIntegral_Iic_sq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in Iic T, x ^ 2 ∂μ =
      (∫ t in (0 : ℝ)..T, 2 * t * μ.real (Ioi t)) - T ^ 2 * μ.real (Ioi T) := by
  simpa using setIntegral_Iic_pow_eq hneg hT (n := 2) (by norm_num)

/-- Layer-cake identity for the rational power kernel $(x / (x + c))^p$: for a probability measure
$\mu$ on $[0, \infty)$ and $c > 0$, $p > 0$,
$\int (x / (x + c))^p\,\mathrm{d}\mu(x) =
\int_0^\infty \frac{p t^{p - 1}}{(t + 1)^{p + 1}} \mu((c t, \infty))\,\mathrm{d}t$. -/
theorem integral_div_add_rpow_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∫ x, (x / (x + c)) ^ p ∂μ =
      ∫ t in Ioi (0 : ℝ), p * t ^ (p - 1) / (t + 1) ^ (p + 1) * μ.real (Ioi (c * t)) := by
  let f : ℝ → ℝ := fun x ↦ (x / (x + c)) ^ p
  let f' : ℝ → ℝ := fun t ↦ c * p * t ^ (p - 1) / (t + c) ^ (p + 1)
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [zero_div, Real.zero_rpow hp.ne']
  have hderiv : ∀ t > (0 : ℝ), HasDerivAt f (f' t) t := fun t ht ↦ by
    have htc : 0 < t + c := by linarith
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / (x + c)) (c / (t + c) ^ 2) t := by
      have hd : HasDerivAt (fun x : ℝ ↦ x / (x + c))
          ((1 * (t + c) - t * 1) / (t + c) ^ 2) t :=
        (hasDerivAt_id t).fun_div ((hasDerivAt_id t).add_const c) htc.ne'
      rwa [show (1 * (t + c) - t * 1) / (t + c) ^ 2 = c / (t + c) ^ 2 by ring] at hd
    have hrpow := hdiv.rpow_const (p := p) (Or.inl (div_pos ht htc).ne')
    convert hrpow using 1
    dsimp only [f']
    rw [Real.div_rpow ht.le htc.le, Real.rpow_add htc, Real.rpow_one,
      Real.rpow_sub htc, Real.rpow_one]
    field_simp [htc.ne', (Real.rpow_pos_of_pos htc p).ne']
  have hf'_int : IntegrableOn f' (Ioi 0) volume := by
    have h1 : IntegrableOn f' (Ioc 0 c) volume := by
      refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1))).const_mul
          (c * p / c ^ (p + 1))).mono' (by fun_prop : Measurable f').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      dsimp only [f']
      have hnum : 0 ≤ c * p * t ^ (p - 1) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum
        (Real.rpow_pos_of_pos (by linarith) _).le)]
      calc c * p * t ^ (p - 1) / (t + c) ^ (p + 1)
          ≤ c * p * t ^ (p - 1) / c ^ (p + 1) :=
            div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos hc _)
              (Real.rpow_le_rpow hc.le (by linarith) (by linarith))
        _ = c * p / c ^ (p + 1) * t ^ (p - 1) := by ring
    have h2 : IntegrableOn f' (Ioi c) volume := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul
          (c * p)).mono' (by fun_prop : Measurable f').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : c < t)
      have ht0 : 0 < t := hc.trans ht
      dsimp only [f']
      have hnum : 0 ≤ c * p * t ^ (p - 1) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum
        (Real.rpow_pos_of_pos (by linarith) _).le)]
      calc c * p * t ^ (p - 1) / (t + c) ^ (p + 1)
          ≤ c * p * t ^ (p - 1) / t ^ (p + 1) :=
            div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos ht0 _)
              (Real.rpow_le_rpow ht0.le (by linarith) (by linarith))
        _ = c * p * t ^ (-2 : ℝ) := by rw [mul_div_assoc, ← Real.rpow_sub ht0]; ring_nf
    rw [← Ioc_union_Ioi_eq_Ioi hc.le]; exact h1.union h2
  have hint_iv : ∀ x ≥ 0, IntervalIntegrable f' volume 0 x := fun x hx ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hf'_int.mono_set Ioc_subset_Ioi_self)
  have hftc : ∀ x ≥ 0, f x = ∫ t in (0 : ℝ)..x, f' t := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [hf0]
    · have hcont : ContinuousOn f (Icc 0 x) := by
        refine ContinuousOn.rpow_const
          (continuousOn_id.div (continuousOn_id.add continuousOn_const)
            fun t ht ↦ by linarith [ht.1])
          fun t _ ↦ Or.inr hp.le
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont
        (fun t ht ↦ hderiv t ht.1) (hint_iv x hx), hf0, sub_zero]
  have hint_prod := integrableOn_mul_measureReal_Ioi (μ := μ) hf'_int
  rw [(integral_eq_integral_deriv_mul_measureReal_Ioi hneg hftc hint_iv hint_prod).2]
  have hcov := integral_comp_mul_left_Ioi' (g := fun s ↦ f' s * μ.real (Ioi s)) 0 hc
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hcov; rw [← hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  dsimp only [f']
  rw [show c * t + c = c * (t + 1) by ring, Real.mul_rpow hc.le ht.le,
    Real.mul_rpow hc.le (by positivity : (0 : ℝ) ≤ t + 1)]
  have hc_pow : c * c * c ^ (p - 1) = c ^ (p + 1) := by
    rw [Real.rpow_sub hc, Real.rpow_add hc, Real.rpow_one]; field_simp [hc.ne']
  rw [show c * (c * p * (c ^ (p - 1) * t ^ (p - 1)) / (c ^ (p + 1) * (t + 1) ^ (p + 1)) *
      μ.real (Ioi (c * t))) =
      ((c * c * c ^ (p - 1)) / c ^ (p + 1)) *
        (p * t ^ (p - 1) / (t + 1) ^ (p + 1) * μ.real (Ioi (c * t))) by ring,
    hc_pow, div_self (Real.rpow_pos_of_pos hc _).ne', one_mul]

/-- Layer-cake identity for the truncated ratio kernel $(x / \max(x, c))^p$: for a probability
measure $\mu$ on $[0, \infty)$ and $c > 0$, $p > 0$,
$\int (x / \max(x, c))^p\,\mathrm{d}\mu(x) =
\int_{(0, 1]} p t^{p - 1} \mu((c t, \infty))\,\mathrm{d}t$. -/
theorem integral_div_max_rpow_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∫ x, (x / max x c) ^ p ∂μ =
      ∫ t in Ioc (0 : ℝ) 1, p * t ^ (p - 1) * μ.real (Ioi (c * t)) := by
  let f : ℝ → ℝ := fun x ↦ (min x c / c) ^ p
  let f' : ℝ → ℝ := (Ioc (0 : ℝ) c).indicator (fun t ↦ p * c ^ (-p) * t ^ (p - 1))
  have hint_c : IntegrableOn (fun t : ℝ ↦ p * c ^ (-p) * t ^ (p - 1)) (Ioc 0 c) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1))).const_mul _
  have hint_iv : ∀ x ≥ 0, IntervalIntegrable f' volume 0 x := fun x hx ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr <| by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc]
      exact hint_c.mono_set inter_subset_left
  have hftc : ∀ x ≥ 0, f x = ∫ t in (0 : ℝ)..x, f' t := fun x hx ↦ by
    rw [intervalIntegral.integral_of_le hx]; dsimp only [f, f']
    rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self,
      ← intervalIntegral.integral_of_le (le_min hx hc.le), intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
      Real.zero_rpow hp.ne', sub_zero, Real.div_rpow (le_min hx hc.le) hc.le, Real.rpow_neg hc.le]
    field_simp [hp.ne', (Real.rpow_pos_of_pos hc p).ne']
  have hint_prod : IntegrableOn (fun t ↦ f' t * μ.real (Ioi t)) (Ioi 0) volume := by
    have hind : IntegrableOn
        ((Ioc (0 : ℝ) c).indicator (fun t ↦ p * c ^ (-p) * t ^ (p - 1) * μ.real (Ioi t)))
        (Ioi 0) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
      exact integrableOn_mul_measureReal_Ioi hint_c
    exact hind.congr_fun (fun t _ ↦ by
      dsimp only [f']; by_cases h : t ∈ Ioc (0 : ℝ) c <;> simp [h]) measurableSet_Ioi
  have hae : (fun x : ℝ ↦ (x / max x c) ^ p) =ᵐ[μ] f := by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hneg] with x _
    dsimp only [f]
    rcases le_total x c with hxc | hcx
    · rw [max_eq_right hxc, min_eq_left hxc]
    · rw [max_eq_left hcx, min_eq_right hcx, div_self (hc.trans_le hcx).ne', div_self hc.ne']
  rw [integral_congr_ae hae,
    (integral_eq_integral_deriv_mul_measureReal_Ioi hneg hftc hint_iv hint_prod).2,
    setIntegral_congr_fun measurableSet_Ioi
      (g := (Ioc (0 : ℝ) c).indicator (fun t ↦ p * c ^ (-p) * t ^ (p - 1) * μ.real (Ioi t)))
      (fun t _ ↦ by dsimp only [f']; by_cases h : t ∈ Ioc (0 : ℝ) c <;> simp [h]),
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hc.le]
  have hcov := intervalIntegral.smul_integral_comp_mul_left
    (f := fun s ↦ p * c ^ (-p) * s ^ (p - 1) * μ.real (Ioi s)) (a := 0) (b := 1) c
  rw [mul_zero, mul_one, smul_eq_mul] at hcov
  rw [← hcov, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [Real.mul_rpow hc.le ht.1.le]
  have hcp : c * c ^ (-p) * c ^ (p - 1) = 1 := by
    rw [show c * c ^ (-p) = c ^ (1 : ℝ) * c ^ (-p) by rw [Real.rpow_one],
      ← Real.rpow_add hc, ← Real.rpow_add hc, show (1 : ℝ) + -p + (p - 1) = 0 by ring,
      Real.rpow_zero]
  calc c * (p * c ^ (-p) * (c ^ (p - 1) * t ^ (p - 1)) * μ.real (Ioi (c * t)))
      = (c * c ^ (-p) * c ^ (p - 1)) * (p * t ^ (p - 1) * μ.real (Ioi (c * t))) := by ring
    _ = p * t ^ (p - 1) * μ.real (Ioi (c * t)) := by rw [hcp, one_mul]

/-! ### 2. Laplace Transform Smoothness, Derivatives, and Antitone Properties -/

/-- For a probability measure $\mu$ on $[0, \infty)$, $u > 0$, and $k \in \mathbb{N}$,
$x \mapsto x^k \mathrm{e}^{-u x}$ is $\mu$-integrable. -/
theorem integrable_pow_mul_exp_neg_mul_of_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-u * x)) μ :=
  integrable_pow_mul_exp_neg_mul_aux hneg hu k

/-- Differentiation under the integral sign for Laplace moments: for a probability measure $\mu$ on
$[0, \infty)$, $u > 0$, and $k \in \mathbb{N}$, the derivative of
$s \mapsto \int x^k \mathrm{e}^{-s x}\,\mathrm{d}\mu(x)$ at $u$ equals
$-\int x^{k+1} \mathrm{e}^{-u x}\,\mathrm{d}\mu(x)$. -/
theorem hasDerivAt_integral_pow_mul_exp_neg_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, x ^ k * Real.exp (-s * x) ∂μ)
      (-(∫ x, x ^ (k + 1) * Real.exp (-u * x) ∂μ)) u := by
  let F : ℝ → ℝ → ℝ := fun s x ↦ x ^ k * Real.exp (-s * x)
  let F' : ℝ → ℝ → ℝ := fun s x ↦ -(x ^ (k + 1) * Real.exp (-s * x))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun x ↦ x ^ (k + 1) * Real.exp (-(u / 2) * x))
    (isOpen_Ioi.mem_nhds (half_lt_self hu))
    (Eventually.of_forall fun s ↦
      ((continuous_pow k).mul ((continuous_const.mul continuous_id).rexp)).aestronglyMeasurable)
    (integrable_pow_mul_exp_neg_mul_of_pos hneg hu k)
    (((continuous_pow (k + 1)).mul
      ((continuous_const.mul continuous_id).rexp)).neg.aestronglyMeasurable)
    ((ae_nonneg_of_measure_Iio_zero hneg).mono fun x hx s (hs : u / 2 < s) ↦ by
      dsimp only [F']
      rw [norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg hx _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hx _))
    (integrable_pow_mul_exp_neg_mul_of_pos hneg (half_pos hu) (k + 1))
    (ae_of_all _ fun x s _ ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * x)) (Real.exp (-s * x) * (-x)) s :=
        (by simpa using ((hasDerivAt_id s).neg).mul_const x :
          HasDerivAt (fun r : ℝ ↦ -r * x) (-x) s).exp
      convert he.const_mul (x ^ k) using 1; dsimp only [F']; rw [pow_succ]; ring)).2
  simpa only [F', integral_neg] using hres

/-- Tail integral representation for Laplace moments: for a probability measure $\mu$ on
$[0, \infty)$ and $u > 0$, if $k \ge 1$ or $\mu(\{0\}) = 0$, then
$\int x^k \mathrm{e}^{-u x}\,\mathrm{d}\mu(x) =
\int_u^\infty \left(\int x^{k+1} \mathrm{e}^{-v x}\,\mathrm{d}\mu(x)\right)\,\mathrm{d}v$. -/
theorem integral_pow_mul_exp_neg_mul_eq_integral_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 1 ≤ k ∨ μ {0} = 0) :
    ∫ x, x ^ k * Real.exp (-u * x) ∂μ =
      ∫ v in Ioi u, ∫ x, x ^ (k + 1) * Real.exp (-v * x) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi u)
  let g : ℝ → ℝ → ℝ := fun v x ↦ x ^ (k + 1) * Real.exp (-v * x)
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (ν.prod μ) :=
    ((continuous_snd.pow (k + 1)).mul
      ((continuous_fst.neg.mul continuous_snd).rexp)).aestronglyMeasurable
  have h_row (x : ℝ) (hx : 0 < x) :
      Integrable (fun v : ℝ ↦ g v x) ν ∧ ∫ v, g v x ∂ν = x ^ k * Real.exp (-u * x) := by
    have hcongr : (fun v : ℝ ↦ g v x) = fun v ↦ x ^ (k + 1) * Real.exp ((-x) * v) := by
      ext v; dsimp only [g]; ring_nf
    refine ⟨hcongr ▸ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) u).const_mul _, ?_⟩
    change ∫ v in Ioi u, g v x = x ^ k * Real.exp (-u * x)
    rw [hcongr, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hx) u, pow_succ,
      show (-x) * u = -u * x by ring]
    field_simp [hx.ne']
  have h_ae_row : ∀ᵐ x ∂μ,
      Integrable (fun v : ℝ ↦ g v x) ν ∧ ∫ v, g v x ∂ν = x ^ k * Real.exp (-u * x) := by
    rcases hk with hk1 | hμ0
    · filter_upwards [ae_nonneg_of_measure_Iio_zero hneg] with x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · have hg0 : (fun v : ℝ ↦ g v 0) = fun _ ↦ (0 : ℝ) := by
          ext v; dsimp only [g]; rw [zero_pow (Nat.succ_ne_zero k), zero_mul]
        exact ⟨hg0 ▸ integrable_zero _ _ _, by
          rw [hg0, integral_zero, zero_pow (by omega : k ≠ 0), zero_mul]⟩
      · exact h_row x hx_pos
    · have hne0 : ∀ᵐ x ∂μ, x ≠ 0 := by simpa [ae_iff] using hμ0
      exact ((ae_nonneg_of_measure_Iio_zero hneg).and hne0).mono fun x ⟨hx, hx0⟩ ↦
        h_row x (lt_of_le_of_ne hx hx0.symm)
  have hg_int : Integrable (Function.uncurry g) (ν.prod μ) := by
    refine (integrable_prod_iff' hg_meas).mpr ⟨h_ae_row.mono fun _ h ↦ h.1,
      (integrable_pow_mul_exp_neg_mul_of_pos hneg hu k).norm.congr ?_⟩
    filter_upwards [ae_nonneg_of_measure_Iio_zero hneg, h_ae_row] with x hx hrow
    change ‖x ^ k * Real.exp (-u * x)‖ = ∫ v, ‖g v x‖ ∂ν
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx k) (Real.exp_nonneg _)),
      ← hrow.2]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx _) (Real.exp_nonneg _))])
  have hswap := integral_integral_swap hg_int
  rw [integral_congr_ae (h_ae_row.mono fun _ h ↦ h.2)] at hswap
  exact hswap.symm

/-- For every $k \in \mathbb{N}$, the weighted Laplace moment
$u \mapsto \int x^k \mathrm{e}^{-u x}\,\mathrm{d}\mu(x)$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_integral_pow_mul_exp_neg_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) (k : ℕ) :
    AntitoneOn (fun u : ℝ ↦ ∫ x, x ^ k * Real.exp (-u * x) ∂μ) (Ioi 0) := fun u hu v hv huv ↦ by
  refine integral_mono_ae (integrable_pow_mul_exp_neg_mul_of_pos hneg hv k)
    (integrable_pow_mul_exp_neg_mul_of_pos hneg hu k) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hneg] with x hx
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hx k)

/-- If $\mu$ assigns positive mass to $(0, \infty)$, then every weighted Laplace moment
$\int x^k \mathrm{e}^{-u x}\,\mathrm{d}\mu(x)$ is strictly positive for all $u > 0$ and
$k \in \mathbb{N}$. -/
theorem integral_pow_mul_exp_neg_mul_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Iio 0) = 0) (hpos : μ (Ioi 0) ≠ 0) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    0 < ∫ x, x ^ k * Real.exp (-u * x) ∂μ := by
  have hint := integrable_pow_mul_exp_neg_mul_of_pos hneg hu k
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ k * Real.exp (-u * x) :=
    (ae_nonneg_of_measure_Iio_zero hneg).mono fun x hx ↦
      mul_nonneg (pow_nonneg hx k) (Real.exp_nonneg _)
  refine (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr ?_
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ ↦ x ^ k * Real.exp (-u * x)) :=
    fun x hx ↦ mul_ne_zero (pow_pos hx k).ne' (Real.exp_pos _).ne'
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono hsub)

end ProbabilityTheory

end
