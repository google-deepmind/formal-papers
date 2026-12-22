module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Truncated and Full-Line Mézard–Parisi Cavity Operators and Entropy

This module develops the truncated and full-line Mézard–Parisi cavity integral operators, their
fixed-point solution predicates, automatic regularity and super-exponential tail decay for all
pseudo-dimensions $d \ge 1$, and the associated cavity entropy functionals via `Real.negMulLog`.

## Main declarations

- `ProbabilityTheory.truncatedCavityLIntegral`, `ProbabilityTheory.truncatedCavityOp`: extended
  Lebesgue integral and junk-free truncated cavity operator on $[-\lambda, \lambda]$.
- `ProbabilityTheory.IsTruncatedCavitySolution`,
  `ProbabilityTheory.isTruncatedCavitySolution_one_two_thirds_mul_log_two`: fixed-point predicate on
  $[-\lambda, \lambda]$, explicit smooth positive-measure witness, and automatic regularity.
- `ProbabilityTheory.cavityLIntegral`, `ProbabilityTheory.cavityOp`: extended Lebesgue integral
  and junk-free full-line Mézard–Parisi cavity operator on $\mathbb{R}$.
- `ProbabilityTheory.IsCavitySolution`, `ProbabilityTheory.isCavitySolution_iff_integrableOn`,
  `ProbabilityTheory.isCavitySolution_one_inv_one_add_exp`: full-line cavity fixed-point predicate,
  unconditional Bochner-integrability equivalence, and $d = 1$ logistic solution.
- `ProbabilityTheory.IsCavitySolution.le_exp_neg_mul_rpow`,
  `ProbabilityTheory.IsCavitySolution.tendsto_atTop`,
  `ProbabilityTheory.IsCavitySolution.tendsto_atBot`: super-exponential right- and left-tail bounds
  and boundary limits $\lim_{x \to +\infty} f(x) = 0$, $\lim_{x \to -\infty} f(x) = 1$ for
  $d \ge 1$.
- `ProbabilityTheory.truncatedCavityEntropy`, `ProbabilityTheory.cavityEntropy`,
  `ProbabilityTheory.IsTruncatedCavitySolution.integrableOn_negMulLog`,
  `ProbabilityTheory.IsCavitySolution.integrable_negMulLog`: truncated and full-line cavity entropy
  functionals and automatic Bochner integrability for cavity solutions.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section TruncatedCavity

/-- Extended Lebesgue integral $\int_{[-x, \lambda]} (d (x + y)^{d - 1} f(y))_+ \, dy \in
[0, \infty]$ appearing inside the truncated Mézard–Parisi cavity operator for
$d, \lambda \in \mathbb{R}$. -/
noncomputable def truncatedCavityLIntegral (d lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Icc (-x) lam, ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y)

/-- Pointwise evaluation formula for `truncatedCavityLIntegral`. -/
@[simp, grind =]
lemma truncatedCavityLIntegral_apply (d lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncatedCavityLIntegral d lam f x =
      ∫⁻ y in Icc (-x) lam, ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y) := rfl

/-- Function-level unfolding of `truncatedCavityLIntegral`. -/
lemma truncatedCavityLIntegral_def (d lam : ℝ) (f : ℝ → ℝ) :
    truncatedCavityLIntegral d lam f =
      fun x ↦ ∫⁻ y in Icc (-x) lam, ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y) := rfl

/-- Junk-free truncated Mézard–Parisi cavity operator
$(T_{d, \lambda} f)(x) = \exp(-\int_{[-x, \lambda]} (d (x + y)^{d - 1} f(y))_+ \, dy)$, evaluating
to $0$ when `truncatedCavityLIntegral` equals $\infty$. -/
noncomputable def truncatedCavityOp (d lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if truncatedCavityLIntegral d lam f x = ⊤ then 0
  else exp (-(truncatedCavityLIntegral d lam f x).toReal)

/-- Pointwise evaluation formula for `truncatedCavityOp`. -/
@[simp, grind =]
lemma truncatedCavityOp_apply (d lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncatedCavityOp d lam f x =
      if truncatedCavityLIntegral d lam f x = ⊤ then 0
      else exp (-(truncatedCavityLIntegral d lam f x).toReal) := rfl

/-- Function-level unfolding of `truncatedCavityOp`. -/
lemma truncatedCavityOp_def (d lam : ℝ) (f : ℝ → ℝ) :
    truncatedCavityOp d lam f =
      fun x ↦ if truncatedCavityLIntegral d lam f x = ⊤ then 0
        else exp (-(truncatedCavityLIntegral d lam f x).toReal) := rfl

/-- Evaluating `truncatedCavityOp` on the zero function yields identically `1`. -/
lemma truncatedCavityOp_zero_fun (d lam x : ℝ) : truncatedCavityOp d lam 0 x = 1 := by
  simp [truncatedCavityOp_apply, truncatedCavityLIntegral_apply]

/-- Every value of `truncatedCavityOp d lam f x` lies in `[0, 1]`. -/
lemma truncatedCavityOp_mem_Icc (d lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncatedCavityOp d lam f x ∈ Icc 0 1 := by
  rw [truncatedCavityOp_apply]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

/-- For `x ≤ -lam`, the integration interval `[-x, lam]` has zero Lebesgue measure and
`truncatedCavityOp` evaluates to `1`. -/
lemma truncatedCavityOp_of_le_neg (d lam : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ -lam) :
    truncatedCavityOp d lam f x = 1 := by
  have hnull : volume.restrict (Icc (-x) lam) = 0 := Measure.restrict_eq_zero.mpr <| by
    rcases hx.lt_or_eq with hlt | heq
    · rw [Icc_eq_empty (by linarith)]; exact measure_empty
    · rw [heq, neg_neg]; simp
  simp [truncatedCavityOp_apply, truncatedCavityLIntegral_apply, hnull]

/-- `truncatedCavityOp d lam` on $[-\lambda, \lambda]$ depends only on the values of $f$ on
$[-\lambda, \lambda]$. -/
theorem truncatedCavityOp_congr_eqOn (d lam : ℝ) {f₁ f₂ : ℝ → ℝ}
    (heq : EqOn f₁ f₂ (Icc (-lam) lam)) :
    EqOn (truncatedCavityOp d lam f₁) (truncatedCavityOp d lam f₂) (Icc (-lam) lam) := by
  intro x hx
  have hsub : Icc (-x) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx.2) le_rfl
  have hlint : truncatedCavityLIntegral d lam f₁ x = truncatedCavityLIntegral d lam f₂ x :=
    setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by rw [heq (hsub hy)]
  simp only [truncatedCavityOp_apply, hlint]

/-- Any measurable $[0, 1]$-valued function on $[-\lambda, \lambda]$ is Bochner integrable on
$[-\lambda, \lambda]$. -/
theorem integrableOn_Icc_of_mem_Icc {lam : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ x ∈ Icc (-lam) lam, f x ∈ Icc 0 1) :
    IntegrableOn f (Icc (-lam) lam) volume := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-lam) lam) volume :=
    continuousOn_const.integrableOn_Icc
  have hbdd : ∀ᵐ y ∂volume.restrict (Icc (-lam) lam), ‖f y‖ ≤ 1 :=
    (ae_restrict_iff' measurableSet_Icc).mpr <| Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_range y hy).1]; exact (hf_range y hy).2
  simpa only [IntegrableOn, mul_one] using h1.integrable.bdd_mul hf_meas hbdd

private lemma integrableOn_truncatedKernel_of_bounded {d a b : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    {C : ℝ} (hf_bdd : ∀ y ∈ Icc a b, |f y| ≤ C) (x : ℝ) :
    IntegrableOn (fun y ↦ d * (x + y) ^ (d - 1) * f y) (Icc a b) volume := by
  have hcont : ContinuousOn (fun y : ℝ ↦ d * (x + y) ^ (d - 1)) (Icc a b) :=
    (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr hd))).continuousOn
  have hint_ker : IntegrableOn (fun y : ℝ ↦ d * (x + y) ^ (d - 1)) (Icc a b) volume :=
    hcont.integrableOn_Icc
  have hbdd_ae : ∀ᵐ y ∂volume.restrict (Icc a b), ‖f y‖ ≤ max C 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun y hy ↦
      (Real.norm_eq_abs _).trans_le ((hf_bdd y hy).trans (le_max_left C 0))
  have hmul : Integrable (fun y ↦ f y * (d * (x + y) ^ (d - 1))) (volume.restrict (Icc a b)) :=
    hint_ker.integrable.bdd_mul hf_meas hbdd_ae
  simpa only [IntegrableOn, mul_comm (f _)] using hmul

/-- For $d \ge 1$, measurable $[0, 1]$-valued $f$ on $[-\lambda, \lambda]$, and
$x \in [-\lambda, \lambda]$, the truncated cavity kernel $y \mapsto d (x + y)^{d - 1} f(y)$ is
Bochner integrable on $[-x, \lambda]$. -/
theorem integrableOn_truncatedCavityKernel {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    IntegrableOn (fun y ↦ d * (x + y) ^ (d - 1) * f y) (Icc (-x) lam) volume := by
  have hsub : Icc (-x) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx.2) le_rfl
  refine integrableOn_truncatedKernel_of_bounded (C := 1) hd
    (hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) (fun y hy ↦ ?_) x
  rw [abs_of_nonneg (hf_range y (hsub hy)).1]
  exact (hf_range y (hsub hy)).2

/-- Interval integrability of the truncated cavity kernel $y \mapsto d (x + y)^{d - 1} f(y)$ on
$[-x, \lambda]$ for $d \ge 1$, measurable $[0, 1]$-valued $f$ on $[-\lambda, \lambda]$, and
$x \in [-\lambda, \lambda]$. -/
theorem intervalIntegrable_truncatedCavityKernel {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    IntervalIntegrable (fun y ↦ d * (x + y) ^ (d - 1) * f y) volume (-x) lam := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hx.1])]
  exact (integrableOn_truncatedCavityKernel hd hf_meas hf_range hx).mono_set Ioc_subset_Icc_self

/-- Set-integral representation of `truncatedCavityOp` over $[-x, \lambda]$ for $d \ge 1$,
$x \in [-\lambda, \lambda]$, and measurable $[0, 1]$-valued $f$ on $[-\lambda, \lambda]$. -/
theorem truncatedCavityOp_eq_setIntegral {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    truncatedCavityOp d lam f x =
      exp (- ∫ y in Icc (-x) lam, d * (x + y) ^ (d - 1) * f y) := by
  have hsub : Icc (-x) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx.2) le_rfl
  have hint := integrableOn_truncatedCavityKernel hd hf_meas hf_range hx
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-x) lam)] fun y ↦ d * (x + y) ^ (d - 1) * f y :=
    (ae_restrict_iff' measurableSet_Icc).mpr <| Eventually.of_forall fun y hy ↦
      mul_nonneg (mul_nonneg (zero_le_one.trans hd)
        (rpow_nonneg (by linarith [hy.1]) _)) (hf_range y (hsub hy)).1
  rw [truncatedCavityOp_apply, truncatedCavityLIntegral_apply,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrable hnn,
    ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Interval-integral representation of `truncatedCavityOp` for $d \ge 1$,
$x \in [-\lambda, \lambda]$, and measurable $[0, 1]$-valued $f$ on $[-\lambda, \lambda]$. -/
theorem truncatedCavityOp_eq_intervalIntegral {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    truncatedCavityOp d lam f x =
      exp (- ∫ y in (-x)..lam, d * (x + y) ^ (d - 1) * f y) := by
  rw [truncatedCavityOp_eq_setIntegral hd hf_meas hf_range hx,
    intervalIntegral.integral_of_le (by linarith [hx.1]), integral_Icc_eq_integral_Ioc]

/-- Full-line $\mathbf{1}_{[-x, \lambda]}$-indicator integral representation of
`truncatedCavityOp d lam f x` for $d \ge 1$, $x \in [-\lambda, \lambda]$, and measurable
$[0, 1]$-valued $f$ on $[-\lambda, \lambda]$. -/
theorem truncatedCavityOp_eq_integral_indicator_Icc {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    truncatedCavityOp d lam f x =
      exp (- ∫ y : ℝ, (Icc (-x) lam).indicator (fun y ↦ d * (x + y) ^ (d - 1) * f y) y) := by
  rw [truncatedCavityOp_eq_setIntegral hd hf_meas hf_range hx, integral_indicator measurableSet_Icc]

private lemma integrableOn_indicatorKernel_Icc {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    IntegrableOn (fun y ↦ (Ici (0 : ℝ)).indicator (fun u ↦ d * u ^ (d - 1)) (x + y) * f y)
      (Icc (-lam) lam) volume ∧
    ∫ y in Icc (-lam) lam, (Ici (0 : ℝ)).indicator (fun u ↦ d * u ^ (d - 1)) (x + y) * f y =
      ∫ y in Icc (-x) lam, d * (x + y) ^ (d - 1) * f y := by
  have hle : -x ≤ lam := by linarith [hx.1]
  have hsplit : Icc (-lam) lam = Ico (-lam) (-x) ∪ Icc (-x) lam :=
    (Ico_union_Icc_eq_Icc (by linarith [hx.2]) hle).symm
  have hdisj : Disjoint (Ico (-lam) (-x)) (Icc (-x) lam) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge hy2.1 hy1.2
  have hint2 : IntegrableOn
      (fun y ↦ (Ici (0 : ℝ)).indicator (fun u ↦ d * u ^ (d - 1)) (x + y) * f y)
      (Icc (-x) lam) volume :=
    (integrableOn_truncatedCavityKernel hd hf_meas hf_range hx).congr_fun
      (fun y hy ↦ by rw [indicator_of_mem (mem_Ici.mpr (by linarith [hy.1]))])
      measurableSet_Icc
  have hzero1 : EqOn (fun y ↦ (Ici (0 : ℝ)).indicator (fun u ↦ d * u ^ (d - 1)) (x + y) * f y)
      (fun _ ↦ 0) (Ico (-lam) (-x)) := fun y hy ↦ by
    dsimp only; rw [indicator_of_notMem (fun h ↦ by linarith [mem_Ici.mp h, hy.2]), zero_mul]
  have hint1 : IntegrableOn
      (fun y ↦ (Ici (0 : ℝ)).indicator (fun u ↦ d * u ^ (d - 1)) (x + y) * f y)
      (Ico (-lam) (-x)) volume :=
    (integrableOn_zero (s := Ico (-lam) (-x))).congr_fun hzero1.symm measurableSet_Ico
  refine ⟨hsplit ▸ IntegrableOn.union hint1 hint2, ?_⟩
  rw [hsplit, setIntegral_union hdisj measurableSet_Icc hint1 hint2,
    setIntegral_congr_fun measurableSet_Ico hzero1, integral_zero, zero_add]
  exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
    rw [indicator_of_mem (mem_Ici.mpr (by linarith [hy.1]))]

/-- Indicator-integral representation of `truncatedCavityOp d lam f x` over $[-\lambda, \lambda]$
for $d \ge 1$ and $x \in [-\lambda, \lambda]$. -/
theorem truncatedCavityOp_eq_integral_indicator {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    truncatedCavityOp d lam f x =
      exp (- ∫ y in Icc (-lam) lam,
        (Ici (0 : ℝ)).indicator (fun u ↦ d * u ^ (d - 1)) (x + y) * f y) := by
  rw [truncatedCavityOp_eq_setIntegral hd hf_meas hf_range hx,
    (integrableOn_indicatorKernel_Icc hd hf_meas hf_range hx).2]

/-- Predicate that $f : \mathbb{R} \to \mathbb{R}$ solves the truncated Mézard–Parisi cavity
equation on $[-\lambda, \lambda]$: $f$ is almost-everywhere strongly measurable on
$[-\lambda, \lambda]$, takes values in $[0, 1]$ on $[-\lambda, \lambda]$, and satisfies
$f(x) = (T_{d, \lambda} f)(x)$ for every $x \in [-\lambda, \lambda]$. -/
def IsTruncatedCavitySolution (d lam : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)) ∧
    (∀ x ∈ Icc (-lam) lam, f x ∈ Icc 0 1) ∧
    ∀ x ∈ Icc (-lam) lam, f x = truncatedCavityOp d lam f x

/-- Unfolding equivalence for `IsTruncatedCavitySolution`. -/
@[simp, grind =]
lemma isTruncatedCavitySolution_iff (d lam : ℝ) (f : ℝ → ℝ) :
    IsTruncatedCavitySolution d lam f ↔
      AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)) ∧
        (∀ x ∈ Icc (-lam) lam, f x ∈ Icc 0 1) ∧
        ∀ x ∈ Icc (-lam) lam, f x = truncatedCavityOp d lam f x := Iff.rfl

/-- A truncated cavity solution is almost-everywhere strongly measurable on $[-\lambda, \lambda]$.
-/
lemma IsTruncatedCavitySolution.aestronglyMeasurable {d lam : ℝ} {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution d lam f) :
    AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)) := hf.1

/-- A truncated cavity solution maps $[-\lambda, \lambda]$ into `[0, 1]`. -/
lemma IsTruncatedCavitySolution.mem_Icc {d lam : ℝ} {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution d lam f) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    f x ∈ Icc 0 1 := hf.2.1 x hx

/-- Fixed-point identity `f x = truncatedCavityOp d lam f x` for `x ∈ [−lam, lam]`. -/
lemma IsTruncatedCavitySolution.fixed_point {d lam : ℝ} {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution d lam f) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    f x = truncatedCavityOp d lam f x := hf.2.2 x hx

/-- Left-endpoint boundary evaluation $f(-\lambda) = 1$ for every truncated cavity solution when
$\lambda \ge 0$. -/
theorem IsTruncatedCavitySolution.eval_neg_eq_one {d lam : ℝ} (hlam : 0 ≤ lam) {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution d lam f) : f (-lam) = 1 :=
  (hf.fixed_point ⟨le_rfl, by linarith⟩).trans (truncatedCavityOp_of_le_neg d lam f le_rfl)

/-- Every truncated cavity solution is Bochner integrable on $[-\lambda, \lambda]$. -/
theorem IsTruncatedCavitySolution.integrableOn {d lam : ℝ} {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution d lam f) :
    IntegrableOn f (Icc (-lam) lam) volume :=
  integrableOn_Icc_of_mem_Icc hf.aestronglyMeasurable hf.2.1

/-- Every truncated cavity solution is strictly positive on $[-\lambda, \lambda]$ for $d \ge 1$. -/
theorem IsTruncatedCavitySolution.pos_on {d lam : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution d lam f) {x : ℝ} (hx : x ∈ Icc (-lam) lam) : 0 < f x := by
  rw [hf.fixed_point hx,
    truncatedCavityOp_eq_intervalIntegral hd hf.aestronglyMeasurable hf.2.1 hx]
  exact exp_pos _

/-- Every truncated cavity solution is antitone (non-increasing) on $[-\lambda, \lambda]$ for all
$d \ge 1$. -/
theorem IsTruncatedCavitySolution.antitoneOn {d lam : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution d lam f) :
    AntitoneOn f (Icc (-lam) lam) := by
  intro x₁ hx₁ x₂ hx₂ hxle
  rw [hf.fixed_point hx₁, hf.fixed_point hx₂,
    truncatedCavityOp_eq_integral_indicator hd hf.aestronglyMeasurable hf.2.1 hx₁,
    truncatedCavityOp_eq_integral_indicator hd hf.aestronglyMeasurable hf.2.1 hx₂]
  refine exp_le_exp.mpr (neg_le_neg ?_)
  refine setIntegral_mono_on
    (integrableOn_indicatorKernel_Icc hd hf.aestronglyMeasurable hf.2.1 hx₁).1
    (integrableOn_indicatorKernel_Icc hd hf.aestronglyMeasurable hf.2.1 hx₂).1
    measurableSet_Icc fun y hy ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (hf.mem_Icc hy).1
  by_cases h1 : 0 ≤ x₁ + y
  · have h2 : 0 ≤ x₂ + y := by linarith
    rw [indicator_of_mem (mem_Ici.mpr h1), indicator_of_mem (mem_Ici.mpr h2)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow h1 (by linarith) (sub_nonneg.mpr hd)) (zero_le_one.trans hd)
  · rw [indicator_of_notMem (mt mem_Ici.mp h1)]
    by_cases h2 : 0 ≤ x₂ + y
    · rw [indicator_of_mem (mem_Ici.mpr h2)]
      exact mul_nonneg (zero_le_one.trans hd) (rpow_nonneg h2 _)
    · rw [indicator_of_notMem (mt mem_Ici.mp h2)]

private lemma logistic_antideriv_hasDerivAt (c y : ℝ) :
    HasDerivAt (fun w : ℝ ↦ - log (1 + exp (- c * w))) (c / (1 + exp (c * y))) y := by
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 + exp (- c * w)) (exp (- c * y) * (- c * 1)) y :=
    (((hasDerivAt_id' y).const_mul (-c)).exp).const_add 1
  convert (h1.log (by positivity)).neg using 1
  rw [show exp (- c * y) = (exp (c * y))⁻¹ by rw [neg_mul, exp_neg]]
  have : exp (c * y) ≠ 0 := (exp_pos _).ne'
  field_simp; ring

/-- Non-degenerate positive witness on an interval of strictly positive Lebesgue measure: at
$d = 1$ and $\lambda = \frac{2}{3} \log 2 > 0$, the smooth logistic profile
$x \mapsto \frac{3 / 2}{1 + \exp(3 x / 2)}$ satisfies `IsTruncatedCavitySolution 1 lam`. -/
theorem isTruncatedCavitySolution_one_two_thirds_mul_log_two :
    IsTruncatedCavitySolution 1 (2 / 3 * log 2)
      (fun x ↦ (3 / 2) / (1 + exp (3 / 2 * x))) := by
  set c : ℝ := 3 / 2; set lam : ℝ := 2 / 3 * log 2
  set f : ℝ → ℝ := fun x ↦ c / (1 + exp (c * x))
  have hcont : Continuous f :=
    continuous_const.div
      (continuous_const.add (continuous_exp.comp (continuous_const.mul continuous_id)))
      fun y ↦ (by positivity : 0 < 1 + exp (c * y)).ne'
  have hclam : - c * lam = - log 2 := by dsimp [c, lam]; ring
  have hexp_lam : exp (- c * lam) = 2⁻¹ := by rw [hclam, exp_neg, exp_log zero_lt_two]
  have hrange : ∀ x ∈ Icc (-lam) lam, f x ∈ Icc 0 1 := fun x hx ↦ by
    refine ⟨by dsimp [f, c]; positivity, (div_le_one (by positivity)).mpr ?_⟩
    have hcx : - log 2 ≤ c * x := by
      have : - c * lam ≤ c * x := by dsimp [c]; linarith [hx.1]
      linarith
    have hle := exp_le_exp.mpr hcx
    rw [exp_neg, exp_log zero_lt_two] at hle; dsimp [c]; linarith
  refine ⟨hcont.aestronglyMeasurable, hrange, fun x hx ↦ ?_⟩
  rw [truncatedCavityOp_eq_intervalIntegral le_rfl hcont.aestronglyMeasurable hrange hx,
    show (fun y : ℝ ↦ 1 * (x + y) ^ ((1 : ℝ) - 1) * f y) = f by ext y; simp [f],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w : ℝ ↦ - log (1 + exp (- c * w)))
      (fun y _ ↦ logistic_antideriv_hasDerivAt c y) (hcont.intervalIntegrable (-x) lam)]
  have hsub : - (- log (1 + exp (- c * lam)) - - log (1 + exp (- c * -x))) =
      log c - log (1 + exp (c * x)) := by
    rw [show 1 + exp (- c * lam) = c by rw [hexp_lam]; dsimp [c]; norm_num,
      show - c * -x = c * x by ring]; ring
  rw [hsub, exp_sub, exp_log (by dsimp [c]; positivity), exp_log (by positivity)]

/-- Positive witness at $\lambda = 0$: the constant $1$ function satisfies
`IsTruncatedCavitySolution d 0`. -/
theorem isTruncatedCavitySolution_const_one_zero (d : ℝ) :
    IsTruncatedCavitySolution d 0 (fun _ ↦ 1) := by
  refine ⟨aestronglyMeasurable_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun x hx ↦ ?_⟩
  have hx0 : x = 0 := by linarith [hx.1, hx.2]
  subst hx0
  exact (truncatedCavityOp_of_le_neg d 0 (fun _ ↦ 1) (by simp)).symm

/-- Negative witness: for $\lambda \ge 0$, the identically zero function fails
`IsTruncatedCavitySolution d lam`. -/
theorem not_isTruncatedCavitySolution_const_zero (d : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ¬ IsTruncatedCavitySolution d lam 0 := fun hf ↦ by
  have hmem : (0 : ℝ) ∈ Icc (-lam) lam := ⟨by linarith, hlam⟩
  have hfp := hf.fixed_point hmem
  rw [Pi.zero_apply, truncatedCavityOp_zero_fun] at hfp
  exact zero_ne_one hfp

end TruncatedCavity

section FullLineCavity

/-- Extended Lebesgue integral $\int_{(-x, \infty)} (d (x + y)^{d - 1} f(y))_+ \, dy \in
[0, \infty]$ appearing inside the full-line Mézard–Parisi cavity operator for $d \in \mathbb{R}$. -/
noncomputable def cavityLIntegral (d : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (-x), ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y)

/-- Pointwise evaluation formula for `cavityLIntegral`. -/
@[simp, grind =]
lemma cavityLIntegral_apply (d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cavityLIntegral d f x =
      ∫⁻ y in Ioi (-x), ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y) := rfl

/-- Function-level unfolding of `cavityLIntegral`. -/
lemma cavityLIntegral_def (d : ℝ) (f : ℝ → ℝ) :
    cavityLIntegral d f =
      fun x ↦ ∫⁻ y in Ioi (-x), ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y) := rfl

/-- Monotonicity of `cavityLIntegral d f x` in `x` for `1 ≤ d` and nonnegative `f`. -/
lemma cavityLIntegral_mono_point {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    cavityLIntegral d f x₁ ≤ cavityLIntegral d f x₂ := by
  rw [cavityLIntegral_apply, cavityLIntegral_apply]
  have hsub : Ioi (-x₁) ⊆ Ioi (-x₂) := Ioi_subset_Ioi (neg_le_neg hx)
  calc ∫⁻ y in Ioi (-x₁), ENNReal.ofReal (d * (x₁ + y) ^ (d - 1) * f y) ≤
        ∫⁻ y in Ioi (-x₁), ENNReal.ofReal (d * (x₂ + y) ^ (d - 1) * f y) := by
          refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 ≤ x₁ + y := by linarith [mem_Ioi.mp hy]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (rpow_le_rpow h1 (by linarith) (sub_nonneg.mpr hd)) (zero_le_one.trans hd))
            (hf y)
    _ ≤ ∫⁻ y in Ioi (-x₂), ENNReal.ofReal (d * (x₂ + y) ^ (d - 1) * f y) :=
          lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

/-- Junk-free full-line Mézard–Parisi cavity operator
$(T_d f)(x) = \exp(-\int_{(-x, \infty)} (d (x + y)^{d - 1} f(y))_+ \, dy)$, evaluating to $0$ when
`cavityLIntegral` equals $\infty$. -/
noncomputable def cavityOp (d : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if cavityLIntegral d f x = ⊤ then 0 else exp (-(cavityLIntegral d f x).toReal)

/-- Pointwise evaluation formula for `cavityOp`. -/
@[simp, grind =]
lemma cavityOp_apply (d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cavityOp d f x =
      if cavityLIntegral d f x = ⊤ then 0 else exp (-(cavityLIntegral d f x).toReal) := rfl

/-- Function-level unfolding of `cavityOp`. -/
lemma cavityOp_def (d : ℝ) (f : ℝ → ℝ) :
    cavityOp d f =
      fun x ↦ if cavityLIntegral d f x = ⊤ then 0 else exp (-(cavityLIntegral d f x).toReal) := rfl

/-- Evaluating `cavityOp` on the zero function yields identically `1`. -/
lemma cavityOp_zero_fun (d x : ℝ) : cavityOp d 0 x = 1 := by
  simp [cavityOp_apply, cavityLIntegral_apply]

/-- Every value of `cavityOp d f x` lies in `[0, 1]`. -/
lemma cavityOp_mem_Icc (d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cavityOp d f x ∈ Icc 0 1 := by
  rw [cavityOp_apply]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

/-- Predicate that $f : \mathbb{R} \to \mathbb{R}$ solves the full-line Mézard–Parisi cavity
equation: $f(x) \in [0, 1]$ and $f(x) = (T_d f)(x)$ for every $x \in \mathbb{R}$. -/
def IsCavitySolution (d : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, f x ∈ Icc 0 1) ∧ ∀ x : ℝ, f x = cavityOp d f x

/-- Unfolding equivalence for `IsCavitySolution`. -/
@[simp, grind =]
lemma isCavitySolution_iff (d : ℝ) (f : ℝ → ℝ) :
    IsCavitySolution d f ↔
      (∀ x : ℝ, f x ∈ Icc 0 1) ∧ ∀ x : ℝ, f x = cavityOp d f x := Iff.rfl

/-- Every full-line cavity solution takes values in `[0, 1]`. -/
lemma IsCavitySolution.mem_Icc {d : ℝ} {f : ℝ → ℝ} (hf : IsCavitySolution d f) (x : ℝ) :
    f x ∈ Icc 0 1 := hf.1 x

/-- Pointwise fixed-point identity `f x = cavityOp d f x` on $\mathbb{R}$. -/
lemma IsCavitySolution.fixed_point {d : ℝ} {f : ℝ → ℝ} (hf : IsCavitySolution d f) (x : ℝ) :
    f x = cavityOp d f x := hf.2 x

/-- Every full-line cavity solution is antitone (non-increasing) on $\mathbb{R}$ for $d \ge 1$. -/
theorem IsCavitySolution.antitone {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : IsCavitySolution d f) :
    Antitone f := by
  intro x₁ x₂ hx
  rw [hf.fixed_point x₁, hf.fixed_point x₂, cavityOp_apply, cavityOp_apply]
  have hle := cavityLIntegral_mono_point hd (fun y ↦ (hf.mem_Icc y).1) hx
  by_cases h2 : cavityLIntegral d f x₂ = ⊤
  · rw [ite_eq_left h2]
    split_ifs
    · exact le_rfl
    · exact (exp_pos _).le
  · have h1 : cavityLIntegral d f x₁ ≠ ⊤ := ne_top_of_le_ne_top h2 hle
    rw [ite_eq_right h1, ite_eq_right h2]
    exact exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono h2 hle))

private lemma cavityLIntegral_lt_top_of_isCavitySolution {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsCavitySolution d f) (x : ℝ) :
    cavityLIntegral d f x < ⊤ := by
  have hmeas : Measurable f := (hf.antitone hd).measurable
  by_contra htop
  rw [not_lt_top_iff] at htop
  have hall_top : ∀ z : ℝ, cavityLIntegral d f z = ⊤ := fun z ↦ by
    rcases le_total x z with hxz | hzx
    · exact top_unique (htop ▸ cavityLIntegral_mono_point hd (fun y ↦ (hf.mem_Icc y).1) hxz)
    · have hsub : Ioi (-x) ⊆ Ioi (x - 2 * z) ∪ Ioc (-x) (x - 2 * z) := fun y hy ↦
        (lt_or_ge (x - 2 * z) y).imp id fun hle ↦ ⟨hy, hle⟩
      have hker_meas : Measurable (fun y ↦ d * (z + y) ^ (d - 1) * f y) :=
        (measurable_const.mul ((measurable_const.add measurable_id).pow_const (d - 1))).mul hmeas
      have hfin_mid :
          ∫⁻ y in Ioc (-x) (x - 2 * z), ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y) < ⊤ := by
        have hint : IntegrableOn (fun y ↦ d * (x + y) ^ (d - 1) * f y)
            (Icc (-x) (x - 2 * z)) volume :=
          integrableOn_truncatedKernel_of_bounded hd hmeas.aestronglyMeasurable
            (fun y _ ↦ by rw [abs_of_nonneg (hf.mem_Icc y).1]; exact (hf.mem_Icc y).2) x
        have hnn : 0 ≤ᵐ[volume.restrict (Icc (-x) (x - 2 * z))]
            fun y ↦ d * (x + y) ^ (d - 1) * f y :=
          (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy ↦
            mul_nonneg (mul_nonneg (zero_le_one.trans hd)
              (rpow_nonneg (by linarith [hy.1]) _)) (hf.mem_Icc y).1)
        exact (lintegral_mono' (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl).trans_lt
          ((hasFiniteIntegral_iff_ofReal hnn).mp hint.integrable.hasFiniteIntegral)
      have htail : ∫⁻ y in Ioi (x - 2 * z), ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (d - 1)) * cavityLIntegral d f z := by
        calc ∫⁻ y in Ioi (x - 2 * z), ENNReal.ofReal (d * (x + y) ^ (d - 1) * f y) ≤
              ∫⁻ y in Ioi (x - 2 * z), ENNReal.ofReal ((2 : ℝ) ^ (d - 1)) *
                ENNReal.ofReal (d * (z + y) ^ (d - 1) * f y) := by
              refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
              have hy' : x - 2 * z < y := mem_Ioi.mp hy
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hrpow : (x + y) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * (z + y) ^ (d - 1) :=
                (rpow_le_rpow (by linarith) (by linarith) (sub_nonneg.mpr hd)).trans_eq
                  (mul_rpow zero_le_two (by linarith))
              calc d * (x + y) ^ (d - 1) * f y ≤
                    d * ((2 : ℝ) ^ (d - 1) * (z + y) ^ (d - 1)) * f y :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hrpow (zero_le_one.trans hd)) (hf.mem_Icc y).1
                _ = (2 : ℝ) ^ (d - 1) * (d * (z + y) ^ (d - 1) * f y) := by ring
          _ = ENNReal.ofReal ((2 : ℝ) ^ (d - 1)) *
                ∫⁻ y in Ioi (x - 2 * z), ENNReal.ofReal (d * (z + y) ^ (d - 1) * f y) :=
              lintegral_const_mul _ hker_meas.ennreal_ofReal
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d - 1)) * cavityLIntegral d f z := by
              gcongr
              exact lintegral_mono'
                (Measure.restrict_mono (Ioi_subset_Ioi (by linarith)) le_rfl) le_rfl
      by_contra hz_ne
      have hx_lt : cavityLIntegral d f x < ⊤ :=
        (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans_lt
          ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr
            ⟨htail.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (lt_top_iff_ne_top.mpr hz_ne)), hfin_mid⟩))
      exact hx_lt.ne htop
  have hf_zero : f = 0 := funext fun z ↦ by
    rw [hf.fixed_point z, cavityOp_apply, ite_eq_left (hall_top z), Pi.zero_apply]
  have h1 := hf.fixed_point 0
  rw [hf_zero] at h1
  simp at h1

/-- Every full-line cavity solution is strictly positive on $\mathbb{R}$ for $d \ge 1$. -/
theorem IsCavitySolution.pos {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : IsCavitySolution d f)
    (x : ℝ) : 0 < f x := by
  have hne : cavityLIntegral d f x ≠ ⊤ := (cavityLIntegral_lt_top_of_isCavitySolution hd hf x).ne
  rw [hf.fixed_point x, cavityOp_apply, ite_eq_right hne]
  exact exp_pos _

private lemma cavityOp_eq_exp_integral {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf_nn : ∀ y : ℝ, 0 ≤ f y) {x : ℝ}
    (hint : IntegrableOn (fun y ↦ d * (x + y) ^ (d - 1) * f y) (Ioi (-x)) volume) :
    cavityOp d f x = exp (- ∫ y in Ioi (-x), d * (x + y) ^ (d - 1) * f y) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (-x))] fun y ↦ d * (x + y) ^ (d - 1) * f y :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦
      mul_nonneg (mul_nonneg (zero_le_one.trans hd)
        (rpow_nonneg (by linarith [mem_Ioi.mp hy]) _)) (hf_nn y))
  rw [cavityOp_apply, cavityLIntegral_apply,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrable hnn,
    ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Unconditional Bochner-integrability equivalence for full-line Mézard–Parisi cavity solutions
when $d \ge 1$: `IsCavitySolution d f` holds if and only if $f$ takes values in $[0, 1]$, the
kernel $y \mapsto d (x + y)^{d - 1} f(y)$ is Bochner integrable on $(-x, \infty)$ for every
$x \in \mathbb{R}$, and $f(x) = \exp(-\int_{(-x, \infty)} d (x + y)^{d - 1} f(y) \, dy)$. -/
theorem isCavitySolution_iff_integrableOn {d : ℝ} (hd : 1 ≤ d) (f : ℝ → ℝ) :
    IsCavitySolution d f ↔
      (∀ x : ℝ, f x ∈ Icc 0 1) ∧
        (∀ x : ℝ, IntegrableOn (fun y ↦ d * (x + y) ^ (d - 1) * f y) (Ioi (-x)) volume) ∧
        ∀ x : ℝ, f x = exp (- ∫ y in Ioi (-x), d * (x + y) ^ (d - 1) * f y) := by
  constructor
  · intro hf
    have hmeas : Measurable f := (hf.antitone hd).measurable
    have hint : ∀ x : ℝ, IntegrableOn (fun y ↦ d * (x + y) ^ (d - 1) * f y) (Ioi (-x)) volume :=
      fun x ↦ ⟨((measurable_const.mul ((measurable_const.add measurable_id).pow_const
        (d - 1))).mul hmeas).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦
            mul_nonneg (mul_nonneg (zero_le_one.trans hd)
              (rpow_nonneg (by linarith [mem_Ioi.mp hy]) _)) (hf.mem_Icc y).1))).mpr
          (cavityLIntegral_lt_top_of_isCavitySolution hd hf x)⟩
    exact ⟨hf.mem_Icc, hint, fun x ↦
      (hf.fixed_point x).trans (cavityOp_eq_exp_integral hd (fun y ↦ (hf.mem_Icc y).1) (hint x))⟩
  · rintro ⟨hrange, hint, hfp⟩
    exact ⟨hrange, fun x ↦
      (hfp x).trans (cavityOp_eq_exp_integral hd (fun y ↦ (hrange y).1) (hint x)).symm⟩

/-- Explicit positive witness at $d = 1$: the Aldous–Mézard–Parisi logistic profile
$x \mapsto (1 + \exp x)^{-1}$ solves the full-line cavity equation `IsCavitySolution 1`. -/
theorem isCavitySolution_one_inv_one_add_exp :
    IsCavitySolution 1 (fun x ↦ (1 + exp x)⁻¹) := by
  rw [isCavitySolution_iff_integrableOn le_rfl]
  have hlim : Tendsto (fun w : ℝ ↦ - log (1 + exp (- 1 * w))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ ↦ 1 + exp (- 1 * w)) atTop (𝓝 1) := by
      simpa using (tendsto_exp_comp_nhds_zero.mpr
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr zero_lt_one) tendsto_id)).const_add 1
    simpa using ((continuousAt_log one_ne_zero).tendsto.comp h1).neg
  have hker : ∀ x : ℝ,
      IntegrableOn (fun y ↦ 1 * (x + y) ^ ((1 : ℝ) - 1) * (1 + exp y)⁻¹) (Ioi (-x)) volume ∧
      (1 + exp x)⁻¹ = exp (- ∫ y in Ioi (-x), 1 * (x + y) ^ ((1 : ℝ) - 1) * (1 + exp y)⁻¹) := by
    intro x
    have hsimp : (fun y : ℝ ↦ 1 * (x + y) ^ ((1 : ℝ) - 1) * (1 + exp y)⁻¹) =
        fun y : ℝ ↦ 1 / (1 + exp (1 * y)) := by
      ext y; simp
    rw [hsimp]
    have hderiv : ∀ y ∈ Ici (-x),
        HasDerivAt (fun w : ℝ ↦ - log (1 + exp (- 1 * w))) (1 / (1 + exp (1 * y))) y :=
      fun y _ ↦ logistic_antideriv_hasDerivAt 1 y
    have hnn : ∀ y ∈ Ioi (-x), 0 ≤ 1 / (1 + exp (1 * y)) := fun y _ ↦ by positivity
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
    have hval : 0 - -log (1 + exp (-1 * -x)) = log (1 + exp x) := by ring_nf
    rw [hval, exp_neg, exp_log (by positivity)]
  exact ⟨fun x ↦ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [exp_pos x])⟩,
    fun x ↦ (hker x).1, fun x ↦ (hker x).2⟩

/-- Negative witness: the constant $1$ function fails `IsCavitySolution d` for every $d \ge 1$. -/
theorem not_isCavitySolution_const_one {d : ℝ} (hd : 1 ≤ d) :
    ¬ IsCavitySolution d (fun _ ↦ 1) := by
  intro h
  have htop : cavityLIntegral d (fun _ ↦ 1) 0 = ⊤ := by
    rw [cavityLIntegral_apply]
    have hsub : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi zero_le_one
    apply top_unique
    calc ⊤ = ∫⁻ _y in Ioi (1 : ℝ), (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (d * (0 + y) ^ (d - 1) * 1) := by
          refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr : (1 : ℝ) ≤ y ^ (d - 1) := one_le_rpow (le_of_lt hy) (sub_nonneg.mpr hd)
          simp only [zero_add, mul_one]
          nlinarith
      _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (d * (0 + y) ^ (d - 1) * 1) :=
          lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
      _ = ∫⁻ y in Ioi (- (0 : ℝ)), ENNReal.ofReal (d * (0 + y) ^ (d - 1) * 1) := by simp
  have hfp := h.fixed_point 0
  rw [cavityOp_apply, ite_eq_left htop] at hfp
  norm_num at hfp

/-- Negative witness: the identically zero function fails `IsCavitySolution d` for all $d$. -/
theorem not_isCavitySolution_const_zero (d : ℝ) : ¬ IsCavitySolution d 0 := fun h ↦ by
  have hfp := h.fixed_point 0
  simp at hfp

/-- Super-exponential right-tail upper bound for any full-line cavity solution when $d \ge 1$:
for all $x \ge 0$, $f(x) \le \exp(-(d f(0) / 2^d) x^d)$. -/
theorem IsCavitySolution.le_exp_neg_mul_rpow {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsCavitySolution d f) {x : ℝ} (hx : 0 ≤ x) :
    f x ≤ exp (- (d * f 0 / 2 ^ d) * x ^ d) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_rpow hd_pos.ne', mul_zero, exp_zero]
    exact (hf.mem_Icc 0).2
  · obtain ⟨_, hint, hfp⟩ := (isCavitySolution_iff_integrableOn hd f).mp hf
    rw [hfp x]
    refine exp_le_exp.mpr ?_
    have hsub : Icc (-x / 2) 0 ⊆ Ioi (-x) := fun y hy ↦ mem_Ioi.mpr (by linarith [hy.1])
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (-x))] fun y ↦ d * (x + y) ^ (d - 1) * f y :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦
        mul_nonneg (mul_nonneg hd_pos.le (rpow_nonneg (by linarith [mem_Ioi.mp hy]) _))
          (hf.mem_Icc y).1)
    have hlow : (d * f 0 / 2 ^ d) * x ^ d ≤
        ∫ y in Ioi (-x), d * (x + y) ^ (d - 1) * f y := by
      have hconst_le : ∫ _y in Icc (-x / 2) (0 : ℝ), d * (x / 2) ^ (d - 1) * f 0 ≤
          ∫ y in Icc (-x / 2) (0 : ℝ), d * (x + y) ^ (d - 1) * f y := by
        refine setIntegral_mono_on continuousOn_const.integrableOn_Icc
          ((hint x).mono_set hsub) measurableSet_Icc fun y hy ↦ ?_
        have hrpow : (x / 2) ^ (d - 1) ≤ (x + y) ^ (d - 1) :=
          rpow_le_rpow (by positivity) (by linarith [hy.1]) (sub_nonneg.mpr hd)
        have hfy : f 0 ≤ f y := hf.antitone hd hy.2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow hd_pos.le) hfy (hf.pos hd 0).le
          (mul_nonneg hd_pos.le (rpow_nonneg (by linarith [hy.1]) _))
      have hconst_eq : ∫ _y in Icc (-x / 2) (0 : ℝ), d * (x / 2) ^ (d - 1) * f 0 =
          (d * f 0 / 2 ^ d) * x ^ d := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        have hpow : (x / 2) * (x / 2) ^ (d - 1) = x ^ d / 2 ^ d := by
          rw [← rpow_one_add' (by positivity) (by linarith), add_sub_cancel,
            div_rpow hx_pos.le zero_le_two]
        calc (0 - -x / 2) * (d * (x / 2) ^ (d - 1) * f 0) =
              d * f 0 * ((x / 2) * (x / 2) ^ (d - 1)) := by ring
          _ = d * f 0 * (x ^ d / 2 ^ d) := by rw [hpow]
          _ = (d * f 0 / 2 ^ d) * x ^ d := by ring
      exact hconst_eq ▸ hconst_le.trans (setIntegral_mono_set (hint x) hnn hsub.eventuallySubset)
    linarith

/-- Right-tail boundary limit $\lim_{x \to +\infty} f(x) = 0$ for every full-line cavity solution
when $d \ge 1$. -/
theorem IsCavitySolution.tendsto_atTop {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsCavitySolution d f) :
    Tendsto f atTop (𝓝 0) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hc_pos : 0 < d * f 0 / 2 ^ d := by
    have hf0 : 0 < f 0 := hf.pos hd 0
    positivity
  have hlim_exp : Tendsto (fun x : ℝ ↦ exp (- (d * f 0 / 2 ^ d) * x ^ d)) atTop (𝓝 0) := by
    rw [tendsto_exp_comp_nhds_zero]
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) (tendsto_rpow_atTop hd_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (Eventually.of_forall fun x ↦ (hf.mem_Icc x).1) ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx using hf.le_exp_neg_mul_rpow hd hx

private lemma cavityIntegral_neg_le {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsCavitySolution d f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in Ioi t, d * (-t + y) ^ (d - 1) * f y ≤
      (1 / (d * f 0 / 2 ^ d)) * exp (- (d * f 0 / 2 ^ d) * t ^ d) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  set c : ℝ := d * f 0 / 2 ^ d
  have hc_pos : 0 < c := by have := hf.pos hd 0; positivity
  let H : ℝ → ℝ := fun z ↦ - (1 / c) * exp (- c * z ^ d)
  have hH_deriv : ∀ z ∈ Ici t, HasDerivAt H (d * z ^ (d - 1) * exp (- c * z ^ d)) z := fun z _ ↦ by
    have hz_pow : HasDerivAt (fun w : ℝ ↦ w ^ d) (1 * d * z ^ (d - 1)) z :=
      (hasDerivAt_id z).rpow_const (Or.inr hd)
    convert ((hz_pow.const_mul (-c)).exp).const_mul (-(1 / c)) using 1
    have : c ≠ 0 := hc_pos.ne'; field_simp
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    simpa [H] using (tendsto_exp_comp_nhds_zero.mpr
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)
        (tendsto_rpow_atTop hd_pos))).const_mul (-(1 / c))
  have hdom_nn : ∀ y ∈ Ioi t, 0 ≤ d * y ^ (d - 1) * exp (- c * y ^ d) := fun y hy ↦ by
    have : 0 ≤ y := ht.trans (mem_Ioi.mp hy).le; positivity
  have hdom_int := integrableOn_Ioi_deriv_of_nonneg' hH_deriv hdom_nn hH_lim
  have hdom_val : ∫ y in Ioi t, d * y ^ (d - 1) * exp (- c * y ^ d) =
      (1 / c) * exp (- c * t ^ d) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hH_deriv hdom_nn hH_lim]; simp [H]
  obtain ⟨_, hint, _⟩ := (isCavitySolution_iff_integrableOn hd f).mp hf
  rw [← hdom_val]
  refine setIntegral_mono_on (by simpa only [neg_neg] using hint (-t)) hdom_int measurableSet_Ioi
    fun y hy ↦ ?_
  have hy_nn : 0 ≤ y := ht.trans (mem_Ioi.mp hy).le
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by linarith [mem_Ioi.mp hy]) (by linarith) (sub_nonneg.mpr hd)) hd_pos.le)
    (hf.le_exp_neg_mul_rpow hd hy_nn) (hf.mem_Icc y).1
    (mul_nonneg hd_pos.le (rpow_nonneg hy_nn _))

/-- Super-exponential left-tail upper bound for any full-line cavity solution when $d \ge 1$:
for all $t \ge 0$ and $c = d f(0) / 2^d$, $1 - f(-t) \le c^{-1} \exp(- c t^d)$. -/
theorem IsCavitySolution.one_sub_neg_le_exp_neg_mul_rpow {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsCavitySolution d f) {t : ℝ} (ht : 0 ≤ t) :
    1 - f (-t) ≤ (1 / (d * f 0 / 2 ^ d)) * exp (- (d * f 0 / 2 ^ d) * t ^ d) := by
  obtain ⟨_, _, hfp⟩ := (isCavitySolution_iff_integrableOn hd f).mp hf
  have h1 : 1 - f (-t) ≤ ∫ y in Ioi t, d * (-t + y) ^ (d - 1) * f y := by
    have hexp := add_one_le_exp (- ∫ y in Ioi t, d * (-t + y) ^ (d - 1) * f y)
    have hft : f (-t) = exp (- ∫ y in Ioi t, d * (-t + y) ^ (d - 1) * f y) := by
      simpa only [neg_neg] using hfp (-t)
    linarith
  exact h1.trans (cavityIntegral_neg_le hd hf ht)

/-- Left-tail boundary limit $\lim_{x \to -\infty} f(x) = 1$ for every full-line cavity solution
when $d \ge 1$. -/
theorem IsCavitySolution.tendsto_atBot {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsCavitySolution d f) : Tendsto f atBot (𝓝 1) := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  set c : ℝ := d * f 0 / 2 ^ d
  have hc_pos : 0 < c := by have := hf.pos hd 0; positivity
  have hlow : ∀ᶠ x in atBot, 1 - (1 / c) * exp (- c * (-x) ^ d) ≤ f x := by
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with x hx
    have hbound : 1 - f (- -x) ≤ (1 / c) * exp (- c * (-x) ^ d) :=
      hf.one_sub_neg_le_exp_neg_mul_rpow hd (neg_nonneg.mpr hx)
    rw [neg_neg] at hbound; linarith
  have hlim_low : Tendsto (fun x : ℝ ↦ 1 - (1 / c) * exp (- c * (-x) ^ d)) atBot (𝓝 1) := by
    have h2 : Tendsto (fun x : ℝ ↦ exp (- c * (-x) ^ d)) atBot (𝓝 0) :=
      tendsto_exp_comp_nhds_zero.mpr (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)
        ((tendsto_rpow_atTop hd_pos).comp tendsto_neg_atBot_atTop))
    simpa using tendsto_const_nhds.sub (h2.const_mul (1 / c))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow
    (Eventually.of_forall fun x ↦ (hf.mem_Icc x).2)

end FullLineCavity

section CavityEntropy

/-- Truncated Mézard–Parisi cavity entropy functional
$d \int_{[-\lambda, \lambda]} (- f(x) \log f(x)) \, dx$ expressed via `Real.negMulLog`. -/
noncomputable def truncatedCavityEntropy (d lam : ℝ) (f : ℝ → ℝ) : ℝ :=
  d * ∫ x in Icc (-lam) lam, negMulLog (f x)

/-- Evaluation formula for `truncatedCavityEntropy`. -/
@[simp, grind =]
lemma truncatedCavityEntropy_apply (d lam : ℝ) (f : ℝ → ℝ) :
    truncatedCavityEntropy d lam f = d * ∫ x in Icc (-lam) lam, negMulLog (f x) := rfl

/-- Function-level unfolding of `truncatedCavityEntropy`. -/
lemma truncatedCavityEntropy_def (d lam : ℝ) :
    truncatedCavityEntropy d lam = fun f ↦ d * ∫ x in Icc (-lam) lam, negMulLog (f x) := rfl

/-- Explicit `- d * ∫ f x * log (f x)` representation of `truncatedCavityEntropy`. -/
theorem truncatedCavityEntropy_eq_neg_mul_integral_mul_log (d lam : ℝ) (f : ℝ → ℝ) :
    truncatedCavityEntropy d lam f = - d * ∫ x in Icc (-lam) lam, f x * log (f x) := by
  simp_rw [truncatedCavityEntropy_apply, negMulLog_eq_neg, integral_neg]
  ring

/-- Interval-integral representation of `truncatedCavityEntropy d lam f` for $\lambda \ge 0$. -/
theorem truncatedCavityEntropy_eq_intervalIntegral (d : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : ℝ → ℝ) :
    truncatedCavityEntropy d lam f = d * ∫ x in (-lam)..lam, negMulLog (f x) := by
  rw [truncatedCavityEntropy_apply, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

/-- Nonnegativity of `truncatedCavityEntropy d lam f` when $d \ge 0$ and $f$ maps
$[-\lambda, \lambda]$ into $[0, 1]$. -/
theorem truncatedCavityEntropy_nonneg {d lam : ℝ} (hd : 0 ≤ d) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (-lam) lam, f x ∈ Icc 0 1) :
    0 ≤ truncatedCavityEntropy d lam f := by
  rw [truncatedCavityEntropy_apply]
  refine mul_nonneg hd (integral_nonneg_of_ae ?_)
  exact (ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun x hx ↦ negMulLog_nonneg (hf x hx).1 (hf x hx).2)

/-- `truncatedCavityEntropy d lam` depends only on the values of $f$ on $[-\lambda, \lambda]$. -/
theorem truncatedCavityEntropy_congr_eqOn (d lam : ℝ) {f₁ f₂ : ℝ → ℝ}
    (heq : EqOn f₁ f₂ (Icc (-lam) lam)) :
    truncatedCavityEntropy d lam f₁ = truncatedCavityEntropy d lam f₂ := by
  rw [truncatedCavityEntropy_apply, truncatedCavityEntropy_apply]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ congrArg negMulLog (heq hx)

/-- Automatic Bochner integrability of `x ↦ Real.negMulLog (f x)` on $[-\lambda, \lambda]$ for any
measurable $[0, 1]$-valued function $f$ on $[-\lambda, \lambda]$. -/
theorem integrableOn_negMulLog_Icc_of_mem_Icc {lam : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ x ∈ Icc (-lam) lam, f x ∈ Icc 0 1) :
    IntegrableOn (fun x ↦ negMulLog (f x)) (Icc (-lam) lam) volume :=
  integrableOn_Icc_of_mem_Icc (continuous_negMulLog.comp_aestronglyMeasurable hf_meas) fun x hx ↦
    ⟨negMulLog_nonneg (hf_range x hx).1 (hf_range x hx).2,
      (negMulLog_le_one_sub_self (hf_range x hx).1).trans (by linarith [(hf_range x hx).1])⟩

/-- Automatic Bochner integrability of `x ↦ Real.negMulLog (f x)` on $[-\lambda, \lambda]$ for
every truncated cavity solution. -/
theorem IsTruncatedCavitySolution.integrableOn_negMulLog {d lam : ℝ} {f : ℝ → ℝ}
    (hf : IsTruncatedCavitySolution d lam f) :
    IntegrableOn (fun x ↦ negMulLog (f x)) (Icc (-lam) lam) volume :=
  integrableOn_negMulLog_Icc_of_mem_Icc hf.aestronglyMeasurable hf.2.1

/-- Full-line Mézard–Parisi cavity entropy functional
$d \int_{\mathbb{R}} (- f(x) \log f(x)) \, dx$ expressed via `Real.negMulLog`. -/
noncomputable def cavityEntropy (d : ℝ) (f : ℝ → ℝ) : ℝ :=
  d * ∫ x : ℝ, negMulLog (f x)

/-- Evaluation formula for `cavityEntropy`. -/
@[simp, grind =]
lemma cavityEntropy_apply (d : ℝ) (f : ℝ → ℝ) :
    cavityEntropy d f = d * ∫ x : ℝ, negMulLog (f x) := rfl

/-- Function-level unfolding of `cavityEntropy`. -/
lemma cavityEntropy_def (d : ℝ) :
    cavityEntropy d = fun f ↦ d * ∫ x : ℝ, negMulLog (f x) := rfl

/-- Explicit `- d * ∫ f x * log (f x)` representation of `cavityEntropy`. -/
theorem cavityEntropy_eq_neg_mul_integral_mul_log (d : ℝ) (f : ℝ → ℝ) :
    cavityEntropy d f = - d * ∫ x : ℝ, f x * log (f x) := by
  simp_rw [cavityEntropy_apply, negMulLog_eq_neg, integral_neg]
  ring

/-- Nonnegativity of `cavityEntropy d f` when $d \ge 0$ and $f$ maps $\mathbb{R}$ into $[0, 1]$. -/
theorem cavityEntropy_nonneg {d : ℝ} (hd : 0 ≤ d) {f : ℝ → ℝ} (hf : ∀ x : ℝ, f x ∈ Icc 0 1) :
    0 ≤ cavityEntropy d f := by
  rw [cavityEntropy_apply]
  exact mul_nonneg hd (integral_nonneg fun x ↦ negMulLog_nonneg (hf x).1 (hf x).2)

/-- Square-root upper bound $-u \log u \le 2 \sqrt{u}$ on `Real.negMulLog` for all $u \ge 0$. -/
theorem negMulLog_le_two_mul_sqrt {u : ℝ} (hu0 : 0 ≤ u) :
    negMulLog u ≤ 2 * √u := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · have hsqrt_pos : 0 < √u := sqrt_pos_of_pos hu_pos
    have hlog : log ((√u)⁻¹) ≤ (√u)⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
    have hlog_eq : - log u = 2 * log ((√u)⁻¹) := by
      rw [log_inv, log_sqrt hu_pos.le]
      ring
    calc negMulLog u = u * (- log u) := by rw [negMulLog_def]; ring
      _ = u * (2 * log ((√u)⁻¹)) := by rw [hlog_eq]
      _ ≤ u * (2 * ((√u)⁻¹ - 1)) := by gcongr
      _ = 2 * (u * (√u)⁻¹) - 2 * u := by ring
      _ ≤ 2 * (u * (√u)⁻¹) := by linarith
      _ = 2 * √u := by
          have hcancel : u * (√u)⁻¹ = √u := by
            calc u * (√u)⁻¹ = (√u * √u) * (√u)⁻¹ := by rw [mul_self_sqrt hu_pos.le]
              _ = √u := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
          rw [hcancel]

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ exp (- a * x)) (Ioi b) volume := by
  let G : ℝ → ℝ := fun x ↦ - (1 / a) * exp (- a * x)
  have hderiv : ∀ x ∈ Ici b, HasDerivAt G (exp (- a * x)) x := fun x _ ↦ by
    convert (((hasDerivAt_id' x).const_mul (-a)).exp).const_mul (-(1 / a)) using 1
    have : a ≠ 0 := ha.ne'; field_simp
  have hlim : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (tendsto_exp_comp_nhds_zero.mpr
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id)).const_mul (-(1 / a))
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (exp_pos _).le) hlim

/-- Automatic Bochner integrability of `x ↦ Real.negMulLog (f x)` on all of $\mathbb{R}$ for every
full-line Mézard–Parisi cavity solution when $d \ge 1$. -/
theorem IsCavitySolution.integrable_negMulLog {d : ℝ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : IsCavitySolution d f) :
    Integrable (fun x ↦ negMulLog (f x)) volume := by
  have hmeas_g : Measurable (fun x ↦ negMulLog (f x)) :=
    continuous_negMulLog.measurable.comp (hf.antitone hd).measurable
  set c : ℝ := d * f 0 / 2 ^ d
  have hc_pos : 0 < c := by
    have hd_pos : 0 < d := zero_lt_one.trans_le hd
    have hf0 : 0 < f 0 := hf.pos hd 0
    positivity
  -- 1. Bounded interval `Ioc (-1) 1`
  have hint_mid : IntegrableOn (fun x ↦ negMulLog (f x)) (Ioc (-1) 1) volume :=
    (integrableOn_negMulLog_Icc_of_mem_Icc (lam := 1)
      (hf.antitone hd).measurable.aestronglyMeasurable fun x _ ↦ hf.mem_Icc x).mono_set
      Ioc_subset_Icc_self
  -- 2. Right tail `Ioi 1`
  have hint_right : IntegrableOn (fun x ↦ negMulLog (f x)) (Ioi 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ ↦ 2 * exp (- (c / 2) * x)) (Ioi 1) volume :=
      (integrableOn_exp_neg_mul_Ioi (half_pos hc_pos) 1).const_mul 2
    refine Integrable.mono' hdom hmeas_g.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hx1 : 1 ≤ x := (mem_Ioi.mp hx).le
    have hnn : 0 ≤ negMulLog (f x) := negMulLog_nonneg (hf.mem_Icc x).1 (hf.mem_Icc x).2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hfx : f x ≤ exp (- c * x) := by
      refine (hf.le_exp_neg_mul_rpow hd (zero_le_one.trans hx1)).trans (exp_le_exp.mpr ?_)
      have hxpow : x ≤ x ^ d := self_le_rpow_of_one_le hx1 hd
      nlinarith
    have hsqrt : √(f x) ≤ exp (- (c / 2) * x) := by
      have heq : exp (- c * x) = (exp (- (c / 2) * x)) ^ 2 := by
        rw [← exp_natCast_mul]; congr 1; ring
      rw [heq] at hfx
      exact (sqrt_le_sqrt hfx).trans_eq (sqrt_sq (exp_pos _).le)
    exact (negMulLog_le_two_mul_sqrt (hf.mem_Icc x).1).trans (by linarith)
  -- 3. Left tail `Iic (-1)`
  have hint_left : IntegrableOn (fun x ↦ negMulLog (f x)) (Iic (-1)) volume := by
    have hexp_iic : IntegrableOn (fun x : ℝ ↦ exp (c * x)) (Iic (-1)) volume := by
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (-1 : ℝ) = Ici (1 : ℝ) := by ext x; simp
      have hon_ici : IntegrableOn (fun x : ℝ ↦ exp (- c * x)) (Ici 1) volume :=
        Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_mul_Ioi hc_pos 1)
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ exp (c * x)) (s := Iic (-1))
      exact (hpre ▸ hcomp).mp (by simpa [Function.comp_def, neg_mul, mul_neg] using hon_ici)
    refine Integrable.mono' (hexp_iic.const_mul (1 / c)) hmeas_g.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    refine Eventually.of_forall fun x hx ↦ ?_
    have ht1 : 1 ≤ -x := by linarith [mem_Iic.mp hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (negMulLog_nonneg (hf.mem_Icc x).1 (hf.mem_Icc x).2)]
    have h1_le : 1 - f x ≤ (1 / c) * exp (- c * (-x) ^ d) := by
      simpa only [neg_neg] using hf.one_sub_neg_le_exp_neg_mul_rpow hd (zero_le_one.trans ht1)
    have hexp_le : exp (- c * (-x) ^ d) ≤ exp (c * x) :=
      exp_le_exp.mpr (by have := self_le_rpow_of_one_le ht1 hd; nlinarith)
    exact (negMulLog_le_one_sub_self (hf.mem_Icc x).1).trans
      (h1_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
  have huniv : (univ : Set ℝ) = (Iic (-1) ∪ Ioc (-1) 1) ∪ Ioi 1 := by
    rw [Iic_union_Ioc_eq_Iic (by norm_num), Iic_union_Ioi]
  exact integrableOn_univ.mp (huniv ▸ (hint_left.union hint_mid).union hint_right)

end CavityEntropy

end ProbabilityTheory
