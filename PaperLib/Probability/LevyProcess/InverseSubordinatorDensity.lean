module

public import PaperLib.Analysis.CompletelyMonotone.Subordination
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic

import PaperLib.Analysis.LaplaceTransform.MuntzUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Explicit Meerschaert–Scheffler Inverse Subordinator Transition Density

This module constructs the explicit Meerschaert–Scheffler (2008, Theorem 3.1) transition density
kernel
$$w_\eta(t) = \int_{[0, t)} \mu((t - u, \infty))\,\eta(\mathrm{d}u) \quad (t > 0)$$
attached to a Bernstein Lévy measure $\mu$ and a subordinator transition distribution $\eta$ on
$[0, \infty)$, and establishes its joint measurability, Tonelli Laplace transform identities,
almost-everywhere finiteness, and almost-everywhere cumulative tail duality against the
subordinator semigroup `TauCeti.subordinatorMeasure f`.

## Main declarations

- `ProbabilityTheory.inverseSubordinatorKernelENN`,
  `ProbabilityTheory.inverseSubordinatorKernelENN_def`,
  `ProbabilityTheory.inverseSubordinatorKernelENN_apply`,
  `ProbabilityTheory.inverseSubordinatorKernelENN_nonpos`: extended-real transition density
  kernel $w_\eta(t) \in [0, \infty]$ and vanishing for $t \le 0$.
- `ProbabilityTheory.inverseSubordinatorKernel`,
  `ProbabilityTheory.inverseSubordinatorKernel_def`,
  `ProbabilityTheory.inverseSubordinatorKernel_apply`,
  `ProbabilityTheory.inverseSubordinatorKernel_nonpos`,
  `ProbabilityTheory.inverseSubordinatorKernel_nonneg`: real-valued transition density kernel
  $w_\eta(t) \in [0, \infty)$.
- `ProbabilityTheory.measurable_inverseSubordinatorKernelENN`,
  `ProbabilityTheory.measurable_inverseSubordinatorKernel`,
  `ProbabilityTheory.measurable_inverseSubordinatorKernelENN_subordinatorMeasure`,
  `ProbabilityTheory.measurable_inverseSubordinatorKernel_subordinatorMeasure`: single-variable
  and joint `(x, t)` Borel measurability of the kernel along the subordinator semigroup.
- `ProbabilityTheory.lintegral_exp_neg_mul_tail_levyMeasure`,
  `ProbabilityTheory.lintegral_exp_neg_mul_inverseSubordinatorKernelENN`,
  `ProbabilityTheory.ae_lt_top_inverseSubordinatorKernelENN`: Tonelli Laplace identities in
  `ℝ≥0∞` for the Lévy tail function $v \mapsto \mu((v, \infty))$ and for the extended-real kernel,
  implying almost-everywhere finiteness on $(0, \infty)$.
- `ProbabilityTheory.integrableOn_exp_neg_mul_inverseSubordinatorKernel`,
  `ProbabilityTheory.integral_exp_neg_mul_inverseSubordinatorKernel`: Bochner integrability and
  Laplace transform $\int_0^\infty e^{-st} w_{\eta_x^f}(t)\,\mathrm{d}t =
  \frac{f(s)}{s} e^{-x f(s)}$ for all $s > 0$ and $x \ge 0$.
- `ProbabilityTheory.integrableOn_exp_neg_mul_intervalIntegral_inverseSubordinatorKernel`,
  `ProbabilityTheory.integral_exp_neg_mul_intervalIntegral_inverseSubordinatorKernel`,
  `ProbabilityTheory.ae_intervalIntegral_inverseSubordinatorKernel_eq_tail`: Laplace transform of
  the spatial cumulative integral $\int_0^x w_{\eta_u^f}(t)\,\mathrm{d}u$ and almost-everywhere
  equality with the subordinator tail probability $\eta_x^f([t, \infty))$ via Lerch Laplace
  uniqueness.

## References

* Luca Angelani, Alessandro De Gregorio, Roberto Garra, *Generalized time-fractional
  kinetic-type equations with multiple parameters*, arXiv:2410.10608 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Meerschaert–Scheffler Transition Density Kernel -/

/-- Extended-real Meerschaert–Scheffler transition density kernel
$w_\eta(t) = \int_{[0, t)} \mu((t - u, \infty))\,\eta(\mathrm{d}u)$ for $t > 0$ (and $0$ for
$t \le 0$) attached to a Bernstein Lévy measure $\mu$ and a subordinator distribution $\eta$ on
$[0, \infty)$. -/
@[expose] def inverseSubordinatorKernelENN (μ η : Measure ℝ≥0) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Iio t.toNNReal, μ (Ioi (t.toNNReal - u)) ∂η

/-- Definitional unfolding of `inverseSubordinatorKernelENN`. -/
lemma inverseSubordinatorKernelENN_def (μ η : Measure ℝ≥0) (t : ℝ) :
    inverseSubordinatorKernelENN μ η t =
      ∫⁻ u in Iio t.toNNReal, μ (Ioi (t.toNNReal - u)) ∂η := rfl

/-- Evaluation of `inverseSubordinatorKernelENN`. -/
@[simp]
lemma inverseSubordinatorKernelENN_apply (μ η : Measure ℝ≥0) (t : ℝ) :
    inverseSubordinatorKernelENN μ η t =
      ∫⁻ u in Iio t.toNNReal, μ (Ioi (t.toNNReal - u)) ∂η := rfl

/-- The extended-real transition density kernel vanishes for $t \le 0$. -/
theorem inverseSubordinatorKernelENN_nonpos (μ η : Measure ℝ≥0) {t : ℝ} (ht : t ≤ 0) :
    inverseSubordinatorKernelENN μ η t = 0 := by
  simp [inverseSubordinatorKernelENN, Real.toNNReal_of_nonpos ht]

/-- Real-valued Meerschaert–Scheffler transition density kernel
$w_\eta(t) = \int_{[0, t)} \mu((t - u, \infty))\,\eta(\mathrm{d}u)$ for $t > 0$ (and $0$ for
$t \le 0$). -/
@[expose] def inverseSubordinatorKernel (μ η : Measure ℝ≥0) (t : ℝ) : ℝ :=
  (inverseSubordinatorKernelENN μ η t).toReal

/-- Definitional unfolding of `inverseSubordinatorKernel`. -/
lemma inverseSubordinatorKernel_def (μ η : Measure ℝ≥0) (t : ℝ) :
    inverseSubordinatorKernel μ η t = (inverseSubordinatorKernelENN μ η t).toReal := rfl

/-- Evaluation of `inverseSubordinatorKernel`. -/
@[simp]
lemma inverseSubordinatorKernel_apply (μ η : Measure ℝ≥0) (t : ℝ) :
    inverseSubordinatorKernel μ η t = (inverseSubordinatorKernelENN μ η t).toReal := rfl

/-- The real-valued transition density kernel vanishes for $t \le 0$. -/
theorem inverseSubordinatorKernel_nonpos (μ η : Measure ℝ≥0) {t : ℝ} (ht : t ≤ 0) :
    inverseSubordinatorKernel μ η t = 0 := by
  rw [inverseSubordinatorKernel_apply, inverseSubordinatorKernelENN_nonpos μ η ht,
    ENNReal.toReal_zero]

/-- Nonnegativity of `inverseSubordinatorKernel`. -/
theorem inverseSubordinatorKernel_nonneg (μ η : Measure ℝ≥0) (t : ℝ) :
    0 ≤ inverseSubordinatorKernel μ η t :=
  ENNReal.toReal_nonneg

/-! ### 2. Measurability of the Kernel -/

private lemma measurable_levyTail (μ : Measure ℝ≥0) :
    Measurable fun r : ℝ≥0 ↦ μ (Ioi r) := by
  have hanti : Antitone fun r : ℝ≥0 ↦ μ (Ioi r) :=
    fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)
  exact hanti.measurable

private lemma measurable_kernelIntegrand (μ : Measure ℝ≥0) :
    Measurable fun q : ℝ≥0 × ℝ≥0 ↦
      {r : ℝ≥0 × ℝ≥0 | r.2 < r.1}.indicator (fun r ↦ μ (Ioi (r.1 - r.2))) q := by
  refine Measurable.indicator ?_ (isOpen_lt continuous_snd continuous_fst).measurableSet
  exact (measurable_levyTail μ).comp (continuous_fst.sub continuous_snd).measurable

private lemma inverseSubordinatorKernelENN_eq_lintegral_indicator (μ η : Measure ℝ≥0) (t : ℝ) :
    inverseSubordinatorKernelENN μ η t =
      ∫⁻ u : ℝ≥0,
        {r : ℝ≥0 × ℝ≥0 | r.2 < r.1}.indicator (fun r ↦ μ (Ioi (r.1 - r.2))) (t.toNNReal, u) ∂η := by
  rw [inverseSubordinatorKernelENN_apply, ← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u < t.toNNReal
  · simp [indicator_of_mem, hu]
  · simp [indicator_of_notMem, hu]

/-- Single-variable Borel measurability of `inverseSubordinatorKernelENN μ η` in $t \in \mathbb{R}$
for any $s$-finite measure $\eta$ on $[0, \infty)$. -/
theorem measurable_inverseSubordinatorKernelENN (μ η : Measure ℝ≥0) [SFinite η] :
    Measurable (inverseSubordinatorKernelENN μ η) := by
  have heq : inverseSubordinatorKernelENN μ η =
      fun t : ℝ ↦ ∫⁻ u : ℝ≥0,
        {r : ℝ≥0 × ℝ≥0 | r.2 < r.1}.indicator (fun r ↦ μ (Ioi (r.1 - r.2)))
          (t.toNNReal, u) ∂η :=
    funext (inverseSubordinatorKernelENN_eq_lintegral_indicator μ η)
  rw [heq]
  have hmeas : Measurable fun p : ℝ × ℝ≥0 ↦
      {r : ℝ≥0 × ℝ≥0 | r.2 < r.1}.indicator (fun r ↦ μ (Ioi (r.1 - r.2))) (p.1.toNNReal, p.2) :=
    (measurable_kernelIntegrand μ).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  exact hmeas.lintegral_prod_right'

/-- Single-variable Borel measurability of `inverseSubordinatorKernel μ η` in $t \in \mathbb{R}$
for any $s$-finite measure $\eta$ on $[0, \infty)$. -/
theorem measurable_inverseSubordinatorKernel (μ η : Measure ℝ≥0) [SFinite η] :
    Measurable (inverseSubordinatorKernel μ η) :=
  (measurable_inverseSubordinatorKernelENN μ η).ennreal_toReal

/-- Joint Borel measurability of `(x, t) ↦ inverseSubordinatorKernelENN μ (η_{x⁺}^f) t` on
$\mathbb{R} \times \mathbb{R}$ for any Bernstein function $f$ and measure $\mu$ on $[0, \infty)$. -/
theorem measurable_inverseSubordinatorKernelENN_subordinatorMeasure (μ : Measure ℝ≥0)
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) :
    Measurable fun p : ℝ × ℝ ↦
      inverseSubordinatorKernelENN μ (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2 := by
  have hmeas_sub : Measurable (TauCeti.subordinatorMeasure f) :=
    measurable_measure_of_measurable_integral_boundedContinuousFunction fun g ↦
      (hf.continuous_integral_subordinatorMeasure g.continuous ⟨‖g‖, g.norm_coe_le_norm⟩).measurable
  let κ : Kernel (ℝ × ℝ) ℝ≥0 :=
    ⟨fun p ↦ TauCeti.subordinatorMeasure f p.1.toNNReal,
      hmeas_sub.comp (continuous_real_toNNReal.measurable.comp measurable_fst)⟩
  have hκ_fin : IsFiniteKernel κ := by
    refine ⟨1, ENNReal.one_lt_top, fun p ↦ ?_⟩
    change TauCeti.subordinatorMeasure f p.1.toNNReal Set.univ ≤ 1
    have hle : (TauCeti.subordinatorMeasure f p.1.toNNReal).real Set.univ ≤ 1 :=
      hf.subordinatorMeasure_real_univ_le_one p.1.toNNReal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (TauCeti.subordinatorMeasure f p.1.toNNReal) _),
      ← measureReal_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hle
  have hF : Measurable fun q : (ℝ × ℝ) × ℝ≥0 ↦
      {r : ℝ≥0 × ℝ≥0 | r.2 < r.1}.indicator (fun r ↦ μ (Ioi (r.1 - r.2)))
        (q.1.2.toNNReal, q.2) :=
    (measurable_kernelIntegrand μ).comp
      (((continuous_real_toNNReal.measurable.comp measurable_snd).comp measurable_fst).prodMk
        measurable_snd)
  have hlin : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ u : ℝ≥0,
        {r : ℝ≥0 × ℝ≥0 | r.2 < r.1}.indicator (fun r ↦ μ (Ioi (r.1 - r.2)))
          (p.2.toNNReal, u) ∂(κ p) :=
    hF.lintegral_kernel_prod_right'
  have heq : (fun p : ℝ × ℝ ↦
      inverseSubordinatorKernelENN μ (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2) =
      fun p : ℝ × ℝ ↦
        ∫⁻ u : ℝ≥0,
          {r : ℝ≥0 × ℝ≥0 | r.2 < r.1}.indicator (fun r ↦ μ (Ioi (r.1 - r.2)))
            (p.2.toNNReal, u) ∂(κ p) :=
    funext fun p ↦ inverseSubordinatorKernelENN_eq_lintegral_indicator μ
      (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2
  rwa [heq]

/-- Joint Borel measurability of `(x, t) ↦ inverseSubordinatorKernel μ (η_{x⁺}^f) t` on
$\mathbb{R} \times \mathbb{R}$ for any Bernstein function $f$ and measure $\mu$ on $[0, \infty)$. -/
theorem measurable_inverseSubordinatorKernel_subordinatorMeasure (μ : Measure ℝ≥0)
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) :
    Measurable fun p : ℝ × ℝ ↦
      inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2 :=
  (measurable_inverseSubordinatorKernelENN_subordinatorMeasure μ hf).ennreal_toReal

/-! ### 3. Tonelli Laplace Identities and Almost-Everywhere Finiteness -/

private lemma sigmaFinite_of_isBernsteinLevyMeasure {μ : Measure ℝ≥0}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) : SigmaFinite μ := by
  let S : ℕ → Set ℝ≥0 := fun n ↦
    if n = 0 then {0} else {u : ℝ≥0 | (1 / (n : ℝ)) ≤ min (1 : ℝ) (u : ℝ)}
  refine ⟨⟨⟨S, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · dsimp only [S]
    split_ifs
    · simp only [hμ.measure_singleton_zero, ENNReal.zero_lt_top]
    · exact hμ.integrable_min_one.measure_ge_lt_top (by positivity)
  · ext u
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hu : u = 0
    · exact ⟨0, by simp [S, hu]⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (lt_min zero_lt_one (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)))
      exact ⟨n + 1, by
        simpa only [S, Nat.succ_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Nat.cast_add,
          Nat.cast_one] using hn.le⟩

private lemma intervalIntegral_exp_neg_mul {s : ℝ} (hs : 0 < s) (y : ℝ) :
    ∫ v in (0 : ℝ)..y, Real.exp (-s * v) = (1 - Real.exp (-(s * y))) / s := by
  have hftc : ∫ v in (0 : ℝ)..y, Real.exp (-s * v) =
      (-Real.exp (-s * y) / s) - (-Real.exp (-s * 0) / s) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ ↦ -Real.exp (-s * v) / s)
      (fun v _ ↦ ?_)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun v : ℝ ↦ -s * v) (-s) v := by
      simpa using (hasDerivAt_id v).const_mul (-s)
    refine (h1.exp.neg).div_const s |>.congr_deriv ?_
    field_simp [hs.ne']
  rw [hftc]
  simp only [mul_zero, Real.exp_zero, neg_mul]
  ring

/-- **Laplace transform of the Lévy tail function**: for a driftless Bernstein Lévy measure $\mu$
representing $f$ on $[0, \infty)$ via $f(s) = \int_{(0, \infty)} (1 - e^{-sy})\,\mu(\mathrm{d}y)$,
the extended-real Laplace transform of $v \mapsto \mu((v, \infty))$ on $(0, \infty)$ equals
$f(s) / s$ for every $s > 0$. -/
theorem lintegral_exp_neg_mul_tail_levyMeasure {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * v)) * μ (Ioi v.toNNReal) =
      ENNReal.ofReal (f s / s) := by
  have : SigmaFinite μ := sigmaFinite_of_isBernsteinLevyMeasure hμ
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ≥0 → ℝ≥0∞ := fun p ↦
    {q : ℝ × ℝ≥0 | q.1.toNNReal < q.2}.indicator
      (fun q ↦ ENNReal.ofReal (Real.exp (-s * q.1))) p
  have hG_meas : Measurable G := by
    refine Measurable.indicator ?_
      (isOpen_lt (continuous_real_toNNReal.comp continuous_fst) continuous_snd).measurableSet
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))
  have hrow : ∀ v : ℝ,
      ENNReal.ofReal (Real.exp (-s * v)) * μ (Ioi v.toNNReal) = ∫⁻ y : ℝ≥0, G (v, y) ∂μ := by
    intro v
    have hcongr : (fun y : ℝ≥0 ↦ G (v, y)) =
        (Ioi v.toNNReal).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-s * v))) := by
      ext y
      by_cases hy : v.toNNReal < y
      · simp [G, indicator_of_mem, hy]
      · simp [G, indicator_of_notMem, hy]
    rw [hcongr, lintegral_indicator_const measurableSet_Ioi]
  have hcol : ∀ y : ℝ≥0,
      ∫⁻ v : ℝ, G (v, y) ∂ν = ENNReal.ofReal ((1 - Real.exp (-(s * (y : ℝ)))) / s) := by
    intro y
    have hcongr : (fun v : ℝ ↦ G (v, y)) =ᵐ[ν]
        (Iio (y : ℝ)).indicator (fun v ↦ ENNReal.ofReal (Real.exp (-s * v))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have hiff : v.toNNReal < y ↔ v < (y : ℝ) := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal v hv.le]
      by_cases hvy : v < (y : ℝ)
      · simp [G, indicator_of_mem, hvy, hiff.mpr hvy]
      · simp [G, indicator_of_notMem, hvy, mt hiff.mp hvy]
    rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
    have hint : IntegrableOn (fun v : ℝ ↦ Real.exp (-s * v)) (Ioo (0 : ℝ) (y : ℝ)) volume :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le y.coe_nonneg,
      intervalIntegral_exp_neg_mul hs (y : ℝ)]
  have hswap : ∫⁻ v : ℝ, (∫⁻ y : ℝ≥0, G (v, y) ∂μ) ∂ν =
      ∫⁻ y : ℝ≥0, (∫⁻ v : ℝ, G (v, y) ∂ν) ∂μ :=
    lintegral_lintegral_swap hG_meas.aemeasurable
  have hint_jump : Integrable (fun y : ℝ≥0 ↦ (1 - Real.exp (-(s * (y : ℝ)))) / s) μ :=
    (TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one hμ.integrable_min_one
      hs.le).div_const s
  have hnonneg_jump : ∀ y : ℝ≥0, 0 ≤ (1 - Real.exp (-(s * (y : ℝ)))) / s := fun y ↦
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hs.le y.coe_nonneg)))) hs.le
  calc ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * v)) * μ (Ioi v.toNNReal)
      = ∫⁻ v : ℝ, (∫⁻ y : ℝ≥0, G (v, y) ∂μ) ∂ν := lintegral_congr hrow
    _ = ∫⁻ y : ℝ≥0, (∫⁻ v : ℝ, G (v, y) ∂ν) ∂μ := hswap
    _ = ∫⁻ y : ℝ≥0, ENNReal.ofReal ((1 - Real.exp (-(s * (y : ℝ)))) / s) ∂μ :=
        lintegral_congr hcol
    _ = ENNReal.ofReal (∫ y : ℝ≥0, (1 - Real.exp (-(s * (y : ℝ)))) / s ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint_jump (Eventually.of_forall hnonneg_jump)).symm
    _ = ENNReal.ofReal ((∫ y : ℝ≥0, (1 - Real.exp (-(s * (y : ℝ)))) ∂μ) / s) := by
        rw [integral_div]
    _ = ENNReal.ofReal (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ s / s) := by
        rw [TauCeti.bernsteinLevyKhintchineExponent_apply, zero_mul, add_zero, zero_add,
          TauCeti.bernsteinLevyJumpExponent_apply]
    _ = ENNReal.ofReal (f s / s) := by
        rw [← hf_eq (mem_Ici.mpr hs.le)]

/-- **Extended-real Laplace transform of the Meerschaert–Scheffler kernel**: for a driftless
Bernstein function $f$ with Bernstein Lévy measure $\mu$, for all $s > 0$ and $x \ge 0$,
$$\int_0^\infty e^{-st} w_{\eta_x^f}(t)\,\mathrm{d}t = \frac{f(s)}{s}\,e^{-x f(s)}.$$ -/
theorem lintegral_exp_neg_mul_inverseSubordinatorKernelENN {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s : ℝ} (hs : 0 < s) (x : ℝ≥0) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * t)) *
          inverseSubordinatorKernelENN μ (TauCeti.subordinatorMeasure f x) t =
      ENNReal.ofReal ((f s / s) * Real.exp (-((x : ℝ) * f s))) := by
  let η : Measure ℝ≥0 := TauCeti.subordinatorMeasure f x
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ≥0 → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-s * p.1)) *
      {r : ℝ≥0 × ℝ≥0 | r.2 < r.1}.indicator (fun r ↦ μ (Ioi (r.1 - r.2))) (p.1.toNNReal, p.2)
  have hG_meas : Measurable G := by
    refine (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).mul ?_
    exact (measurable_kernelIntegrand μ).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hrow : ∀ t : ℝ,
      ENNReal.ofReal (Real.exp (-s * t)) * inverseSubordinatorKernelENN μ η t =
        ∫⁻ u : ℝ≥0, G (t, u) ∂η := by
    intro t
    rw [inverseSubordinatorKernelENN_eq_lintegral_indicator μ η t, ← lintegral_const_mul]
    exact (measurable_kernelIntegrand μ).comp (measurable_const.prodMk measurable_id)
  have hcol : ∀ u : ℝ≥0,
      ∫⁻ t : ℝ, G (t, u) ∂ν =
        ENNReal.ofReal (f s / s) * ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) := by
    intro u
    have hcongr : (fun t : ℝ ↦ G (t, u)) =ᵐ[ν]
        (Ioi (u : ℝ)).indicator
          (fun t ↦ ENNReal.ofReal (Real.exp (-s * t)) * μ (Ioi (t - (u : ℝ)).toNNReal)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hiff : u < t.toNNReal ↔ (u : ℝ) < t := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le]
      by_cases hut : (u : ℝ) < t
      · have hsub : t.toNNReal - u = (t - (u : ℝ)).toNNReal := by
          ext
          rw [NNReal.coe_sub (hiff.mpr hut).le, Real.coe_toNNReal t ht.le,
            Real.coe_toNNReal (t - (u : ℝ)) (sub_nonneg.mpr hut.le)]
        simp [G, indicator_of_mem, hut, hiff.mpr hut, hsub]
      · simp [G, indicator_of_notMem, hut, mt hiff.mp hut]
    rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi u.coe_nonneg)]
    have hshift :
        ∫⁻ t in Ioi (u : ℝ),
            ENNReal.ofReal (Real.exp (-s * t)) * μ (Ioi (t - (u : ℝ)).toNNReal) =
          ∫⁻ v in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-s * (v + (u : ℝ)))) * μ (Ioi v.toNNReal) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_right_eq_self _ (u : ℝ)]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : 0 < v
      · have hvu : (u : ℝ) < v + (u : ℝ) := by linarith
        simp [indicator_of_mem, hv, hvu, add_sub_cancel_right]
      · have hvu : ¬ (u : ℝ) < v + (u : ℝ) := by linarith
        simp [indicator_of_notMem, hv, hvu]
    rw [hshift]
    have hpull :
        (fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-s * (v + (u : ℝ)))) * μ (Ioi v.toNNReal)) =
          fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) *
            (ENNReal.ofReal (Real.exp (-s * v)) * μ (Ioi v.toNNReal)) := by
      ext v
      have hexp : Real.exp (-s * (v + (u : ℝ))) =
          Real.exp (-(s * (u : ℝ))) * Real.exp (-s * v) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    rw [hpull, lintegral_const_mul, lintegral_exp_neg_mul_tail_levyMeasure hμ hf_eq hs, mul_comm]
    exact (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
      ((measurable_levyTail μ).comp continuous_real_toNNReal.measurable)
  have hswap : ∫⁻ t : ℝ, (∫⁻ u : ℝ≥0, G (t, u) ∂η) ∂ν =
      ∫⁻ u : ℝ≥0, (∫⁻ t : ℝ, G (t, u) ∂ν) ∂η :=
    lintegral_lintegral_swap hG_meas.aemeasurable
  have hlap_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ)))) η :=
    TauCeti.integrable_exp_neg_mul η hs.le
  have hlap_lin : ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) ∂η =
      ENNReal.ofReal (Real.exp (-((x : ℝ) * f s))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hlap_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← TauCeti.laplaceTransform_apply, hf.laplaceTransform_subordinatorMeasure x hs.le]
  calc ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-s * t)) * inverseSubordinatorKernelENN μ η t
      = ∫⁻ t : ℝ, (∫⁻ u : ℝ≥0, G (t, u) ∂η) ∂ν := lintegral_congr hrow
    _ = ∫⁻ u : ℝ≥0, (∫⁻ t : ℝ, G (t, u) ∂ν) ∂η := hswap
    _ = ∫⁻ u : ℝ≥0,
          ENNReal.ofReal (f s / s) * ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) ∂η :=
        lintegral_congr hcol
    _ = ENNReal.ofReal (f s / s) *
          ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) ∂η := by
        rw [lintegral_const_mul]
        exact ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_coe_nnreal_real).neg)
    _ = ENNReal.ofReal (f s / s) * ENNReal.ofReal (Real.exp (-((x : ℝ) * f s))) := by
        rw [hlap_lin]
    _ = ENNReal.ofReal ((f s / s) * Real.exp (-((x : ℝ) * f s))) := by
        rw [ENNReal.ofReal_mul (div_nonneg (hf.nonneg hs.le) hs.le)]

/-- For every $x \ge 0$, the extended-real Meerschaert–Scheffler kernel $w_{\eta_x^f}(t)$ is
finite for Lebesgue-almost every $t > 0$. -/
theorem ae_lt_top_inverseSubordinatorKernelENN {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    (x : ℝ≥0) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      inverseSubordinatorKernelENN μ (TauCeti.subordinatorMeasure f x) t < ⊤ := by
  have hlin := lintegral_exp_neg_mul_inverseSubordinatorKernelENN hμ hf hf_eq zero_lt_one x
  have hmeas : Measurable fun t : ℝ ↦
      ENNReal.ofReal (Real.exp (-1 * t)) *
        inverseSubordinatorKernelENN μ (TauCeti.subordinatorMeasure f x) t :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
      (measurable_inverseSubordinatorKernelENN μ (TauCeti.subordinatorMeasure f x))
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (Real.exp (-1 * t)) *
        inverseSubordinatorKernelENN μ (TauCeti.subordinatorMeasure f x) t < ⊤ :=
    ae_lt_top hmeas (hlin.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hae] with t ht
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at ht
  exact lt_irrefl ⊤ ht

/-! ### 4. Bochner Laplace Transform and Cumulative Tail Duality -/

private lemma lintegral_ofReal_exp_neg_mul_inverseSubordinatorKernel {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s : ℝ} (hs : 0 < s) (x : ℝ≥0) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * t) *
          inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f x) t) =
      ENNReal.ofReal ((f s / s) * Real.exp (-((x : ℝ) * f s))) := by
  have hcongr :
      (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f x) t)) =ᵐ[
          volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t)) *
        inverseSubordinatorKernelENN μ (TauCeti.subordinatorMeasure f x) t := by
    filter_upwards [ae_lt_top_inverseSubordinatorKernelENN hμ hf hf_eq x] with t ht
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, inverseSubordinatorKernel_apply,
      ENNReal.ofReal_toReal ht.ne]
  rw [lintegral_congr_ae hcongr]
  exact lintegral_exp_neg_mul_inverseSubordinatorKernelENN hμ hf hf_eq hs x

/-- Bochner integrability of $t \mapsto e^{-st} w_{\eta_x^f}(t)$ on $(0, \infty)$ for every
$s > 0$ and $x \ge 0$. -/
theorem integrableOn_exp_neg_mul_inverseSubordinatorKernel {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s : ℝ} (hs : 0 < s) (x : ℝ≥0) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f x) t)
      (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f x) t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (measurable_inverseSubordinatorKernel μ
        (TauCeti.subordinatorMeasure f x))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hen :
      (fun t : ℝ ↦ ‖Real.exp (-s * t) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f x) t‖ₑ) =
      fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f x) t) := by
    ext t
    rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le
      (inverseSubordinatorKernel_nonneg _ _ _))]
  rw [hen, lintegral_ofReal_exp_neg_mul_inverseSubordinatorKernel hμ hf hf_eq hs x]
  exact ENNReal.ofReal_lt_top

/-- **Bochner Laplace transform of the Meerschaert–Scheffler kernel**: for a driftless Bernstein
function $f$ with Bernstein Lévy measure $\mu$, for all $s > 0$ and $x \ge 0$,
$$\int_0^\infty e^{-st} w_{\eta_x^f}(t)\,\mathrm{d}t = \frac{f(s)}{s}\,e^{-x f(s)}.$$ -/
theorem integral_exp_neg_mul_inverseSubordinatorKernel {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s : ℝ} (hs : 0 < s) (x : ℝ≥0) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) *
          inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f x) t =
      (f s / s) * Real.exp (-((x : ℝ) * f s)) := by
  have hint := integrableOn_exp_neg_mul_inverseSubordinatorKernel hμ hf hf_eq hs x
  have hnonneg : ∀ t : ℝ, 0 ≤ Real.exp (-s * t) *
      inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f x) t := fun t ↦
    mul_nonneg (Real.exp_pos _).le (inverseSubordinatorKernel_nonneg _ _ _)
  have hlin := lintegral_ofReal_exp_neg_mul_inverseSubordinatorKernel hμ hf hf_eq hs x
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)
  have hrhs_nonneg : 0 ≤ (f s / s) * Real.exp (-((x : ℝ) * f s)) :=
    mul_nonneg (div_nonneg (hf.nonneg hs.le) hs.le) (Real.exp_pos _).le
  have hval := congrArg ENNReal.toReal (hof.trans hlin)
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hnonneg t),
    ENNReal.toReal_ofReal hrhs_nonneg] at hval
  exact hval

private lemma integrable_prod_exp_neg_mul_inverseSubordinatorKernel {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable
      (fun p : ℝ × ℝ ↦ Real.exp (-s * p.2) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2)
      ((volume.restrict (Ioc (0 : ℝ) x)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : Measurable fun p : ℝ × ℝ ↦
      Real.exp (-s * p.2) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2 :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      (measurable_inverseSubordinatorKernel_subordinatorMeasure μ hf)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hen :
      (fun p : ℝ × ℝ ↦ ‖Real.exp (-s * p.2) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2‖ₑ) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-s * p.2) *
        inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2) := by
    ext p
    rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le
      (inverseSubordinatorKernel_nonneg _ _ _))]
  rw [hen]
  rw [lintegral_prod
    (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-s * p.2) *
      inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f p.1.toNNReal) p.2))
    (ENNReal.measurable_ofReal.comp hmeas).aemeasurable]
  have hinner : ∀ u : ℝ,
      ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-s * t) *
            inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t) =
        ENNReal.ofReal ((f s / s) * Real.exp (-((u.toNNReal : ℝ) * f s))) := fun u ↦
    lintegral_ofReal_exp_neg_mul_inverseSubordinatorKernel hμ hf hf_eq hs u.toNNReal
  simp_rw [hinner]
  have hcongr :
      (fun u : ℝ ↦ ENNReal.ofReal ((f s / s) * Real.exp (-((u.toNNReal : ℝ) * f s)))) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) x)]
      fun u : ℝ ↦ ENNReal.ofReal ((f s / s) * Real.exp (-(u * f s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.coe_toNNReal u hu.1.le]
  rw [lintegral_congr_ae hcongr]
  have hcont : Continuous fun u : ℝ ↦ (f s / s) * Real.exp (-(u * f s)) := by fun_prop
  have hint : IntegrableOn (fun u : ℝ ↦ (f s / s) * Real.exp (-(u * f s))) (Ioc 0 x) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun u ↦ mul_nonneg (div_nonneg (hf.nonneg hs.le) hs.le)
        (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

/-- Bochner integrability of $t \mapsto e^{-st} \int_0^x w_{\eta_u^f}(t)\,\mathrm{d}u$ on
$(0, \infty)$ for every $s > 0$ and $x \ge 0$. -/
theorem integrableOn_exp_neg_mul_intervalIntegral_inverseSubordinatorKernel
    {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        ∫ u in (0 : ℝ)..x,
          inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t)
      (Ioi 0) volume := by
  have hprod := integrable_prod_exp_neg_mul_inverseSubordinatorKernel hμ hf hf_eq hs x
  refine hprod.integral_prod_right.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hx, ← integral_const_mul]

/-- **Laplace transform of the cumulative spatial integral of the Meerschaert–Scheffler kernel**:
for a driftless Bernstein function $f$ with Bernstein Lévy measure $\mu$, for all $s > 0$ and
$x \ge 0$,
$$\int_0^\infty e^{-st} \left(\int_0^x w_{\eta_u^f}(t)\,\mathrm{d}u\right) \mathrm{d}t =
\frac{1 - e^{-x f(s)}}{s}.$$ -/
theorem integral_exp_neg_mul_intervalIntegral_inverseSubordinatorKernel
    {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) *
          ∫ u in (0 : ℝ)..x,
            inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t =
      (1 - Real.exp (-(x * f s))) / s := by
  have hprod := integrable_prod_exp_neg_mul_inverseSubordinatorKernel hμ hf hf_eq hs x
  have hswap := integral_integral_swap
    (f := fun u t : ℝ ↦ Real.exp (-s * t) *
      inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t) hprod
  have hlhs :
      ∫ t in Ioi (0 : ℝ),
          Real.exp (-s * t) *
            ∫ u in (0 : ℝ)..x,
              inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t =
        ∫ t in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) x,
          Real.exp (-s * t) *
            inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hx, ← integral_const_mul]
  rw [hlhs, ← hswap]
  have hinner :
      ∫ u in Ioc (0 : ℝ) x,
          ∫ t in Ioi (0 : ℝ),
            Real.exp (-s * t) *
              inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t =
        ∫ u in Ioc (0 : ℝ) x, (f s / s) * Real.exp (-(u * f s)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [integral_exp_neg_mul_inverseSubordinatorKernel hμ hf hf_eq hs u.toNNReal,
      Real.coe_toNNReal u hu.1.le]
  rw [hinner, ← intervalIntegral.integral_of_le hx]
  have hftc :
      ∫ u in (0 : ℝ)..x, (f s / s) * Real.exp (-(u * f s)) =
        (-Real.exp (-(x * f s)) / s) - (-Real.exp (-(0 * f s)) / s) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -Real.exp (-(u * f s)) / s)
      (fun u _ ↦ ?_)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const).neg)).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u * f s)) (-f s) u := by
      simpa using ((hasDerivAt_id u).mul_const (f s)).fun_neg
    refine (h1.exp.fun_neg).div_const s |>.congr_deriv ?_
    ring
  rw [hftc]
  simp only [zero_mul, neg_zero, Real.exp_zero]
  ring

private lemma integrableOn_and_laplace_subordinatorMeasure_tail {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    IntegrableOn
        (fun t : ℝ ↦ Real.exp (-s * t) *
          (TauCeti.subordinatorMeasure f x.toNNReal).real {u : ℝ≥0 | t ≤ (u : ℝ)})
        (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
          (TauCeti.subordinatorMeasure f x.toNNReal).real {u : ℝ≥0 | t ≤ (u : ℝ)}) =
        (1 - Real.exp (-(x * f s))) / s := by
  let η : Measure ℝ≥0 := TauCeti.subordinatorMeasure f x.toNNReal
  have hf0 : f 0 = 0 := by
    rw [hf_eq (mem_Ici.mpr le_rfl), TauCeti.bernsteinLevyKhintchineExponent_zero]
  have : IsProbabilityMeasure η := by
    dsimp only [η]
    rcases eq_or_ne x.toNNReal 0 with h0 | hne
    · rw [h0, TauCeti.subordinatorMeasure_zero]
      infer_instance
    · exact (hf.isProbabilityMeasure_subordinatorMeasure_iff (pos_iff_ne_zero.mpr hne)).mpr hf0
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ≥0 → ℝ := fun t u ↦ if t ≤ (u : ℝ) then Real.exp (-s * t) else 0
  have hS : MeasurableSet {p : ℝ × ℝ≥0 | p.1 ≤ (p.2 : ℝ)} :=
    measurableSet_le measurable_fst (measurable_coe_nnreal_real.comp measurable_snd)
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite hS (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))
      measurable_const
  have hdom_t : Integrable (fun t : ℝ ↦ Real.exp (-s * t)) ν :=
    integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0
  have hdom : Integrable (fun p : ℝ × ℝ≥0 ↦ Real.exp (-s * p.1) * (1 : ℝ)) (ν.prod η) :=
    hdom_t.mul_prod (integrable_const (1 : ℝ))
  have hF_int : Integrable (Function.uncurry F) (ν.prod η) := by
    refine hdom.mono' hF_meas.aestronglyMeasurable (.of_forall fun ⟨t, u⟩ ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [mul_one]
    split_ifs
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    · simp [(Real.exp_pos _).le]
  have hrow : ∀ t : ℝ, (∫ u : ℝ≥0, F t u ∂η) =
      Real.exp (-s * t) * η.real {u : ℝ≥0 | t ≤ (u : ℝ)} := fun t ↦ by
    have hset : MeasurableSet {u : ℝ≥0 | t ≤ (u : ℝ)} :=
      measurableSet_le measurable_const measurable_coe_nnreal_real
    have hcongr : (fun u : ℝ≥0 ↦ F t u) =
        {u : ℝ≥0 | t ≤ (u : ℝ)}.indicator (fun _ ↦ Real.exp (-s * t)) := by
      ext u; simp [F, indicator]
    rw [hcongr, integral_indicator_const _ hset, smul_eq_mul, mul_comm]
  have hcol : ∀ u : ℝ≥0, (∫ t : ℝ, F t u ∂ν) = (1 - Real.exp (-(s * (u : ℝ)))) / s := fun u ↦ by
    have hcongr : (fun t : ℝ ↦ F t u) =ᵐ[ν]
        (Ioc (0 : ℝ) (u : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-s * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      by_cases htu : t ≤ (u : ℝ)
      · simp [F, htu, mem_Ioc.mpr ⟨ht, htu⟩]
      · simp [F, htu, mt (fun h : t ∈ Ioc 0 (u : ℝ) ↦ h.2) htu]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le u.coe_nonneg,
      intervalIntegral_exp_neg_mul hs (u : ℝ)]
  have hint_tail : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * η.real {u : ℝ≥0 | t ≤ (u : ℝ)}) (Ioi 0) volume :=
    hF_int.integral_prod_left.congr (.of_forall fun t ↦ hrow t)
  refine ⟨hint_tail, ?_⟩
  have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * η.real {u : ℝ≥0 | t ≤ (u : ℝ)}) =
      ∫ t : ℝ, (∫ u : ℝ≥0, F t u ∂η) ∂ν :=
    integral_congr_ae (.of_forall fun t ↦ (hrow t).symm)
  have h_exp_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ)))) η :=
    TauCeti.integrable_exp_neg_mul η hs.le
  calc (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * η.real {u : ℝ≥0 | t ≤ (u : ℝ)})
      = ∫ t : ℝ, (∫ u : ℝ≥0, F t u ∂η) ∂ν := h1
    _ = ∫ u : ℝ≥0, (∫ t : ℝ, F t u ∂ν) ∂η := integral_integral_swap hF_int
    _ = ∫ u : ℝ≥0, (1 - Real.exp (-(s * (u : ℝ)))) / s ∂η :=
        integral_congr_ae (.of_forall fun u ↦ hcol u)
    _ = (∫ u : ℝ≥0, (1 - Real.exp (-(s * (u : ℝ)))) ∂η) / s := integral_div s _
    _ = ((∫ _ : ℝ≥0, (1 : ℝ) ∂η) - ∫ u : ℝ≥0, Real.exp (-(s * (u : ℝ))) ∂η) / s := by
        rw [integral_sub (integrable_const 1) h_exp_int]
    _ = (1 - TauCeti.laplaceTransform η s) / s := by
        rw [integral_const, smul_eq_mul, mul_one, probReal_univ, TauCeti.laplaceTransform_apply]
    _ = (1 - Real.exp (-(x * f s))) / s := by
        rw [hf.laplaceTransform_subordinatorMeasure x.toNNReal hs.le, Real.coe_toNNReal x hx]

/-- **Almost-everywhere cumulative tail duality**: for a driftless Bernstein function $f$ with
Bernstein Lévy measure $\mu$ and every $x \ge 0$,
$$\int_0^x w_{\eta_u^f}(t)\,\mathrm{d}u = \eta_x^f([t, \infty))$$
for Lebesgue-almost every $t > 0$. -/
theorem ae_intervalIntegral_inverseSubordinatorKernel_eq_tail {μ : Measure ℝ≥0} {f : ℝ → ℝ}
    (hμ : TauCeti.IsBernsteinLevyMeasure μ) (hf : TauCeti.IsBernsteinFunction f)
    (hf_eq : Set.EqOn f (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      (∫ u in (0 : ℝ)..x,
          inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t) =
        (TauCeti.subordinatorMeasure f x.toNNReal).real {u : ℝ≥0 | t ≤ (u : ℝ)} := by
  let g₁ : ℝ → ℝ := fun t ↦
    ∫ u in (0 : ℝ)..x,
      inverseSubordinatorKernel μ (TauCeti.subordinatorMeasure f u.toNNReal) t
  let g₂ : ℝ → ℝ := fun t ↦
    (TauCeti.subordinatorMeasure f x.toNNReal).real {u : ℝ≥0 | t ≤ (u : ℝ)}
  have hsub_int : ∀ s > (0 : ℝ),
      IntegrableOn (fun t : ℝ ↦ (g₁ t - g₂ t) * Real.exp (-(s * t))) (Ioi 0) volume := by
    intro s hs
    have h1 := integrableOn_exp_neg_mul_intervalIntegral_inverseSubordinatorKernel hμ hf hf_eq hs hx
    have h2 := (integrableOn_and_laplace_subordinatorMeasure_tail hf hf_eq hs hx).1
    refine (h1.sub h2).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.sub_apply, g₁, g₂]
    rw [neg_mul]
    ring
  have hsub_lap : ∀ s > (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), (g₁ t - g₂ t) * Real.exp (-(s * t)) = 0 := by
    intro s hs
    have h1 := integrableOn_exp_neg_mul_intervalIntegral_inverseSubordinatorKernel hμ hf hf_eq hs hx
    have h2 := (integrableOn_and_laplace_subordinatorMeasure_tail hf hf_eq hs hx).1
    have hcongr : (fun t : ℝ ↦ (g₁ t - g₂ t) * Real.exp (-(s * t))) =
        fun t : ℝ ↦ Real.exp (-s * t) * g₁ t - Real.exp (-s * t) * g₂ t := by
      ext t
      rw [neg_mul]
      ring
    rw [hcongr, integral_sub h1 h2,
      integral_exp_neg_mul_intervalIntegral_inverseSubordinatorKernel hμ hf hf_eq hs hx,
      (integrableOn_and_laplace_subordinatorMeasure_tail hf hf_eq hs hx).2, sub_self]
  have hae := MeasureTheory.ae_eq_zero_of_laplace_eq_zero_of_gt hsub_int hsub_lap
  filter_upwards [hae] with t ht
  exact sub_eq_zero.mp ht

end ProbabilityTheory
