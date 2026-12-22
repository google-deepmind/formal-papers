module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Jordan and Stieltjes Decomposition of Càglàd Bounded-Variation Trajectories

Pathwise Jordan decomposition, jump calculus, and continuous Stieltjes decomposition for
real-valued càglàd trajectories $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ of locally bounded
variation with $f(0) = 0$, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.IsCagladBVZero`: càglàd BV trajectories on $\mathbb{R}_{\ge 0}$ with
  $f(0) = 0$.
- `ProbabilityTheory.cagladTotalVar`, `ProbabilityTheory.cagladPosPart`,
  `ProbabilityTheory.cagladNegPart`: minimal Jordan decomposition ($f = f^+ - f^-$,
  $V = f^+ + f^-$).
- `ProbabilityTheory.cagladJump`, `ProbabilityTheory.cagladJumpPos`,
  `ProbabilityTheory.cagladJumpNeg`: right-hand jumps, summability, and $C^1$ jump identity.
- `ProbabilityTheory.cagladContPos`, `ProbabilityTheory.cagladContNeg`,
  `ProbabilityTheory.cagladContPosStieltjes`, `ProbabilityTheory.cagladContNegStieltjes`:
  continuous monotone parts bundled as atomless `StieltjesFunction ℝ≥0` integrators.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Càglàd Locally-Bounded-Variation Space & Linear Closure -/

/-- Predicate asserting that $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ satisfies $f(0) = 0$, is
càglàd, and has locally bounded variation on $\mathbb{R}_{\ge 0}$. -/
def IsCagladBVZero (f : ℝ≥0 → ℝ) : Prop :=
  f 0 = 0 ∧ IsCaglad f ∧ LocallyBoundedVariationOn f Set.univ

theorem isCagladBVZero_def (f : ℝ≥0 → ℝ) :
    IsCagladBVZero f = (f 0 = 0 ∧ IsCaglad f ∧ LocallyBoundedVariationOn f Set.univ) := by rfl

@[simp, grind =]
theorem isCagladBVZero_iff (f : ℝ≥0 → ℝ) :
    IsCagladBVZero f ↔ f 0 = 0 ∧ IsCaglad f ∧ LocallyBoundedVariationOn f Set.univ := Iff.rfl

theorem IsCagladBVZero.apply_zero {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) : f 0 = 0 := hf.1

theorem IsCagladBVZero.isCaglad {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) : IsCaglad f := hf.2.1

theorem IsCagladBVZero.locallyBoundedVariationOn {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    LocallyBoundedVariationOn f Set.univ := hf.2.2

/-- Compact-horizon characterization of `ProbabilityTheory.IsCagladBVZero` on $[0, T]$. -/
theorem isCagladBVZero_iff_forall_Icc (f : ℝ≥0 → ℝ) :
    IsCagladBVZero f ↔
      f 0 = 0 ∧ IsCaglad f ∧ ∀ T : ℝ≥0, BoundedVariationOn f (Set.Icc 0 T) := by
  rw [isCagladBVZero_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h T ↦ ?_, fun h a b _ _ ↦ ?_⟩
  · simpa using h 0 T (Set.mem_univ 0) (Set.mem_univ T)
  · exact (h b).mono fun u hu ↦ ⟨zero_le, hu.2.2⟩

/-- Every trajectory in `ProbabilityTheory.IsCagladBVZero` has bounded variation on $[0, T]$. -/
theorem IsCagladBVZero.boundedVariationOn_Icc {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    BoundedVariationOn f (Set.Icc 0 T) := ((isCagladBVZero_iff_forall_Icc f).mp hf).2.2 T

/-- The zero trajectory belongs to `ProbabilityTheory.IsCagladBVZero`. -/
theorem IsCagladBVZero.zero : IsCagladBVZero 0 := by
  refine ⟨rfl, IsCaglad.const, fun a b _ _ ↦ ?_⟩
  rw [BoundedVariationOn, eVariationOn.constant_on (f := (0 : ℝ≥0 → ℝ))
    (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]
  exact ENNReal.zero_ne_top

/-- Negation preserves `ProbabilityTheory.IsCagladBVZero`. -/
theorem IsCagladBVZero.neg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) : IsCagladBVZero (-f) :=
  ⟨by simp [hf.apply_zero], hf.isCaglad.continuous_comp continuous_neg,
    fun a b ha hb ↦ by rw [BoundedVariationOn, eVariationOn.neg]; exact hf.2.2 a b ha hb⟩

/-- Scalar multiplication preserves `ProbabilityTheory.IsCagladBVZero`. -/
theorem IsCagladBVZero.const_smul (c : ℝ) {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    IsCagladBVZero (c • f) := by
  refine ⟨by simp [hf.apply_zero], hf.isCaglad.const_smul c, ?_⟩
  have hc : LocallyBoundedVariationOn (fun _ : ℝ≥0 ↦ c) Set.univ := fun a b _ _ ↦ by
    rw [BoundedVariationOn, eVariationOn.constant_on (f := fun _ : ℝ≥0 ↦ c)
      (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]
    exact ENNReal.zero_ne_top
  exact hc.smul hf.locallyBoundedVariationOn

/-- Addition preserves `ProbabilityTheory.IsCagladBVZero`. -/
theorem IsCagladBVZero.add {f g : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (hg : IsCagladBVZero g) :
    IsCagladBVZero (f + g) :=
  ⟨by simp [hf.apply_zero, hg.apply_zero], hf.isCaglad.add hg.isCaglad,
    hf.locallyBoundedVariationOn.add hg.locallyBoundedVariationOn⟩

/-- Subtraction preserves `ProbabilityTheory.IsCagladBVZero`. -/
theorem IsCagladBVZero.sub {f g : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (hg : IsCagladBVZero g) :
    IsCagladBVZero (f - g) :=
  ⟨by simp [hf.apply_zero, hg.apply_zero], hf.isCaglad.sub hg.isCaglad,
    hf.locallyBoundedVariationOn.sub hg.locallyBoundedVariationOn⟩

/-- Every `ProbabilityTheory.IsCagladBVZero` trajectory is bounded on $[0, T]$. -/
theorem IsCagladBVZero.isBounded_image_Icc {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    Bornology.IsBounded (f '' Set.Icc 0 T) :=
  isBounded_image_of_isCaglad_of_isCompact hf.isCaglad isCompact_Icc

/-! ### 2. Minimal Jordan Decomposition -/

/-- Cumulative total variation $V_f(t) = V_0^t(f)$ on $[0, t] \subseteq \mathbb{R}_{\ge 0}$. -/
noncomputable def cagladTotalVar (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  variationOnFromTo f Set.univ 0 t

/-- Positive variation part $f^+(t) = \frac{1}{2}(V_f(t) + f(t))$ of the Jordan decomposition. -/
noncomputable def cagladPosPart (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * (cagladTotalVar f t + f t)

/-- Negative variation part $f^-(t) = \frac{1}{2}(V_f(t) - f(t))$ of the Jordan decomposition. -/
noncomputable def cagladNegPart (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * (cagladTotalVar f t - f t)

theorem cagladTotalVar_def (f : ℝ≥0 → ℝ) :
    cagladTotalVar f = fun t ↦ variationOnFromTo f Set.univ 0 t := by rfl

@[grind =]
theorem cagladTotalVar_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladTotalVar f t = variationOnFromTo f Set.univ 0 t := by rfl

theorem cagladPosPart_def (f : ℝ≥0 → ℝ) :
    cagladPosPart f = fun t ↦ (1 / 2 : ℝ) * (cagladTotalVar f t + f t) := by rfl

@[grind =]
theorem cagladPosPart_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladPosPart f t = (1 / 2 : ℝ) * (cagladTotalVar f t + f t) := by rfl

theorem cagladNegPart_def (f : ℝ≥0 → ℝ) :
    cagladNegPart f = fun t ↦ (1 / 2 : ℝ) * (cagladTotalVar f t - f t) := by rfl

@[grind =]
theorem cagladNegPart_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladNegPart f t = (1 / 2 : ℝ) * (cagladTotalVar f t - f t) := by rfl

/-- At the origin $t = 0$, the cumulative total variation vanishes. -/
@[simp, grind =]
theorem cagladTotalVar_zero (f : ℝ≥0 → ℝ) : cagladTotalVar f 0 = 0 :=
  variationOnFromTo.self f Set.univ 0

/-- Cumulative total variation on $[0, t] \subseteq \mathbb{R}_{\ge 0}$ is non-negative. -/
theorem cagladTotalVar_nonneg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ cagladTotalVar f t := by
  rw [cagladTotalVar_apply]
  exact variationOnFromTo.nonneg_of_le f Set.univ (zero_le : (0 : ℝ≥0) ≤ t)

/-- When $f(0) = 0$, the positive variation part vanishes at $t = 0$. -/
theorem cagladPosPart_zero {f : ℝ≥0 → ℝ} (hf0 : f 0 = 0) : cagladPosPart f 0 = 0 := by
  rw [cagladPosPart_apply, cagladTotalVar_zero, hf0]; ring

/-- When $f(0) = 0$, the negative variation part vanishes at $t = 0$. -/
theorem cagladNegPart_zero {f : ℝ≥0 → ℝ} (hf0 : f 0 = 0) : cagladNegPart f 0 = 0 := by
  rw [cagladNegPart_apply, cagladTotalVar_zero, hf0]; ring

/-- Pointwise total-variation sum identity $f^+(t) + f^-(t) = V_f(t)$. -/
@[simp, grind =]
theorem cagladPosPart_add_cagladNegPart (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladPosPart f t + cagladNegPart f t = cagladTotalVar f t := by
  rw [cagladPosPart_apply, cagladNegPart_apply]; ring

/-- Pointwise Jordan difference identity $f^+(t) - f^-(t) = f(t)$. -/
@[simp, grind =]
theorem cagladPosPart_sub_cagladNegPart (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladPosPart f t - cagladNegPart f t = f t := by
  rw [cagladPosPart_apply, cagladNegPart_apply]; ring

/-- Uniqueness of $(f^+, f^-)$ characterized by $p - q = f$ and $p + q = V_f$. -/
theorem eq_cagladPosPart_and_cagladNegPart_of_sub_of_add {f p q : ℝ≥0 → ℝ}
    (hsub : ∀ t, p t - q t = f t) (hadd : ∀ t, p t + q t = cagladTotalVar f t) :
    p = cagladPosPart f ∧ q = cagladNegPart f := by
  refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩ <;>
    { have := hsub t; have := hadd t
      simp only [cagladPosPart_apply, cagladNegPart_apply]; linarith }

/-- Minimality of total variation: $V_f(t) \le p(t) + q(t)$ whenever $p, q$ are monotone with
$p(0) = q(0) = 0$ and $p - q = f$. -/
theorem cagladTotalVar_le_of_monotone_sub {f p q : ℝ≥0 → ℝ} (hp : Monotone p) (hq : Monotone q)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (hsub : ∀ t, p t - q t = f t) (t : ℝ≥0) :
    cagladTotalVar f t ≤ p t + q t := by
  have hf_eq : f = p - q := funext fun u ↦ (hsub u).symm
  rw [cagladTotalVar_apply, variationOnFromTo.eq_of_le f Set.univ (zero_le : (0 : ℝ≥0) ≤ t),
    Set.univ_inter, hf_eq]
  refine ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (hp0 ▸ hp zero_le) (hq0 ▸ hq zero_le)) ?_
  calc eVariationOn (p - q) (Set.Icc 0 t)
      ≤ eVariationOn p (Set.Icc 0 t) + eVariationOn q (Set.Icc 0 t) := eVariationOn.sub_le
    _ = ENNReal.ofReal (p t - p 0) + ENNReal.ofReal (q t - q 0) := by
        have hvp := hp.monotoneOn Set.univ |>.eVariationOn_eq (Set.mem_univ 0) (Set.mem_univ t)
        have hvq := hq.monotoneOn Set.univ |>.eVariationOn_eq (Set.mem_univ 0) (Set.mem_univ t)
        simpa using congrArg₂ (· + ·) hvp hvq
    _ = ENNReal.ofReal (p t + q t) := by
        rw [hp0, hq0, sub_zero, sub_zero,
          ENNReal.ofReal_add (hp0 ▸ hp zero_le) (hq0 ▸ hq zero_le)]

/-- Minimality of `cagladPosPart`: $f^+(t) \le p(t)$ for any monotone decomposition $f = p - q$
with $p(0) = q(0) = 0$. -/
theorem cagladPosPart_le_of_monotone_sub {f p q : ℝ≥0 → ℝ} (hp : Monotone p) (hq : Monotone q)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (hsub : ∀ t, p t - q t = f t) (t : ℝ≥0) :
    cagladPosPart f t ≤ p t := by
  have := cagladTotalVar_le_of_monotone_sub hp hq hp0 hq0 hsub t
  have := hsub t; rw [cagladPosPart_apply]; linarith

/-- Minimality of `cagladNegPart`: $f^-(t) \le q(t)$ for any monotone decomposition $f = p - q$
with $p(0) = q(0) = 0$. -/
theorem cagladNegPart_le_of_monotone_sub {f p q : ℝ≥0 → ℝ} (hp : Monotone p) (hq : Monotone q)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (hsub : ∀ t, p t - q t = f t) (t : ℝ≥0) :
    cagladNegPart f t ≤ q t := by
  have := cagladTotalVar_le_of_monotone_sub hp hq hp0 hq0 hsub t
  have := hsub t; rw [cagladNegPart_apply]; linarith

/-- Monotonicity of `cagladTotalVar` under locally bounded variation. -/
theorem monotone_cagladTotalVar {f : ℝ≥0 → ℝ} (hbv : LocallyBoundedVariationOn f Set.univ) :
    Monotone (cagladTotalVar f) :=
  monotoneOn_univ.mp (variationOnFromTo.monotoneOn hbv (Set.mem_univ 0))

/-- Monotonicity of `cagladPosPart` under locally bounded variation. -/
theorem monotone_cagladPosPart {f : ℝ≥0 → ℝ} (hbv : LocallyBoundedVariationOn f Set.univ) :
    Monotone (cagladPosPart f) := fun s t hst ↦ by
  have h := variationOnFromTo.add_self_monotoneOn hbv (Set.mem_univ 0)
    (Set.mem_univ s) (Set.mem_univ t) hst
  simp only [Pi.add_apply] at h; simp only [cagladPosPart_apply, cagladTotalVar_apply]; linarith

/-- Monotonicity of `cagladNegPart` under locally bounded variation. -/
theorem monotone_cagladNegPart {f : ℝ≥0 → ℝ} (hbv : LocallyBoundedVariationOn f Set.univ) :
    Monotone (cagladNegPart f) := fun s t hst ↦ by
  have h := variationOnFromTo.sub_self_monotoneOn hbv (Set.mem_univ 0)
    (Set.mem_univ s) (Set.mem_univ t) hst
  simp only [Pi.sub_apply] at h; simp only [cagladNegPart_apply, cagladTotalVar_apply]; linarith

/-- Non-negativity of `cagladPosPart` when $f(0) = 0$ and $f$ has locally bounded variation. -/
theorem cagladPosPart_nonneg {f : ℝ≥0 → ℝ} (hf0 : f 0 = 0)
    (hbv : LocallyBoundedVariationOn f Set.univ) (t : ℝ≥0) : 0 ≤ cagladPosPart f t :=
  cagladPosPart_zero hf0 ▸ monotone_cagladPosPart hbv zero_le

/-- Non-negativity of `cagladNegPart` when $f(0) = 0$ and $f$ has locally bounded variation. -/
theorem cagladNegPart_nonneg {f : ℝ≥0 → ℝ} (hf0 : f 0 = 0)
    (hbv : LocallyBoundedVariationOn f Set.univ) (t : ℝ≥0) : 0 ≤ cagladNegPart f t :=
  cagladNegPart_zero hf0 ▸ monotone_cagladNegPart hbv zero_le

/-- Uniform bound $|f(t)| \le V_f(T)$ on $[0, T]$ for `IsCagladBVZero f`. -/
theorem IsCagladBVZero.abs_le_cagladTotalVar {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    {t T : ℝ≥0} (ht : t ≤ T) : |f t| ≤ cagladTotalVar f T := by
  have h0 := variationOnFromTo.abs_sub_le_sub_of_le hf.locallyBoundedVariationOn
    (Set.mem_univ 0) (Set.mem_univ 0) (Set.mem_univ t) (zero_le : (0 : ℝ≥0) ≤ t)
  rw [hf.apply_zero, sub_zero, variationOnFromTo.self, sub_zero] at h0
  exact h0.trans (monotone_cagladTotalVar hf.locallyBoundedVariationOn ht)

/-- Uniform bound $|f(t+)| \le V_f(T + 1)$ for $t \le T$ under `IsCagladBVZero f`. -/
theorem IsCagladBVZero.abs_rightLim_le_cagladTotalVar {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    {t T : ℝ≥0} (ht : t ≤ T) : |Function.rightLim f t| ≤ cagladTotalVar f (T + 1) := by
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
    (hf.isCaglad.tendsto_nhdsGT_rightLim t)) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_of_le_of_lt ht (lt_add_one T))] with u hu
  exact hf.abs_le_cagladTotalVar hu.2.le

/-- Boundedness of `Function.rightLim f` on $[0, T]$ under `IsCagladBVZero f`. -/
theorem IsCagladBVZero.isBounded_image_rightLim_Icc {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (T : ℝ≥0) : Bornology.IsBounded (Function.rightLim f '' Set.Icc 0 T) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨cagladTotalVar f (T + 1), fun _ ⟨t, ht, htx⟩ ↦ by
    simpa [← htx, Real.dist_eq] using hf.abs_rightLim_le_cagladTotalVar ht.2⟩

/-- Cumulative total variation of an `IsCagladBVZero` trajectory is càglàd. -/
theorem isCaglad_cagladTotalVar {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    IsCaglad (cagladTotalVar f) where
  isLeftContinuous t := by
    have hl : Tendsto f (𝓝[Set.univ ∩ Set.Iio t] t) (𝓝 (f t)) := by
      simpa using (hf.isCaglad.isLeftContinuous t).tendsto
    simpa [ContinuousWithinAt, cagladTotalVar_def] using variationOnFromTo.tendsto_left
      (Set.mem_univ (0 : ℝ≥0)) (Set.mem_univ t) hf.locallyBoundedVariationOn hl
  tendsto_nhdsGT t := by
    have hr : Tendsto f (𝓝[Set.univ ∩ Set.Ioi t] t) (𝓝 (Function.rightLim f t)) := by
      simpa using hf.isCaglad.tendsto_nhdsGT_rightLim t
    exact ⟨cagladTotalVar f t + dist (f t) (Function.rightLim f t), by
      simpa [cagladTotalVar_def] using variationOnFromTo.tendsto_right (Set.mem_univ (0 : ℝ≥0))
        (Set.mem_univ t) hf.locallyBoundedVariationOn hr⟩

/-- The positive variation part of an `IsCagladBVZero` trajectory is càglàd. -/
theorem isCaglad_cagladPosPart {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    IsCaglad (cagladPosPart f) :=
  ((isCaglad_cagladTotalVar hf).add hf.isCaglad).const_smul (1 / 2 : ℝ)

/-- The negative variation part of an `IsCagladBVZero` trajectory is càglàd. -/
theorem isCaglad_cagladNegPart {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    IsCaglad (cagladNegPart f) :=
  ((isCaglad_cagladTotalVar hf).sub hf.isCaglad).const_smul (1 / 2 : ℝ)

/-- `cagladTotalVar` preserves `IsCagladBVZero`. -/
theorem IsCagladBVZero.cagladTotalVar {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    IsCagladBVZero (ProbabilityTheory.cagladTotalVar f) :=
  ⟨cagladTotalVar_zero f, isCaglad_cagladTotalVar hf,
    (monotone_cagladTotalVar hf.locallyBoundedVariationOn).monotoneOn Set.univ
      |>.locallyBoundedVariationOn⟩

/-- `cagladPosPart` preserves `IsCagladBVZero`. -/
theorem IsCagladBVZero.cagladPosPart {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    IsCagladBVZero (ProbabilityTheory.cagladPosPart f) :=
  ⟨cagladPosPart_zero hf.apply_zero, isCaglad_cagladPosPart hf,
    (monotone_cagladPosPart hf.locallyBoundedVariationOn).monotoneOn Set.univ
      |>.locallyBoundedVariationOn⟩

/-- `cagladNegPart` preserves `IsCagladBVZero`. -/
theorem IsCagladBVZero.cagladNegPart {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    IsCagladBVZero (ProbabilityTheory.cagladNegPart f) :=
  ⟨cagladNegPart_zero hf.apply_zero, isCaglad_cagladNegPart hf,
    (monotone_cagladNegPart hf.locallyBoundedVariationOn).monotoneOn Set.univ
      |>.locallyBoundedVariationOn⟩

/-! ### 3. Right-Hand Jumps, Summability, and $C^1$ Single-Jump Calculus -/

/-- Right-hand jump $\Delta^+ f(t) = f(t+) - f(t)$ of a càglàd trajectory at time $t$. -/
noncomputable def cagladJump (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Function.rightLim f t - f t

/-- Positive part $\Delta^{+, +} f(t) = \max(0, \Delta^+ f(t))$ of the right-hand jump. -/
noncomputable def cagladJumpPos (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := max 0 (cagladJump f t)

/-- Negative part $\Delta^{+, -} f(t) = \max(0, -\Delta^+ f(t))$ of the right-hand jump. -/
noncomputable def cagladJumpNeg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := max 0 (-cagladJump f t)

theorem cagladJump_def (f : ℝ≥0 → ℝ) :
    cagladJump f = fun t ↦ Function.rightLim f t - f t := by rfl

@[grind =]
theorem cagladJump_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladJump f t = Function.rightLim f t - f t := by rfl

theorem cagladJumpPos_def (f : ℝ≥0 → ℝ) :
    cagladJumpPos f = fun t ↦ max 0 (cagladJump f t) := by rfl

@[grind =]
theorem cagladJumpPos_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladJumpPos f t = max 0 (cagladJump f t) := by rfl

theorem cagladJumpNeg_def (f : ℝ≥0 → ℝ) :
    cagladJumpNeg f = fun t ↦ max 0 (-cagladJump f t) := by rfl

@[grind =]
theorem cagladJumpNeg_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladJumpNeg f t = max 0 (-cagladJump f t) := by rfl

/-- Non-negativity of `cagladJumpPos`. -/
theorem cagladJumpPos_nonneg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ cagladJumpPos f t := by
  rw [cagladJumpPos_apply]; exact le_max_left 0 _

/-- Non-negativity of `cagladJumpNeg`. -/
theorem cagladJumpNeg_nonneg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ cagladJumpNeg f t := by
  rw [cagladJumpNeg_apply]; exact le_max_left 0 _

/-- Decomposition $\Delta^+ f(t) = \Delta^{+, +} f(t) - \Delta^{+, -} f(t)$. -/
@[simp, grind =]
theorem cagladJumpPos_sub_cagladJumpNeg (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladJumpPos f t - cagladJumpNeg f t = cagladJump f t := by
  rw [cagladJumpPos_apply, cagladJumpNeg_apply]
  rcases le_total 0 (cagladJump f t) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Modulus identity $\Delta^{+, +} f(t) + \Delta^{+, -} f(t) = |\Delta^+ f(t)|$. -/
@[simp, grind =]
theorem cagladJumpPos_add_cagladJumpNeg (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladJumpPos f t + cagladJumpNeg f t = |cagladJump f t| := by
  rw [cagladJumpPos_apply, cagladJumpNeg_apply]
  rcases le_total 0 (cagladJump f t) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h, zero_add]

/-- Complementarity $\min(\Delta^{+, +} f(t), \Delta^{+, -} f(t)) = 0$. -/
@[simp, grind =]
theorem min_cagladJumpPos_cagladJumpNeg (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    min (cagladJumpPos f t) (cagladJumpNeg f t) = 0 := by
  rw [cagladJumpPos_apply, cagladJumpNeg_apply]
  rcases le_total 0 (cagladJump f t) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), min_eq_right h]
  · rw [max_eq_left h, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Right limit of `cagladTotalVar`: $V_f(t+) = V_f(t) + |\Delta^+ f(t)|$. -/
theorem rightLim_cagladTotalVar {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    Function.rightLim (cagladTotalVar f) t = cagladTotalVar f t + |cagladJump f t| := by
  have hr : Tendsto f (𝓝[Set.univ ∩ Set.Ioi t] t) (𝓝 (Function.rightLim f t)) := by
    simpa using hf.isCaglad.tendsto_nhdsGT_rightLim t
  have hv : Tendsto (cagladTotalVar f) (𝓝[>] t)
      (𝓝 (cagladTotalVar f t + dist (f t) (Function.rightLim f t))) := by
    simpa [cagladTotalVar_def] using variationOnFromTo.tendsto_right (Set.mem_univ (0 : ℝ≥0))
      (Set.mem_univ t) hf.locallyBoundedVariationOn hr
  rw [rightLim_eq_of_tendsto hv, Real.dist_eq, abs_sub_comm, ← cagladJump_apply]

/-- Jump of `cagladTotalVar`: $\Delta^+ V_f(t) = |\Delta^+ f(t)|$. -/
theorem cagladJump_cagladTotalVar {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    cagladJump (cagladTotalVar f) t = |cagladJump f t| := by
  rw [cagladJump_apply, rightLim_cagladTotalVar hf t, add_sub_cancel_left]

/-- Right limit of `cagladPosPart`: $f^+(t+) = f^+(t) + \Delta^{+, +} f(t)$. -/
theorem rightLim_cagladPosPart {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    Function.rightLim (cagladPosPart f) t = cagladPosPart f t + cagladJumpPos f t := by
  have hlim : Tendsto (cagladPosPart f) (𝓝[>] t)
      (𝓝 ((1 / 2 : ℝ) * (Function.rightLim (cagladTotalVar f) t + Function.rightLim f t))) := by
    simpa [cagladPosPart_def] using (((isCaglad_cagladTotalVar hf).tendsto_nhdsGT_rightLim t).add
      (hf.isCaglad.tendsto_nhdsGT_rightLim t)).const_mul (1 / 2 : ℝ)
  rw [rightLim_eq_of_tendsto hlim, rightLim_cagladTotalVar hf t, cagladPosPart_apply,
    cagladJumpPos_apply, cagladJump_apply]
  rcases le_total 0 (Function.rightLim f t - f t) with h | h
  · rw [abs_of_nonneg h, max_eq_right h]; ring
  · rw [abs_of_nonpos h, max_eq_left h]; ring

/-- Jump of `cagladPosPart`: $\Delta^+(f^+)(t) = \Delta^{+, +} f(t)$. -/
theorem cagladJump_cagladPosPart {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    cagladJump (cagladPosPart f) t = cagladJumpPos f t := by
  rw [cagladJump_apply, rightLim_cagladPosPart hf t, add_sub_cancel_left]

/-- Right limit of `cagladNegPart`: $f^-(t+) = f^-(t) + \Delta^{+, -} f(t)$. -/
theorem rightLim_cagladNegPart {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    Function.rightLim (cagladNegPart f) t = cagladNegPart f t + cagladJumpNeg f t := by
  have hlim : Tendsto (cagladNegPart f) (𝓝[>] t)
      (𝓝 ((1 / 2 : ℝ) * (Function.rightLim (cagladTotalVar f) t - Function.rightLim f t))) := by
    simpa [cagladNegPart_def] using (((isCaglad_cagladTotalVar hf).tendsto_nhdsGT_rightLim t).sub
      (hf.isCaglad.tendsto_nhdsGT_rightLim t)).const_mul (1 / 2 : ℝ)
  rw [rightLim_eq_of_tendsto hlim, rightLim_cagladTotalVar hf t, cagladNegPart_apply,
    cagladJumpNeg_apply, cagladJump_apply]
  rcases le_total 0 (Function.rightLim f t - f t) with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]; ring

/-- Jump of `cagladNegPart`: $\Delta^+(f^-)(t) = \Delta^{+, -} f(t)$. -/
theorem cagladJump_cagladNegPart {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    cagladJump (cagladNegPart f) t = cagladJumpNeg f t := by
  rw [cagladJump_apply, rightLim_cagladNegPart hf t, add_sub_cancel_left]

private theorem sum_ite_Ico_rightLim_sub_le {g : ℝ≥0 → ℝ} (hg : Monotone g) :
    ∀ (n : ℕ) (S : Finset ℝ≥0) {a b : ℝ≥0}, S.card = n → a ≤ b →
      ∑ s ∈ S, (if a ≤ s ∧ s < b then Function.rightLim g s - g s else 0) ≤ g b - g a
  | 0, S, a, b, hcard, hab => by
      rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]; exact sub_nonneg.mpr (hg hab)
  | n + 1, S, a, b, hcard, hab => by
      have hS : S.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
      let m := S.max' hS
      have hm_mem : m ∈ S := S.max'_mem hS
      have hcard' : (S.erase m).card = n := by rw [Finset.card_erase_of_mem hm_mem, hcard]; rfl
      rw [← Finset.add_sum_erase S _ hm_mem]
      by_cases hmb : m < b
      · by_cases ham : a ≤ m
        · have hterm : (if a ≤ m ∧ m < b then Function.rightLim g m - g m else 0) =
              Function.rightLim g m - g m := ite_eq_left_iff.mpr fun h ↦ absurd ⟨ham, hmb⟩ h
          have hsub : ∑ s ∈ S.erase m,
              (if a ≤ s ∧ s < b then Function.rightLim g s - g s else 0) =
              ∑ s ∈ S.erase m,
                (if a ≤ s ∧ s < m then Function.rightLim g s - g s else 0) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hsm : s < m := lt_of_le_of_ne (S.le_max' s (Finset.mem_of_mem_erase hs))
              (Finset.ne_of_mem_erase hs)
            simp [show (a ≤ s ∧ s < b) ↔ (a ≤ s ∧ s < m) from
              ⟨fun h ↦ ⟨h.1, hsm⟩, fun h ↦ ⟨h.1, h.2.trans hmb⟩⟩]
          have hih := sum_ite_Ico_rightLim_sub_le hg n (S.erase m) hcard' ham
          linarith [hg.rightLim_le hmb]
        · have hterm : (if a ≤ m ∧ m < b then Function.rightLim g m - g m else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 ham
          have hzero : ∑ s ∈ S.erase m,
              (if a ≤ s ∧ s < b then Function.rightLim g s - g s else 0) = 0 :=
            Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun h ↦
              False.elim (ham (h.1.trans (S.le_max' s (Finset.mem_of_mem_erase hs))))
          linarith [hg hab]
      · have hterm : (if a ≤ m ∧ m < b then Function.rightLim g m - g m else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hmb
        linarith [sum_ite_Ico_rightLim_sub_le hg n (S.erase m) hcard' hab]

private theorem summable_ite_Ico_rightLim_sub {g : ℝ≥0 → ℝ} (hg : Monotone g)
    {a b : ℝ≥0} (hab : a ≤ b) :
    Summable (fun s : ℝ≥0 ↦ if a ≤ s ∧ s < b then Function.rightLim g s - g s else 0) :=
  summable_of_sum_le
    (fun s ↦ by
      by_cases h : a ≤ s ∧ s < b
      · simp [h, sub_nonneg.mpr (hg.le_rightLim le_rfl)]
      · simp [h])
    fun S ↦ sum_ite_Ico_rightLim_sub_le hg S.card S rfl hab

private theorem sum_ite_le_rightLim_sub_le {g : ℝ≥0 → ℝ} (hg : Monotone g) (hg0 : g 0 = 0)
    (S : Finset ℝ≥0) (T : ℝ≥0) :
    ∑ s ∈ S, (if s ≤ T then Function.rightLim g s - g s else 0) ≤ Function.rightLim g T := by
  have hsplit : ∑ s ∈ S, (if s ≤ T then Function.rightLim g s - g s else 0) =
      (∑ s ∈ S, (if s < T then Function.rightLim g s - g s else 0)) +
        ∑ s ∈ S, (if s = T then Function.rightLim g s - g s else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rcases lt_trichotomy s T with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  have h1 : (∑ s ∈ S, if s < T then Function.rightLim g s - g s else 0) ≤ g T := by
    simpa [hg0] using sum_ite_Ico_rightLim_sub_le hg S.card S rfl (zero_le : (0 : ℝ≥0) ≤ T)
  have h2 : ∑ s ∈ S, (if s = T then Function.rightLim g s - g s else 0) ≤
      Function.rightLim g T - g T := by
    by_cases hT : T ∈ S <;> simp [hT, sub_nonneg.mpr (hg.le_rightLim le_rfl)]
  linarith

private theorem summable_ite_lt_of_bound {Δ : ℝ≥0 → ℝ} {t : ℝ≥0} {B : ℝ}
    (hnn : ∀ s, 0 ≤ Δ s) (hsum : ∀ S : Finset ℝ≥0, ∑ s ∈ S, (if s < t then Δ s else 0) ≤ B) :
    Summable (fun s : ℝ≥0 ↦ if s < t then Δ s else 0) :=
  summable_of_sum_le (fun s ↦ by by_cases h : s < t <;> simp [h, hnn s]) hsum

private theorem summable_ite_le_of_bound {Δ : ℝ≥0 → ℝ} {T : ℝ≥0} {B : ℝ}
    (hnn : ∀ s, 0 ≤ Δ s) (hsum : ∀ S : Finset ℝ≥0, ∑ s ∈ S, (if s ≤ T then Δ s else 0) ≤ B) :
    Summable (fun s : ℝ≥0 ↦ if s ≤ T then Δ s else 0) :=
  summable_of_sum_le (fun s ↦ by by_cases h : s ≤ T <;> simp [h, hnn s]) hsum

/-- Finite partial sums of $\Delta^{+, +} f$ over $s < t$ are bounded by $f^+(t)$. -/
theorem sum_ite_lt_cagladJumpPos_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (S : Finset ℝ≥0) (t : ℝ≥0) :
    ∑ s ∈ S, (if s < t then cagladJumpPos f s else 0) ≤ cagladPosPart f t := by
  have h := sum_ite_Ico_rightLim_sub_le
    (monotone_cagladPosPart hf.locallyBoundedVariationOn) S.card S rfl (zero_le : (0 : ℝ≥0) ≤ t)
  rw [cagladPosPart_zero hf.apply_zero, sub_zero] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ ↦ ?_) h
  by_cases hs : s < t
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨zero_le, hs⟩ hn,
      ← cagladJump_cagladPosPart hf s, cagladJump_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs]

/-- Summability of positive jumps $\Delta^{+, +} f(s)$ over $s < t$. -/
theorem summable_ite_lt_cagladJumpPos {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦ if s < t then cagladJumpPos f s else 0) :=
  summable_ite_lt_of_bound (cagladJumpPos_nonneg f) fun S ↦ sum_ite_lt_cagladJumpPos_le hf S t

/-- Unconditional sum bound $\sum_{s < t} \Delta^{+, +} f(s) \le f^+(t)$. -/
theorem tsum_ite_lt_cagladJumpPos_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    (∑' s : ℝ≥0, if s < t then cagladJumpPos f s else 0) ≤ cagladPosPart f t :=
  (summable_ite_lt_cagladJumpPos hf t).tsum_le_of_sum_le fun S ↦
    sum_ite_lt_cagladJumpPos_le hf S t

/-- Finite partial sums of $\Delta^{+, +} f$ over $s \le T$ are bounded by $f^+(T+)$. -/
theorem sum_ite_le_cagladJumpPos_le_rightLim {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (S : Finset ℝ≥0) (T : ℝ≥0) :
    ∑ s ∈ S, (if s ≤ T then cagladJumpPos f s else 0) ≤
      Function.rightLim (cagladPosPart f) T := by
  have h := sum_ite_le_rightLim_sub_le
    (monotone_cagladPosPart hf.locallyBoundedVariationOn) (cagladPosPart_zero hf.apply_zero) S T
  refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ ↦ ?_) h
  by_cases hs : s ≤ T
  · simp only [hs, ↓reduceIte]; rw [← cagladJump_cagladPosPart hf s, cagladJump_apply]
  · simp [hs]

/-- Right-limit bound $f^+(T+) \le f^+(T + 1)$. -/
theorem rightLim_cagladPosPart_le_add_one {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    Function.rightLim (cagladPosPart f) T ≤ cagladPosPart f (T + 1) :=
  (monotone_cagladPosPart hf.locallyBoundedVariationOn).rightLim_le (lt_add_one T)

/-- Summability of positive jumps $\Delta^{+, +} f(s)$ over $s \le T$. -/
theorem summable_ite_le_cagladJumpPos {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦ if s ≤ T then cagladJumpPos f s else 0) :=
  summable_ite_le_of_bound (cagladJumpPos_nonneg f) fun S ↦
    sum_ite_le_cagladJumpPos_le_rightLim hf S T

/-- Unconditional sum bound $\sum_{s \le T} \Delta^{+, +} f(s) \le f^+(T+)$. -/
theorem tsum_ite_le_cagladJumpPos_le_rightLim {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    (∑' s : ℝ≥0, if s ≤ T then cagladJumpPos f s else 0) ≤
      Function.rightLim (cagladPosPart f) T :=
  (summable_ite_le_cagladJumpPos hf T).tsum_le_of_sum_le fun S ↦
    sum_ite_le_cagladJumpPos_le_rightLim hf S T

/-- Finite partial sums of $\Delta^{+, -} f$ over $s < t$ are bounded by $f^-(t)$. -/
theorem sum_ite_lt_cagladJumpNeg_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (S : Finset ℝ≥0) (t : ℝ≥0) :
    ∑ s ∈ S, (if s < t then cagladJumpNeg f s else 0) ≤ cagladNegPart f t := by
  have h := sum_ite_Ico_rightLim_sub_le
    (monotone_cagladNegPart hf.locallyBoundedVariationOn) S.card S rfl (zero_le : (0 : ℝ≥0) ≤ t)
  rw [cagladNegPart_zero hf.apply_zero, sub_zero] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ ↦ ?_) h
  by_cases hs : s < t
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨zero_le, hs⟩ hn,
      ← cagladJump_cagladNegPart hf s, cagladJump_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs]

/-- Summability of negative jumps $\Delta^{+, -} f(s)$ over $s < t$. -/
theorem summable_ite_lt_cagladJumpNeg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦ if s < t then cagladJumpNeg f s else 0) :=
  summable_ite_lt_of_bound (cagladJumpNeg_nonneg f) fun S ↦ sum_ite_lt_cagladJumpNeg_le hf S t

/-- Unconditional sum bound $\sum_{s < t} \Delta^{+, -} f(s) \le f^-(t)$. -/
theorem tsum_ite_lt_cagladJumpNeg_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    (∑' s : ℝ≥0, if s < t then cagladJumpNeg f s else 0) ≤ cagladNegPart f t :=
  (summable_ite_lt_cagladJumpNeg hf t).tsum_le_of_sum_le fun S ↦
    sum_ite_lt_cagladJumpNeg_le hf S t

/-- Finite partial sums of $\Delta^{+, -} f$ over $s \le T$ are bounded by $f^-(T+)$. -/
theorem sum_ite_le_cagladJumpNeg_le_rightLim {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (S : Finset ℝ≥0) (T : ℝ≥0) :
    ∑ s ∈ S, (if s ≤ T then cagladJumpNeg f s else 0) ≤
      Function.rightLim (cagladNegPart f) T := by
  have h := sum_ite_le_rightLim_sub_le
    (monotone_cagladNegPart hf.locallyBoundedVariationOn) (cagladNegPart_zero hf.apply_zero) S T
  refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ ↦ ?_) h
  by_cases hs : s ≤ T
  · simp only [hs, ↓reduceIte]; rw [← cagladJump_cagladNegPart hf s, cagladJump_apply]
  · simp [hs]

/-- Right-limit bound $f^-(T+) \le f^-(T + 1)$. -/
theorem rightLim_cagladNegPart_le_add_one {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    Function.rightLim (cagladNegPart f) T ≤ cagladNegPart f (T + 1) :=
  (monotone_cagladNegPart hf.locallyBoundedVariationOn).rightLim_le (lt_add_one T)

/-- Summability of negative jumps $\Delta^{+, -} f(s)$ over $s \le T$. -/
theorem summable_ite_le_cagladJumpNeg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦ if s ≤ T then cagladJumpNeg f s else 0) :=
  summable_ite_le_of_bound (cagladJumpNeg_nonneg f) fun S ↦
    sum_ite_le_cagladJumpNeg_le_rightLim hf S T

/-- Unconditional sum bound $\sum_{s \le T} \Delta^{+, -} f(s) \le f^-(T+)$. -/
theorem tsum_ite_le_cagladJumpNeg_le_rightLim {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    (∑' s : ℝ≥0, if s ≤ T then cagladJumpNeg f s else 0) ≤
      Function.rightLim (cagladNegPart f) T :=
  (summable_ite_le_cagladJumpNeg hf T).tsum_le_of_sum_le fun S ↦
    sum_ite_le_cagladJumpNeg_le_rightLim hf S T

/-- Finite partial sums of $|\Delta^+ f|$ over $s < t$ are bounded by $V_f(t)$. -/
theorem sum_ite_lt_abs_cagladJump_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (S : Finset ℝ≥0) (t : ℝ≥0) :
    ∑ s ∈ S, (if s < t then |cagladJump f s| else 0) ≤ cagladTotalVar f t := by
  have h := sum_ite_Ico_rightLim_sub_le
    (monotone_cagladTotalVar hf.locallyBoundedVariationOn) S.card S rfl (zero_le : (0 : ℝ≥0) ≤ t)
  rw [cagladTotalVar_zero f, sub_zero] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ ↦ ?_) h
  by_cases hs : s < t
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨zero_le, hs⟩ hn,
      ← cagladJump_cagladTotalVar hf s, cagladJump_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs]

/-- Summability of $|\Delta^+ f(s)|$ over $s < t$. -/
theorem summable_ite_lt_abs_cagladJump {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦ if s < t then |cagladJump f s| else 0) :=
  summable_ite_lt_of_bound (fun _ ↦ abs_nonneg _) fun S ↦ sum_ite_lt_abs_cagladJump_le hf S t

/-- Unconditional sum bound $\sum_{s < t} |\Delta^+ f(s)| \le V_f(t)$. -/
theorem tsum_ite_lt_abs_cagladJump_le {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    (∑' s : ℝ≥0, if s < t then |cagladJump f s| else 0) ≤ cagladTotalVar f t :=
  (summable_ite_lt_abs_cagladJump hf t).tsum_le_of_sum_le fun S ↦
    sum_ite_lt_abs_cagladJump_le hf S t

/-- Finite partial sums of $|\Delta^+ f|$ over $s \le T$ are bounded by $V_f(T+)$. -/
theorem sum_ite_le_abs_cagladJump_le_rightLim {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (S : Finset ℝ≥0) (T : ℝ≥0) :
    ∑ s ∈ S, (if s ≤ T then |cagladJump f s| else 0) ≤
      Function.rightLim (cagladTotalVar f) T := by
  have h := sum_ite_le_rightLim_sub_le
    (monotone_cagladTotalVar hf.locallyBoundedVariationOn) (cagladTotalVar_zero f) S T
  refine le_of_eq_of_le (Finset.sum_congr rfl fun s _ ↦ ?_) h
  by_cases hs : s ≤ T
  · simp only [hs, ↓reduceIte]; rw [← cagladJump_cagladTotalVar hf s, cagladJump_apply]
  · simp [hs]

/-- Right-limit bound $V_f(T+) \le V_f(T + 1)$. -/
theorem rightLim_cagladTotalVar_le_add_one {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    Function.rightLim (cagladTotalVar f) T ≤ cagladTotalVar f (T + 1) :=
  (monotone_cagladTotalVar hf.locallyBoundedVariationOn).rightLim_le (lt_add_one T)

/-- Summability of $|\Delta^+ f(s)|$ over $s \le T$. -/
theorem summable_ite_le_abs_cagladJump {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦ if s ≤ T then |cagladJump f s| else 0) :=
  summable_ite_le_of_bound (fun _ ↦ abs_nonneg _) fun S ↦
    sum_ite_le_abs_cagladJump_le_rightLim hf S T

/-- Unconditional sum bound $\sum_{s \le T} |\Delta^+ f(s)| \le V_f(T+)$. -/
theorem tsum_ite_le_abs_cagladJump_le_rightLim {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    (∑' s : ℝ≥0, if s ≤ T then |cagladJump f s| else 0) ≤
      Function.rightLim (cagladTotalVar f) T :=
  (summable_ite_le_abs_cagladJump hf T).tsum_le_of_sum_le fun S ↦
    sum_ite_le_abs_cagladJump_le_rightLim hf S T

/-- Absolute summability of signed jumps $\Delta^+ f(s)$ over $s < t$. -/
theorem summable_ite_lt_cagladJump {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦ if s < t then cagladJump f s else 0) :=
  Summable.of_norm_bounded (summable_ite_lt_abs_cagladJump hf t) fun _ ↦ by split_ifs <;> simp

/-- Absolute summability of signed jumps $\Delta^+ f(s)$ over $s \le T$. -/
theorem summable_ite_le_cagladJump {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (T : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦ if s ≤ T then cagladJump f s else 0) :=
  Summable.of_norm_bounded (summable_ite_le_abs_cagladJump hf T) fun _ ↦ by split_ifs <;> simp

private theorem summable_ite_le_integral_of_nonneg {Δ X : ℝ≥0 → ℝ} {g : ℝ → ℝ} {T : ℝ≥0}
    (hΔ_nn : ∀ s ≤ T, 0 ≤ Δ s) (hΔ : Summable (fun s : ℝ≥0 ↦ if s ≤ T then Δ s else 0))
    (hg : Continuous g) (hX : Bornology.IsBounded (X '' Set.Icc 0 T)) (sgn : ℝ)
    (hsgn : |sgn| ≤ 1) :
    Summable (fun s : ℝ≥0 ↦ if s ≤ T then ∫ r in (0 : ℝ)..Δ s, g (X s + sgn * r) else 0) := by
  obtain ⟨B, hB⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hX
  let D : ℝ := ∑' u : ℝ≥0, if u ≤ T then Δ u else 0
  let R : ℝ := max 0 B + max 0 D
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (-R) R)
    (continuous_norm.comp hg).continuousOn
  let M₀ : ℝ := max 0 M
  refine Summable.of_norm_bounded (hΔ.mul_left M₀) fun s ↦ ?_
  by_cases hs : s ≤ T
  · simp only [hs, ↓reduceIte]
    have hΔs_nn : 0 ≤ Δ s := hΔ_nn s hs
    have hΔs_le : Δ s ≤ D := by
      have := hΔ.le_tsum s fun u _ ↦ by by_cases hu : u ≤ T <;> simp [hu, hΔ_nn u]
      simpa [hs] using this
    have hXs : |X s| ≤ max 0 B :=
      (by simpa [Real.dist_eq] using hB ⟨s, ⟨zero_le, hs⟩, rfl⟩ :
        |X s| ≤ B).trans (le_max_right 0 B)
    have hbound : ∀ r ∈ Set.uIoc 0 (Δ s), ‖g (X s + sgn * r)‖ ≤ M₀ := fun r hr ↦ by
      rw [Set.uIoc_of_le hΔs_nn] at hr
      have hr_abs : |sgn * r| ≤ max 0 D := by
        rw [abs_mul, abs_of_nonneg hr.1.le]
        exact (mul_le_mul_of_nonneg_right hsgn hr.1.le).trans
          (by linarith [hr.2, le_max_right 0 D])
      have hy : X s + sgn * r ∈ Set.Icc (-R) R :=
        abs_le.mp ((abs_add_le (X s) (sgn * r)).trans (add_le_add hXs hr_abs))
      exact (hM ⟨X s + sgn * r, hy, rfl⟩).trans (le_max_right 0 M)
    simpa [abs_of_nonneg hΔs_nn] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  · simp [hs]

/-- Summability of $\int_0^{\Delta^{+, +} f(s)} g(X_s + r)\,dr$ over $s \le T$. -/
theorem summable_ite_le_integral_cagladJumpPos_add {f X : ℝ≥0 → ℝ} {g : ℝ → ℝ} {T : ℝ≥0}
    (hf : IsCagladBVZero f) (hg : Continuous g) (hX : Bornology.IsBounded (X '' Set.Icc 0 T)) :
    Summable (fun s : ℝ≥0 ↦
      if s ≤ T then ∫ r in (0 : ℝ)..cagladJumpPos f s, g (X s + r) else 0) := by
  simpa using summable_ite_le_integral_of_nonneg (fun s _ ↦ cagladJumpPos_nonneg f s)
    (summable_ite_le_cagladJumpPos hf T) hg hX 1 (by norm_num)

/-- Summability of $\int_0^{\Delta^{+, +} f(s)} g(X_s - r)\,dr$ over $s \le T$. -/
theorem summable_ite_le_integral_cagladJumpPos_sub {f X : ℝ≥0 → ℝ} {g : ℝ → ℝ} {T : ℝ≥0}
    (hf : IsCagladBVZero f) (hg : Continuous g) (hX : Bornology.IsBounded (X '' Set.Icc 0 T)) :
    Summable (fun s : ℝ≥0 ↦
      if s ≤ T then ∫ r in (0 : ℝ)..cagladJumpPos f s, g (X s - r) else 0) := by
  simpa [sub_eq_add_neg] using summable_ite_le_integral_of_nonneg
    (fun s _ ↦ cagladJumpPos_nonneg f s) (summable_ite_le_cagladJumpPos hf T) hg hX (-1)
    (by norm_num)

/-- Summability of $\int_0^{\Delta^{+, -} f(s)} g(X_s + r)\,dr$ over $s \le T$. -/
theorem summable_ite_le_integral_cagladJumpNeg_add {f X : ℝ≥0 → ℝ} {g : ℝ → ℝ} {T : ℝ≥0}
    (hf : IsCagladBVZero f) (hg : Continuous g) (hX : Bornology.IsBounded (X '' Set.Icc 0 T)) :
    Summable (fun s : ℝ≥0 ↦
      if s ≤ T then ∫ r in (0 : ℝ)..cagladJumpNeg f s, g (X s + r) else 0) := by
  simpa using summable_ite_le_integral_of_nonneg (fun s _ ↦ cagladJumpNeg_nonneg f s)
    (summable_ite_le_cagladJumpNeg hf T) hg hX 1 (by norm_num)

/-- Summability of $\int_0^{\Delta^{+, -} f(s)} g(X_s - r)\,dr$ over $s \le T$. -/
theorem summable_ite_le_integral_cagladJumpNeg_sub {f X : ℝ≥0 → ℝ} {g : ℝ → ℝ} {T : ℝ≥0}
    (hf : IsCagladBVZero f) (hg : Continuous g) (hX : Bornology.IsBounded (X '' Set.Icc 0 T)) :
    Summable (fun s : ℝ≥0 ↦
      if s ≤ T then ∫ r in (0 : ℝ)..cagladJumpNeg f s, g (X s - r) else 0) := by
  simpa [sub_eq_add_neg] using summable_ite_le_integral_of_nonneg
    (fun s _ ↦ cagladJumpNeg_nonneg f s) (summable_ite_le_cagladJumpNeg hf T) hg hX (-1)
    (by norm_num)

/-- Single-jump fundamental theorem of calculus for differentiable $w : \mathbb{R} \to \mathbb{R}$
with continuous derivative. -/
theorem sub_eq_integral_cagladJumpPos_sub_integral_cagladJumpNeg_of_differentiable
    {w : ℝ → ℝ} (hw : Differentiable ℝ w) (hdw : Continuous (deriv w))
    (f : ℝ≥0 → ℝ) (x : ℝ) (t : ℝ≥0) :
    w (x + cagladJump f t) - w x =
      (∫ r in (0 : ℝ)..cagladJumpPos f t, deriv w (x + r)) -
        ∫ r in (0 : ℝ)..cagladJumpNeg f t, deriv w (x - r) := by
  rcases le_total 0 (cagladJump f t) with h | h
  · rw [cagladJumpPos_apply, cagladJumpNeg_apply, max_eq_right h, max_eq_left (by linarith),
      intervalIntegral.integral_same, sub_zero]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (cagladJump f t),
        HasDerivAt (fun u ↦ w (x + u)) (deriv w (x + r)) r := fun r _ ↦ by
      simpa [Function.comp_def] using
        (hw (x + r)).hasDerivAt.comp r ((hasDerivAt_const r x).add (hasDerivAt_id r))
    have hint : IntervalIntegrable (fun u ↦ deriv w (x + u)) volume 0 (cagladJump f t) :=
      (hdw.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  · rw [cagladJumpPos_apply, cagladJumpNeg_apply, max_eq_left h, max_eq_right (by linarith),
      intervalIntegral.integral_same, zero_sub]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (-cagladJump f t),
        HasDerivAt (fun u ↦ w (x - u)) (-deriv w (x - r)) r := fun r _ ↦ by
      simpa [Function.comp_def, mul_neg, mul_one] using
        (hw (x - r)).hasDerivAt.comp r ((hasDerivAt_const r x).sub (hasDerivAt_id r))
    have hint : IntervalIntegrable (fun u ↦ -deriv w (x - u)) volume 0 (-cagladJump f t) :=
      (hdw.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_neg, sub_zero] at hftc
    have hsimp : w (x - -cagladJump f t) - w x = w (x + cagladJump f t) - w x := by
      rw [sub_neg_eq_add]
    linarith [hftc, hsimp]

/-- Single-jump $C^1$ identity expressing $w(x + \Delta^+ f(t)) - w(x)$ via jump integrals. -/
theorem sub_eq_integral_cagladJumpPos_sub_integral_cagladJumpNeg
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (f : ℝ≥0 → ℝ) (x : ℝ) (t : ℝ≥0) :
    w (x + cagladJump f t) - w x =
      (∫ r in (0 : ℝ)..cagladJumpPos f t, deriv w (x + r)) -
        ∫ r in (0 : ℝ)..cagladJumpNeg f t, deriv w (x - r) :=
  sub_eq_integral_cagladJumpPos_sub_integral_cagladJumpNeg_of_differentiable
    (hw.differentiable one_ne_zero) (hw.continuous_deriv le_rfl) f x t

/-! ### 4. Continuous Parts & Atomless Stieltjes Bundles -/

/-- Continuous monotone part $(f^+)^{\mathrm{c}}(t) = f^+(t) - \sum_{s < t} \Delta^{+, +} f(s)$.
-/
noncomputable def cagladContPos (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  cagladPosPart f t - ∑' s : ℝ≥0, if s < t then cagladJumpPos f s else 0

/-- Continuous monotone part $(f^-)^{\mathrm{c}}(t) = f^-(t) - \sum_{s < t} \Delta^{+, -} f(s)$.
-/
noncomputable def cagladContNeg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  cagladNegPart f t - ∑' s : ℝ≥0, if s < t then cagladJumpNeg f s else 0

theorem cagladContPos_def (f : ℝ≥0 → ℝ) :
    cagladContPos f = fun t ↦
      cagladPosPart f t - ∑' s : ℝ≥0, if s < t then cagladJumpPos f s else 0 := by rfl

@[grind =]
theorem cagladContPos_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladContPos f t =
      cagladPosPart f t - ∑' s : ℝ≥0, if s < t then cagladJumpPos f s else 0 := by rfl

theorem cagladContNeg_def (f : ℝ≥0 → ℝ) :
    cagladContNeg f = fun t ↦
      cagladNegPart f t - ∑' s : ℝ≥0, if s < t then cagladJumpNeg f s else 0 := by rfl

@[grind =]
theorem cagladContNeg_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladContNeg f t =
      cagladNegPart f t - ∑' s : ℝ≥0, if s < t then cagladJumpNeg f s else 0 := by rfl

/-- Decomposition $f^+(t) = (f^+)^{\mathrm{c}}(t) + \sum_{s < t} \Delta^{+, +} f(s)$. -/
theorem cagladPosPart_eq_cagladContPos_add_tsum (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladPosPart f t =
      cagladContPos f t + ∑' s : ℝ≥0, if s < t then cagladJumpPos f s else 0 := by
  rw [cagladContPos_apply, sub_add_cancel]

/-- Decomposition $f^-(t) = (f^-)^{\mathrm{c}}(t) + \sum_{s < t} \Delta^{+, -} f(s)$. -/
theorem cagladNegPart_eq_cagladContNeg_add_tsum (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    cagladNegPart f t =
      cagladContNeg f t + ∑' s : ℝ≥0, if s < t then cagladJumpNeg f s else 0 := by
  rw [cagladContNeg_apply, sub_add_cancel]

/-- At the origin $t = 0$, $(f^+)^{\mathrm{c}}(0) = 0$. -/
theorem cagladContPos_zero {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) : cagladContPos f 0 = 0 := by
  rw [cagladContPos_apply, cagladPosPart_zero hf.apply_zero]
  simp

/-- At the origin $t = 0$, $(f^-)^{\mathrm{c}}(0) = 0$. -/
theorem cagladContNeg_zero {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) : cagladContNeg f 0 = 0 := by
  rw [cagladContNeg_apply, cagladNegPart_zero hf.apply_zero]
  simp

private theorem tsum_ite_lt_sub_eq_Ico {g : ℝ≥0 → ℝ} (hg : Monotone g) {a b : ℝ≥0} (hab : a ≤ b) :
    (∑' s : ℝ≥0, if s < b then Function.rightLim g s - g s else 0) -
      (∑' s : ℝ≥0, if s < a then Function.rightLim g s - g s else 0) =
      ∑' s : ℝ≥0, if a ≤ s ∧ s < b then Function.rightLim g s - g s else 0 := by
  have ha : Summable (fun s : ℝ≥0 ↦ if s < a then Function.rightLim g s - g s else 0) := by
    simpa using summable_ite_Ico_rightLim_sub hg (zero_le : (0 : ℝ≥0) ≤ a)
  have hab_s := summable_ite_Ico_rightLim_sub hg hab
  have hpoint : (fun s : ℝ≥0 ↦ if s < b then Function.rightLim g s - g s else 0) =
      fun s : ℝ≥0 ↦ (if s < a then Function.rightLim g s - g s else 0) +
        (if a ≤ s ∧ s < b then Function.rightLim g s - g s else 0) := by
    ext s; by_cases hsa : s < a
    · simp [hsa, hsa.trans_le hab, not_le.mpr hsa]
    · simp [hsa, le_of_not_gt hsa]
  rw [hpoint, ha.tsum_add hab_s, add_sub_cancel_left]

private theorem monotone_sub_tsum_rightLim_sub {g : ℝ≥0 → ℝ} (hg : Monotone g) :
    Monotone (fun t ↦ g t - ∑' s : ℝ≥0, if s < t then Function.rightLim g s - g s else 0) :=
  fun _ _ hab ↦ by
    have hdiff := tsum_ite_lt_sub_eq_Ico hg hab
    have hle := (summable_ite_Ico_rightLim_sub hg hab).tsum_le_of_sum_le fun S ↦
      sum_ite_Ico_rightLim_sub_le hg S.card S rfl hab
    linarith

private theorem continuous_sub_tsum_rightLim_sub {g : ℝ≥0 → ℝ} (hg : Monotone g)
    (hlc : IsLeftContinuous g) :
    Continuous (fun t ↦ g t - ∑' s : ℝ≥0, if s < t then Function.rightLim g s - g s else 0) := by
  let h : ℝ≥0 → ℝ := fun t ↦ g t - ∑' s : ℝ≥0, if s < t then Function.rightLim g s - g s else 0
  have hmono : Monotone h := monotone_sub_tsum_rightLim_sub hg
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, ?_⟩
  · have hlower : Tendsto (fun u ↦ h t - (g t - g u)) (𝓝[<] t) (𝓝 (h t)) := by
      have ht : Tendsto (fun u ↦ h t - (g t - g u)) (𝓝[<] t) (𝓝 (h t - (g t - g t))) :=
        (tendsto_const_nhds (x := h t)).sub ((tendsto_const_nhds (x := g t)).sub (hlc t).tendsto)
      simpa only [sub_self, sub_zero] using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
      have hdiff := tsum_ite_lt_sub_eq_Ico hg hu.le
      have hnn : 0 ≤ ∑' s : ℝ≥0, if u ≤ s ∧ s < t then Function.rightLim g s - g s else 0 :=
        tsum_nonneg fun s ↦ by
          by_cases hmem : u ≤ s ∧ s < t
          · simp [hmem, sub_nonneg.mpr (hg.le_rightLim le_rfl)]
          · simp [hmem]
      dsimp only [h]; linarith
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < t) using hmono hu.le
  · have hupper : Tendsto (fun u ↦ h t + (g u - Function.rightLim g t)) (𝓝[>] t) (𝓝 (h t)) := by
      have ht := (tendsto_const_nhds (x := h t)).add
        ((hg.tendsto_rightLim t).sub (tendsto_const_nhds (x := Function.rightLim g t)))
      simpa only [sub_self, add_zero] using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : t < u) using hmono hu.le
    · filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
      have hdiff := tsum_ite_lt_sub_eq_Ico hg hu.le
      have hsingle : Function.rightLim g t - g t ≤
          ∑' s : ℝ≥0, if t ≤ s ∧ s < u then Function.rightLim g s - g s else 0 := by
        have := (summable_ite_Ico_rightLim_sub hg hu.le).le_tsum t fun s _ ↦ by
          by_cases hmem : t ≤ s ∧ s < u
          · simp [hmem, sub_nonneg.mpr (hg.le_rightLim le_rfl)]
          · simp [hmem]
        simpa [hu] using this
      dsimp only [h]; linarith

/-- Monotonicity of $(f^+)^{\mathrm{c}}$ under `IsCagladBVZero f`. -/
theorem monotone_cagladContPos {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    Monotone (cagladContPos f) := by
  have hm := monotone_sub_tsum_rightLim_sub (monotone_cagladPosPart hf.locallyBoundedVariationOn)
  convert hm using 1
  ext t; rw [cagladContPos_apply]; congr 1; congr 1; ext s
  by_cases hs : s < t
  · simp only [hs, ↓reduceIte]; rw [← cagladJump_cagladPosPart hf s, cagladJump_apply]
  · simp [hs]

/-- Monotonicity of $(f^-)^{\mathrm{c}}$ under `IsCagladBVZero f`. -/
theorem monotone_cagladContNeg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    Monotone (cagladContNeg f) := by
  have hm := monotone_sub_tsum_rightLim_sub (monotone_cagladNegPart hf.locallyBoundedVariationOn)
  convert hm using 1
  ext t; rw [cagladContNeg_apply]; congr 1; congr 1; ext s
  by_cases hs : s < t
  · simp only [hs, ↓reduceIte]; rw [← cagladJump_cagladNegPart hf s, cagladJump_apply]
  · simp [hs]

/-- Non-negativity of $(f^+)^{\mathrm{c}}(t)$ under `IsCagladBVZero f`. -/
theorem cagladContPos_nonneg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    0 ≤ cagladContPos f t := cagladContPos_zero hf ▸ monotone_cagladContPos hf zero_le

/-- Non-negativity of $(f^-)^{\mathrm{c}}(t)$ under `IsCagladBVZero f`. -/
theorem cagladContNeg_nonneg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) (t : ℝ≥0) :
    0 ≤ cagladContNeg f t := cagladContNeg_zero hf ▸ monotone_cagladContNeg hf zero_le

/-- Continuity of $(f^+)^{\mathrm{c}}$ on $\mathbb{R}_{\ge 0}$ under `IsCagladBVZero f`. -/
theorem continuous_cagladContPos {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    Continuous (cagladContPos f) := by
  have hc := continuous_sub_tsum_rightLim_sub
    (monotone_cagladPosPart hf.locallyBoundedVariationOn)
    (isCaglad_cagladPosPart hf).isLeftContinuous
  convert hc using 1
  ext t; rw [cagladContPos_apply]; congr 1; congr 1; ext s
  by_cases hs : s < t
  · simp only [hs, ↓reduceIte]; rw [← cagladJump_cagladPosPart hf s, cagladJump_apply]
  · simp [hs]

/-- Continuity of $(f^-)^{\mathrm{c}}$ on $\mathbb{R}_{\ge 0}$ under `IsCagladBVZero f`. -/
theorem continuous_cagladContNeg {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    Continuous (cagladContNeg f) := by
  have hc := continuous_sub_tsum_rightLim_sub
    (monotone_cagladNegPart hf.locallyBoundedVariationOn)
    (isCaglad_cagladNegPart hf).isLeftContinuous
  convert hc using 1
  ext t; rw [cagladContNeg_apply]; congr 1; congr 1; ext s
  by_cases hs : s < t
  · simp only [hs, ↓reduceIte]; rw [← cagladJump_cagladNegPart hf s, cagladJump_apply]
  · simp [hs]

/-- Continuous-plus-jumps decomposition of $f(t)$. -/
theorem eq_cagladContPos_sub_cagladContNeg_add_tsum {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (t : ℝ≥0) :
    f t = (cagladContPos f t - cagladContNeg f t) +
      ∑' s : ℝ≥0, if s < t then cagladJump f s else 0 := by
  have hsub := (summable_ite_lt_cagladJumpPos hf t).tsum_sub (summable_ite_lt_cagladJumpNeg hf t)
  have hpt : (fun s : ℝ≥0 ↦ (if s < t then cagladJumpPos f s else 0) -
      (if s < t then cagladJumpNeg f s else 0)) =
      fun s : ℝ≥0 ↦ if s < t then cagladJump f s else 0 := by
    ext s; by_cases hs : s < t
    · simp [hs]
    · simp [hs]
  rw [hpt] at hsub
  rw [← cagladPosPart_sub_cagladNegPart f t, cagladPosPart_eq_cagladContPos_add_tsum,
    cagladNegPart_eq_cagladContNeg_add_tsum, hsub]
  ring

private theorem tsum_ite_le_eq_tsum_ite_lt_add {Δ : ℝ≥0 → ℝ} (T : ℝ≥0)
    (h1 : Summable (fun s : ℝ≥0 ↦ if s < T then Δ s else 0)) :
    (∑' s : ℝ≥0, if s ≤ T then Δ s else 0) =
      (∑' s : ℝ≥0, if s < T then Δ s else 0) + Δ T := by
  have h2 : Summable (fun s : ℝ≥0 ↦ if s = T then Δ s else 0) := summable_of_ne_finset_zero
    (s := {T}) fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hs
  have hpt : (fun s : ℝ≥0 ↦ if s ≤ T then Δ s else 0) =
      fun s ↦ (if s < T then Δ s else 0) + (if s = T then Δ s else 0) := by
    ext s; rcases lt_trichotomy s T with hlt | rfl | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  rw [hpt, h1.tsum_add h2, tsum_ite_eq]

/-- Right-limit continuous-plus-jumps decomposition of $f^+(T+)$. -/
theorem rightLim_cagladPosPart_eq_cagladContPos_add_tsum {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (T : ℝ≥0) :
    Function.rightLim (cagladPosPart f) T =
      cagladContPos f T + ∑' s : ℝ≥0, if s ≤ T then cagladJumpPos f s else 0 := by
  rw [rightLim_cagladPosPart hf T, cagladPosPart_eq_cagladContPos_add_tsum,
    tsum_ite_le_eq_tsum_ite_lt_add T (summable_ite_lt_cagladJumpPos hf T), add_assoc]

/-- Right-limit continuous-plus-jumps decomposition of $f^-(T+)$. -/
theorem rightLim_cagladNegPart_eq_cagladContNeg_add_tsum {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (T : ℝ≥0) :
    Function.rightLim (cagladNegPart f) T =
      cagladContNeg f T + ∑' s : ℝ≥0, if s ≤ T then cagladJumpNeg f s else 0 := by
  rw [rightLim_cagladNegPart hf T, cagladNegPart_eq_cagladContNeg_add_tsum,
    tsum_ite_le_eq_tsum_ite_lt_add T (summable_ite_lt_cagladJumpNeg hf T), add_assoc]

/-- Right-limit continuous-plus-jumps decomposition of $f(T+)$. -/
theorem rightLim_eq_cagladContPos_sub_cagladContNeg_add_tsum {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (T : ℝ≥0) :
    Function.rightLim f T = (cagladContPos f T - cagladContNeg f T) +
      ∑' s : ℝ≥0, if s ≤ T then cagladJump f s else 0 := by
  rw [show Function.rightLim f T = f T + cagladJump f T by rw [cagladJump_apply]; ring,
    eq_cagladContPos_sub_cagladContNeg_add_tsum hf T,
    tsum_ite_le_eq_tsum_ite_lt_add T (summable_ite_lt_cagladJump hf T), add_assoc]

/-- Bundled continuous positive variation `StieltjesFunction ℝ≥0`. -/
noncomputable def cagladContPosStieltjes (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f) :
    StieltjesFunction ℝ≥0 where
  toFun := cagladContPos f
  mono' := monotone_cagladContPos hf
  right_continuous' _ := (continuous_cagladContPos hf).continuousAt.continuousWithinAt

/-- Bundled continuous negative variation `StieltjesFunction ℝ≥0`. -/
noncomputable def cagladContNegStieltjes (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f) :
    StieltjesFunction ℝ≥0 where
  toFun := cagladContNeg f
  mono' := monotone_cagladContNeg hf
  right_continuous' _ := (continuous_cagladContNeg hf).continuousAt.continuousWithinAt

theorem cagladContPosStieltjes_def (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f) :
    (cagladContPosStieltjes f hf : ℝ≥0 → ℝ) = cagladContPos f := by rfl

theorem cagladContNegStieltjes_def (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f) :
    (cagladContNegStieltjes f hf : ℝ≥0 → ℝ) = cagladContNeg f := by rfl

@[simp, grind =]
theorem cagladContPosStieltjes_apply (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f) (t : ℝ≥0) :
    cagladContPosStieltjes f hf t = cagladContPos f t := by rfl

@[simp, grind =]
theorem cagladContNegStieltjes_apply (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f) (t : ℝ≥0) :
    cagladContNegStieltjes f hf t = cagladContNeg f t := by rfl

/-- Atomlessness of `(cagladContPosStieltjes f hf).measure` at every singleton $\{t\}$. -/
@[grind =]
theorem measure_cagladContPosStieltjes_singleton (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f)
    (t : ℝ≥0) : (cagladContPosStieltjes f hf).measure {t} = 0 := by
  rw [StieltjesFunction.measure_singleton, cagladContPosStieltjes_def,
    ((continuous_cagladContPos hf).continuousAt.continuousWithinAt).leftLim_eq, sub_self,
    ENNReal.ofReal_zero]

/-- Atomlessness of `(cagladContNegStieltjes f hf).measure` at every singleton $\{t\}$. -/
@[grind =]
theorem measure_cagladContNegStieltjes_singleton (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f)
    (t : ℝ≥0) : (cagladContNegStieltjes f hf).measure {t} = 0 := by
  rw [StieltjesFunction.measure_singleton, cagladContNegStieltjes_def,
    ((continuous_cagladContNeg hf).continuousAt.continuousWithinAt).leftLim_eq, sub_self,
    ENNReal.ofReal_zero]

/-- `NullSingletonClass` for `(cagladContPosStieltjes f hf).measure`. -/
theorem nullSingletonClass_cagladContPosStieltjes (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f) :
    NullSingletonClass (cagladContPosStieltjes f hf).measure :=
  ⟨measure_cagladContPosStieltjes_singleton f hf⟩

/-- `NullSingletonClass` for `(cagladContNegStieltjes f hf).measure`. -/
theorem nullSingletonClass_cagladContNegStieltjes (f : ℝ≥0 → ℝ) (hf : IsCagladBVZero f) :
    NullSingletonClass (cagladContNegStieltjes f hf).measure :=
  ⟨measure_cagladContNegStieltjes_singleton f hf⟩

end ProbabilityTheory
