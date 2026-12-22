module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import PaperLib.Probability.Renewal.HeavyTail.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.HasLaw

import TauCeti.MeasureTheory.Group.Convolution.Tail
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Two-Sided Regularly Varying Probability Laws, Transformations, and Subexponentiality

This module develops two-sided regular variation with tail balance for Borel probability measures on
$\mathbb{R}$ and real-valued random variables, slowly varying representation and one-sided tail
regular variation, bridges to `MeasureTheory.Measure.HasRegularlyVaryingRightTail`, closure under
reflection, positive scaling, and positive real powers, canonical Pareto and exponential
witnesses, and subexponentiality with the single-big-jump asymptotic for positive regularly varying
laws.

## Main declarations

- `MeasureTheory.Measure.HasRegularlyVaryingTail`,
  `MeasureTheory.Measure.hasRegularlyVaryingTail_def`,
  `MeasureTheory.Measure.hasRegularlyVaryingTail_iff`,
  `MeasureTheory.Measure.hasRegularlyVaryingTail_iff_exists_isSlowlyVarying`: two-sided regularly
  varying tail predicate on `Measure ℝ` and its slowly varying representation equivalence.
- `MeasureTheory.Measure.measurable_abs_tail`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.abs_tail_pos`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.isRegularlyVarying_Ioi`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.isRegularlyVarying_Iio`: Borel measurability and
  strict positivity of the two-sided survival tail, and one-sided regular variation when the
  corresponding balance weight is positive.
- `MeasureTheory.Measure.HasRegularlyVaryingRightTail.hasRegularlyVaryingTail`: bridge from
  one-sided regularly varying right tails to `HasRegularlyVaryingTail α 1 0`.
- `MeasureTheory.Measure.HasRegularlyVaryingTail.neg`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.const_mul_pos`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.rpow_pos`: transformation closure under
  reflection, positive dilation, and positive real powers.
- `ProbabilityTheory.HasRegularlyVaryingTail`,
  `ProbabilityTheory.hasRegularlyVaryingTail_def`,
  `ProbabilityTheory.hasRegularlyVaryingTail_iff`,
  `ProbabilityTheory.HasLaw.hasRegularlyVaryingTail_iff`,
  `ProbabilityTheory.HasLaw.hasRegularlyVaryingTail`: random-variable regular variation and
  `HasLaw` transfer API.
- `ProbabilityTheory.hasRegularlyVaryingTail_paretoMeasure`,
  `ProbabilityTheory.not_exists_hasRegularlyVaryingTail_expMeasure`: Pareto witness and
  exponential obstruction.
- `MeasureTheory.Measure.HasRegularlyVaryingTail.isSubexponentialMeasure`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.tendsto_convolutionPower_div_mul`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.tendsto_convolutionPower_div_max`:
  subexponentiality and the $n$-fold single-big-jump principle for positive laws in
  $\mathrm{RV}(\alpha; 1, 0)$.

## References

* Tom Hadfield, *Patnaik-Pearson intrinsic dimension for internal representations of neural
  networks*, arXiv:2606.19268 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal

namespace MeasureTheory.Measure

/-! ### 1. Two-Sided Regularly Varying Probability Laws and Structural API -/

/-- A Borel measure $\mu$ on $\mathbb{R}$ has a regularly varying two-sided tail of index
$\alpha > 0$ with tail balance $(p_+, p_-)$ if $\mu$ is a probability measure, $p_+, p_- \ge 0$
with $p_+ + p_- = 1$, $x \mapsto \mu(\{y : |y| > x\})$ is regularly varying of index $-\alpha$
at $+\infty$, and $\mu((x, \infty)) / \mu(\{y : |y| > x\}) \to p_+$ and
$\mu((-\infty, -x)) / \mu(\{y : |y| > x\}) \to p_-$ as $x \to +\infty$. -/
@[expose]
def HasRegularlyVaryingTail (μ : Measure ℝ) (α pPos pNeg : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < α ∧ 0 ≤ pPos ∧ 0 ≤ pNeg ∧ pPos + pNeg = 1 ∧
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ.real {y : ℝ | x < |y|}) (-α) ∧
    Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pPos) ∧
    Tendsto (fun x : ℝ ↦ μ.real (Set.Iio (-x)) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pNeg)

/-- Definitional unfolding of `MeasureTheory.Measure.HasRegularlyVaryingTail`. -/
lemma hasRegularlyVaryingTail_def (μ : Measure ℝ) (α pPos pNeg : ℝ) :
    μ.HasRegularlyVaryingTail α pPos pNeg =
      (IsProbabilityMeasure μ ∧ 0 < α ∧ 0 ≤ pPos ∧ 0 ≤ pNeg ∧ pPos + pNeg = 1 ∧
        Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ.real {y : ℝ | x < |y|}) (-α) ∧
        Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pPos) ∧
        Tendsto (fun x : ℝ ↦ μ.real (Set.Iio (-x)) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pNeg)) :=
  rfl

/-- Characterization of `MeasureTheory.Measure.HasRegularlyVaryingTail`. -/
@[simp, grind =]
lemma hasRegularlyVaryingTail_iff {μ : Measure ℝ} {α pPos pNeg : ℝ} :
    μ.HasRegularlyVaryingTail α pPos pNeg ↔
      IsProbabilityMeasure μ ∧ 0 < α ∧ 0 ≤ pPos ∧ 0 ≤ pNeg ∧ pPos + pNeg = 1 ∧
        Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ.real {y : ℝ | x < |y|}) (-α) ∧
        Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pPos) ∧
        Tendsto (fun x : ℝ ↦ μ.real (Set.Iio (-x)) / μ.real {y : ℝ | x < |y|}) atTop
          (𝓝 pNeg) :=
  Iff.rfl

/-- A measure with a regularly varying tail is a probability measure. -/
lemma HasRegularlyVaryingTail.isProbabilityMeasure {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) : IsProbabilityMeasure μ := h.1

/-- The tail index $\alpha$ of `HasRegularlyVaryingTail` is strictly positive. -/
lemma HasRegularlyVaryingTail.alpha_pos {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) : 0 < α := h.2.1

/-- The positive tail balance weight $p_+$ is nonnegative. -/
lemma HasRegularlyVaryingTail.pPos_nonneg {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) : 0 ≤ pPos := h.2.2.1

/-- The negative tail balance weight $p_-$ is nonnegative. -/
lemma HasRegularlyVaryingTail.pNeg_nonneg {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) : 0 ≤ pNeg := h.2.2.2.1

/-- The tail balance weights satisfy $p_+ + p_- = 1$. -/
lemma HasRegularlyVaryingTail.pPos_add_pNeg {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) : pPos + pNeg = 1 := h.2.2.2.2.1

/-- The positive tail balance weight satisfies $p_+ \le 1$. -/
lemma HasRegularlyVaryingTail.pPos_le_one {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) : pPos ≤ 1 := by
  linarith [h.pNeg_nonneg, h.pPos_add_pNeg]

/-- The negative tail balance weight satisfies $p_- \le 1$. -/
lemma HasRegularlyVaryingTail.pNeg_le_one {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) : pNeg ≤ 1 := by
  linarith [h.pPos_nonneg, h.pPos_add_pNeg]

/-- The two-sided survival function $x \mapsto \mu(\{y : |y| > x\})$ is regularly varying of index
$-\alpha$ at $+\infty$. -/
lemma HasRegularlyVaryingTail.isRegularlyVarying_abs {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ.real {y : ℝ | x < |y|}) (-α) :=
  h.2.2.2.2.2.1

/-- The upper-to-total tail ratio converges to $p_+$. -/
lemma HasRegularlyVaryingTail.tendsto_Ioi_div_abs {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pPos) :=
  h.2.2.2.2.2.2.1

/-- The lower-to-total tail ratio converges to $p_-$. -/
lemma HasRegularlyVaryingTail.tendsto_Iio_div_abs {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ μ.real (Set.Iio (-x)) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pNeg) :=
  h.2.2.2.2.2.2.2

/-- The two-sided survival function $x \mapsto \mu(\{y : |y| > x\})$ is Borel measurable for every
measure $\mu$ on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_abs_tail (μ : Measure ℝ) :
    Measurable (fun x : ℝ ↦ μ.real {y : ℝ | x < |y|}) := by
  have hanti : Antitone (fun x : ℝ ↦ μ {y : ℝ | x < |y|}) := fun _ _ hxy ↦
    measure_mono fun _ hy ↦ lt_of_le_of_lt hxy hy
  exact ENNReal.measurable_toReal.comp hanti.measurable

/-- If $\mu$ has a regularly varying tail, then $\mu(\{y : |y| > x\}) > 0$ for every
$x \in \mathbb{R}$. -/
theorem HasRegularlyVaryingTail.abs_tail_pos {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) (x : ℝ) :
    0 < μ.real {y : ℝ | x < |y|} := by
  have _hprob := h.isProbabilityMeasure
  obtain ⟨u, hu_gt, hu_pos⟩ :=
    ((eventually_gt_atTop x).and h.isRegularlyVarying_abs.eventually_pos).exists
  exact hu_pos.trans_le (measureReal_mono fun _ hy ↦ hu_gt.trans hy)

/-- The normalized tail factor $L(x) = x^\alpha \mu(\{y : |y| > x\})$ is slowly varying at
$+\infty$. -/
theorem HasRegularlyVaryingTail.isSlowlyVarying_rpow_mul {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ x ^ α * μ.real {y : ℝ | x < |y|}) := by
  simpa only [neg_neg] using
    Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h.isRegularlyVarying_abs

/-- Characterization of `HasRegularlyVaryingTail` via existence of a slowly varying factor $L$
with $\mu(\{y : |y| > x\}) = L(x)\,x^{-\alpha}$ for all $x > 0$. -/
theorem hasRegularlyVaryingTail_iff_exists_isSlowlyVarying {μ : Measure ℝ} {α pPos pNeg : ℝ} :
    μ.HasRegularlyVaryingTail α pPos pNeg ↔
      IsProbabilityMeasure μ ∧ 0 < α ∧ 0 ≤ pPos ∧ 0 ≤ pNeg ∧ pPos + pNeg = 1 ∧
        (∃ L : ℝ → ℝ, Asymptotics.IsSlowlyVarying L ∧
          ∀ x > 0, μ.real {y : ℝ | x < |y|} = L x * x ^ (-α)) ∧
        Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pPos) ∧
        Tendsto (fun x : ℝ ↦ μ.real (Set.Iio (-x)) / μ.real {y : ℝ | x < |y|}) atTop (𝓝 pNeg) := by
  rw [hasRegularlyVaryingTail_iff]
  refine ⟨fun ⟨hprob, hα, hp, hn, hsum, hrv, hlimP, hlimN⟩ ↦ ?_,
    fun ⟨hprob, hα, hp, hn, hsum, ⟨L, hL, hrep⟩, hlimP, hlimN⟩ ↦ ?_⟩
  · have hμ : μ.HasRegularlyVaryingTail α pPos pNeg :=
      hasRegularlyVaryingTail_iff.mpr ⟨hprob, hα, hp, hn, hsum, hrv, hlimP, hlimN⟩
    exact ⟨hprob, hα, hp, hn, hsum,
      ⟨fun x ↦ x ^ α * μ.real {y : ℝ | x < |y|}, hμ.isSlowlyVarying_rpow_mul, fun _ hx ↦ by
        rw [mul_right_comm, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]⟩,
      hlimP, hlimN⟩
  · refine ⟨hprob, hα, hp, hn, hsum,
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mpr ?_, hlimP, hlimN⟩
    refine hL.congr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [neg_neg, hrep x hx, mul_comm (x ^ α), mul_assoc, ← Real.rpow_add hx, neg_add_cancel,
      Real.rpow_zero, mul_one]

private lemma isRegularlyVarying_of_tendsto_div {f T : ℝ → ℝ} {ρ p : ℝ}
    (hT : Asymptotics.IsRegularlyVarying T ρ) (hp : 0 < p)
    (hdiv : Tendsto (fun x : ℝ ↦ f x / T x) atTop (𝓝 p)) :
    Asymptotics.IsRegularlyVarying f ρ := by
  have hpT : Asymptotics.IsRegularlyVarying (fun x ↦ p * T x) ρ := by
    simpa only [zero_add] using (Asymptotics.isSlowlyVarying_const hp).isRegularlyVarying.mul hT
  refine hpT.of_isEquivalent ((Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_)
  · exact hT.eventually_ne_zero.mono fun _ hx ↦ mul_ne_zero hp.ne' hx
  · have hlim := hdiv.div_const p
    rw [div_self hp.ne'] at hlim
    exact hlim.congr fun x ↦ by dsimp only [Pi.div_apply]; ring

/-- When the positive tail share $p_+$ is strictly positive, $x \mapsto \mu((x, \infty))$ is
regularly varying of index $-\alpha$ at $+\infty$. -/
theorem HasRegularlyVaryingTail.isRegularlyVarying_Ioi {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) (hp : 0 < pPos) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ.real (Set.Ioi x)) (-α) :=
  isRegularlyVarying_of_tendsto_div h.isRegularlyVarying_abs hp h.tendsto_Ioi_div_abs

/-- When the negative tail share $p_-$ is strictly positive, $x \mapsto \mu((-\infty, -x))$ is
regularly varying of index $-\alpha$ at $+\infty$. -/
theorem HasRegularlyVaryingTail.isRegularlyVarying_Iio {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) (hp : 0 < pNeg) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ.real (Set.Iio (-x))) (-α) :=
  isRegularlyVarying_of_tendsto_div h.isRegularlyVarying_abs hp h.tendsto_Iio_div_abs

/-- Uniqueness of the tail index $\alpha$ and balance weights $(p_+, p_-)$. -/
theorem HasRegularlyVaryingTail.eq_of_hasRegularlyVaryingTail {μ : Measure ℝ}
    {α₁ pPos₁ pNeg₁ α₂ pPos₂ pNeg₂ : ℝ} (h₁ : μ.HasRegularlyVaryingTail α₁ pPos₁ pNeg₁)
    (h₂ : μ.HasRegularlyVaryingTail α₂ pPos₂ pNeg₂) :
    α₁ = α₂ ∧ pPos₁ = pPos₂ ∧ pNeg₁ = pNeg₂ :=
  ⟨neg_inj.mp (h₁.isRegularlyVarying_abs.index_unique h₂.isRegularlyVarying_abs),
   tendsto_nhds_unique h₁.tendsto_Ioi_div_abs h₂.tendsto_Ioi_div_abs,
   tendsto_nhds_unique h₁.tendsto_Iio_div_abs h₂.tendsto_Iio_div_abs⟩

private lemma setOf_lt_abs_eq_Iio_union_Ioi (x : ℝ) :
    {y : ℝ | x < |y|} = Set.Iio (-x) ∪ Set.Ioi x := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs, lt_neg]
  exact or_comm

private lemma measureReal_setOf_lt_abs_eq_Ioi {μ : Measure ℝ}
    (h0 : μ (Set.Iic 0) = 0) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {y : ℝ | x < |y|} = μ.real (Set.Ioi x) := by
  have hnull : μ (Set.Iio (-x)) = 0 := measure_mono_null (Set.Iio_subset_Iic (by linarith)) h0
  have heq : ({y : ℝ | x < |y|} : Set ℝ) =ᵐ[μ] Set.Ioi x := by
    rw [setOf_lt_abs_eq_Iio_union_Ioi]
    exact union_ae_eq_right.mpr (measure_mono_null Set.sdiff_subset hnull)
  exact measureReal_congr heq

/-- If $\mu$ has a regularly varying tail and vanishes on $(-\infty, 0]$, then $p_- = 0$. -/
theorem HasRegularlyVaryingTail.pNeg_eq_zero_of_measure_Iic_zero {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) (h0 : μ (Set.Iic 0) = 0) : pNeg = 0 := by
  have hlim : Tendsto (fun x : ℝ ↦ μ.real (Set.Iio (-x)) / μ.real {y : ℝ | x < |y|})
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      have hnull : μ (Set.Iio (-x)) = 0 :=
        measure_mono_null (Set.Iio_subset_Iic (by linarith)) h0
      simp [measureReal_def, hnull])
  exact tendsto_nhds_unique h.tendsto_Iio_div_abs hlim

/-- If $\mu$ has a regularly varying tail and vanishes on $(-\infty, 0]$, then $p_+ = 1$. -/
theorem HasRegularlyVaryingTail.pPos_eq_one_of_measure_Iic_zero {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) (h0 : μ (Set.Iic 0) = 0) : pPos = 1 := by
  linarith [h.pPos_add_pNeg, h.pNeg_eq_zero_of_measure_Iic_zero h0]

/-- For any probability measure with a regularly varying tail, the two-sided survival tail tends
to $0$ at $+\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_abs_tail_atTop {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ μ.real {y : ℝ | x < |y|}) atTop (𝓝 0) := by
  have _hprob := h.isProbabilityMeasure
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (μ.tendsto_measureReal_Icc_neg_mul_atTop zero_lt_one)
  rw [probReal_univ, sub_self] at hlim
  refine hlim.congr' (Eventually.of_forall fun x ↦ ?_)
  have hcompl : {y : ℝ | x < |y|} = (Set.Icc (-(1 * x)) (1 * x))ᶜ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, one_mul, ← abs_le, not_le]
  dsimp only
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Icc]

/-- For any probability measure with a regularly varying tail, the upper tail $\mu((x, \infty))$
tends to $0$ at $+\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_Ioi_atTop {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x)) atTop (𝓝 0) := by
  have _hprob := h.isProbabilityMeasure
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (ProbabilityTheory.tendsto_cdf_atTop μ)
  rw [sub_self] at hlim
  exact hlim.congr fun x ↦ (Measure.measureReal_Ioi_eq_one_sub_cdf μ x).symm

/-- For any probability measure with a regularly varying tail, the lower tail $\mu((-\infty, -x))$
tends to $0$ at $+\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_Iio_atTop {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ μ.real (Set.Iio (-x))) atTop (𝓝 0) := by
  have _hprob := h.isProbabilityMeasure
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.tendsto_abs_tail_atTop
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_ge_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
  exact measureReal_mono fun _ hy ↦ lt_of_lt_of_le (lt_neg.mp hy) (neg_le_abs _)

/-- If $\mu$ has a regularly varying tail and vanishes on $(-\infty, 0]$, then $\mu$ satisfies
`HasRegularlyVaryingRightTail` with slowly varying factor $x^\alpha \mu(\{y : |y| > x\})$. -/
theorem HasRegularlyVaryingTail.hasRegularlyVaryingRightTail {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) (h0 : μ (Set.Iic 0) = 0) :
    μ.HasRegularlyVaryingRightTail α (fun x : ℝ ↦ x ^ α * μ.real {y : ℝ | x < |y|}) := by
  have _hprob := h.isProbabilityMeasure
  refine hasRegularlyVaryingRightTail_iff.mpr
    ⟨h.isProbabilityMeasure, h0, h.isSlowlyVarying_rpow_mul, fun x hx ↦ ?_⟩
  rw [← measureReal_setOf_lt_abs_eq_Ioi h0 hx.le, mul_right_comm, ← Real.rpow_add hx,
    add_neg_cancel, Real.rpow_zero, one_mul]

/-- Bridge from one-sided right-tail regular variation `HasRegularlyVaryingRightTail` (with
$\alpha > 0$) to `HasRegularlyVaryingTail α 1 0`. -/
theorem HasRegularlyVaryingRightTail.hasRegularlyVaryingTail {μ : Measure ℝ} {α : ℝ} {L : ℝ → ℝ}
    (h : μ.HasRegularlyVaryingRightTail α L) (hα : 0 < α) :
    μ.HasRegularlyVaryingTail α 1 0 := by
  have _hprob := h.isProbabilityMeasure
  refine hasRegularlyVaryingTail_iff_exists_isSlowlyVarying.mpr
    ⟨h.isProbabilityMeasure, hα, zero_le_one, le_rfl, add_zero 1,
      ⟨L, h.isSlowlyVarying, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · rw [measureReal_setOf_lt_abs_eq_Ioi h.measure_Iic_zero hx.le, h.measureReal_Ioi hx]
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [measureReal_setOf_lt_abs_eq_Ioi h.measure_Iic_zero hx.le,
      div_self (h.measureReal_Ioi_pos hx).ne']
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hnull : μ (Set.Iio (-x)) = 0 :=
      measure_mono_null (Set.Iio_subset_Iic (by linarith)) h.measure_Iic_zero
    simp [measureReal_def, hnull]

private lemma isRegularlyVarying_comp_const_mul {f : ℝ → ℝ} {ρ c : ℝ}
    (hf : Asymptotics.IsRegularlyVarying f ρ) (hc : 0 < c) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ f (c * x)) ρ := by
  refine Asymptotics.isRegularlyVarying_iff.mpr
    ⟨(tendsto_id.const_mul_atTop hc).eventually hf.eventually_pos, fun d hd ↦ ?_⟩
  refine ((hf.tendsto_div hd).comp (tendsto_id.const_mul_atTop hc)).congr fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [mul_left_comm]

/-- Reflection `y ↦ -y` preserves the tail index $\alpha$ and swaps the balance weights
$(p_+, p_-)$ to $(p_-, p_+)$. -/
theorem HasRegularlyVaryingTail.neg {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) :
    (μ.map (- ·)).HasRegularlyVaryingTail α pNeg pPos := by
  have _hprob := h.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (μ.map (- ·)) := inferInstance
  have habs (x : ℝ) : (μ.map (- ·)).real {y : ℝ | x < |y|} = μ.real {y : ℝ | x < |y|} := by
    rw [map_measureReal_apply measurable_neg
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    congr 1; ext y; simp
  have hIoi (x : ℝ) : (μ.map (- ·)).real (Set.Ioi x) = μ.real (Set.Iio (-x)) := by
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
    congr 1; ext y; simp
  have hIio (x : ℝ) : (μ.map (- ·)).real (Set.Iio (-x)) = μ.real (Set.Ioi x) := by
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1; ext y; simp
  refine hasRegularlyVaryingTail_iff.mpr ⟨hprob, h.alpha_pos, h.pNeg_nonneg, h.pPos_nonneg,
    by linarith [h.pPos_add_pNeg], h.isRegularlyVarying_abs.congr (Eventually.of_forall fun x ↦
      (habs x).symm), ?_, ?_⟩
  · exact h.tendsto_Iio_div_abs.congr fun x ↦ by rw [hIoi x, habs x]
  · exact h.tendsto_Ioi_div_abs.congr fun x ↦ by rw [hIio x, habs x]

/-- Positive scaling `y ↦ c * y` ($c > 0$) preserves both the tail index $\alpha$ and the tail
balance $(p_+, p_-)$. -/
theorem HasRegularlyVaryingTail.const_mul_pos {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) {c : ℝ} (hc : 0 < c) :
    (μ.map (c * ·)).HasRegularlyVaryingTail α pPos pNeg := by
  have _hprob := h.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (μ.map (c * ·)) := inferInstance
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have habs (x : ℝ) : (μ.map (c * ·)).real {y : ℝ | x < |y|} = μ.real {y : ℝ | c⁻¹ * x < |y|} := by
    rw [map_measureReal_apply (measurable_const_mul c)
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    congr 1; ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hc]
    rw [inv_mul_eq_div, div_lt_iff₀' hc]
  have hIoi (x : ℝ) : (μ.map (c * ·)).real (Set.Ioi x) = μ.real (Set.Ioi (c⁻¹ * x)) := by
    rw [map_measureReal_apply (measurable_const_mul c) measurableSet_Ioi]
    congr 1; ext y
    simp only [Set.mem_preimage, Set.mem_Ioi]
    rw [inv_mul_eq_div, div_lt_iff₀' hc]
  have hIio (x : ℝ) : (μ.map (c * ·)).real (Set.Iio (-x)) = μ.real (Set.Iio (-(c⁻¹ * x))) := by
    rw [map_measureReal_apply (measurable_const_mul c) measurableSet_Iio]
    congr 1; ext y
    simp only [Set.mem_preimage, Set.mem_Iio, show -(c⁻¹ * x) = (-x) / c by ring, lt_div_iff₀' hc]
  have hcomp := tendsto_id.const_mul_atTop hc_inv
  refine hasRegularlyVaryingTail_iff.mpr ⟨hprob, h.alpha_pos, h.pPos_nonneg, h.pNeg_nonneg,
    h.pPos_add_pNeg, (isRegularlyVarying_comp_const_mul h.isRegularlyVarying_abs hc_inv).congr
      (Eventually.of_forall fun x ↦ (habs x).symm), ?_, ?_⟩
  · exact (h.tendsto_Ioi_div_abs.comp hcomp).congr fun x ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [hIoi x, habs x]
  · exact (h.tendsto_Iio_div_abs.comp hcomp).congr fun x ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [hIio x, habs x]

/-- Raising a positive regularly varying law ($\mu((-\infty, 0]) = 0$) to a positive real power
$q > 0$ yields a regularly varying law of index $\alpha / q$ and tail balance $(1, 0)$. -/
theorem HasRegularlyVaryingTail.rpow_pos {μ : Measure ℝ} {α pPos pNeg : ℝ}
    (h : μ.HasRegularlyVaryingTail α pPos pNeg) (h0 : μ (Set.Iic 0) = 0) {q : ℝ} (hq : 0 < q) :
    (μ.map (· ^ q)).HasRegularlyVaryingTail (α / q) 1 0 := by
  have _hprob := h.isProbabilityMeasure
  let ν : Measure ℝ := μ.map (· ^ q)
  have hmeas : Measurable (fun y : ℝ ↦ y ^ q) := measurable_id.pow_const q
  have hprob : IsProbabilityMeasure ν := inferInstance
  have hν0 : ν (Set.Iic 0) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iic]
    refine measure_mono_null (fun y hy ↦ ?_) h0
    by_contra hy_pos
    have hlt : 0 < y := not_le.mp hy_pos
    exact (Real.rpow_pos_of_pos hlt q).not_ge hy
  have hIoi_eq {x : ℝ} (hx : 0 < x) : ν.real (Set.Ioi x) = μ.real (Set.Ioi (x ^ q⁻¹)) := by
    rw [map_measureReal_apply hmeas measurableSet_Ioi]
    refine measureReal_congr (Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioi 0, ?_, ?_⟩)
    · rw [mem_ae_iff, compl_Ioi]; exact h0
    · intro y hy
      simp only [Set.mem_preimage, Set.mem_Ioi]
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx.le q⁻¹) (Set.mem_Ioi.mp hy).le hq,
        ← Real.rpow_mul hx.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have habs_eq {x : ℝ} (hx : 0 < x) :
      ν.real {y : ℝ | x < |y|} = μ.real {y : ℝ | x ^ q⁻¹ < |y|} := by
    rw [measureReal_setOf_lt_abs_eq_Ioi hν0 hx.le, hIoi_eq hx,
      measureReal_setOf_lt_abs_eq_Ioi h0 (Real.rpow_nonneg hx.le q⁻¹)]
  have hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ ν.real {y : ℝ | x < |y|}) (-(α / q)) := by
    refine Asymptotics.isRegularlyVarying_iff.mpr
      ⟨(eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_, fun c hc ↦ ?_⟩
    · rw [habs_eq hx]; exact h.abs_tail_pos (x ^ q⁻¹)
    · have hcq : 0 < c ^ q⁻¹ := Real.rpow_pos_of_pos hc q⁻¹
      have hpow_lim : Tendsto (fun x : ℝ ↦ x ^ q⁻¹) atTop atTop :=
        tendsto_rpow_atTop (inv_pos.mpr hq)
      have hlim := (h.isRegularlyVarying_abs.tendsto_div hcq).comp hpow_lim
      rw [← Real.rpow_mul hc.le] at hlim
      have hexp : q⁻¹ * (-α) = -(α / q) := by ring
      rw [hexp] at hlim
      refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [habs_eq (mul_pos hc hx), habs_eq hx, Real.mul_rpow hc.le hx.le]
  refine hasRegularlyVaryingTail_iff.mpr ⟨hprob, div_pos h.alpha_pos hq, zero_le_one, le_rfl,
    add_zero 1, hrv, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hpos_Ioi : μ.real (Set.Ioi (x ^ q⁻¹)) ≠ 0 := by
      rw [← measureReal_setOf_lt_abs_eq_Ioi h0 (Real.rpow_nonneg hx.le q⁻¹)]
      exact (h.abs_tail_pos (x ^ q⁻¹)).ne'
    change (1 : ℝ) = ν.real (Set.Ioi x) / ν.real {y : ℝ | x < |y|}
    rw [measureReal_setOf_lt_abs_eq_Ioi hν0 hx.le, hIoi_eq hx, div_self hpos_Ioi]
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hnull : ν (Set.Iio (-x)) = 0 :=
      measure_mono_null (Set.Iio_subset_Iic (by linarith)) hν0
    change (0 : ℝ) = ν.real (Set.Iio (-x)) / ν.real {y : ℝ | x < |y|}
    simp [measureReal_def, hnull]

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 2. Random-Variable Regular Variation and Transfer API -/

/-- A real-valued random variable $X$ on $(\Omega, \mathcal{F}, \mathbb{P})$ has a regularly varying
tail of index $\alpha > 0$ with tail balance $(p_+, p_-)$ if $X$ is a.e. measurable and its
pushforward law $\mathbb{P} \circ X^{-1}$ satisfies `Measure.HasRegularlyVaryingTail α pPos pNeg`.
-/
@[expose]
def HasRegularlyVaryingTail {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (α pPos pNeg : ℝ) : Prop :=
  AEMeasurable X P ∧ (P.map X).HasRegularlyVaryingTail α pPos pNeg

/-- Definitional unfolding of `ProbabilityTheory.HasRegularlyVaryingTail`. -/
lemma hasRegularlyVaryingTail_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (α pPos pNeg : ℝ) :
    HasRegularlyVaryingTail X P α pPos pNeg =
      (AEMeasurable X P ∧ (P.map X).HasRegularlyVaryingTail α pPos pNeg) :=
  rfl

/-- Characterization of `ProbabilityTheory.HasRegularlyVaryingTail`. -/
@[simp, grind =]
lemma hasRegularlyVaryingTail_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    {α pPos pNeg : ℝ} :
    HasRegularlyVaryingTail X P α pPos pNeg ↔
      AEMeasurable X P ∧ (P.map X).HasRegularlyVaryingTail α pPos pNeg :=
  Iff.rfl

/-- Real-measure pushforward transfer for two-sided survival tails `{y | x < |y|}`. -/
@[simp]
lemma map_measureReal_setOf_lt_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    (P.map X).real {y : ℝ | x < |y|} = P.real {ω : Ω | x < |X ω|} := by
  rw [map_measureReal_apply_of_aemeasurable hX
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  rfl

/-- Real-measure pushforward transfer for upper tails `Set.Ioi x`. -/
@[simp]
lemma map_measureReal_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    (P.map X).real (Set.Ioi x) = P.real {ω : Ω | x < X ω} := by
  rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]
  rfl

/-- Real-measure pushforward transfer for lower tails `Set.Iio (-x)`. -/
@[simp]
lemma map_measureReal_Iio_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    (P.map X).real (Set.Iio (-x)) = P.real {ω : Ω | X ω < -x} := by
  rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Iio]
  rfl

/-- A random variable with `HasLaw X μ P` has a regularly varying tail iff its law `μ` does. -/
lemma HasLaw.hasRegularlyVaryingTail_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure ℝ} {P : Measure Ω} (h : HasLaw X μ P) {α pPos pNeg : ℝ} :
    HasRegularlyVaryingTail X P α pPos pNeg ↔ μ.HasRegularlyVaryingTail α pPos pNeg := by
  rw [ProbabilityTheory.hasRegularlyVaryingTail_iff, h.map_eq]
  exact and_iff_right h.aemeasurable

/-- If `HasLaw X μ P` and `μ` has a regularly varying tail, then `X` has a regularly varying
tail. -/
lemma HasLaw.hasRegularlyVaryingTail {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure ℝ} {P : Measure Ω} (h : HasLaw X μ P) {α pPos pNeg : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α pPos pNeg) :
    HasRegularlyVaryingTail X P α pPos pNeg :=
  h.hasRegularlyVaryingTail_iff.mpr hμ

/-- Direct event-probability characterization of `ProbabilityTheory.HasRegularlyVaryingTail`. -/
theorem hasRegularlyVaryingTail_iff_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ} :
    HasRegularlyVaryingTail X P α pPos pNeg ↔
      AEMeasurable X P ∧ IsProbabilityMeasure P ∧ 0 < α ∧ 0 ≤ pPos ∧ 0 ≤ pNeg ∧
        pPos + pNeg = 1 ∧
        Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω : Ω | x < |X ω|}) (-α) ∧
        Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < X ω} / P.real {ω : Ω | x < |X ω|})
          atTop (𝓝 pPos) ∧
        Tendsto (fun x : ℝ ↦ P.real {ω : Ω | X ω < -x} / P.real {ω : Ω | x < |X ω|})
          atTop (𝓝 pNeg) := by
  rw [hasRegularlyVaryingTail_iff, Measure.hasRegularlyVaryingTail_iff]
  constructor
  · rintro ⟨hX, hprob, hα, hp, hn, hsum, hrv, hlimP, hlimN⟩
    have hP : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hX
    refine ⟨hX, hP, hα, hp, hn, hsum, ?_, ?_, ?_⟩
    · simpa only [map_measureReal_setOf_lt_abs hX] using hrv
    · simpa only [map_measureReal_Ioi hX, map_measureReal_setOf_lt_abs hX] using hlimP
    · simpa only [map_measureReal_Iio_neg hX, map_measureReal_setOf_lt_abs hX] using hlimN
  · rintro ⟨hX, hP, hα, hp, hn, hsum, hrv, hlimP, hlimN⟩
    have hprob : IsProbabilityMeasure (P.map X) := inferInstance
    refine ⟨hX, hprob, hα, hp, hn, hsum, ?_, ?_, ?_⟩
    · simpa only [map_measureReal_setOf_lt_abs hX] using hrv
    · simpa only [map_measureReal_Ioi hX, map_measureReal_setOf_lt_abs hX] using hlimP
    · simpa only [map_measureReal_Iio_neg hX, map_measureReal_setOf_lt_abs hX] using hlimN

/-- A regularly varying random variable is a.e. measurable. -/
lemma HasRegularlyVaryingTail.aemeasurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    AEMeasurable X P := h.1

/-- The ambient measure of a regularly varying random variable is a probability measure. -/
lemma HasRegularlyVaryingTail.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    IsProbabilityMeasure P :=
  (hasRegularlyVaryingTail_iff_measureReal.mp h).2.1

/-- The tail index $\alpha$ of a regularly varying random variable is strictly positive. -/
lemma HasRegularlyVaryingTail.alpha_pos {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    0 < α :=
  h.2.alpha_pos

/-- The positive tail balance weight $p_+$ of a regularly varying random variable is nonnegative. -/
lemma HasRegularlyVaryingTail.pPos_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    0 ≤ pPos :=
  h.2.pPos_nonneg

/-- The negative tail balance weight $p_-$ of a regularly varying random variable is nonnegative. -/
lemma HasRegularlyVaryingTail.pNeg_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    0 ≤ pNeg :=
  h.2.pNeg_nonneg

/-- The tail balance weights of a regularly varying random variable sum to $1$. -/
lemma HasRegularlyVaryingTail.pPos_add_pNeg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    pPos + pNeg = 1 :=
  h.2.pPos_add_pNeg

/-- The two-sided survival tail $x \mapsto \mathbb{P}(|X| > x)$ is regularly varying of index
$-\alpha$ at $+\infty$. -/
lemma HasRegularlyVaryingTail.isRegularlyVarying_abs {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω : Ω | x < |X ω|}) (-α) :=
  (hasRegularlyVaryingTail_iff_measureReal.mp h).2.2.2.2.2.2.1

/-- The upper-to-total tail ratio of $X$ converges to $p_+$. -/
lemma HasRegularlyVaryingTail.tendsto_Ioi_div_abs {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < X ω} / P.real {ω : Ω | x < |X ω|}) atTop
      (𝓝 pPos) :=
  (hasRegularlyVaryingTail_iff_measureReal.mp h).2.2.2.2.2.2.2.1

/-- The lower-to-total tail ratio of $X$ converges to $p_-$. -/
lemma HasRegularlyVaryingTail.tendsto_Iio_div_abs {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | X ω < -x} / P.real {ω : Ω | x < |X ω|}) atTop
      (𝓝 pNeg) :=
  (hasRegularlyVaryingTail_iff_measureReal.mp h).2.2.2.2.2.2.2.2

/-- For a regularly varying random variable $X$, $\mathbb{P}(|X| > x) > 0$ for every
$x \in \mathbb{R}$. -/
theorem HasRegularlyVaryingTail.abs_tail_pos {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg)
    (x : ℝ) : 0 < P.real {ω : Ω | x < |X ω|} := by
  simpa only [map_measureReal_setOf_lt_abs h.1] using h.2.abs_tail_pos x

/-- When $p_+ > 0$, $x \mapsto \mathbb{P}(X > x)$ is regularly varying of index $-\alpha$ at
$+\infty$. -/
theorem HasRegularlyVaryingTail.isRegularlyVarying_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg)
    (hp : 0 < pPos) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω : Ω | x < X ω}) (-α) := by
  simpa only [map_measureReal_Ioi h.1] using h.2.isRegularlyVarying_Ioi hp

/-- When $p_- > 0$, $x \mapsto \mathbb{P}(X < -x)$ is regularly varying of index $-\alpha$ at
$+\infty$. -/
theorem HasRegularlyVaryingTail.isRegularlyVarying_Iio {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg)
    (hp : 0 < pNeg) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω : Ω | X ω < -x}) (-α) := by
  simpa only [map_measureReal_Iio_neg h.1] using h.2.isRegularlyVarying_Iio hp

/-- The normalized tail factor $x^\alpha \mathbb{P}(|X| > x)$ is slowly varying at $+\infty$. -/
theorem HasRegularlyVaryingTail.isSlowlyVarying_rpow_mul {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ x ^ α * P.real {ω : Ω | x < |X ω|}) := by
  simpa only [map_measureReal_setOf_lt_abs h.1] using h.2.isSlowlyVarying_rpow_mul

/-- Two-sided survival tail $\mathbb{P}(|X| > x) \to 0$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_abs_tail_atTop {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < |X ω|}) atTop (𝓝 0) := by
  simpa only [map_measureReal_setOf_lt_abs h.1] using h.2.tendsto_abs_tail_atTop

/-- Upper survival tail $\mathbb{P}(X > x) \to 0$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_Ioi_atTop {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | x < X ω}) atTop (𝓝 0) := by
  simpa only [map_measureReal_Ioi h.1] using h.2.tendsto_Ioi_atTop

/-- Lower tail $\mathbb{P}(X < -x) \to 0$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_Iio_atTop {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    Tendsto (fun x : ℝ ↦ P.real {ω : Ω | X ω < -x}) atTop (𝓝 0) := by
  simpa only [map_measureReal_Iio_neg h.1] using h.2.tendsto_Iio_atTop

/-- Two a.e. equal random variables simultaneously have regularly varying tails with the same
parameters. -/
theorem HasRegularlyVaryingTail.congr_ae {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (hXY : X =ᵐ[P] Y) :
    HasRegularlyVaryingTail X P α pPos pNeg ↔ HasRegularlyVaryingTail Y P α pPos pNeg := by
  refine ⟨fun h ↦ ⟨h.1.congr hXY, ?_⟩, fun h ↦ ⟨h.1.congr hXY.symm, ?_⟩⟩
  · simpa only [Measure.map_congr hXY] using h.2
  · simpa only [Measure.map_congr hXY.symm] using h.2

/-- Negating a regularly varying random variable swaps the balance weights $(p_+, p_-)$. -/
theorem HasRegularlyVaryingTail.neg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg) :
    HasRegularlyVaryingTail (fun ω ↦ -X ω) P α pNeg pPos := by
  refine ⟨h.1.neg, ?_⟩
  rw [show (fun ω ↦ -X ω) = (- ·) ∘ X from rfl,
    ← measurable_neg.aemeasurable.map_map_of_aemeasurable h.1]
  exact h.2.neg

/-- Scaling a regularly varying random variable by $c > 0$ preserves $(\alpha; p_+, p_-)$. -/
theorem HasRegularlyVaryingTail.const_mul_pos {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg)
    {c : ℝ} (hc : 0 < c) :
    HasRegularlyVaryingTail (fun ω ↦ c * X ω) P α pPos pNeg := by
  refine ⟨h.1.const_mul c, ?_⟩
  rw [show (fun ω ↦ c * X ω) = (c * ·) ∘ X from rfl,
    ← (measurable_const_mul c).aemeasurable.map_map_of_aemeasurable h.1]
  exact h.2.const_mul_pos hc

/-- Raising an a.s. positive regularly varying random variable to $q > 0$ yields index $\alpha / q$
and balance $(1, 0)$. -/
theorem HasRegularlyVaryingTail.rpow_pos {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {α pPos pNeg : ℝ} (h : HasRegularlyVaryingTail X P α pPos pNeg)
    (h0 : P {ω : Ω | X ω ≤ 0} = 0) {q : ℝ} (hq : 0 < q) :
    HasRegularlyVaryingTail (fun ω ↦ X ω ^ q) P (α / q) 1 0 := by
  have hmeas : Measurable (fun y : ℝ ↦ y ^ q) := measurable_id.pow_const q
  refine ⟨hmeas.comp_aemeasurable h.1, ?_⟩
  rw [show (fun ω ↦ X ω ^ q) = (· ^ q) ∘ X from rfl,
    ← hmeas.aemeasurable.map_map_of_aemeasurable h.1]
  refine h.2.rpow_pos ?_ hq
  rw [Measure.map_apply_of_aemeasurable h.1 measurableSet_Iic]
  exact h0

/-! ### 3. Canonical Pareto Witness and Exponential Obstruction -/

/-- Every nondegenerate Pareto law `paretoMeasure x₀ α` ($x_0 > 0$, $\alpha > 0$) has a regularly
varying tail of index $\alpha$ with balance $(1, 0)$. -/
theorem hasRegularlyVaryingTail_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    (paretoMeasure x₀ α).HasRegularlyVaryingTail α 1 0 := by
  have hprob : IsProbabilityMeasure (paretoMeasure x₀ α) :=
    isProbabilityMeasure_paretoMeasure hx₀ hα
  let L : ℝ → ℝ := fun t ↦ if t < x₀ then t ^ α else x₀ ^ α
  have hIic0 : paretoMeasure x₀ α (Set.Iic 0) = 0 := by
    simpa [ite_eq_left hx₀, cdf_eq_real, measureReal_eq_zero_iff] using
      TauCeti.Probability.cdf_paretoMeasure_eq hx₀ hα 0
  have hL : Asymptotics.IsSlowlyVarying L :=
    (Asymptotics.isSlowlyVarying_const (Real.rpow_pos_of_pos hx₀ α)).congr
      ((eventually_ge_atTop x₀).mono fun t ht ↦ (ite_eq_right (not_lt.mpr ht)).symm)
  have htail : ∀ t > 0, (paretoMeasure x₀ α).real (Set.Ioi t) = L t * t ^ (-α) := by
    intro t ht
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, TauCeti.Probability.cdf_paretoMeasure_eq hx₀ hα t]
    dsimp only [L]
    split_ifs
    · rw [sub_zero, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    · rw [sub_sub_cancel, Real.div_rpow hx₀.le ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]
  exact (show (paretoMeasure x₀ α).HasRegularlyVaryingRightTail α L from
    Measure.hasRegularlyVaryingRightTail_iff.mpr ⟨hprob, hIic0, hL, htail⟩).hasRegularlyVaryingTail
      hα

/-- No positive-rate exponential law `expMeasure r` ($r > 0$) has a regularly varying tail for any
index $\alpha$ and balance $(p_+, p_-)$. -/
theorem not_exists_hasRegularlyVaryingTail_expMeasure {r : ℝ} (hr : 0 < r) :
    ¬ ∃ α pPos pNeg, (expMeasure r).HasRegularlyVaryingTail α pPos pNeg := by
  rintro ⟨α, pPos, pNeg, h⟩
  have _hprob := h.isProbabilityMeasure
  have hIic0 : expMeasure r (Set.Iic 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hle ↦ hx.not_ge hle)
  have h2 := h.isRegularlyVarying_abs.tendsto_div two_pos
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-(r * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr))
  have heq : (fun x : ℝ ↦
      (expMeasure r).real {y : ℝ | 2 * x < |y|} / (expMeasure r).real {y : ℝ | x < |y|})
      =ᶠ[atTop] fun x : ℝ ↦ Real.exp (-(r * x)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Measure.measureReal_setOf_lt_abs_eq_Ioi hIic0 (mul_nonneg zero_le_two hx),
      Measure.measureReal_setOf_lt_abs_eq_Ioi hIic0 hx,
      TauCeti.Probability.measureReal_Ioi_expMeasure hr (2 * x),
      TauCeti.Probability.measureReal_Ioi_expMeasure hr x,
      ite_eq_left (mul_nonneg zero_le_two hx), ite_eq_left hx, ← Real.exp_sub]
    congr 1; ring
  have h0_eq : (0 : ℝ) = (2 : ℝ) ^ (-α) := tendsto_nhds_unique (hexp_lim.congr' heq.symm) h2
  exact (Real.rpow_pos_of_pos two_pos (-α)).ne' h0_eq.symm

/-- Non-vacuity witness: for every $\alpha > 0$, there exists a probability measure on $\mathbb{R}$
with a regularly varying tail of index $\alpha$ and balance $(1, 0)$. -/
theorem exists_hasRegularlyVaryingTail {α : ℝ} (hα : 0 < α) :
    ∃ μ : Measure ℝ, μ.HasRegularlyVaryingTail α 1 0 :=
  ⟨paretoMeasure 1 α, hasRegularlyVaryingTail_paretoMeasure zero_lt_one hα⟩

/-- Non-tautology witness: there exists a probability measure on $\mathbb{R}$ with no regularly
varying tail of any index $\alpha$ and balance $(p_+, p_-)$. -/
theorem exists_isProbabilityMeasure_not_hasRegularlyVaryingTail :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ α pPos pNeg, ¬ μ.HasRegularlyVaryingTail α pPos pNeg :=
  ⟨expMeasure 1, isProbabilityMeasure_expMeasure zero_lt_one, fun α pPos pNeg h ↦
    not_exists_hasRegularlyVaryingTail_expMeasure zero_lt_one ⟨α, pPos, pNeg, h⟩⟩

end ProbabilityTheory

namespace MeasureTheory.Measure

/-! ### 4. Subexponentiality and the Single-Big-Jump Principle -/

/-- Every positive probability law in $\mathrm{RV}(\alpha; 1, 0)$ ($\mu((-\infty, 0]) = 0$) is
subexponential: $(\mu * \mu)((x, \infty)) / \mu((x, \infty)) \to 2$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.isSubexponentialMeasure {μ : Measure ℝ} {α : ℝ}
    (h : μ.HasRegularlyVaryingTail α 1 0) (h0 : μ (Set.Iic 0) = 0) :
    ProbabilityTheory.IsSubexponentialMeasure μ := by
  have hprob := h.isProbabilityMeasure
  have hrv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ μ.real (Set.Ioi x)) (-α) :=
    h.isRegularlyVarying_Ioi zero_lt_one
  have hIoi_pos : ∀ x : ℝ, 0 < μ.real (Set.Ioi x) := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · refine (by rw [← measureReal_setOf_lt_abs_eq_Ioi h0 zero_le_one]
                 exact h.abs_tail_pos 1 : 0 < μ.real (Set.Ioi (1 : ℝ))).trans_le
        (measureReal_mono (Set.Ioi_subset_Ioi (hx.trans zero_le_one)))
    · rw [← measureReal_setOf_lt_abs_eq_Ioi h0 hx.le]; exact h.abs_tail_pos x
  have hinf : ProbabilityTheory.HasInfiniteRightEndpoint (ProbabilityTheory.cdf μ) :=
    ProbabilityTheory.hasInfiniteRightEndpoint_iff.mpr fun x ↦ by
      rw [← sub_pos, ← Measure.measureReal_Ioi_eq_one_sub_cdf]; exact hIoi_pos x
  have hS_zero : Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x)) atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (ProbabilityTheory.tendsto_cdf_atTop μ)
    rw [sub_self] at hlim
    exact hlim.congr fun x ↦ (Measure.measureReal_Ioi_eq_one_sub_cdf μ x).symm
  have near (sgn : ℝ) : Tendsto (fun δ : ℝ ↦ 2 * (1 + sgn * δ) ^ (-α)) (𝓝[>] 0) (𝓝 2) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ 2 * (1 + sgn * δ) ^ (-α)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hconv_ratio : Tendsto (fun x : ℝ ↦ (μ ∗ μ).real (Set.Ioi x) / μ.real (Set.Ioi x))
      atTop (𝓝 2) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨δ, hδ, haδ⟩ :=
        (hpos.and ((near 1).eventually (eventually_gt_nhds ha))).exists
      rw [one_mul] at haδ
      have hlo_lim : Tendsto (fun x : ℝ ↦
          2 * (μ.real (Set.Ioi ((1 + δ) * x)) / μ.real (Set.Ioi x)) *
            μ.real (Set.Icc (-(δ * x)) (δ * x)))
          atTop (𝓝 (2 * (1 + δ) ^ (-α))) := by
        simpa only [mul_one, probReal_univ] using
          ((hrv.tendsto_div (by linarith : 0 < 1 + δ)).const_mul 2).mul
            (μ.tendsto_measureReal_Icc_neg_mul_atTop hδ)
      filter_upwards [hlo_lim.eventually (eventually_gt_nhds haδ),
        eventually_gt_atTop (0 : ℝ)] with x hx hx_pos
      have hle_div := div_le_div_of_nonneg_right
        (Measure.le_conv_real_Ioi μ μ (δ := δ) hx_pos) (hIoi_pos x).le
      rw [show (μ.real (Set.Ioi ((1 + δ) * x)) * μ.real (Set.Icc (-(δ * x)) (δ * x)) +
            μ.real (Set.Icc (-(δ * x)) (δ * x)) * μ.real (Set.Ioi ((1 + δ) * x))) /
            μ.real (Set.Ioi x) =
          2 * (μ.real (Set.Ioi ((1 + δ) * x)) / μ.real (Set.Ioi x)) *
            μ.real (Set.Icc (-(δ * x)) (δ * x)) by ring] at hle_div
      exact hx.trans_le hle_div
    · obtain ⟨δ, hδ, hδ', hδa⟩ :=
        (hpos.and (hsmall.and ((near (-1)).eventually (eventually_lt_nhds ha)))).exists
      rw [neg_one_mul, ← sub_eq_add_neg] at hδa
      have htail : Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi (δ * x))) atTop (𝓝 0) :=
        hS_zero.comp (tendsto_id.const_mul_atTop hδ)
      have hhi_lim : Tendsto (fun x : ℝ ↦
          2 * (μ.real (Set.Ioi ((1 - δ) * x)) / μ.real (Set.Ioi x)) +
            (μ.real (Set.Ioi (δ * x)) / μ.real (Set.Ioi x)) * μ.real (Set.Ioi (δ * x)))
          atTop (𝓝 (2 * (1 - δ) ^ (-α))) := by
        simpa only [mul_zero, add_zero] using
          ((hrv.tendsto_div (by linarith : 0 < 1 - δ)).const_mul 2).add
            ((hrv.tendsto_div hδ).mul htail)
      filter_upwards [hhi_lim.eventually (eventually_lt_nhds hδa),
        eventually_gt_atTop (0 : ℝ)] with x hx _
      have hle := Measure.conv_real_Ioi_le μ μ δ x
      rw [probReal_univ, mul_one, one_mul] at hle
      have hle_div := div_le_div_of_nonneg_right hle (hIoi_pos x).le
      rw [show (μ.real (Set.Ioi ((1 - δ) * x)) + μ.real (Set.Ioi ((1 - δ) * x)) +
            μ.real (Set.Ioi (δ * x)) * μ.real (Set.Ioi (δ * x))) / μ.real (Set.Ioi x) =
          2 * (μ.real (Set.Ioi ((1 - δ) * x)) / μ.real (Set.Ioi x)) +
            (μ.real (Set.Ioi (δ * x)) / μ.real (Set.Ioi x)) *
              μ.real (Set.Ioi (δ * x)) by ring] at hle_div
      exact hle_div.trans_lt hx
  refine ProbabilityTheory.isSubexponentialMeasure_iff.mpr ⟨hprob, h0, hinf, ?_⟩
  refine hconv_ratio.congr fun x ↦ ?_
  rw [Measure.convolutionPower_succ, Measure.convolutionPower_one,
    Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- For a positive probability law in $\mathrm{RV}(\alpha; 1, 0)$ ($\mu((-\infty, 0]) = 0$) and
every $n \ge 1$, $\frac{1 - F_{\mu^{*n}}(x)}{n (1 - F_\mu(x))} \to 1$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_convolutionPower_div_mul {μ : Measure ℝ} {α : ℝ}
    (h : μ.HasRegularlyVaryingTail α 1 0) (h0 : μ (Set.Iic 0) = 0) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦
      (1 - ProbabilityTheory.cdf (μ.convolutionPower n) x) /
        ((n : ℝ) * (1 - ProbabilityTheory.cdf μ x))) atTop (𝓝 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv := ((h.isSubexponentialMeasure h0).tendsto_convolutionPower_div hn).div_const (n : ℝ)
  rw [div_self hn_pos.ne'] at hdiv
  exact hdiv.congr fun x ↦ by rw [div_div, mul_comm (1 - ProbabilityTheory.cdf μ x)]

/-- Single-big-jump principle for $n$-fold maxima: for a positive probability law in
$\mathrm{RV}(\alpha; 1, 0)$ ($\mu((-\infty, 0]) = 0$) and every $n \ge 1$,
$\frac{1 - F_{\mu^{*n}}(x)}{1 - F_\mu(x)^n} \to 1$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_convolutionPower_div_max {μ : Measure ℝ} {α : ℝ}
    (h : μ.HasRegularlyVaryingTail α 1 0) (h0 : μ (Set.Iic 0) = 0) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦
      (1 - ProbabilityTheory.cdf (μ.convolutionPower n) x) /
        (1 - (ProbabilityTheory.cdf μ x) ^ n)) atTop (𝓝 1) := by
  have hsub := h.isSubexponentialMeasure h0
  have _hprob := h.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : Tendsto (fun x : ℝ ↦
      (1 - ProbabilityTheory.cdf (μ.convolutionPower n) x) / (1 - ProbabilityTheory.cdf μ x))
      atTop (𝓝 (n : ℝ)) :=
    hsub.tendsto_convolutionPower_div hn
  have hgeom : Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range n, (ProbabilityTheory.cdf μ x) ^ i)
      atTop (𝓝 (n : ℝ)) := by
    have hcont : Continuous (fun p : ℝ ↦ ∑ i ∈ Finset.range n, p ^ i) := by fun_prop
    have hlim : Tendsto (fun p : ℝ ↦ ∑ i ∈ Finset.range n, p ^ i) (𝓝 1) (𝓝 (n : ℝ)) := by
      simpa using hcont.tendsto 1
    exact (hlim.comp (ProbabilityTheory.tendsto_cdf_atTop μ)).congr fun _ ↦ rfl
  have hdiv := hnum.div hgeom hn_pos.ne'
  rw [div_self hn_pos.ne'] at hdiv
  refine hdiv.congr fun x ↦ ?_
  have hpow : 1 - (ProbabilityTheory.cdf μ x) ^ n =
      (1 - ProbabilityTheory.cdf μ x) * ∑ i ∈ Finset.range n, (ProbabilityTheory.cdf μ x) ^ i := by
    have hg := geom_sum_mul (ProbabilityTheory.cdf μ x) n
    linarith
  dsimp only [Pi.div_apply]
  rw [div_div, ← hpow]

end MeasureTheory.Measure
