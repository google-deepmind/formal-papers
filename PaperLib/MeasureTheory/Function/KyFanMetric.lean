module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Ky Fan Metric, Metrization of Convergence in Measure, and Riesz–Fischer Completeness

Given a measure space $(\alpha, \mu)$ and a target space $E$ equipped with an extended distance
$d : E \times E \to [0, \infty]$, the Ky Fan extended distance between two functions
$f, g : \alpha \to E$ is
$d_{\mathrm{KF}, \mu}(f, g) := \inf\{\varepsilon \in [0, \infty] :
\mu(\{x \in \alpha : \varepsilon < d(f(x), g(x))\}) \le \varepsilon\}.$
Without any finiteness assumption on $\mu$ and without any measurability assumption on $f$ or $g$,
outer-measure continuity from below implies that the infimum is attained at
$\varepsilon = d_{\mathrm{KF}, \mu}(f, g)$, yielding the exact Galois equivalence
$d_{\mathrm{KF}, \mu}(f, g) \le c \iff \mu(\{x : c < d(f(x), g(x))\}) \le c$. Consequently,
$d_{\mathrm{KF}, \mu}$ forms an extended pseudometric on $\alpha \to E$ that vanishes if and only
if $d(f, g) = 0$ $\mu$-almost everywhere, satisfies the Chebyshev bound
$d_{\mathrm{KF}, \mu}(f, g)^{p + 1} \le \lVert f - g \rVert_{L^p(\mu)}^p$ for $0 < p < \infty$,
metrizes `MeasureTheory.TendstoInMeasure` along arbitrary filters on arbitrary measure spaces, and
satisfies Riesz–Fischer sequential completeness whenever $E$ is a complete extended pseudometric
space.

When $\mu(\alpha) < \infty$ and $(E, d)$ is a pseudometric (or metric) space, descending to
$\mu$-almost-everywhere equivalence classes of $\mu$-almost everywhere strongly measurable
functions (`α →ₘ[μ] E`) via `MeasureTheory.KyFanInMeasure` turns
$(d_{\mathrm{KF}, \mu}).\mathrm{toReal}$ into a genuine `PseudoMetricSpace` (and `MetricSpace`
when $E$ is a `MetricSpace`, `CompleteSpace` when $E$ is complete) whose metric topology coincides
with convergence in $\mu$-measure. Finally,
explicit separation witnesses on $(\mathbb{R}, dx)$ and $([0, 1], dx)$ demonstrate that pointwise
convergence does not imply convergence in measure on infinite-measure spaces and that convergence
in measure does not imply pointwise convergence on finite-measure spaces.

## Main declarations

- `MeasureTheory.kyFanEDist`, `MeasureTheory.kyFanEDist_def`, `MeasureTheory.kyFanEDist_eq_sInf`:
  Ky Fan extended distance $d_{\mathrm{KF}, \mu}(f, g) \in [0, \infty]$ on $\alpha \to E$.
- `MeasureTheory.measure_edist_gt_le_kyFanEDist`, `MeasureTheory.kyFanEDist_le_iff`,
  `MeasureTheory.lt_kyFanEDist_iff`: threshold attainment and Galois equivalence on arbitrary
  measure spaces.
- `MeasureTheory.kyFanEDist_self`, `MeasureTheory.kyFanEDist_comm`,
  `MeasureTheory.kyFanEDist_le_measure_univ`, `MeasureTheory.kyFanEDist_triangle`,
  `MeasureTheory.kyFanEDist_congr_ae`, `MeasureTheory.kyFanEDist_eq_zero_iff`,
  `MeasureTheory.kyFanEDist_eq_zero_iff_ae_eq`,
  `MeasureTheory.kyFanEDist_rpow_add_one_le_eLpNorm_rpow`: extended pseudometric laws, nullity
  characterization, and Chebyshev $L^p$ control.
- `MeasureTheory.tendstoInMeasure_iff_tendsto_kyFanEDist`: exact metrization of
  `MeasureTheory.TendstoInMeasure` along arbitrary filters without finiteness or measurability
  hypotheses.
- `MeasureTheory.exists_tendsto_kyFanEDist_of_cauchy`,
  `MeasureTheory.exists_aestronglyMeasurable_tendsto_kyFanEDist_of_cauchy`: Riesz–Fischer
  sequential completeness in $d_{\mathrm{KF}, \mu}$ with almost-everywhere convergent subsequence
  extraction and strong measurability preservation.
- `MeasureTheory.KyFanInMeasure`, `MeasureTheory.KyFanInMeasure.equivAEEqFun`,
  `MeasureTheory.KyFanInMeasure.instPseudoMetricSpace`,
  `MeasureTheory.KyFanInMeasure.instMetricSpace`, `MeasureTheory.KyFanInMeasure.instCompleteSpace`,
  `MeasureTheory.KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure`: quotient `L⁰(μ; E)`
  metric space for finite measures, completeness, and convergence-in-measure topology.
- `MeasureTheory.escapingTailSeq`, `MeasureTheory.tendsto_escapingTailSeq_pointwise`,
  `MeasureTheory.kyFanEDist_escapingTailSeq_zero`,
  `MeasureTheory.not_tendstoInMeasure_escapingTailSeq`, `MeasureTheory.escapingIdTailSeq`,
  `MeasureTheory.tendsto_escapingIdTailSeq_pointwise`,
  `MeasureTheory.kyFanEDist_escapingIdTailSeq_zero`,
  `MeasureTheory.not_tendstoInMeasure_escapingIdTailSeq`, `MeasureTheory.typewriterInterval`,
  `MeasureTheory.typewriterInterval_subset_Icc`, `MeasureTheory.typewriterSeq`,
  `MeasureTheory.tendsto_kyFanEDist_typewriterSeq`, `MeasureTheory.tendstoInMeasure_typewriterSeq`,
  `MeasureTheory.not_exists_tendsto_typewriterSeq_pointwise`,
  `MeasureTheory.not_tendsto_typewriterSeq_pointwise`: separation witnesses on $(\mathbb{R}, dx)$
  and $([0, 1], dx)$.

## References

* Xia Zhang, Leilei Wei, Ming Liu, *$C$-existence families, $C$-semigroups and their associated
  abstract Cauchy problems in complete random normed modules*, arXiv:2503.03096 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Definition, Threshold Attainment, and Galois Connection -/

section EDist

variable {α E : Type*} [MeasurableSpace α] [EDist E]

/-- The Ky Fan extended distance $d_{\mathrm{KF}, \mu}(f, g) \in [0, \infty]$ between two functions
$f, g : \alpha \to E$ on a measure space $(\alpha, \mu)$, defined as the infimum of all thresholds
$\varepsilon \in [0, \infty]$ such that $\mu(\{x \in \alpha : \varepsilon < d(f(x), g(x))\}) \le
\varepsilon$. No finiteness assumption on $\mu$ or measurability assumption on $f, g$ is
imposed. -/
def kyFanEDist (μ : Measure α) (f g : α → E) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0∞) (_ : μ {x | ε < edist (f x) (g x)} ≤ ε), ε

/-- Definitional unfolding of `MeasureTheory.kyFanEDist`. -/
theorem kyFanEDist_def (μ : Measure α) (f g : α → E) :
    kyFanEDist μ f g = ⨅ (ε : ℝ≥0∞) (_ : μ {x | ε < edist (f x) (g x)} ≤ ε), ε := rfl

/-- Set-infimum presentation of `MeasureTheory.kyFanEDist`. -/
theorem kyFanEDist_eq_sInf (μ : Measure α) (f g : α → E) :
    kyFanEDist μ f g = sInf {ε : ℝ≥0∞ | μ {x | ε < edist (f x) (g x)} ≤ ε} := by
  simp only [sInf_eq_iInf, mem_ofPred_eq, kyFanEDist]

/-- Threshold attainment for the Ky Fan extended distance on an arbitrary measure space: the
defining infimum is always attained at $\varepsilon = d_{\mathrm{KF}, \mu}(f, g)$, i.e.,
$\mu(\{x \in \alpha : d_{\mathrm{KF}, \mu}(f, g) < d(f(x), g(x))\}) \le d_{\mathrm{KF}, \mu}(f, g)$,
without any finiteness or measurability hypothesis. -/
theorem measure_edist_gt_le_kyFanEDist (μ : Measure α) (f g : α → E) :
    μ {x | kyFanEDist μ f g < edist (f x) (g x)} ≤ kyFanEDist μ f g := by
  set η := kyFanEDist μ f g
  rcases eq_or_ne η ∞ with htop | hfin
  · simp [htop]
  · let c : ℕ → ℝ≥0∞ := fun n ↦ η + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
    let A : ℕ → Set α := fun n ↦ {x | c n < edist (f x) (g x)}
    have hη_lt : ∀ n : ℕ, η < c n := fun n ↦
      ENNReal.lt_add_right hfin (ENNReal.inv_pos.mpr (by finiteness)).ne'
    have hμA : ∀ n : ℕ, μ (A n) ≤ c n := by
      intro n
      obtain ⟨ε, hε_lt⟩ := iInf_lt_iff.mp (hη_lt n)
      obtain ⟨hε_adm, hε_c⟩ := iInf_lt_iff.mp hε_lt
      have hsub : A n ⊆ {x | ε < edist (f x) (g x)} := fun x hx ↦ hε_c.trans hx
      exact (measure_mono hsub).trans (hε_adm.trans hε_c.le)
    have hA_mono : Monotone A := by
      intro m n hmn x hx
      have hcmn : c n ≤ c m := by dsimp only [c]; gcongr
      exact lt_of_le_of_lt hcmn hx
    have h_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h_tendsto : Tendsto c atTop (𝓝 η) := by
      simpa only [c, add_zero] using tendsto_const_nhds.add h_inv
    have h_union : {x | η < edist (f x) (g x)} = ⋃ n : ℕ, A n := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, A]
      exact ⟨fun hx ↦ (h_tendsto.eventually (gt_mem_nhds hx)).exists,
        fun ⟨n, hn⟩ ↦ le_self_add.trans_lt hn⟩
    rw [h_union, hA_mono.measure_iUnion]
    exact le_of_tendsto_of_tendsto
      (tendsto_atTop_iSup fun m n hmn ↦ measure_mono (hA_mono hmn))
      h_tendsto (Eventually.of_forall hμA)

/-- Galois equivalence for the Ky Fan extended distance: $d_{\mathrm{KF}, \mu}(f, g) \le c$ if and
only if $\mu(\{x \in \alpha : c < d(f(x), g(x))\}) \le c$. -/
@[simp, grind =]
theorem kyFanEDist_le_iff {μ : Measure α} {f g : α → E} {c : ℝ≥0∞} :
    kyFanEDist μ f g ≤ c ↔ μ {x | c < edist (f x) (g x)} ≤ c :=
  ⟨fun h ↦ (measure_mono fun _ hx ↦ h.trans_lt hx).trans
    ((measure_edist_gt_le_kyFanEDist μ f g).trans h),
   fun h ↦ iInf₂_le (f := fun ε (_ : μ {x | ε < edist (f x) (g x)} ≤ ε) ↦ ε) c h⟩

/-- Contrapositive strict lower bound criterion for the Ky Fan extended distance:
$c < d_{\mathrm{KF}, \mu}(f, g)$ if and only if $c < \mu(\{x \in \alpha : c < d(f(x), g(x))\})$. -/
theorem lt_kyFanEDist_iff {μ : Measure α} {f g : α → E} {c : ℝ≥0∞} :
    c < kyFanEDist μ f g ↔ c < μ {x | c < edist (f x) (g x)} := by
  rw [← not_le, kyFanEDist_le_iff, not_le]

/-- Universal upper bound $d_{\mathrm{KF}, \mu}(f, g) \le \mu(\alpha)$ on any measure space. -/
theorem kyFanEDist_le_measure_univ (μ : Measure α) (f g : α → E) : kyFanEDist μ f g ≤ μ univ :=
  kyFanEDist_le_iff.mpr (measure_mono (subset_univ _))

/-- On a finite measure space, the Ky Fan extended distance is always finite (`≠ ∞`). -/
theorem kyFanEDist_ne_top (μ : Measure α) [IsFiniteMeasure μ] (f g : α → E) :
    kyFanEDist μ f g ≠ ∞ :=
  ne_top_of_le_ne_top (measure_ne_top μ univ) (kyFanEDist_le_measure_univ μ f g)

/-- On a finite measure space, the Ky Fan extended distance is strictly less than `∞`. -/
theorem kyFanEDist_lt_top (μ : Measure α) [IsFiniteMeasure μ] (f g : α → E) :
    kyFanEDist μ f g < ∞ := (kyFanEDist_ne_top μ f g).lt_top

/-- Almost-everywhere congruence invariance of `MeasureTheory.kyFanEDist`. -/
theorem kyFanEDist_congr_ae {μ : Measure α} {f₁ f₂ g₁ g₂ : α → E}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) :
    kyFanEDist μ f₁ g₁ = kyFanEDist μ f₂ g₂ := by
  have haux : ∀ {u₁ u₂ v₁ v₂ : α → E}, u₁ =ᵐ[μ] u₂ → v₁ =ᵐ[μ] v₂ →
      kyFanEDist μ u₁ v₁ ≤ kyFanEDist μ u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv
    rw [kyFanEDist_le_iff]
    have heq : μ {x | kyFanEDist μ u₂ v₂ < edist (u₁ x) (v₁ x)} =
        μ {x | kyFanEDist μ u₂ v₂ < edist (u₂ x) (v₂ x)} := by
      refine measure_congr ?_
      filter_upwards [hu, hv] with x hux hvx
      rw [hux, hvx]
    exact heq.le.trans (measure_edist_gt_le_kyFanEDist μ u₂ v₂)
  exact le_antisymm (haux hf hg) (haux hf.symm hg.symm)

/-- Nullity characterization for `MeasureTheory.kyFanEDist`: $d_{\mathrm{KF}, \mu}(f, g) = 0$ if and
only if $d(f(x), g(x)) = 0$ for $\mu$-almost every $x \in \alpha$. -/
@[simp, grind =]
theorem kyFanEDist_eq_zero_iff {μ : Measure α} {f g : α → E} :
    kyFanEDist μ f g = 0 ↔ ∀ᵐ x ∂μ, edist (f x) (g x) = 0 := by
  rw [← nonpos_iff_eq_zero, kyFanEDist_le_iff, nonpos_iff_eq_zero, ae_iff]
  simp only [pos_iff_ne_zero]

/-- On the zero measure, the Ky Fan extended distance vanishes identically. -/
@[simp]
theorem kyFanEDist_zero_measure (f g : α → E) : kyFanEDist (0 : Measure α) f g = 0 := by simp

/-- Monotonicity of `MeasureTheory.kyFanEDist` with respect to the measure `μ ≤ ν`. -/
theorem kyFanEDist_mono_measure {μ ν : Measure α} (f g : α → E) (hμν : μ ≤ ν) :
    kyFanEDist μ f g ≤ kyFanEDist ν f g :=
  kyFanEDist_le_iff.mpr ((hμν _).trans (measure_edist_gt_le_kyFanEDist ν f g))

end EDist

/-! ### 2. Extended Pseudometric Laws, EMetric Nullity, and Chebyshev Bound -/

section PseudoEMetric

variable {α E : Type*} [MeasurableSpace α] [PseudoEMetricSpace E]

/-- Self-distance law $d_{\mathrm{KF}, \mu}(f, f) = 0$ when $E$ is an extended pseudometric
space. -/
@[simp]
theorem kyFanEDist_self (μ : Measure α) (f : α → E) : kyFanEDist μ f f = 0 := by
  rw [kyFanEDist_eq_zero_iff]
  exact Eventually.of_forall fun x ↦ edist_self (f x)

/-- Symmetry $d_{\mathrm{KF}, \mu}(f, g) = d_{\mathrm{KF}, \mu}(g, f)$ when $E$ is an extended
pseudometric space. -/
theorem kyFanEDist_comm (μ : Measure α) (f g : α → E) : kyFanEDist μ f g = kyFanEDist μ g f := by
  simp_rw [kyFanEDist, edist_comm]

/-- Triangle inequality $d_{\mathrm{KF}, \mu}(f, h) \le d_{\mathrm{KF}, \mu}(f, g) +
d_{\mathrm{KF}, \mu}(g, h)$ when $E$ is an extended pseudometric space, proved on arbitrary measure
spaces without finiteness or measurability assumptions. -/
theorem kyFanEDist_triangle (μ : Measure α) (f g h : α → E) :
    kyFanEDist μ f h ≤ kyFanEDist μ f g + kyFanEDist μ g h := by
  rw [kyFanEDist_le_iff]
  set a := kyFanEDist μ f g
  set b := kyFanEDist μ g h
  have hsub : {x | a + b < edist (f x) (h x)} ⊆
      {x | a < edist (f x) (g x)} ∪ {x | b < edist (g x) (h x)} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    by_contra! h_le
    exact hx.not_ge ((edist_triangle (f x) (g x) (h x)).trans (add_le_add h_le.1 h_le.2))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_edist_gt_le_kyFanEDist μ f g) (measure_edist_gt_le_kyFanEDist μ g h)))

end PseudoEMetric

section EMetric

variable {α E : Type*} [MeasurableSpace α] [EMetricSpace E]

/-- When $E$ is an extended metric space, the Ky Fan extended distance vanishes if and only if
$f = g$ $\mu$-almost everywhere. -/
theorem kyFanEDist_eq_zero_iff_ae_eq {μ : Measure α} {f g : α → E} :
    kyFanEDist μ f g = 0 ↔ f =ᵐ[μ] g := by
  simp_rw [kyFanEDist_eq_zero_iff, edist_eq_zero, EventuallyEq]

end EMetric

section Chebyshev

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]

/-- Quantitative Chebyshev–Markov bound controlling the Ky Fan extended distance by the $L^p$
extended seminorm: for $0 < p < \infty$, $d_{\mathrm{KF}, \mu}(f, g)^{p + 1} \le
\lVert f - g \rVert_{L^p(\mu)}^p$. -/
theorem kyFanEDist_rpow_add_one_le_eLpNorm_rpow {μ : Measure α} {f g : α → E} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) :
    kyFanEDist μ f g ^ (p.toReal + 1) ≤ eLpNorm (f - g) p μ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hp1_pos : 0 < p.toReal + 1 := by positivity
  rcases eq_or_ne (eLpNorm (f - g) p μ) ∞ with htop | hfin
  · rw [htop, ENNReal.top_rpow_of_pos hp_pos]
    exact le_top
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set B := eLpNorm (f - g) p μ ^ p.toReal + δ
    rcases eq_or_ne δ ∞ with rfl | hδ_fin
    · simp [B]
    have hB_pos : 0 < B := lt_of_lt_of_le hδ le_add_self
    have hB_fin : B ≠ ∞ := by finiteness
    set c := B ^ (p.toReal + 1)⁻¹
    have hc_pos : 0 < c := ENNReal.rpow_pos hB_pos hB_fin
    have hc_fin : c ≠ ∞ := by finiteness
    have hc_pow : c ^ (p.toReal + 1) = B := by
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp1_pos.ne', ENNReal.rpow_one]
    suffices kyFanEDist μ f g ≤ c by
      exact (ENNReal.rpow_le_rpow this hp1_pos.le).trans_eq hc_pow
    rw [kyFanEDist_le_iff]
    have hcp : c ^ p.toReal ≠ 0 := (ENNReal.rpow_pos hc_pos hc_fin).ne'
    have hcp_fin : c ^ p.toReal ≠ ∞ := by finiteness
    rw [← ENNReal.mul_le_mul_iff_right hcp hcp_fin]
    have hsub : {x | c < edist (f x) (g x)} ⊆ {x | c ≤ ‖(f - g) x‖ₑ} := fun x hx ↦ by
      simpa only [mem_ofPred_eq, Pi.sub_apply, ← eDist_eq_eNorm_sub] using hx.le
    calc c ^ p.toReal * μ {x | c < edist (f x) (g x)}
        ≤ c ^ p.toReal * μ {x | c ≤ ‖(f - g) x‖ₑ} := by gcongr
      _ ≤ eLpNorm (f - g) p μ ^ p.toReal := mul_meas_ge_le_pow_eLpNorm' μ hp₀ hp_top c
      _ ≤ B := le_self_add
      _ = c ^ p.toReal * c := by
          rw [← hc_pow, ENNReal.rpow_add _ _ hc_pos.ne' hc_fin, ENNReal.rpow_one]

/-- Explicit exponent-inverted form of the Chebyshev bound: for $0 < p < \infty$,
$d_{\mathrm{KF}, \mu}(f, g) \le (\lVert f - g \rVert_{L^p(\mu)}^p)^{1 / (p + 1)}$. -/
theorem kyFanEDist_le_eLpNorm_rpow_div_add_one {μ : Measure α} {f g : α → E} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) :
    kyFanEDist μ f g ≤ (eLpNorm (f - g) p μ ^ p.toReal) ^ (1 / (p.toReal + 1)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hp1_pos : 0 < p.toReal + 1 := by positivity
  have h1 : kyFanEDist μ f g = (kyFanEDist μ f g ^ (p.toReal + 1)) ^ (1 / (p.toReal + 1)) := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp1_pos.ne', ENNReal.rpow_one]
  exact h1 ▸ ENNReal.rpow_le_rpow
    (kyFanEDist_rpow_add_one_le_eLpNorm_rpow hp₀ hp_top) (by positivity)

end Chebyshev

/-! ### 3. Exact Metrization of Convergence in Measure -/

section Metrization

variable {α ι E : Type*} [MeasurableSpace α] [EDist E]

/-- Exact metrization of convergence in measure on an arbitrary measure space: a family
$(f_i)_{i \in \iota}$ converges to $g$ in $\mu$-measure along a filter $l$ if and only if
$d_{\mathrm{KF}, \mu}(f_i, g) \to 0$ along $l$. Neither finiteness of $\mu$ nor measurability of
$f_i, g$ is required. -/
theorem tendstoInMeasure_iff_tendsto_kyFanEDist {μ : Measure α} {f : ι → α → E}
    {l : Filter ι} {g : α → E} :
    TendstoInMeasure μ f l g ↔ Tendsto (fun i ↦ kyFanEDist μ (f i) g) l (𝓝 0) := by
  refine ⟨fun h ↦ ENNReal.tendsto_nhds_zero.mpr fun δ hδ ↦ ?_,
    fun h ↦ tendstoInMeasure_of_ne_top fun ε hε hε_top ↦
      ENNReal.tendsto_nhds_zero.mpr fun η hη ↦ ?_⟩
  · set ε := min (δ / 2) 1
    have hε_pos : 0 < ε :=
      lt_min (ENNReal.div_pos_iff.mpr ⟨hδ.ne', ENNReal.ofNat_ne_top⟩) zero_lt_one
    have hε_le_δ : ε ≤ δ := (min_le_left _ _).trans ENNReal.half_le_self
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp (h ε hε_pos)) ε hε_pos] with i hi
    have hsub : {x | ε < edist (f i x) (g x)} ⊆ {x | ε ≤ edist (f i x) (g x)} :=
      fun _ (hx : ε < _) ↦ le_of_lt hx
    exact (kyFanEDist_le_iff.mpr ((measure_mono hsub).trans hi)).trans hε_le_δ
  · set δ := min (ε / 2) η
    have hε2_pos : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', ENNReal.ofNat_ne_top⟩
    have hδ_pos : 0 < δ := lt_min hε2_pos hη
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (ENNReal.half_lt_self hε.ne' hε_top)
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp h) δ hδ_pos] with i hi
    have hsub : {x | ε ≤ edist (f i x) (g x)} ⊆ {x | δ < edist (f i x) (g x)} :=
      fun _ hx ↦ lt_of_lt_of_le hδ_lt_ε hx
    exact (measure_mono hsub).trans ((kyFanEDist_le_iff.mp hi).trans (min_le_right _ _))

end Metrization

/-! ### 4. Riesz–Fischer Sequential Completeness -/

section RieszFischer

private def cauchySubseqAux {α E : Type*} [MeasurableSpace α] [EDist E]
    {μ : Measure α} {f : ℕ → α → E}
    (hf : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, kyFanEDist μ (f m) (f n) < ε) (k : ℕ) : ℕ :=
  Classical.choose (hf ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) (ENNReal.pow_pos (by simp) _))

private def cauchySubseq {α E : Type*} [MeasurableSpace α] [EDist E]
    {μ : Measure α} {f : ℕ → α → E}
    (hf : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, kyFanEDist μ (f m) (f n) < ε) : ℕ → ℕ
  | 0 => cauchySubseqAux hf 0
  | k + 1 => max (cauchySubseqAux hf (k + 1)) (cauchySubseq hf k + 1)

private lemma cauchySubseq_strictMono {α E : Type*} [MeasurableSpace α] [EDist E]
    {μ : Measure α} {f : ℕ → α → E}
    (hf : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, kyFanEDist μ (f m) (f n) < ε) :
    StrictMono (cauchySubseq hf) :=
  strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (cauchySubseq hf k)) (le_max_right _ _)

private lemma cauchySubseq_spec {α E : Type*} [MeasurableSpace α] [EDist E]
    {μ : Measure α} {f : ℕ → α → E}
    (hf : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, kyFanEDist μ (f m) (f n) < ε)
    (k m n : ℕ) (hm : cauchySubseq hf k ≤ m) (hn : cauchySubseq hf k ≤ n) :
    kyFanEDist μ (f m) (f n) < (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  have hspec := Classical.choose_spec
    (hf ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) (ENNReal.pow_pos (by simp) _))
  cases k with
  | zero => exact hspec m hm n hn
  | succ _ => exact hspec m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)

variable {α E : Type*} [MeasurableSpace α] [PseudoEMetricSpace E] [CompleteSpace E]

/-- Riesz–Fischer sequential completeness for the Ky Fan extended distance on an arbitrary measure
space: every sequence $(f_n)_{n \in \mathbb{N}}$ of functions $\alpha \to E$ into a complete
extended pseudometric space $E$ that is Cauchy in $d_{\mathrm{KF}, \mu}$ converges in
$d_{\mathrm{KF}, \mu}$ (and hence in $\mu$-measure) to a limit function $g : \alpha \to E$, along
which a strictly increasing subsequence converges $\mu$-almost everywhere. -/
theorem exists_tendsto_kyFanEDist_of_cauchy {μ : Measure α} {f : ℕ → α → E}
    (hf : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, kyFanEDist μ (f m) (f n) < ε) :
    ∃ g : α → E, Tendsto (fun n ↦ kyFanEDist μ (f n) g) atTop (𝓝 0) ∧
      TendstoInMeasure μ f atTop g ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x)) := by
  classical
  let ns := cauchySubseq hf
  have hns_mono : StrictMono ns := cauchySubseq_strictMono hf
  let B : ℕ → Set α := fun k ↦ {x | (2 : ℝ≥0∞)⁻¹ ^ k < edist (f (ns k) x) (f (ns (k + 1)) x)}
  have hμB : ∀ k, μ (B k) ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
    intro k
    have hk_le : kyFanEDist μ (f (ns k)) (f (ns (k + 1))) ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
      (cauchySubseq_spec hf k (ns k) (ns (k + 1)) le_rfl (hns_mono (Nat.lt_succ_self k)).le).le
    have h_lt : (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ (2 : ℝ≥0∞)⁻¹ ^ k :=
      pow_le_pow_right_of_le_one (by norm_num) (Nat.le_succ k)
    have hsub : B k ⊆ {x | (2 : ℝ≥0∞)⁻¹ ^ (k + 1) < edist (f (ns k) x) (f (ns (k + 1)) x)} :=
      fun _ hx ↦ h_lt.trans_lt hx
    exact (measure_mono hsub).trans (kyFanEDist_le_iff.mp hk_le)
  have h_tsum_B : ∑' k, μ (B k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hμB)
    simp only [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ENNReal.one_sub_inv_two, inv_inv]
    finiteness
  set s := atTop.limsup B with hs_def
  have hμs : μ s = 0 := measure_limsup_atTop_eq_zero h_tsum_B
  have h_conv : ∀ x ∉ s, ∃ y : E, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 y) := by
    intro x hx
    rw [hs_def, limsup_eq_iInf_iSup_of_nat] at hx
    simp only [iSup_eq_iUnion, iInf_eq_iInter, mem_iInter, mem_iUnion, not_forall,
      not_exists] at hx
    obtain ⟨K, hK⟩ := hx
    have h_cauchy_shift : CauchySeq (fun j ↦ f (ns (j + K)) x) := by
      refine cauchySeq_of_edist_le_of_tsum_ne_top (fun j ↦ (2 : ℝ≥0∞)⁻¹ ^ (j + K)) (fun j ↦ ?_) ?_
      · have hnotB : x ∉ B (j + K) := hK (j + K) (Nat.le_add_left K j)
        simpa only [B, mem_ofPred_eq, not_lt, Nat.succ_add] using hnotB
      · simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
          ENNReal.one_sub_inv_two, inv_inv]
        finiteness
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h_cauchy_shift
    exact ⟨y, (tendsto_add_atTop_iff_nat K).mp hy⟩
  let g : α → E := fun x ↦ if hx : x ∉ s then Classical.choose (h_conv x hx) else f 0 x
  have hg_lim : ∀ x ∉ s, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x)) := by
    intro x hx
    have hgx : g x = Classical.choose (h_conv x hx) := dite_eq_left_of_eq_true (eq_true hx)
    exact hgx ▸ Classical.choose_spec (h_conv x hx)
  have hg_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x)) := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ not_not.mp fun hxs ↦ hx (hg_lim x hxs)) hμs
  have h_subseq_kf : ∀ k : ℕ, kyFanEDist μ (f (ns k)) g ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    rw [kyFanEDist_le_iff]
    let U : Set α := s ∪ ⋃ j ≥ k, B j
    have hsub : {x | 2 * (2 : ℝ≥0∞)⁻¹ ^ k < edist (f (ns k) x) (g x)} ⊆ U := by
      intro x hx
      by_contra hxU
      have hxs : x ∉ s := fun h ↦ hxU (subset_union_left h)
      have hxB : ∀ j ≥ k, x ∉ B j :=
        fun j hj h ↦ hxU (subset_union_right (mem_iUnion₂.mpr ⟨j, hj, h⟩))
      have h_step : ∀ m : ℕ,
          edist (f (ns (m + k)) x) (f (ns (m + 1 + k)) x) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + k) := by
        intro m
        have hnb := hxB (m + k) (Nat.le_add_left k m)
        simpa only [B, mem_ofPred_eq, not_lt, show m + k + 1 = m + 1 + k by lia] using hnb
      have h_lim_shift : Tendsto (fun m ↦ f (ns (m + k)) x) atTop (𝓝 (g x)) :=
        (tendsto_add_atTop_iff_nat k).mpr (hg_lim x hxs)
      have h_bound := edist_le_tsum_of_edist_le_of_tendsto
        (fun m ↦ (2 : ℝ≥0∞)⁻¹ ^ (m + k)) h_step h_lim_shift 0
      simp only [zero_add, pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
        ENNReal.one_sub_inv_two, inv_inv] at h_bound
      have hx' : 2 * (2 : ℝ≥0∞)⁻¹ ^ k < edist (f (ns k) x) (g x) := hx
      exact hx'.not_ge h_bound
    calc μ {x | 2 * (2 : ℝ≥0∞)⁻¹ ^ k < edist (f (ns k) x) (g x)}
        ≤ μ U := measure_mono hsub
      _ ≤ μ s + μ (⋃ j ≥ k, B j) := measure_union_le _ _
      _ = μ (⋃ m : ℕ, B (m + k)) := by
          rw [hμs, zero_add]
          congr 1
          ext x
          simp only [mem_iUnion, exists_prop]
          exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨j - k, by rwa [Nat.sub_add_cancel hj]⟩,
            fun ⟨m, hxm⟩ ↦ ⟨m + k, Nat.le_add_left k m, hxm⟩⟩
      _ ≤ ∑' m : ℕ, μ (B (m + k)) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + k + 1) := tsum_le_tsum fun m ↦ hμB (m + k)
      _ = (2 : ℝ≥0∞)⁻¹ ^ k := by
          simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
            ENNReal.one_sub_inv_two, inv_inv, pow_one]
          rw [mul_right_comm, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ k := le_mul_of_one_le_left zero_le (by norm_num)
  have h_tendsto_full : Tendsto (fun n ↦ kyFanEDist μ (f n) g) atTop (𝓝 0) := by
    refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', ENNReal.ofNat_ne_top⟩
    obtain ⟨N, hN⟩ := hf (ε / 2) hε2
    obtain ⟨k₀, hk₀⟩ := ENNReal.exists_inv_two_pow_lt hε2.ne'
    let K := max N (k₀ + 1)
    have hnsK_ge_N : N ≤ ns K := (le_max_left N (k₀ + 1)).trans (hns_mono.id_le K)
    refine ⟨ns K, fun n hn ↦ ?_⟩
    have h1 : kyFanEDist μ (f n) (f (ns K)) ≤ ε / 2 :=
      (hN n (hnsK_ge_N.trans hn) (ns K) hnsK_ge_N).le
    have h2 : kyFanEDist μ (f (ns K)) g ≤ ε / 2 := by
      refine (h_subseq_kf K).trans ?_
      have hK_ge : k₀ + 1 ≤ K := le_max_right N (k₀ + 1)
      have hpow : (2 : ℝ≥0∞)⁻¹ ^ K ≤ (2 : ℝ≥0∞)⁻¹ ^ (k₀ + 1) :=
        pow_le_pow_right_of_le_one (by norm_num) hK_ge
      calc 2 * (2 : ℝ≥0∞)⁻¹ ^ K
          ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ (k₀ + 1) := by gcongr
        _ = (2 : ℝ≥0∞)⁻¹ ^ k₀ := by
            rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
        _ ≤ ε / 2 := hk₀.le
    calc kyFanEDist μ (f n) g
        ≤ kyFanEDist μ (f n) (f (ns K)) + kyFanEDist μ (f (ns K)) g :=
          kyFanEDist_triangle μ (f n) (f (ns K)) g
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := ENNReal.add_halves ε
  exact ⟨g, h_tendsto_full, tendstoInMeasure_iff_tendsto_kyFanEDist.mpr h_tendsto_full,
    ns, hns_mono, hg_ae⟩

/-- Measurability-preserving Riesz–Fischer sequential completeness: if every $f_n$ is
$\mu$-almost everywhere strongly measurable and $(f_n)$ is Cauchy in $d_{\mathrm{KF}, \mu}$, then
there exists a $\mu$-almost everywhere strongly measurable limit $g : \alpha \to E$ to which
$(f_n)$ converges in $d_{\mathrm{KF}, \mu}$ (and in $\mu$-measure) with an almost-everywhere
convergent subsequence. -/
theorem exists_aestronglyMeasurable_tendsto_kyFanEDist_of_cauchy {μ : Measure α}
    {f : ℕ → α → E} (hmeas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hf : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, kyFanEDist μ (f m) (f n) < ε) :
    ∃ g : α → E, AEStronglyMeasurable g μ ∧
      Tendsto (fun n ↦ kyFanEDist μ (f n) g) atTop (𝓝 0) ∧
      TendstoInMeasure μ f atTop g ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x)) := by
  obtain ⟨g, h_kf, h_inm, ns, hns, h_ae⟩ := exists_tendsto_kyFanEDist_of_cauchy hf
  have hg_meas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hmeas (ns k)) h_ae
  exact ⟨g, hg_meas, h_kf, h_inm, ns, hns, h_ae⟩

end RieszFischer

/-! ### 5. Quotient Metric Space `KyFanInMeasure` for Finite Measures -/

/-- The space $L^0(\mu; E)$ of $\mu$-almost-everywhere equivalence classes of $\mu$-almost
everywhere strongly measurable functions $\alpha \to E$ (`α →ₘ[μ] E`), equipped with the real-valued
Ky Fan pseudometric (or metric) $d_{\mathrm{KF}, \mu}^{\mathbb{R}}([f]_\mu, [g]_\mu) =
(d_{\mathrm{KF}, \mu}(f, g)).\mathrm{toReal}$ when $\mu$ is a finite measure. -/
structure KyFanInMeasure (α E : Type*) [MeasurableSpace α] (μ : Measure α)
    [PseudoMetricSpace E] where
  /-- Construct an element of `KyFanInMeasure α E μ` from an `AEEqFun` equivalence class. -/
  ofAEEqFun ::
  /-- The underlying `AEEqFun` equivalence class in `α →ₘ[μ] E`. -/
  toAEEqFun : α →ₘ[μ] E

namespace KyFanInMeasure

/-- Extensionality for `KyFanInMeasure α E μ`: two classes are equal if their underlying `AEEqFun`
representatives are equal. -/
@[ext (iff := false)]
theorem ext {α E : Type*} {inst : MeasurableSpace α} {μ : Measure α} {inst₁ : PseudoMetricSpace E}
    {x y : KyFanInMeasure α E μ} (h : x.toAEEqFun = y.toAEEqFun) : x = y := by
  cases x; cases y; congr

/-- Equality in `KyFanInMeasure α E μ` is equivalent to equality of the underlying `AEEqFun`
classes. -/
theorem ext_iff {α E : Type*} {inst : MeasurableSpace α} {μ : Measure α}
    {inst₁ : PseudoMetricSpace E} {x y : KyFanInMeasure α E μ} :
    x = y ↔ x.toAEEqFun = y.toAEEqFun :=
  ⟨congr_arg toAEEqFun, ext⟩

section Basic

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [PseudoMetricSpace E]

/-- Canonical bijection between `KyFanInMeasure α E μ` and `α →ₘ[μ] E`. -/
def equivAEEqFun : KyFanInMeasure α E μ ≃ (α →ₘ[μ] E) where
  toFun := toAEEqFun
  invFun := ofAEEqFun
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `KyFanInMeasure.equivAEEqFun` returns the underlying `AEEqFun` class. -/
@[simp, grind =]
theorem equivAEEqFun_apply (u : KyFanInMeasure α E μ) : equivAEEqFun u = u.toAEEqFun := rfl

/-- Applying the inverse of `KyFanInMeasure.equivAEEqFun` wraps an `AEEqFun` via `ofAEEqFun`. -/
@[simp, grind =]
theorem equivAEEqFun_symm_apply (f : α →ₘ[μ] E) : equivAEEqFun.symm f = ofAEEqFun f := rfl

/-- Extracting the underlying `AEEqFun` of `ofAEEqFun f` recovers `f`. -/
@[simp]
theorem toAEEqFun_ofAEEqFun (f : α →ₘ[μ] E) : (ofAEEqFun f).toAEEqFun = f := rfl

/-- Wrapping `u.toAEEqFun` with `ofAEEqFun` recovers `u`. -/
@[simp]
theorem ofAEEqFun_toAEEqFun (u : KyFanInMeasure α E μ) : ofAEEqFun u.toAEEqFun = u := rfl

/-- Coercion of an element of `KyFanInMeasure α E μ` to its canonical strongly measurable function
representative via `AEEqFun`. -/
instance instCoeFun : CoeFun (KyFanInMeasure α E μ) fun _ ↦ α → E := ⟨fun u ↦ u.toAEEqFun⟩

/-- Coercing `ofAEEqFun f` to a function agrees definitionally with coercing `f`. -/
@[simp]
theorem coeFn_ofAEEqFun (f : α →ₘ[μ] E) : ⇑(ofAEEqFun f) = ⇑f := rfl

/-- Construct an element of `KyFanInMeasure α E μ` directly from a function `f : α → E` and a proof
that `f` is `μ`-almost everywhere strongly measurable. -/
def mk (f : α → E) (hf : AEStronglyMeasurable f μ) : KyFanInMeasure α E μ :=
  ofAEEqFun (AEEqFun.mk f hf)

/-- Definitional unfolding of `KyFanInMeasure.mk`. -/
theorem mk_def (f : α → E) (hf : AEStronglyMeasurable f μ) :
    mk f hf = ofAEEqFun (AEEqFun.mk f hf) := rfl

/-- The underlying `AEEqFun` class of `KyFanInMeasure.mk f hf` is `AEEqFun.mk f hf`. -/
@[simp, grind =]
theorem toAEEqFun_mk (f : α → E) (hf : AEStronglyMeasurable f μ) :
    (mk f hf).toAEEqFun = AEEqFun.mk f hf := rfl

/-- Two classes `KyFanInMeasure.mk f hf` and `KyFanInMeasure.mk g hg` are equal iff `f =ᵐ[μ] g`. -/
@[simp, grind =]
theorem mk_eq_mk {f g : α → E} {hf : AEStronglyMeasurable f μ} {hg : AEStronglyMeasurable g μ} :
    mk f hf = mk g hg ↔ f =ᵐ[μ] g := by
  rw [KyFanInMeasure.ext_iff, toAEEqFun_mk, toAEEqFun_mk, AEEqFun.mk_eq_mk]

/-- The coerced representative of `KyFanInMeasure.mk f hf` agrees `μ`-almost everywhere with `f`. -/
theorem coeFn_mk (f : α → E) (hf : AEStronglyMeasurable f μ) : (mk f hf : α → E) =ᵐ[μ] f :=
  AEEqFun.coeFn_mk f hf

/-- Every element of `KyFanInMeasure α E μ` is `μ`-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable (u : KyFanInMeasure α E μ) : AEStronglyMeasurable u μ :=
  u.toAEEqFun.aestronglyMeasurable

/-- Inhabited instance on `KyFanInMeasure α E μ` inherited from `E`. -/
instance instInhabited [Inhabited E] : Inhabited (KyFanInMeasure α E μ) := ⟨ofAEEqFun default⟩

/-- Zero element on `KyFanInMeasure α E μ` when `E` has a zero. -/
instance instZero [Zero E] : Zero (KyFanInMeasure α E μ) := ⟨ofAEEqFun 0⟩

/-- The underlying `AEEqFun` class of `0 : KyFanInMeasure α E μ` is `0`. -/
@[simp, grind =]
theorem toAEEqFun_zero [Zero E] : (0 : KyFanInMeasure α E μ).toAEEqFun = 0 := rfl

/-- The coerced representative of `0 : KyFanInMeasure α E μ` vanishes `μ`-almost everywhere. -/
theorem coeFn_zero [Zero E] : ((0 : KyFanInMeasure α E μ) : α → E) =ᵐ[μ] 0 := AEEqFun.coeFn_zero

/-- Nontriviality of `KyFanInMeasure α E μ` whenever `μ ≠ 0` and `E` is nontrivial: distinct
constant functions represent distinct $\mu$-almost-everywhere classes. -/
instance instNontrivial [NeZero μ] [Nontrivial E] : Nontrivial (KyFanInMeasure α E μ) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  refine ⟨mk (fun _ ↦ x) aestronglyMeasurable_const,
    mk (fun _ ↦ y) aestronglyMeasurable_const, ?_⟩
  rw [ne_eq, mk_eq_mk, EventuallyEq, eventually_const]
  exact hxy

end Basic

section FiniteMeasure

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- On a finite measure space $(\alpha, \mu)$ with pseudometric target $E$, `KyFanInMeasure α E μ`
is a `PseudoMetricSpace` under
$d([f]_\mu, [g]_\mu) = (d_{\mathrm{KF}, \mu}(f, g)).\mathrm{toReal}$. -/
instance instPseudoMetricSpace [PseudoMetricSpace E] :
    PseudoMetricSpace (KyFanInMeasure α E μ) where
  dist u v := (kyFanEDist μ u v).toReal
  dist_self u := by simp [kyFanEDist_self]
  dist_comm u v := by simp [kyFanEDist_comm]
  dist_triangle u v w :=
    (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨kyFanEDist_ne_top μ u v, kyFanEDist_ne_top μ v w⟩)
      (kyFanEDist_triangle μ u v w)).trans_eq
      (ENNReal.toReal_add (kyFanEDist_ne_top μ u v) (kyFanEDist_ne_top μ v w))

/-- Formula for the real-valued Ky Fan distance `dist` on `KyFanInMeasure α E μ`. -/
@[grind =]
theorem dist_eq [PseudoMetricSpace E] (u v : KyFanInMeasure α E μ) :
    dist u v = (kyFanEDist μ u v).toReal := rfl

/-- The Ky Fan distance between equivalence classes `mk f hf` and `mk g hg` equals
`(kyFanEDist μ f g).toReal`. -/
@[simp, grind =]
theorem dist_mk_mk [PseudoMetricSpace E] {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    dist (mk f hf) (mk g hg) = (kyFanEDist μ f g).toReal := by
  rw [dist_eq, kyFanEDist_congr_ae (coeFn_mk f hf) (coeFn_mk g hg)]

/-- On a finite measure space, `ENNReal.ofReal (dist u v)` recovers `kyFanEDist μ u v` without
truncation loss. -/
theorem ofReal_dist [PseudoMetricSpace E] (u v : KyFanInMeasure α E μ) :
    ENNReal.ofReal (dist u v) = kyFanEDist μ u v :=
  ENNReal.ofReal_toReal (kyFanEDist_ne_top μ u v)

/-- The extended distance `edist u v` on `KyFanInMeasure α E μ` equals `kyFanEDist μ u v`. -/
@[simp, grind =]
theorem edist_eq [PseudoMetricSpace E] (u v : KyFanInMeasure α E μ) :
    edist u v = kyFanEDist μ u v := by rw [edist_dist, ofReal_dist]

/-- On a finite measure space $(\alpha, \mu)$, the real-valued Ky Fan distance lies in
$[0, \mu(\alpha)]$, bounded above by `μ.real univ`. -/
theorem dist_le_measureReal_univ [PseudoMetricSpace E] (u v : KyFanInMeasure α E μ) :
    dist u v ≤ μ.real univ := by
  rw [dist_eq, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μ univ) (kyFanEDist_le_measure_univ μ u v)

/-- On a finite measure space $(\alpha, \mu)$ with metric target $E$, `KyFanInMeasure α E μ` is a
genuine `MetricSpace` whose zero-distance relation identifies $\mu$-almost-everywhere equal
strongly measurable functions. -/
instance instMetricSpace [MetricSpace E] : MetricSpace (KyFanInMeasure α E μ) where
  eq_of_dist_eq_zero {u v} h := by
    ext1
    apply AEEqFun.ext
    rw [← kyFanEDist_eq_zero_iff_ae_eq]
    exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (kyFanEDist_ne_top μ u v)

/-- Metric convergence in `KyFanInMeasure α E μ` along any filter $l$ coincides with
`MeasureTheory.TendstoInMeasure` of the underlying function representatives. -/
theorem tendsto_kyFanInMeasure_iff_tendstoInMeasure {ι : Type*} [PseudoMetricSpace E]
    {u : ι → KyFanInMeasure α E μ} {l : Filter ι} {v : KyFanInMeasure α E μ} :
    Tendsto u l (𝓝 v) ↔ TendstoInMeasure μ (fun i ↦ (u i : α → E)) l v := by
  rw [tendsto_iff_dist_tendsto_zero, tendstoInMeasure_iff_tendsto_kyFanEDist]
  simp_rw [dist_eq]
  rw [← ENNReal.toReal_zero, ENNReal.tendsto_toReal_iff (fun i ↦ kyFanEDist_ne_top μ (u i) v)
    ENNReal.zero_ne_top]

/-- Completeness of the Ky Fan quotient metric space `KyFanInMeasure α E μ` whenever $\mu$ is a
finite measure and $E$ is a complete pseudometric space. -/
instance instCompleteSpace [PseudoMetricSpace E] [CompleteSpace E] :
    CompleteSpace (KyFanInMeasure α E μ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hcauchy_kf : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ N, ∀ m ≥ N, ∀ n ≥ N, kyFanEDist μ (u m) (u n) < ε := by
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact ⟨0, fun m _ n _ ↦ kyFanEDist_lt_top μ (u m) (u n)⟩
    · obtain ⟨N, hN⟩ := hu ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [← ofReal_dist, ← ENNReal.ofReal_toReal hε_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hε_top)).mpr (hN m hm n hn)
  obtain ⟨g, hg_meas, _, hg_inm, -⟩ :=
    exists_aestronglyMeasurable_tendsto_kyFanEDist_of_cauchy
      (fun n ↦ (u n).aestronglyMeasurable) hcauchy_kf
  exact ⟨mk g hg_meas, tendsto_kyFanInMeasure_iff_tendstoInMeasure.mpr
    (hg_inm.congr_right (coeFn_mk g hg_meas).symm)⟩

end FiniteMeasure

end KyFanInMeasure

/-! ### 6. Separation Witnesses on $(\mathbb{R}, dx)$ and $([0, 1], dx)$ -/

section SeparationWitnesses

/-- The bounded escaping-tail sequence $f_n = \mathbf{1}_{[n, \infty)}$ on $\mathbb{R}$, which
converges pointwise everywhere to $0$ while staying at constant Ky Fan extended distance $1$ from
$0$ with respect to Lebesgue measure. -/
def escapingTailSeq (n : ℕ) : ℝ → ℝ := (Ici (n : ℝ)).indicator fun _ ↦ (1 : ℝ)

/-- Definitional unfolding of `MeasureTheory.escapingTailSeq`. -/
theorem escapingTailSeq_def (n : ℕ) :
    escapingTailSeq n = (Ici (n : ℝ)).indicator fun _ ↦ (1 : ℝ) := rfl

/-- Pointwise convergence everywhere on $\mathbb{R}$ of the escaping indicator tail
$f_n = \mathbf{1}_{[n, \infty)}$ to $0$. -/
theorem tendsto_escapingTailSeq_pointwise (x : ℝ) :
    Tendsto (fun n ↦ escapingTailSeq n x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
    indicator_of_notMem (notMem_Ici.mpr (hN.trans_le (Nat.cast_le.mpr hn))) _

/-- On $(\mathbb{R}, dx)$, the indicator $f_n = \mathbf{1}_{[n, \infty)}$ has exact Ky Fan extended
distance $d_{\mathrm{KF}, dx}(f_n, 0) = 1$ for every $n \in \mathbb{N}$. -/
theorem kyFanEDist_escapingTailSeq_zero (n : ℕ) :
    kyFanEDist volume (escapingTailSeq n) 0 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [kyFanEDist_le_iff]
    have hempty : {x : ℝ | (1 : ℝ≥0∞) < edist (escapingTailSeq n x) ((0 : ℝ → ℝ) x)} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, escapingTailSeq,
        Pi.zero_apply]
      by_cases hx : x ∈ Ici (n : ℝ) <;> simp [hx]
    rw [hempty, measure_empty]; exact zero_le
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hc_lt : c < kyFanEDist volume (escapingTailSeq n) 0 := by
      rw [lt_kyFanEDist_iff]
      have hsub : Ici (n : ℝ) ⊆ {x : ℝ | c < edist (escapingTailSeq n x) ((0 : ℝ → ℝ) x)} := by
        intro x hx
        simpa only [mem_ofPred_eq, escapingTailSeq, indicator_of_mem hx, Pi.zero_apply,
          edist_dist, dist_zero_right, Real.norm_eq_abs, abs_one, ENNReal.ofReal_one] using hc
      have hvol : volume {x : ℝ | c < edist (escapingTailSeq n x) ((0 : ℝ → ℝ) x)} = ∞ :=
        top_unique (Real.volume_Ici (a := (n : ℝ)) ▸ measure_mono hsub)
      exact hvol ▸ hc.trans_le le_top
    exact hc_lt.le

/-- Although $f_n = \mathbf{1}_{[n, \infty)} \to 0$ everywhere on $\mathbb{R}$, it fails to
converge to $0$ in Lebesgue measure, witnessing the necessity of `[IsFiniteMeasure μ]` in
`MeasureTheory.tendstoInMeasure_of_tendsto_ae`. -/
theorem not_tendstoInMeasure_escapingTailSeq :
    ¬ TendstoInMeasure volume escapingTailSeq atTop 0 := by
  simp [tendstoInMeasure_iff_tendsto_kyFanEDist, kyFanEDist_escapingTailSeq_zero]

/-- The unbounded escaping-tail sequence $g_n(x) = x \, \mathbf{1}_{[n, \infty)}(x)$ on
$\mathbb{R}$, which converges pointwise everywhere to $0$ while having infinite Ky Fan extended
distance $d_{\mathrm{KF}, dx}(g_n, 0) = \infty$ for every $n \in \mathbb{N}$. -/
def escapingIdTailSeq (n : ℕ) : ℝ → ℝ := (Ici (n : ℝ)).indicator id

/-- Definitional unfolding of `MeasureTheory.escapingIdTailSeq`. -/
theorem escapingIdTailSeq_def (n : ℕ) : escapingIdTailSeq n = (Ici (n : ℝ)).indicator id := rfl

/-- Pointwise convergence everywhere on $\mathbb{R}$ of $g_n(x) = x \, \mathbf{1}_{[n, \infty)}(x)$
to $0$. -/
theorem tendsto_escapingIdTailSeq_pointwise (x : ℝ) :
    Tendsto (fun n ↦ escapingIdTailSeq n x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
    indicator_of_notMem (notMem_Ici.mpr (hN.trans_le (Nat.cast_le.mpr hn))) _

/-- On $(\mathbb{R}, dx)$, $g_n(x) = x \, \mathbf{1}_{[n, \infty)}(x)$ satisfies
$d_{\mathrm{KF}, dx}(g_n, 0) = \infty$ for every $n \in \mathbb{N}$, witnessing that
`MeasureTheory.kyFanEDist` genuinely attains the value $\infty$ on infinite-measure spaces. -/
theorem kyFanEDist_escapingIdTailSeq_zero (n : ℕ) :
    kyFanEDist volume (escapingIdTailSeq n) 0 = ∞ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc_lt : c < kyFanEDist volume (escapingIdTailSeq n) 0 := by
    rw [lt_kyFanEDist_iff]
    let M : ℝ := max (n : ℝ) (c.toReal + 1)
    have hsub : Ici M ⊆ {x : ℝ | c < edist (escapingIdTailSeq n x) ((0 : ℝ → ℝ) x)} := by
      intro x hx
      have hxn : x ∈ Ici (n : ℝ) := (le_max_left _ _).trans hx
      have hxc : c.toReal < x :=
        (lt_add_one c.toReal).trans_le ((le_max_right _ _).trans hx)
      have hx_nonneg : 0 ≤ x := (Nat.cast_nonneg n).trans hxn
      simp only [mem_ofPred_eq, escapingIdTailSeq, indicator_of_mem hxn, id_eq, Pi.zero_apply,
        edist_dist, dist_zero_right, Real.norm_of_nonneg hx_nonneg]
      exact (ENNReal.ofReal_toReal hc.ne).symm ▸
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hxc)).mpr hxc
    have hvol : volume {x : ℝ | c < edist (escapingIdTailSeq n x) ((0 : ℝ → ℝ) x)} = ∞ :=
      top_unique (Real.volume_Ici (a := M) ▸ measure_mono hsub)
    exact hvol ▸ hc
  exact hc_lt.le

/-- Non-convergence in Lebesgue measure of $g_n(x) = x \, \mathbf{1}_{[n, \infty)}(x)$. -/
theorem not_tendstoInMeasure_escapingIdTailSeq :
    ¬ TendstoInMeasure volume escapingIdTailSeq atTop 0 := by
  simp [tendstoInMeasure_iff_tendsto_kyFanEDist, kyFanEDist_escapingIdTailSeq_zero]

/-- The $n$-th dyadic typewriter subinterval $[j / 2^k, (j + 1) / 2^k] \subseteq [0, 1]$, where
$n + 1 = 2^k + j$ with $k = \lfloor \log_2(n + 1) \rfloor$ and $0 \le j < 2^k$. -/
def typewriterInterval (n : ℕ) : Set ℝ :=
  let k := Nat.log 2 (n + 1)
  let j := n + 1 - 2 ^ k
  Icc ((j : ℝ) / 2 ^ k) (((j : ℝ) + 1) / 2 ^ k)

/-- Definitional unfolding of `MeasureTheory.typewriterInterval`. -/
theorem typewriterInterval_def (n : ℕ) :
    typewriterInterval n =
      Icc (((n + 1 - 2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) / 2 ^ Nat.log 2 (n + 1))
        ((((n + 1 - 2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) + 1) / 2 ^ Nat.log 2 (n + 1)) :=
  rfl

/-- Every dyadic typewriter subinterval `typewriterInterval n` is contained in `[0, 1]`. -/
theorem typewriterInterval_subset_Icc (n : ℕ) :
    typewriterInterval n ⊆ Icc (0 : ℝ) 1 := by
  dsimp only [typewriterInterval]
  set k := Nat.log 2 (n + 1)
  set j := n + 1 - 2 ^ k
  have hpow_le : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hlt_pow : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 1)
  have hj_succ_le : j + 1 ≤ 2 ^ k := by rw [pow_succ, mul_two] at hlt_pow; lia
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  exact Icc_subset_Icc (by positivity) ((div_le_one h2k_pos).mpr (by exact_mod_cast hj_succ_le))

/-- The dyadic typewriter sequence on $\mathbb{R}$, given by the indicator function of
`MeasureTheory.typewriterInterval n`. -/
def typewriterSeq (n : ℕ) : ℝ → ℝ := (typewriterInterval n).indicator fun _ ↦ (1 : ℝ)

/-- Definitional unfolding of `MeasureTheory.typewriterSeq`. -/
theorem typewriterSeq_def (n : ℕ) :
    typewriterSeq n = (typewriterInterval n).indicator fun _ ↦ (1 : ℝ) := rfl

/-- Quantitative Ky Fan decay bound $2^{-\lfloor \log_2(n + 1) \rfloor}$ for
`MeasureTheory.typewriterSeq` on $([0, 1], dx)$. -/
theorem kyFanEDist_typewriterSeq_le (n : ℕ) :
    kyFanEDist (volume.restrict (Icc (0 : ℝ) 1)) (typewriterSeq n) 0 ≤
      (2 : ℝ≥0∞)⁻¹ ^ Nat.log 2 (n + 1) := by
  rw [kyFanEDist_le_iff]
  set k := Nat.log 2 (n + 1)
  set j := n + 1 - 2 ^ k
  have hsub : {x : ℝ | (2 : ℝ≥0∞)⁻¹ ^ k < edist (typewriterSeq n x) ((0 : ℝ → ℝ) x)} ⊆
      typewriterInterval n := by
    intro x hx
    by_contra hxn
    have h0 : edist (typewriterSeq n x) ((0 : ℝ → ℝ) x) = 0 := by
      simp [typewriterSeq, indicator_of_notMem hxn]
    have hx' : (2 : ℝ≥0∞)⁻¹ ^ k < edist (typewriterSeq n x) ((0 : ℝ → ℝ) x) := hx
    rw [h0] at hx'
    exact not_lt_zero hx'
  calc (volume.restrict (Icc (0 : ℝ) 1))
          {x : ℝ | (2 : ℝ≥0∞)⁻¹ ^ k < edist (typewriterSeq n x) ((0 : ℝ → ℝ) x)}
      ≤ (volume.restrict (Icc (0 : ℝ) 1)) (typewriterInterval n) := measure_mono hsub
    _ ≤ volume (typewriterInterval n) := Measure.restrict_apply_le _ _
    _ = (2 : ℝ≥0∞)⁻¹ ^ k := by
        dsimp only [typewriterInterval]
        rw [Real.volume_Icc]
        have hdiff : ((j : ℝ) + 1) / 2 ^ k - (j : ℝ) / 2 ^ k = (2⁻¹ : ℝ) ^ k := by
          rw [add_div, add_sub_cancel_left, one_div, inv_pow]
        rw [hdiff, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]

/-- On $([0, 1], dx)$, the dyadic typewriter sequence converges to $0$ in the Ky Fan extended
distance. -/
theorem tendsto_kyFanEDist_typewriterSeq :
    Tendsto (fun n ↦ kyFanEDist (volume.restrict (Icc (0 : ℝ) 1)) (typewriterSeq n) 0)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ zero_le) kyFanEDist_typewriterSeq_le
  have h_pow : Tendsto (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have h_log : Tendsto (fun n : ℕ ↦ Nat.log 2 (n + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun K ↦ ⟨2 ^ K, fun n hn ↦ Nat.le_log_of_pow_le one_lt_two (hn.trans (Nat.le_succ n))⟩
  exact h_pow.comp h_log

/-- Consequently, the dyadic typewriter sequence converges to $0$ in measure on $([0, 1], dx)$. -/
theorem tendstoInMeasure_typewriterSeq :
    TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) typewriterSeq atTop 0 :=
  tendstoInMeasure_iff_tendsto_kyFanEDist.mpr tendsto_kyFanEDist_typewriterSeq

private lemma typewriterInterval_index_eq {k j : ℕ} (hj : j < 2 ^ k) :
    typewriterInterval (2 ^ k + j - 1) = Icc ((j : ℝ) / 2 ^ k) (((j : ℝ) + 1) / 2 ^ k) := by
  have hm_succ : 2 ^ k + j - 1 + 1 = 2 ^ k + j := by
    have := Nat.one_le_two_pow (n := k); lia
  have hlog : Nat.log 2 (2 ^ k + j - 1 + 1) = k := by
    rw [hm_succ, Nat.log_eq_iff (Or.inr ⟨one_lt_two, by positivity⟩)]
    exact ⟨Nat.le_add_right _ _, by rw [pow_succ, mul_two]; exact Nat.add_lt_add_left hj (2 ^ k)⟩
  dsimp only [typewriterInterval]
  rw [hlog, hm_succ, Nat.add_sub_cancel_left]

/-- At every point $x \in [0, 1]$, the dyadic typewriter sequence diverges (admitting no limit
$y \in \mathbb{R}$, since it visits both $1$ and $0$ infinitely often), witnessing that convergence
in measure on a finite measure space does not imply pointwise convergence anywhere. -/
theorem not_exists_tendsto_typewriterSeq_pointwise {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ¬ ∃ y : ℝ, Tendsto (fun n ↦ typewriterSeq n x) atTop (𝓝 y) := by
  rintro ⟨y, h_lim⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_lim (1 / 2) (by norm_num)
  let k := N + 2
  have hk_pow : N + 1 < 2 ^ k := (Nat.lt_succ_self (N + 1)).trans Nat.lt_two_pow_self
  have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_right zero_lt_two (show 2 ≤ k by lia)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let j₁ := min ⌊x * (2 : ℝ) ^ k⌋₊ (2 ^ k - 1)
  have hj₁_lt : j₁ < 2 ^ k :=
    (min_le_right _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos k) zero_lt_one)
  let m₁ := 2 ^ k + j₁ - 1
  have hm₁_ge_N : N ≤ m₁ := by lia
  have hx_mem : x ∈ typewriterInterval m₁ := by
    rw [typewriterInterval_index_eq hj₁_lt]
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ h2k_pos]
      have hj_le_floor : j₁ ≤ ⌊x * (2 : ℝ) ^ k⌋₊ := min_le_left _ _
      exact (Nat.cast_le.mpr hj_le_floor).trans (Nat.floor_le (mul_nonneg hx.1 h2k_pos.le))
    · rw [le_div_iff₀ h2k_pos]
      rcases lt_or_ge ⌊x * (2 : ℝ) ^ k⌋₊ (2 ^ k - 1) with hlt | hge
      · rw [show j₁ = ⌊x * (2 : ℝ) ^ k⌋₊ from min_eq_left hlt.le]
        exact (Nat.lt_floor_add_one (x * (2 : ℝ) ^ k)).le
      · rw [show j₁ = 2 ^ k - 1 from min_eq_right hge, Nat.cast_sub Nat.one_le_two_pow,
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_add_cancel]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2 h2k_pos.le
  have hval₁ : typewriterSeq m₁ x = 1 := by simp [typewriterSeq, indicator_of_mem hx_mem]
  let j₂ := if x ≤ 1 / 2 then 2 ^ k - 1 else 0
  have hj₂_lt : j₂ < 2 ^ k := by
    dsimp only [j₂]
    split_ifs <;> [exact Nat.sub_lt (Nat.two_pow_pos k) zero_lt_one; exact Nat.two_pow_pos k]
  let m₂ := 2 ^ k + j₂ - 1
  have hm₂_ge_N : N ≤ m₂ := by lia
  have hx_notMem : x ∉ typewriterInterval m₂ := by
    rw [typewriterInterval_index_eq hj₂_lt]
    dsimp only [j₂]
    split_ifs with hx_half <;> intro hxI
    · have hleft := (div_le_iff₀ h2k_pos).mp hxI.1
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hleft
      have hx_mul := mul_le_mul_of_nonneg_right hx_half h2k_pos.le
      linarith
    · have hright := (le_div_iff₀ h2k_pos).mp hxI.2
      rw [Nat.cast_zero, zero_add] at hright
      have hx_mul := mul_lt_mul_of_pos_right (lt_of_not_ge hx_half) h2k_pos
      linarith
  have hval₂ : typewriterSeq m₂ x = 0 := by simp [typewriterSeq, indicator_of_notMem hx_notMem]
  have hdist₁ := hval₁ ▸ hN m₁ hm₁_ge_N
  have hdist₂ := hval₂ ▸ hN m₂ hm₂_ge_N
  have htri : (1 : ℝ) ≤ dist 1 y + dist 0 y := by
    simpa only [dist_comm y 0, Real.dist_eq, sub_zero, abs_one] using dist_triangle (1 : ℝ) y 0
  linarith

/-- In particular, at every point $x \in [0, 1]$, the dyadic typewriter sequence fails to converge
to $0$. -/
theorem not_tendsto_typewriterSeq_pointwise {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ¬ Tendsto (fun n ↦ typewriterSeq n x) atTop (𝓝 0) :=
  fun h ↦ not_exists_tendsto_typewriterSeq_pointwise hx ⟨0, h⟩

end SeparationWitnesses

end MeasureTheory
