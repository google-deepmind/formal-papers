module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Metric Shift Indistinguishability and Variance Optimality of the Laplace Mechanism

This module develops pure metric shift indistinguishability for additive noise distributions on
$\mathbb{R}$, establishes the exact exponential tail lower bound and second-moment / variance
optimality of the scalar Laplace distribution (Koufogiannis, Han, and Pappas, *IEEE Trans. Autom.
Control* 62(10):5516--5521, 2017), provides a log-Lipschitz differentiable density bridge, and
constructs a continuous-density counterexample showing that unit-step shift indistinguishability
alone allows strictly smaller variance than $2 / \varepsilon^2$ (cf. Geng and Viswanath, *IEEE
Trans. Inform. Theory* 62(1):325--350, 2016):

1. **Metric shift indistinguishability**: `IsMetricShiftIndistinguishable α μ` requires $\mu$ to
   be a probability measure on $\mathbb{R}$ whose additive shifts $x \mapsto u + x$ and
   $x \mapsto v + x$ are $(\alpha |u - v|, 0)$-indistinguishable for all $u, v \in \mathbb{R}$.
   Includes monotonicity, shift and reflection invariance, bounded-step privacy, Lipschitz query
   preservation with its linear-query converse, and instantiation by the Laplace distribution.
2. **Exact tail lower bound and variance optimality**: every $\alpha$-metric-shift-indistinguishable
   probability measure satisfies $\mu(\{x \mid |x| \ge r\}) \ge e^{-\alpha r}$ for all $r > 0$
   (attained with equality by the centered Laplace law of scale $\alpha^{-1}$), forcing $\alpha > 0$
   and yielding the sharp lower bounds $2 / \alpha^2 \le \int x^2 \, d\mu$ and
   $2 / \alpha^2 \le \mathrm{Var}_\mu(\mathrm{id})$.
3. **Log-Lipschitz density bridge**: measurable and differentiable probability densities satisfying
   $|p'(x)| \le \alpha p(x)$ induce $\alpha$-metric-shift-indistinguishable laws (illustrated by
   the smooth Cauchy family) and satisfy $\int x^2 p(x) \, dx \ge 2 / \alpha^2$.
4. **Unit-step adjacency sharpness**: an explicit symmetric piecewise-exponential probability law
   satisfies $(\varepsilon, 0)$-indistinguishability for all unit-bounded shifts $|u - v| \le 1$
   yet has zero mean and variance strictly below $2 / \varepsilon^2$.

## Main declarations

- `InformationTheory.IsMetricShiftIndistinguishable`,
  `InformationTheory.IsMetricShiftIndistinguishable.lipschitz_query`,
  `InformationTheory.isMetricShiftIndistinguishable_div_iff_linear_query`,
  `InformationTheory.isMetricShiftIndistinguishable_laplaceMeasure`: metric shift
  indistinguishability API, Lipschitz query characterization, and Laplace instantiation.
- `InformationTheory.IsMetricShiftIndistinguishable.exp_neg_mul_le_measureReal_abs_ge`,
  `InformationTheory.measureReal_abs_ge_laplaceMeasure`,
  `InformationTheory.IsMetricShiftIndistinguishable.pos`: exact exponential tail lower bound,
  centered Laplace attainment, and strict parameter positivity $\alpha > 0$.
- `InformationTheory.IsMetricShiftIndistinguishable.ofReal_two_div_sq_le_lintegral_sq`,
  `InformationTheory.IsMetricShiftIndistinguishable.two_div_sq_le_integral_sq`,
  `InformationTheory.IsMetricShiftIndistinguishable.ofReal_two_div_sq_le_evariance`,
  `InformationTheory.IsMetricShiftIndistinguishable.two_div_sq_le_variance`,
  `InformationTheory.variance_laplaceMeasure_le_of_isMetricShiftIndistinguishable`: sharp second
  moment and variance lower bounds and optimality of the Laplace law.
- `InformationTheory.isMetricShiftIndistinguishable_withDensity_of_abs_deriv_le`,
  `InformationTheory.two_div_sq_le_integral_sq_mul_of_abs_deriv_le`,
  `InformationTheory.isMetricShiftIndistinguishable_withDensity_cauchyPDF`: log-Lipschitz density
  criterion, second-moment corollary, and smooth Cauchy witness.
- `InformationTheory.exists_unit_step_indistinguishable_variance_lt_laplace`,
  `InformationTheory.exists_unit_step_not_isMetricShiftIndistinguishable`: unit-step adjacency
  sharpness counterexample with variance strictly smaller than $2 / \varepsilon^2$.

## References

* Marios Papachristou, M. Amin Rahimian, *Differentially Private Distributed Estimation and
  Learning*, arXiv:2306.15865 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Metric shift indistinguishability on $\mathbb{R}$ -/

section MetricShiftIndistinguishability

private lemma add_left_eq_add_right (u : ℝ) : (u + ·) = (· + u) :=
  funext fun x ↦ add_comm u x

private lemma isProbabilityMeasure_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    IsProbabilityMeasure (μ.map (u + ·)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_add u).aemeasurable).mpr inferInstance

/-- A probability measure $\mu$ on $\mathbb{R}$ is $\alpha$-metric-shift-indistinguishable if for
every pair of shifts $u, v \in \mathbb{R}$, the translated laws $(u + \cdot)_* \mu$ and
$(v + \cdot)_* \mu$ are $(\alpha |u - v|, 0)$-indistinguishable. -/
def IsMetricShiftIndistinguishable (α : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ u v : ℝ, IsApproxIndistinguishable (α * |u - v|) 0 (μ.map (u + ·)) (μ.map (v + ·))

/-- Unfolding formula for `InformationTheory.IsMetricShiftIndistinguishable`. -/
lemma isMetricShiftIndistinguishable_def (α : ℝ) (μ : Measure ℝ) :
    IsMetricShiftIndistinguishable α μ =
      (IsProbabilityMeasure μ ∧
        ∀ u v : ℝ, IsApproxIndistinguishable (α * |u - v|) 0 (μ.map (u + ·)) (μ.map (v + ·))) := by
  rfl

/-- Characterization of `InformationTheory.IsMetricShiftIndistinguishable`. -/
@[simp, grind =]
lemma isMetricShiftIndistinguishable_iff (α : ℝ) (μ : Measure ℝ) :
    IsMetricShiftIndistinguishable α μ ↔
      IsProbabilityMeasure μ ∧
        ∀ u v : ℝ, IsApproxIndistinguishable (α * |u - v|) 0 (μ.map (u + ·)) (μ.map (v + ·)) := by
  rfl

/-- Right-addition characterization of `InformationTheory.IsMetricShiftIndistinguishable`. -/
lemma isMetricShiftIndistinguishable_iff_map_add_right (α : ℝ) (μ : Measure ℝ) :
    IsMetricShiftIndistinguishable α μ ↔
      IsProbabilityMeasure μ ∧
        ∀ u v : ℝ, IsApproxIndistinguishable (α * |u - v|) 0 (μ.map (· + u)) (μ.map (· + v)) := by
  simp_rw [isMetricShiftIndistinguishable_iff, ← add_left_eq_add_right]

/-- Probability-measure projection from `InformationTheory.IsMetricShiftIndistinguishable`. -/
lemma IsMetricShiftIndistinguishable.isProbabilityMeasure {α : ℝ} {μ : Measure ℝ}
    (h : IsMetricShiftIndistinguishable α μ) : IsProbabilityMeasure μ := by
  exact h.1

/-- Finite-measure projection from `InformationTheory.IsMetricShiftIndistinguishable`. -/
lemma IsMetricShiftIndistinguishable.isFiniteMeasure {α : ℝ} {μ : Measure ℝ}
    (h : IsMetricShiftIndistinguishable α μ) : IsFiniteMeasure μ := by
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  infer_instance

/-- Shift-pair indistinguishability projection from `IsMetricShiftIndistinguishable`. -/
lemma IsMetricShiftIndistinguishable.isApproxIndistinguishable_map_add {α : ℝ} {μ : Measure ℝ}
    (h : IsMetricShiftIndistinguishable α μ) (u v : ℝ) :
    IsApproxIndistinguishable (α * |u - v|) 0 (μ.map (u + ·)) (μ.map (v + ·)) := by
  exact h.2 u v

/-- Right-addition shift-pair indistinguishability projection from
`IsMetricShiftIndistinguishable`. -/
lemma IsMetricShiftIndistinguishable.isApproxIndistinguishable_map_add_right {α : ℝ}
    {μ : Measure ℝ} (h : IsMetricShiftIndistinguishable α μ) (u v : ℝ) :
    IsApproxIndistinguishable (α * |u - v|) 0 (μ.map (· + u)) (μ.map (· + v)) := by
  rw [← add_left_eq_add_right u, ← add_left_eq_add_right v]
  exact h.2 u v

/-- Any $\alpha$-metric-shift-indistinguishable measure has $\alpha \ge 0$. -/
lemma IsMetricShiftIndistinguishable.nonneg {α : ℝ} {μ : Measure ℝ}
    (h : IsMetricShiftIndistinguishable α μ) : 0 ≤ α := by
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have _ : IsProbabilityMeasure (μ.map ((0 : ℝ) + ·)) := isProbabilityMeasure_map_add μ 0
  have _ : IsProbabilityMeasure (μ.map ((1 : ℝ) + ·)) := isProbabilityMeasure_map_add μ 1
  have h01 := (h.isApproxIndistinguishable_map_add 0 1).nonneg_of_zero
  simpa using h01

/-- Parameter monotonicity of `InformationTheory.IsMetricShiftIndistinguishable`. -/
lemma IsMetricShiftIndistinguishable.mono {α₁ α₂ : ℝ} {μ : Measure ℝ}
    (h : IsMetricShiftIndistinguishable α₁ μ) (hα : α₁ ≤ α₂) :
    IsMetricShiftIndistinguishable α₂ μ := by
  exact ⟨h.1, fun u v ↦
    (h.2 u v).mono (mul_le_mul_of_nonneg_right hα (abs_nonneg (u - v))) le_rfl⟩

/-- Translating $\mu$ by a constant $c \in \mathbb{R}$ preserves $\alpha$-metric-shift
indistinguishability. -/
lemma IsMetricShiftIndistinguishable.map_const_add {α : ℝ} {μ : Measure ℝ}
    (h : IsMetricShiftIndistinguishable α μ) (c : ℝ) :
    IsMetricShiftIndistinguishable α (μ.map (c + ·)) := by
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  refine ⟨isProbabilityMeasure_map_add μ c, fun u v ↦ ?_⟩
  have hcomp : ∀ w : ℝ, (μ.map (c + ·)).map (w + ·) = μ.map ((w + c) + ·) := fun w ↦ by
    rw [Measure.map_map (measurable_const_add w) (measurable_const_add c)]
    congr 1
    funext x
    exact (add_assoc w c x).symm
  rw [hcomp u, hcomp v]
  have hstep := h.isApproxIndistinguishable_map_add (u + c) (v + c)
  rwa [add_sub_add_right_eq_sub] at hstep

/-- Negating $\mu$ along $x \mapsto -x$ preserves $\alpha$-metric-shift indistinguishability. -/
lemma IsMetricShiftIndistinguishable.map_neg {α : ℝ} {μ : Measure ℝ}
    (h : IsMetricShiftIndistinguishable α μ) :
    IsMetricShiftIndistinguishable α (μ.map Neg.neg) := by
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance,
    fun u v ↦ ?_⟩
  have hcomp : ∀ w : ℝ, (μ.map Neg.neg).map (w + ·) = (μ.map ((-w) + ·)).map Neg.neg := fun w ↦ by
    rw [Measure.map_map (measurable_const_add w) measurable_neg,
      Measure.map_map measurable_neg (measurable_const_add (-w))]
    congr 1
    funext x
    simp only [Function.comp_apply]
    ring
  rw [hcomp u, hcomp v]
  have hstep := (h.isApproxIndistinguishable_map_add (-u) (-v)).map measurable_neg
  rwa [neg_sub_neg, abs_sub_comm] at hstep

/-- Bounded-step privacy: if $\mu$ is $\alpha$-metric-shift-indistinguishable and
$|u - v| \le \Delta$, then $(u + \cdot)_* \mu \approx_{\alpha \Delta, 0} (v + \cdot)_* \mu$. -/
theorem IsMetricShiftIndistinguishable.unit_step {α : ℝ} {μ : Measure ℝ}
    (h : IsMetricShiftIndistinguishable α μ) {Δ u v : ℝ} (huv : |u - v| ≤ Δ) :
    IsApproxIndistinguishable (α * Δ) 0 (μ.map (u + ·)) (μ.map (v + ·)) :=
  (h.isApproxIndistinguishable_map_add u v).mono
    (mul_le_mul_of_nonneg_left huv h.nonneg) le_rfl

/-- General distance-scaled query privacy: if $\mu$ is $(\varepsilon / \Delta)$-metric-shift
indistinguishable ($\Delta > 0$) and $\xi : S \to \mathbb{R}$ satisfies
$|\xi(s) - \xi(s')| \le \Delta \cdot d(s, s')$, then adding noise from $\mu$ achieves
$(\varepsilon \cdot d(s, s'), 0)$-indistinguishability for all $s, s' \in S$. -/
theorem IsMetricShiftIndistinguishable.lipschitz_query_of_le_mul {S : Type*} {d : S → S → ℝ}
    {ξ : S → ℝ} {Δ ε : ℝ} {μ : Measure ℝ} (hμ : IsMetricShiftIndistinguishable (ε / Δ) μ)
    (hΔ : 0 < Δ) (hξ : ∀ s s' : S, |ξ s - ξ s'| ≤ Δ * d s s') (s s' : S) :
    IsApproxIndistinguishable (ε * d s s') 0 (μ.map (ξ s + ·)) (μ.map (ξ s' + ·)) := by
  have hstep := hμ.unit_step (hξ s s')
  have hmul : (ε / Δ) * (Δ * d s s') = ε * d s s' := by
    rw [← mul_assoc, div_mul_cancel₀ ε hΔ.ne']
  rwa [hmul] at hstep

/-- Lipschitz query privacy on a pseudometric space: if $\mu$ is $(\varepsilon / \Delta)$-metric
shift indistinguishable ($\Delta > 0$) and $\xi : S \to \mathbb{R}$ is $\Delta$-Lipschitz with
respect to `dist`, then $s \mapsto (\xi(s) + \cdot)_* \mu$ satisfies
$(\varepsilon \cdot \mathrm{dist}(s, s'), 0)$-indistinguishability for all $s, s' \in S$. -/
theorem IsMetricShiftIndistinguishable.lipschitz_query {S : Type*} [PseudoMetricSpace S]
    {ξ : S → ℝ} {Δ ε : ℝ} {μ : Measure ℝ} (hμ : IsMetricShiftIndistinguishable (ε / Δ) μ)
    (hΔ : 0 < Δ) (hξ : ∀ s s' : S, |ξ s - ξ s'| ≤ Δ * dist s s') (s s' : S) :
    IsApproxIndistinguishable (ε * dist s s') 0 (μ.map (ξ s + ·)) (μ.map (ξ s' + ·)) :=
  hμ.lipschitz_query_of_le_mul hΔ hξ s s'

/-- Converse linear-query characterization: if a probability measure $\mu$ on $\mathbb{R}$ makes
the $\Delta$-Lipschitz linear query $s \mapsto \Delta s$ ($\Delta > 0$) satisfy
$(\varepsilon |s - s'|, 0)$-indistinguishability for all $s, s' \in \mathbb{R}$, then $\mu$ is
$(\varepsilon / \Delta)$-metric-shift-indistinguishable. -/
theorem isMetricShiftIndistinguishable_div_of_linear_query {Δ ε : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hΔ : 0 < Δ)
    (hlin : ∀ s s' : ℝ,
      IsApproxIndistinguishable (ε * |s - s'|) 0 (μ.map (Δ * s + ·)) (μ.map (Δ * s' + ·))) :
    IsMetricShiftIndistinguishable (ε / Δ) μ := by
  refine ⟨inferInstance, fun u v ↦ ?_⟩
  have hstep := hlin (u / Δ) (v / Δ)
  have hu : Δ * (u / Δ) = u := mul_div_cancel₀ u hΔ.ne'
  have hv : Δ * (v / Δ) = v := mul_div_cancel₀ v hΔ.ne'
  have hparam : ε * |u / Δ - v / Δ| = (ε / Δ) * |u - v| := by
    rw [← sub_div, abs_div, abs_of_pos hΔ]
    ring
  rwa [hu, hv, hparam] at hstep

/-- Exact equivalence between $(\varepsilon / \Delta)$-metric shift indistinguishability
($\Delta > 0$) and $(\varepsilon |s - s'|, 0)$-indistinguishability of the linear query
$s \mapsto \Delta s$ on $\mathbb{R}$. -/
theorem isMetricShiftIndistinguishable_div_iff_linear_query {Δ ε : ℝ} {μ : Measure ℝ}
    (hΔ : 0 < Δ) :
    IsMetricShiftIndistinguishable (ε / Δ) μ ↔
      IsProbabilityMeasure μ ∧
        ∀ s s' : ℝ,
          IsApproxIndistinguishable (ε * |s - s'|) 0 (μ.map (Δ * s + ·)) (μ.map (Δ * s' + ·)) := by
  refine ⟨fun h ↦ ⟨h.1, fun s s' ↦ ?_⟩, fun ⟨hprob, hlin⟩ ↦ ?_⟩
  · have hlip : ∀ a b : ℝ, |Δ * a - Δ * b| ≤ Δ * dist a b := fun a b ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos hΔ, Real.dist_eq]
    have hstep := h.lipschitz_query hΔ hlip s s'
    rwa [Real.dist_eq] at hstep
  · have _ : IsProbabilityMeasure μ := hprob
    exact isMetricShiftIndistinguishable_div_of_linear_query hΔ hlin

/-- Dataset differential privacy from metric shift indistinguishability: if $\mu$ is
$(\varepsilon / \Delta)$-metric-shift-indistinguishable ($\Delta > 0$) and
$q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ has global sensitivity at most $\Delta$, then
$x \mapsto (q(x) + \cdot)_* \mu$ is $(\varepsilon, 0)$-differentially private. -/
theorem IsMetricShiftIndistinguishable.isDifferentiallyPrivate_map_add {Z : Type*} {n : ℕ}
    {q : (Fin n → Z) → ℝ} {Δ ε : ℝ} {μ : Measure ℝ}
    (hμ : IsMetricShiftIndistinguishable (ε / Δ) μ) (hΔ : 0 < Δ)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → |q x - q x'| ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ μ.map (q x + ·)) ε 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  have hstep := hμ.unit_step (hq x x' hAdj)
  rwa [div_mul_cancel₀ ε hΔ.ne'] at hstep

/-- Every scalar Laplace distribution $\mathrm{Laplace}(m, b)$ with scale $b > 0$ is
$b^{-1}$-metric-shift-indistinguishable. -/
theorem isMetricShiftIndistinguishable_laplaceMeasure {b : ℝ} (hb : 0 < b) (m : ℝ) :
    IsMetricShiftIndistinguishable b⁻¹ (TauCeti.Probability.laplaceMeasure m b) := by
  refine ⟨TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb m, fun u v ↦ ?_⟩
  rw [add_left_eq_add_right u, add_left_eq_add_right v,
    TauCeti.Probability.laplaceMeasure_map_add_const,
    TauCeti.Probability.laplaceMeasure_map_add_const]
  have hsub : |(m + u) - (m + v)| / b = b⁻¹ * |u - v| := by
    rw [add_sub_add_left_eq_sub, div_eq_inv_mul]
  have hstep := isApproxIndistinguishable_laplaceMeasure hb (m + u) (m + v)
  rwa [hsub] at hstep

/-- Calibrated scalar Laplace distribution: for $\Delta > 0$ and $\varepsilon > 0$,
$\mathrm{Laplace}(m, \Delta / \varepsilon)$ is $(\varepsilon / \Delta)$-metric-shift
indistinguishable. -/
theorem isMetricShiftIndistinguishable_laplaceMeasure_div {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (m : ℝ) :
    IsMetricShiftIndistinguishable (ε / Δ)
      (TauCeti.Probability.laplaceMeasure m (Δ / ε)) := by
  simpa [inv_div] using isMetricShiftIndistinguishable_laplaceMeasure (div_pos hΔ hε) m

end MetricShiftIndistinguishability

/-! ### Exact exponential tail lower bound and variance optimality -/

section TailAndVarianceOptimality

/-- Exact exponential tail lower bound: if $\mu$ is $\alpha$-metric-shift-indistinguishable, then
$\mu(\{x \in \mathbb{R} \mid r \le |x|\}) \ge e^{-\alpha r}$ for every $r > 0$. -/
theorem IsMetricShiftIndistinguishable.exp_neg_mul_le_measureReal_abs_ge
    {α : ℝ} {μ : Measure ℝ} (hμ : IsMetricShiftIndistinguishable α μ) {r : ℝ} (hr : 0 < r) :
    Real.exp (-α * r) ≤ μ.real {x : ℝ | r ≤ |x|} := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hIci0 : MeasurableSet (Ici (0 : ℝ)) := measurableSet_Ici
  have hIio0 : MeasurableSet (Iio (0 : ℝ)) := measurableSet_Iio
  have hpos_half : μ.real (Ici 0) ≤ Real.exp (α * r) * μ.real (Ici r) := by
    have h1 := ((hμ.isApproxIndistinguishable_map_add 0 (-r)).approxIndistinguishableReal hIci0).1
    rw [map_measureReal_apply (measurable_const_add 0) hIci0,
      map_measureReal_apply (measurable_const_add (-r)) hIci0, add_zero] at h1
    have hpre0 : ((0 : ℝ) + ·) ⁻¹' Ici (0 : ℝ) = Ici 0 := by ext x; simp
    have hprer : ((-r : ℝ) + ·) ⁻¹' Ici (0 : ℝ) = Ici r := by
      ext x; simp only [mem_preimage, mem_Ici]; constructor <;> intro hx <;> linarith
    have habs : |(0 : ℝ) - (-r)| = r := by rw [sub_neg_eq_add, zero_add, abs_of_pos hr]
    rwa [hpre0, hprer, habs] at h1
  have hneg_half : μ.real (Iio 0) ≤ Real.exp (α * r) * μ.real (Iio (-r)) := by
    have h2 := ((hμ.isApproxIndistinguishable_map_add 0 r).approxIndistinguishableReal hIio0).1
    rw [map_measureReal_apply (measurable_const_add 0) hIio0,
      map_measureReal_apply (measurable_const_add r) hIio0, add_zero] at h2
    have hpre0 : ((0 : ℝ) + ·) ⁻¹' Iio (0 : ℝ) = Iio 0 := by ext x; simp
    have hprer : (r + ·) ⁻¹' Iio (0 : ℝ) = Iio (-r) := by
      ext x; simp only [mem_preimage, mem_Iio]; constructor <;> intro hx <;> linarith
    have habs : |(0 : ℝ) - r| = r := by rw [zero_sub, abs_neg, abs_of_pos hr]
    rwa [hpre0, hprer, habs] at h2
  have huniv : μ.real (Iio 0) + μ.real (Ici 0) = 1 := by
    rw [← measureReal_union (Iio_disjoint_Ici le_rfl) hIci0, Iio_union_Ici, probReal_univ]
  have htail_union : μ.real (Iio (-r)) + μ.real (Ici r) ≤ μ.real {x : ℝ | r ≤ |x|} := by
    have hdisj : Disjoint (Iio (-r)) (Ici r) := Iio_disjoint_Ici (by linarith)
    rw [← measureReal_union hdisj measurableSet_Ici]
    refine measureReal_mono fun x hx ↦ ?_
    rcases hx with hx_lt | hx_ge
    · have hxr : r ≤ -x := by linarith [mem_Iio.mp hx_lt]
      exact hxr.trans (neg_le_abs x)
    · exact hx_ge.trans (le_abs_self x)
  have hone : 1 ≤ Real.exp (α * r) * μ.real {x : ℝ | r ≤ |x|} := by
    calc
      (1 : ℝ) = μ.real (Iio 0) + μ.real (Ici 0) := huniv.symm
      _ ≤ Real.exp (α * r) * μ.real (Iio (-r)) + Real.exp (α * r) * μ.real (Ici r) :=
        add_le_add hneg_half hpos_half
      _ = Real.exp (α * r) * (μ.real (Iio (-r)) + μ.real (Ici r)) := by ring
      _ ≤ Real.exp (α * r) * μ.real {x : ℝ | r ≤ |x|} :=
        mul_le_mul_of_nonneg_left htail_union (Real.exp_nonneg _)
  calc
    Real.exp (-α * r) = Real.exp (-α * r) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-α * r) * (Real.exp (α * r) * μ.real {x : ℝ | r ≤ |x|}) :=
      mul_le_mul_of_nonneg_left hone (Real.exp_nonneg _)
    _ = (Real.exp (-α * r) * Real.exp (α * r)) * μ.real {x : ℝ | r ≤ |x|} := by ring
    _ = μ.real {x : ℝ | r ≤ |x|} := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      one_mul]

/-- The centered Laplace distribution $\mathrm{Laplace}(0, b)$ ($b > 0$) attains the exponential
tail bound $\mu(\{x \mid r \le |x|\}) = e^{-b^{-1} r}$ with exact equality for every $r \ge 0$. -/
theorem measureReal_abs_ge_laplaceMeasure {b : ℝ} (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.laplaceMeasure 0 b).real {x : ℝ | r ≤ |x|} = Real.exp (-b⁻¹ * r) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  rcases hr.eq_or_lt with rfl | hr_pos
  · have huniv : {x : ℝ | (0 : ℝ) ≤ |x|} = univ := eq_univ_of_forall fun x ↦ abs_nonneg x
    rw [huniv, probReal_univ]
    simp
  · have hset : {x : ℝ | r ≤ |x|} = Iic (-r) ∪ Ici r := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl h
    have hdisj : Disjoint (Iic (-r)) (Ici r) :=
      disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ by linarith [mem_Iic.mp hx1, mem_Ici.mp hx2]
    have hsing : (TauCeti.Probability.laplaceMeasure 0 b) {r} = 0 := by
      rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
        withDensity_apply _ (MeasurableSet.singleton r),
        Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := r)), lintegral_zero_measure]
    have hIci : (TauCeti.Probability.laplaceMeasure 0 b).real (Ici r) =
        (TauCeti.Probability.laplaceMeasure 0 b).real (Ioi r) := by
      rw [← Ioi_union_left (a := r),
        measureReal_union (disjoint_singleton_right.mpr (lt_irrefl r))
          (MeasurableSet.singleton r)]
      simp [measureReal_def, hsing]
    rw [hset, measureReal_union hdisj measurableSet_Ici, hIci,
      TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith),
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hr_pos.le]
    have hexp : (-r - 0) / b = -b⁻¹ * r ∧ -(r - 0) / b = -b⁻¹ * r := by
      constructor <;> ring
    rw [hexp.1, hexp.2]
    ring

/-- Every $\alpha$-metric-shift-indistinguishable probability measure on $\mathbb{R}$ forces
strict positivity $\alpha > 0$. -/
theorem IsMetricShiftIndistinguishable.pos {α : ℝ} {μ : Measure ℝ}
    (hμ : IsMetricShiftIndistinguishable α μ) : 0 < α := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  by_contra! hle
  let s : ℕ → Set ℝ := fun n ↦ {x : ℝ | (n : ℝ) + 1 ≤ |x|}
  have hs_meas : ∀ n, NullMeasurableSet (s n) μ := fun n ↦
    (isClosed_le continuous_const continuous_abs).measurableSet.nullMeasurableSet
  have hs_anti : Antitone s := fun m n hmn x hx ↦ by
    simp only [s, mem_ofPred_eq] at hx ⊢
    have hcast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    linarith
  have hs_inter : ⋂ n : ℕ, s n = ∅ := by
    ext x
    simp only [s, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, by linarith⟩
  have htend : Tendsto (μ ∘ s) atTop (𝓝 0) := by
    simpa [hs_inter] using
      tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top μ (s 0)⟩
  have hge : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ (μ ∘ s) n := fun n ↦ by
    have hr : 0 < (n : ℝ) + 1 := by positivity
    have hexp : 1 ≤ Real.exp (-α * ((n : ℝ) + 1)) :=
      Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hle) hr.le)
    have hreal : 1 ≤ μ.real (s n) := hexp.trans (hμ.exp_neg_mul_le_measureReal_abs_ge hr)
    simpa [ofReal_measureReal] using ENNReal.ofReal_le_ofReal hreal
  have hone_le_zero : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' htend hge
  exact absurd hone_le_zero (by simp)

/-- For $\alpha \le 0$, no measure $\mu$ on $\mathbb{R}$ is $\alpha$-metric-shift
indistinguishable. -/
lemma not_isMetricShiftIndistinguishable_of_nonpos {α : ℝ} (hα : α ≤ 0) (μ : Measure ℝ) :
    ¬ IsMetricShiftIndistinguishable α μ :=
  fun hμ ↦ (not_lt_of_ge hα) hμ.pos

/-- Extended second-moment lower bound: for any $\alpha$-metric-shift-indistinguishable measure
$\mu$ ($\alpha > 0$), $\int_{\mathbb{R}}^- x^2 \, d\mu \ge 2 / \alpha^2$ in $[0, \infty]$ without
any moment-finiteness assumption. -/
theorem IsMetricShiftIndistinguishable.ofReal_two_div_sq_le_lintegral_sq
    {α : ℝ} {μ : Measure ℝ} (hμ : IsMetricShiftIndistinguishable α μ) (hα : 0 < α) :
    ENNReal.ofReal (2 / α ^ 2) ≤ ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := fun x : ℝ ↦ |x|) (g := fun r : ℝ ↦ 2 * r)
    (ae_of_all μ abs_nonneg) continuous_abs.measurable.aemeasurable
    (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 t)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by positivity)
  have hlhs : (∫⁻ x : ℝ, ENNReal.ofReal (∫ r in 0..|x|, 2 * r) ∂μ) =
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) |x|, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r :=
      fun r _ ↦ by simpa [two_mul] using hasDerivAt_pow 2 r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 |x|), sq_abs]
    simp
  rw [hlhs] at hlayer
  have hint_exp : IntegrableOn (fun r : ℝ ↦ 2 * (r ^ 1 * Real.exp (-(α * r)))) (Ioi 0) volume :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hα).const_mul 2
  have hexp_eval : ∫ r : ℝ in Ioi 0, 2 * (r ^ 1 * Real.exp (-(α * r))) = 2 / α ^ 2 := by
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hα]
    norm_num
    ring
  have hle_ae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (2 * (r ^ 1 * Real.exp (-(α * r)))) ≤
        μ {x : ℝ | r ≤ |x|} * ENNReal.ofReal (2 * r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have htail := ENNReal.ofReal_le_ofReal (hμ.exp_neg_mul_le_measureReal_abs_ge hr)
    rw [ofReal_measureReal] at htail
    have hrew : 2 * (r ^ 1 * Real.exp (-(α * r))) = Real.exp (-α * r) * (2 * r) := by
      rw [pow_one, ← neg_mul]
      ring
    rw [hrew, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right htail (by positivity)
  calc
    ENNReal.ofReal (2 / α ^ 2)
        = ENNReal.ofReal (∫ r : ℝ in Ioi 0, 2 * (r ^ 1 * Real.exp (-(α * r)))) := by
          rw [hexp_eval]
    _ = ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (2 * (r ^ 1 * Real.exp (-(α * r)))) :=
          ofReal_integral_eq_lintegral_ofReal hint_exp
            ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by positivity)
    _ ≤ ∫⁻ r : ℝ in Ioi 0, μ {x : ℝ | r ≤ |x|} * ENNReal.ofReal (2 * r) :=
          lintegral_mono_ae hle_ae
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ := hlayer.symm

/-- Sharp second-moment lower bound: for any $\alpha$-metric-shift-indistinguishable probability
measure $\mu$ ($\alpha > 0$) with integrable second moment, $2 / \alpha^2 \le \int x^2 \, d\mu$. -/
theorem IsMetricShiftIndistinguishable.two_div_sq_le_integral_sq
    {α : ℝ} {μ : Measure ℝ} (hμ : IsMetricShiftIndistinguishable α μ) (hα : 0 < α)
    (hL2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    2 / α ^ 2 ≤ ∫ x : ℝ, x ^ 2 ∂μ := by
  have hlin := hμ.ofReal_two_div_sq_le_lintegral_sq hα
  rw [← ofReal_integral_eq_lintegral_ofReal hL2 (ae_of_all μ sq_nonneg)] at hlin
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rwa [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal

/-- Extended variance lower bound: for any $\alpha$-metric-shift-indistinguishable measure $\mu$
($\alpha > 0$), $\mathrm{eVar}_\mu(\mathrm{id}) \ge 2 / \alpha^2$ in $[0, \infty]$ without any
integrability or zero-mean assumption. -/
theorem IsMetricShiftIndistinguishable.ofReal_two_div_sq_le_evariance
    {α : ℝ} {μ : Measure ℝ} (hμ : IsMetricShiftIndistinguishable α μ) (hα : 0 < α) :
    ENNReal.ofReal (2 / α ^ 2) ≤ evariance id μ := by
  let m : ℝ := ∫ x : ℝ, x ∂μ
  have hshift : IsMetricShiftIndistinguishable α (μ.map ((-m) + ·)) := hμ.map_const_add (-m)
  calc
    ENNReal.ofReal (2 / α ^ 2)
        ≤ ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂(μ.map ((-m) + ·)) :=
          hshift.ofReal_two_div_sq_le_lintegral_sq hα
    _ = ∫⁻ x : ℝ, ENNReal.ofReal ((-m + x) ^ 2) ∂μ :=
          lintegral_map ((continuous_pow 2).measurable.ennreal_ofReal) (measurable_const_add (-m))
    _ = evariance id μ := by
          rw [evariance_eq_lintegral_ofReal]
          refine lintegral_congr fun x ↦ ?_
          have hsq : (-m + x) ^ 2 = (x - m) ^ 2 := by ring
          simp [m, hsq]

/-- Sharp variance lower bound: for any $\alpha$-metric-shift-indistinguishable probability
measure $\mu$ ($\alpha > 0$) with finite second moment (`MemLp id 2 μ`),
$2 / \alpha^2 \le \mathrm{Var}_\mu(\mathrm{id})$. -/
theorem IsMetricShiftIndistinguishable.two_div_sq_le_variance
    {α : ℝ} {μ : Measure ℝ} (hμ : IsMetricShiftIndistinguishable α μ) (hα : 0 < α)
    (hL2 : MemLp id 2 μ) :
    2 / α ^ 2 ≤ variance id μ := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hev := hμ.ofReal_two_div_sq_le_evariance hα
  rw [← ofReal_variance hL2] at hev
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hev
  rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (variance_nonneg id μ)]
    at hreal

/-- Second-moment optimality of the centered Laplace mechanism: for $\Delta > 0$ and
$\varepsilon > 0$, $\mathrm{Laplace}(0, \Delta / \varepsilon)$ minimizes $\int x^2 \, d\mu$ over
all $(\varepsilon / \Delta)$-metric-shift-indistinguishable laws $\mu$ with integrable second
moment. -/
theorem integral_sq_laplaceMeasure_le_of_isMetricShiftIndistinguishable
    {Δ ε : ℝ} {μ : Measure ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hμ : IsMetricShiftIndistinguishable (ε / Δ) μ) (hL2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (Δ / ε) ≤ ∫ x : ℝ, x ^ 2 ∂μ := by
  have hlap : ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.laplaceMeasure 0 (Δ / ε) =
      2 / (ε / Δ) ^ 2 := by
    have hsq := integral_sq_sub_laplaceMeasure (div_pos hΔ hε) 0
    simp only [sub_zero] at hsq
    rw [hsq]
    field_simp [hΔ.ne', hε.ne']
  rw [hlap]
  exact hμ.two_div_sq_le_integral_sq (div_pos hε hΔ) hL2

/-- Variance optimality of the Laplace mechanism: for $\Delta > 0$ and $\varepsilon > 0$,
$\mathrm{Laplace}(0, \Delta / \varepsilon)$ minimizes $\mathrm{Var}_\mu(\mathrm{id})$ (attaining
$2 (\Delta / \varepsilon)^2$) over all $(\varepsilon / \Delta)$-metric-shift-indistinguishable laws
$\mu$ in $L^2$. -/
theorem variance_laplaceMeasure_le_of_isMetricShiftIndistinguishable
    {Δ ε : ℝ} {μ : Measure ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hμ : IsMetricShiftIndistinguishable (ε / Δ) μ) (hL2 : MemLp id 2 μ) :
    variance id (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ≤ variance id μ := by
  rw [TauCeti.Probability.variance_id_laplaceMeasure (div_pos hΔ hε) 0]
  have hrew : 2 * (Δ / ε) ^ 2 = 2 / (ε / Δ) ^ 2 := by field_simp [hΔ.ne', hε.ne']
  rw [hrew]
  exact hμ.two_div_sq_le_variance (div_pos hε hΔ) hL2

end TailAndVarianceOptimality

/-! ### Log-Lipschitz differentiable density bridge -/

section LogLipschitzDensityBridge

private lemma isProbabilityMeasure_withDensity_of_mass {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_mass : ∫ x, p x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  have hp_int : Integrable p volume := integrable_of_integral_eq_one hp_mass
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all volume hp_nn), hp_mass,
    ENNReal.ofReal_one]

/-- Shift indistinguishability for Lebesgue probability densities satisfying a two-sided pointwise
exponential ratio bound $p(y - u) \le e^\beta p(y - v)$ and $p(y - v) \le e^\beta p(y - u)$. -/
theorem isApproxIndistinguishable_map_add_withDensity_of_le {β : ℝ} {p : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1) {u v : ℝ}
    (huv : ∀ y, p (y - u) ≤ Real.exp β * p (y - v) ∧ p (y - v) ≤ Real.exp β * p (y - u)) :
    IsApproxIndistinguishable β 0
      ((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).map (u + ·))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).map (v + ·)) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_mass hp_nn hp_mass
  have _ : IsProbabilityMeasure (μ.map (u + ·)) := isProbabilityMeasure_map_add μ u
  have _ : IsProbabilityMeasure (μ.map (v + ·)) := isProbabilityMeasure_map_add μ v
  have hone : ∀ (a b : ℝ), (∀ y, p (y - a) ≤ Real.exp β * p (y - b)) →
      ∀ E : Set ℝ, MeasurableSet E →
        (μ.map (a + ·)).real E ≤ Real.exp β * (μ.map (b + ·)).real E := by
    intro a b hab E hE
    have _ : IsFiniteMeasure (μ.map (b + ·)) := Measure.isFiniteMeasure_map μ (b + ·)
    have hmeas : (μ.map (a + ·)) E ≤ ENNReal.ofReal (Real.exp β) * (μ.map (b + ·)) E := by
      have ha : μ.map (a + ·) = volume.withDensity fun y ↦ ENNReal.ofReal (p (y - a)) := by
        rw [add_left_eq_add_right a, Measure.map_add_right_withDensity]
      have hb : μ.map (b + ·) = volume.withDensity fun y ↦ ENNReal.ofReal (p (y - b)) := by
        rw [add_left_eq_add_right b, Measure.map_add_right_withDensity]
      rw [ha, hb, withDensity_apply _ hE, withDensity_apply _ hE,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg β)]
      exact ENNReal.ofReal_le_ofReal (hab y)
    have hfin : ENNReal.ofReal (Real.exp β) * (μ.map (b + ·)) E ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)
    have hreal := ENNReal.toReal_mono hfin hmeas
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg β)]
      using hreal
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hone u v (fun y ↦ (huv y).1) E hE, hone v u (fun y ↦ (huv y).2) E hE⟩

/-- Pointwise log-Lipschitz density criterion: if $p \ge 0$ integrates to $1$ on $\mathbb{R}$ and
satisfies $p(x - w) \le e^{\alpha |w|} p(x)$ for all $x, w \in \mathbb{R}$, then $p(x)\,dx$ is
$\alpha$-metric-shift-indistinguishable. -/
theorem isMetricShiftIndistinguishable_withDensity_of_le {α : ℝ} {p : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_mass : ∫ x, p x = 1)
    (hp_ratio : ∀ x w : ℝ, p (x - w) ≤ Real.exp (α * |w|) * p x) :
    IsMetricShiftIndistinguishable α (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  refine ⟨isProbabilityMeasure_withDensity_of_mass hp_nn hp_mass, fun u v ↦ ?_⟩
  refine isApproxIndistinguishable_map_add_withDensity_of_le hp_nn hp_mass fun y ↦ ⟨?_, ?_⟩
  · have h1 := hp_ratio (y - v) (u - v)
    have hsub : (y - v) - (u - v) = y - u := by ring
    rwa [hsub] at h1
  · have h2 := hp_ratio (y - u) (v - u)
    have hsub : (y - u) - (v - u) = y - v := by ring
    rwa [hsub, abs_sub_comm v u] at h2

/-- Differentiable log-Lipschitz density criterion: if $p : \mathbb{R} \to \mathbb{R}$ is
nonnegative, differentiable on $\mathbb{R}$, satisfies $\int_{\mathbb{R}} p(x)\,dx = 1$, and obeys
$|p'(x)| \le \alpha p(x)$ for all $x \in \mathbb{R}$, then $p(x)\,dx$ is
$\alpha$-metric-shift-indistinguishable. -/
theorem isMetricShiftIndistinguishable_withDensity_of_abs_deriv_le {α : ℝ} {p : ℝ → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_diff : Differentiable ℝ p) (hp_mass : ∫ x, p x = 1)
    (hp_lip : ∀ x, |deriv p x| ≤ α * p x) :
    IsMetricShiftIndistinguishable α (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  let f₁ : ℝ → ℝ := fun x ↦ p x * Real.exp (α * x)
  let f₂ : ℝ → ℝ := fun x ↦ p x * Real.exp (-α * x)
  have hf₁_mono : Monotone f₁ := by
    refine monotone_of_deriv_nonneg (hp_diff.mul (differentiable_id.const_mul α).exp) fun x ↦ ?_
    have hd : HasDerivAt f₁ ((deriv p x + α * p x) * Real.exp (α * x)) x := by
      have hexp : HasDerivAt (fun t ↦ Real.exp (α * t)) (α * Real.exp (α * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
      convert (hp_diff x).hasDerivAt.mul hexp using 1
      ring
    rw [hd.deriv]
    exact mul_nonneg (by linarith [(abs_le.mp (hp_lip x)).1]) (Real.exp_nonneg _)
  have hf₂_anti : Antitone f₂ := by
    refine antitone_of_deriv_nonpos (hp_diff.mul (differentiable_id.const_mul (-α)).exp)
      fun x ↦ ?_
    have hd : HasDerivAt f₂ ((deriv p x - α * p x) * Real.exp (-α * x)) x := by
      have hexp : HasDerivAt (fun t ↦ Real.exp (-α * t)) (-α * Real.exp (-α * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-α)).exp
      convert (hp_diff x).hasDerivAt.mul hexp using 1
      ring
    rw [hd.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (hp_lip x)).2])
      (Real.exp_nonneg _)
  refine isMetricShiftIndistinguishable_withDensity_of_le hp_nonneg hp_mass fun x w ↦ ?_
  rcases le_total 0 w with hw | hw
  · have hle : f₁ (x - w) ≤ f₁ x := hf₁_mono (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-α * (x - w)))
    calc
      p (x - w) = f₁ (x - w) * Real.exp (-α * (x - w)) := by
        simp only [f₁, mul_assoc, ← Real.exp_add]
        ring_nf
        rw [Real.exp_zero, mul_one]
      _ ≤ f₁ x * Real.exp (-α * (x - w)) := hmul
      _ = Real.exp (α * |w|) * p x := by
        simp only [f₁, abs_of_nonneg hw, mul_assoc, ← Real.exp_add]
        have hexp : α * x + -α * (x - w) = α * w := by ring
        rw [hexp, mul_comm]
  · have hle : f₂ (x - w) ≤ f₂ x := hf₂_anti (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (α * (x - w)))
    calc
      p (x - w) = f₂ (x - w) * Real.exp (α * (x - w)) := by
        simp only [f₂, mul_assoc, ← Real.exp_add]
        ring_nf
        rw [Real.exp_zero, mul_one]
      _ ≤ f₂ x * Real.exp (α * (x - w)) := hmul
      _ = Real.exp (α * |w|) * p x := by
        simp only [f₂, abs_of_nonpos hw, mul_assoc, ← Real.exp_add]
        have hexp : -α * x + α * (x - w) = α * -w := by ring
        rw [hexp, mul_comm]

/-- Second-moment lower bound for differentiable log-Lipschitz probability densities: if
$p : \mathbb{R} \to \mathbb{R}$ is nonnegative, differentiable, integrates to $1$, satisfies
$|p'(x)| \le \alpha p(x)$ everywhere, and has integrable $x \mapsto x^2 p(x)$, then
$2 / \alpha^2 \le \int_{\mathbb{R}} x^2 p(x)\,dx$. -/
theorem two_div_sq_le_integral_sq_mul_of_abs_deriv_le {α : ℝ} {p : ℝ → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_diff : Differentiable ℝ p) (hp_mass : ∫ x, p x = 1)
    (hp_lip : ∀ x, |deriv p x| ≤ α * p x)
    (hp_sq : Integrable (fun x : ℝ ↦ x ^ 2 * p x) volume) :
    2 / α ^ 2 ≤ ∫ x, x ^ 2 * p x := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have hμ : IsMetricShiftIndistinguishable α μ :=
    isMetricShiftIndistinguishable_withDensity_of_abs_deriv_le hp_nonneg hp_diff hp_mass hp_lip
  have hf_meas : Measurable fun x ↦ ENNReal.ofReal (p x) :=
    hp_diff.continuous.measurable.ennreal_ofReal
  have hf_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ⊤ :=
    ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top
  have hL2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    rw [integrable_withDensity_iff hf_meas hf_lt]
    refine hp_sq.congr (ae_of_all volume fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp_nonneg x)]
  have hbound := hμ.two_div_sq_le_integral_sq hμ.pos hL2
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt] at hbound
  refine hbound.trans_eq (integral_congr_ae (ae_of_all volume fun x ↦ ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (hp_nonneg x), smul_eq_mul, mul_comm]

/-- Smooth non-vacuity witness for the differentiable log-Lipschitz density criterion: for every
location $m \in \mathbb{R}$ and positive scale $\gamma > 0$, the smooth Cauchy distribution
`volume.withDensity (cauchyPDF m γ)` is $\gamma^{-1}$-metric-shift-indistinguishable. -/
theorem isMetricShiftIndistinguishable_withDensity_cauchyPDF (m : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    IsMetricShiftIndistinguishable (γ : ℝ)⁻¹ (volume.withDensity (cauchyPDF m γ)) := by
  have hγ_pos : 0 < (γ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hpdf_eq : cauchyPDF m γ = fun x ↦ ENNReal.ofReal (cauchyPDFReal m γ x) :=
    funext (cauchyPDF_def m γ)
  rw [hpdf_eq]
  refine isMetricShiftIndistinguishable_withDensity_of_abs_deriv_le
    (fun x ↦ (cauchyPDF_pos m hγ x).le) ?_ (integral_cauchyPDFReal_eq_one m hγ) (fun x ↦ ?_)
  · intro x
    rw [funext (cauchyPDFReal_def m γ)]
    have hdenom : (x - m) ^ 2 + (γ : ℝ) ^ 2 ≠ 0 := by positivity
    exact (differentiableAt_const _).mul
      (((differentiableAt_id.sub (differentiableAt_const m)).pow 2 |>.add
        (differentiableAt_const _)).inv hdenom)
  · have hd : HasDerivAt (cauchyPDFReal m γ)
        (Real.pi⁻¹ * (γ : ℝ) * (-(2 * (x - m)) / ((x - m) ^ 2 + (γ : ℝ) ^ 2) ^ 2)) x := by
      rw [funext (cauchyPDFReal_def m γ)]
      let q : ℝ → ℝ := fun t ↦ (t - m) ^ 2 + (γ : ℝ) ^ 2
      have hq : HasDerivAt q (2 * (x - m)) x := by
        simpa [q, two_mul] using ((hasDerivAt_id x).sub_const m).pow 2 |>.add_const ((γ : ℝ) ^ 2)
      have hq_ne : q x ≠ 0 := by dsimp [q]; positivity
      exact (hq.inv hq_ne).const_mul (Real.pi⁻¹ * (γ : ℝ))
    rw [hd.deriv, cauchyPDFReal_def]
    have hpi_nn : 0 ≤ Real.pi⁻¹ * (γ : ℝ) := by positivity
    have hq_pos : 0 < (x - m) ^ 2 + (γ : ℝ) ^ 2 := by positivity
    rw [abs_mul, abs_of_nonneg hpi_nn, abs_div, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hq_pos 2)]
    have hquad : 2 * |x - m| * (γ : ℝ) ≤ (x - m) ^ 2 + (γ : ℝ) ^ 2 := by
      have hsq : 0 ≤ (|x - m| - (γ : ℝ)) ^ 2 := sq_nonneg _
      have habs_sq : |x - m| ^ 2 = (x - m) ^ 2 := sq_abs (x - m)
      nlinarith
    have hfrac : 2 * |x - m| / ((x - m) ^ 2 + (γ : ℝ) ^ 2) ^ 2 ≤
        (γ : ℝ)⁻¹ * ((x - m) ^ 2 + (γ : ℝ) ^ 2)⁻¹ := by
      rw [← one_div, ← one_div ((x - m) ^ 2 + (γ : ℝ) ^ 2), one_div_mul_one_div,
        div_le_div_iff₀ (pow_pos hq_pos 2) (mul_pos hγ_pos hq_pos)]
      nlinarith
    calc
      Real.pi⁻¹ * (γ : ℝ) * (2 * |x - m| / ((x - m) ^ 2 + (γ : ℝ) ^ 2) ^ 2)
          ≤ Real.pi⁻¹ * (γ : ℝ) * ((γ : ℝ)⁻¹ * ((x - m) ^ 2 + (γ : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hfrac hpi_nn
      _ = (γ : ℝ)⁻¹ * (Real.pi⁻¹ * (γ : ℝ) * ((x - m) ^ 2 + (γ : ℝ) ^ 2)⁻¹) := by ring

end LogLipschitzDensityBridge

/-! ### Unit-step adjacency sharpness counterexample -/

section UnitStepSharpness

private noncomputable def stepTailExponent (x : ℝ) : ℝ :=
  if |x| < 1 / 20 then 0 else |x| / 2 + 19 / 40

private lemma measurable_stepTailExponent : Measurable stepTailExponent :=
  Measurable.ite (isOpen_lt continuous_abs continuous_const).measurableSet measurable_const
    ((continuous_abs.measurable.div_const 2).add_const (19 / 40))

private lemma stepTailExponent_neg (x : ℝ) : stepTailExponent (-x) = stepTailExponent x := by
  simp [stepTailExponent]

private lemma abs_stepTailExponent_sub_le_one {x y : ℝ} (hxy : |x - y| ≤ 1) :
    |stepTailExponent x - stepTailExponent y| ≤ 1 := by
  have hab : |(|x| - |y|)| ≤ 1 := (abs_abs_sub_abs_le_abs_sub x y).trans hxy
  obtain ⟨h1, h2⟩ := abs_le.mp hab
  have ha0 : 0 ≤ |x| := abs_nonneg x
  have hb0 : 0 ≤ |y| := abs_nonneg y
  dsimp only [stepTailExponent]
  split_ifs with hx hy hy
  · simp
  · rw [zero_sub, abs_neg, abs_le]
    constructor <;> linarith
  · rw [sub_zero, abs_le]
    constructor <;> linarith
  · have hdiff : (|x| / 2 + 19 / 40) - (|y| / 2 + 19 / 40) = (|x| - |y|) / 2 := by ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

private noncomputable def stepTailUnnorm (x : ℝ) : ℝ :=
  Real.exp (-12 * stepTailExponent x)

private lemma stepTailUnnorm_pos (x : ℝ) : 0 < stepTailUnnorm x :=
  Real.exp_pos _

private lemma measurable_stepTailUnnorm : Measurable stepTailUnnorm :=
  (measurable_stepTailExponent.const_mul (-12)).exp

private lemma stepTailUnnorm_le_laplace (x : ℝ) :
    stepTailUnnorm x ≤ (Real.exp 1 / 3) * TauCeti.Probability.laplacePDFReal 0 (1 / 6) x := by
  have hb : (0 : ℝ) < 1 / 6 := by norm_num
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero]
  have hrew : (Real.exp 1 / 3) * ((2 * (1 / 6 : ℝ))⁻¹ * Real.exp (-|x| / (1 / 6))) =
      Real.exp (1 - 6 * |x|) := by
    have hcoeff : (Real.exp 1 / 3) * (2 * (1 / 6 : ℝ))⁻¹ = Real.exp 1 := by norm_num
    have hexp : -|x| / (1 / 6 : ℝ) = -(6 * |x|) := by ring
    rw [← mul_assoc, hcoeff, hexp, ← Real.exp_add, sub_eq_add_neg]
  rw [hrew, stepTailUnnorm, Real.exp_le_exp]
  dsimp only [stepTailExponent]
  split_ifs with hx
  · linarith
  · linarith

private lemma integrable_pow_mul_stepTailUnnorm (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n * stepTailUnnorm x) volume := by
  have hdom : Integrable
      (fun x : ℝ ↦ (Real.exp 1 / 3) *
        (TauCeti.Probability.laplacePDFReal 0 (1 / 6) x * |x - 0| ^ n)) volume := by
    have hlap := (TauCeti.Probability.integrable_laplaceMeasure_iff 0 (1 / 6)
      (g := fun x : ℝ ↦ |x - 0| ^ n)).mp
      (TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1 / 6) 0 n)
    simpa [smul_eq_mul] using hlap.const_mul (Real.exp 1 / 3)
  refine hdom.mono'
    (((continuous_abs.pow n).measurable.mul measurable_stepTailUnnorm)).aestronglyMeasurable
    (ae_of_all volume fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) n) (stepTailUnnorm_pos x).le),
    sub_zero]
  nlinarith [stepTailUnnorm_le_laplace x, pow_nonneg (abs_nonneg x) n]

/-- Unit-step adjacency sharpness counterexample: there exist $\varepsilon > 0$ and a centered
probability measure $\mu$ on $\mathbb{R}$ with finite second moment (`MemLp id 2 μ`) such that
$(u + \cdot)_* \mu \approx_{\varepsilon, 0} (v + \cdot)_* \mu$ for all unit-bounded shifts
$|u - v| \le 1$, yet $\mathrm{Var}_\mu(\mathrm{id}) < 2 / \varepsilon^2$. -/
theorem exists_unit_step_indistinguishable_variance_lt_laplace :
    ∃ (ε : ℝ) (μ : Measure ℝ), 0 < ε ∧ IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      ∫ x : ℝ, x ∂μ = 0 ∧
      (∀ u v : ℝ, |u - v| ≤ 1 → IsApproxIndistinguishable ε 0 (μ.map (u + ·)) (μ.map (v + ·))) ∧
      variance id μ < 2 / ε ^ 2 := by
  have hq_int : Integrable stepTailUnnorm volume := by
    simpa using integrable_pow_mul_stepTailUnnorm 0
  let Z : ℝ := ∫ x : ℝ, stepTailUnnorm x
  have hZ_ge : 1 / 10 ≤ Z := by
    have hsub : ∫ x in Ioo (-1 / 20 : ℝ) (1 / 20), stepTailUnnorm x ≤ Z :=
      setIntegral_le_integral hq_int (ae_of_all volume fun x ↦ (stepTailUnnorm_pos x).le)
    have hconst : ∫ x in Ioo (-1 / 20 : ℝ) (1 / 20), stepTailUnnorm x = 1 / 10 := by
      have heq : EqOn stepTailUnnorm (fun _ ↦ (1 : ℝ)) (Ioo (-1 / 20 : ℝ) (1 / 20)) := by
        intro x hx
        have habs : |x| < 1 / 20 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
        simp only [stepTailUnnorm, stepTailExponent, habs, ↓reduceIte, mul_zero, Real.exp_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo heq]
      simp only [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      norm_num
    linarith
  have hZ_pos : 0 < Z := by linarith
  let p : ℝ → ℝ := fun x ↦ stepTailUnnorm x / Z
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ div_nonneg (stepTailUnnorm_pos x).le hZ_pos.le
  have hp_meas : Measurable p := measurable_stepTailUnnorm.div_const Z
  have hp_mass : ∫ x, p x = 1 := by
    dsimp only [p]
    rw [integral_div, div_self hZ_pos.ne']
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_mass hp_nn hp_mass
  have hf_meas : Measurable fun x ↦ ENNReal.ofReal (p x) := hp_meas.ennreal_ofReal
  have hf_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ⊤ :=
    ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    rw [integrable_withDensity_iff hf_meas hf_lt]
    have h2 : Integrable (fun x : ℝ ↦ (|x| ^ 2 * stepTailUnnorm x) / Z) volume :=
      (integrable_pow_mul_stepTailUnnorm 2).div_const Z
    refine h2.congr (ae_of_all volume fun x ↦ ?_)
    dsimp only [p]
    rw [ENNReal.toReal_ofReal (hp_nn x), sq_abs]
    dsimp only [p]
    ring
  have hmemLp : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq_int
  have hmean : ∫ x : ℝ, x ∂μ = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
    have heq : (fun x : ℝ ↦ (ENNReal.ofReal (p x)).toReal • x) =
        fun x : ℝ ↦ x * p x := funext fun x ↦ by
      rw [ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul, mul_comm]
    rw [heq]
    have hneg : ∫ x : ℝ, (-x) * p (-x) = ∫ x : ℝ, x * p x :=
      MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x * p x) volume
    have hodd : (fun x : ℝ ↦ (-x) * p (-x)) = fun x : ℝ ↦ -(x * p x) := funext fun x ↦ by
      simp only [p, stepTailUnnorm, stepTailExponent_neg]
      ring
    rw [hodd, integral_neg] at hneg
    linarith
  have hunit : ∀ u v : ℝ, |u - v| ≤ 1 →
      IsApproxIndistinguishable 12 0 (μ.map (u + ·)) (μ.map (v + ·)) := by
    intro u v huv
    refine isApproxIndistinguishable_map_add_withDensity_of_le hp_nn hp_mass fun y ↦ ?_
    have h1 : |(y - u) - (y - v)| ≤ 1 := by
      have hsub : (y - u) - (y - v) = -(u - v) := by ring
      rwa [hsub, abs_neg]
    have hexp1 : p (y - u) ≤ Real.exp 12 * p (y - v) := by
      have hstep := (abs_le.mp (abs_stepTailExponent_sub_le_one h1)).1
      dsimp only [p, stepTailUnnorm]
      have hle : Real.exp (-12 * stepTailExponent (y - u)) ≤
          Real.exp 12 * Real.exp (-12 * stepTailExponent (y - v)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      calc
        Real.exp (-12 * stepTailExponent (y - u)) / Z
            ≤ (Real.exp 12 * Real.exp (-12 * stepTailExponent (y - v))) / Z :=
          div_le_div_of_nonneg_right hle hZ_pos.le
        _ = Real.exp 12 * (Real.exp (-12 * stepTailExponent (y - v)) / Z) :=
          mul_div_assoc _ _ _
    have hexp2 : p (y - v) ≤ Real.exp 12 * p (y - u) := by
      have hstep := (abs_le.mp (abs_stepTailExponent_sub_le_one h1)).2
      dsimp only [p, stepTailUnnorm]
      have hle : Real.exp (-12 * stepTailExponent (y - v)) ≤
          Real.exp 12 * Real.exp (-12 * stepTailExponent (y - u)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      calc
        Real.exp (-12 * stepTailExponent (y - v)) / Z
            ≤ (Real.exp 12 * Real.exp (-12 * stepTailExponent (y - u))) / Z :=
          div_le_div_of_nonneg_right hle hZ_pos.le
        _ = Real.exp 12 * (Real.exp (-12 * stepTailExponent (y - u)) / Z) :=
          mul_div_assoc _ _ _
    exact ⟨hexp1, hexp2⟩
  have hvar_lt : variance id μ < 2 / 12 ^ 2 := by
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable hmean,
      integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
    have heq : (∫ x : ℝ, (ENNReal.ofReal (p x)).toReal • (id x ^ 2)) =
        (∫ x : ℝ, x ^ 2 * stepTailUnnorm x) / Z := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul, id_eq]
      dsimp only [p]
      ring
    rw [heq]
    let g₁ : ℝ → ℝ := (Ioo (-1 / 20 : ℝ) (1 / 20)).indicator fun _ ↦ (1 / 400 : ℝ)
    let g₂ : ℝ → ℝ := fun x ↦
      (Real.exp (-5) / 3) * (TauCeti.Probability.laplacePDFReal 0 (1 / 6) x * x ^ 2)
    have hg₁_int : Integrable g₁ volume :=
      (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ioo
    have hg₂_int : Integrable g₂ volume := by
      have hlap := (TauCeti.Probability.integrable_laplaceMeasure_iff 0 (1 / 6)
        (g := fun x : ℝ ↦ |x - 0| ^ 2)).mp
        (TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1 / 6) 0 2)
      simpa [g₂, smul_eq_mul, sq_abs] using hlap.const_mul (Real.exp (-5) / 3)
    have hq2_int : Integrable (fun x : ℝ ↦ x ^ 2 * stepTailUnnorm x) volume := by
      simpa [sq_abs] using integrable_pow_mul_stepTailUnnorm 2
    have hpt : ∀ x : ℝ, x ^ 2 * stepTailUnnorm x ≤ g₁ x + g₂ x := by
      intro x
      have hb : (0 : ℝ) < 1 / 6 := by norm_num
      have hg₂_nonneg : 0 ≤ g₂ x := by
        dsimp only [g₂]
        exact mul_nonneg (by positivity)
          (mul_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 (1 / 6) x) (sq_nonneg x))
      by_cases hx : x ∈ Ioo (-1 / 20 : ℝ) (1 / 20)
      · have habs : |x| < 1 / 20 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
        have hsq : x ^ 2 ≤ 1 / 400 := by nlinarith [hx.1, hx.2]
        have hq1 : stepTailUnnorm x = 1 := by
          simp only [stepTailUnnorm, stepTailExponent, habs, ↓reduceIte, mul_zero, Real.exp_zero]
        simp only [g₁, indicator_of_mem hx, hq1, mul_one]
        linarith
      · have habs : ¬ |x| < 1 / 20 := by
          intro hlt
          obtain ⟨h1, h2⟩ := abs_lt.mp hlt
          exact hx ⟨by linarith, h2⟩
        have hg₁_zero : g₁ x = 0 := indicator_of_notMem hx _
        have hq_tail : stepTailUnnorm x ≤
            (Real.exp (-5) / 3) * TauCeti.Probability.laplacePDFReal 0 (1 / 6) x := by
          rw [TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero]
          have hrew : (Real.exp (-5) / 3) * ((2 * (1 / 6 : ℝ))⁻¹ * Real.exp (-|x| / (1 / 6))) =
              Real.exp (-5 - 6 * |x|) := by
            have hcoeff : (Real.exp (-5) / 3) * (2 * (1 / 6 : ℝ))⁻¹ = Real.exp (-5) := by norm_num
            have hexp : -|x| / (1 / 6 : ℝ) = -(6 * |x|) := by ring
            rw [← mul_assoc, hcoeff, hexp, ← Real.exp_add, sub_eq_add_neg]
          rw [hrew, stepTailUnnorm, Real.exp_le_exp]
          simp only [stepTailExponent, habs, ↓reduceIte]
          linarith
        rw [hg₁_zero, zero_add]
        dsimp only [g₂]
        calc
          x ^ 2 * stepTailUnnorm x
              ≤ x ^ 2 * ((Real.exp (-5) / 3) *
                  TauCeti.Probability.laplacePDFReal 0 (1 / 6) x) :=
            mul_le_mul_of_nonneg_left hq_tail (sq_nonneg x)
          _ = (Real.exp (-5) / 3) *
                (TauCeti.Probability.laplacePDFReal 0 (1 / 6) x * x ^ 2) := by ring
    have hint_le : ∫ x : ℝ, x ^ 2 * stepTailUnnorm x ≤ ∫ x : ℝ, (g₁ x + g₂ x) :=
      integral_mono hq2_int (hg₁_int.add hg₂_int) hpt
    rw [integral_add hg₁_int hg₂_int] at hint_le
    have hg₁_eval : ∫ x : ℝ, g₁ x = 1 / 4000 := by
      dsimp only [g₁]
      rw [integral_indicator measurableSet_Ioo]
      simp only [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      norm_num
    have hg₂_eval : ∫ x : ℝ, g₂ x = Real.exp (-5) / 54 := by
      dsimp only [g₂]
      rw [integral_const_mul]
      have hlap := integral_sq_sub_laplaceMeasure (by norm_num : (0 : ℝ) < 1 / 6) 0
      rw [TauCeti.Probability.integral_laplaceMeasure_eq] at hlap
      simp only [sub_zero, smul_eq_mul] at hlap
      rw [hlap]
      ring
    have hexp5 : Real.exp (-5) ≤ 1 / 32 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he5 : (32 : ℝ) ≤ Real.exp 5 := by
        calc
          (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
          _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he5
    have hnum_lt : ∫ x : ℝ, x ^ 2 * stepTailUnnorm x < 1 / 1000 := by
      linarith [hint_le, hg₁_eval, hg₂_eval, hexp5]
    have hdiv_le : (∫ x : ℝ, x ^ 2 * stepTailUnnorm x) / Z < (1 / 1000) / (1 / 10) := by
      have hq2_nn : 0 ≤ ∫ x : ℝ, x ^ 2 * stepTailUnnorm x :=
        integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (stepTailUnnorm_pos x).le
      calc
        (∫ x : ℝ, x ^ 2 * stepTailUnnorm x) / Z
            ≤ (∫ x : ℝ, x ^ 2 * stepTailUnnorm x) / (1 / 10) :=
          div_le_div_of_nonneg_left hq2_nn (by norm_num) hZ_ge
        _ < (1 / 1000) / (1 / 10) :=
          div_lt_div_of_pos_right hnum_lt (by norm_num)
    linarith
  exact ⟨12, μ, by norm_num, hμ_prob, hmemLp, hmean, hunit, hvar_lt⟩

/-- Unit-step shift indistinguishability is strictly weaker than metric shift
indistinguishability: there exist $\varepsilon > 0$ and a probability measure $\mu$ on $\mathbb{R}$
satisfying $(u + \cdot)_* \mu \approx_{\varepsilon, 0} (v + \cdot)_* \mu$ for all $|u - v| \le 1$
that is not $\varepsilon$-metric-shift-indistinguishable. -/
theorem exists_unit_step_not_isMetricShiftIndistinguishable :
    ∃ (ε : ℝ) (μ : Measure ℝ), 0 < ε ∧ IsProbabilityMeasure μ ∧
      (∀ u v : ℝ, |u - v| ≤ 1 → IsApproxIndistinguishable ε 0 (μ.map (u + ·)) (μ.map (v + ·))) ∧
      ¬ IsMetricShiftIndistinguishable ε μ := by
  obtain ⟨ε, μ, hε, hprob, hL2, _, hunit, hvar⟩ :=
    exists_unit_step_indistinguishable_variance_lt_laplace
  refine ⟨ε, μ, hε, hprob, hunit, fun hμ ↦ ?_⟩
  exact not_le_of_gt hvar (hμ.two_div_sq_le_variance hε hL2)

end UnitStepSharpness

end InformationTheory
