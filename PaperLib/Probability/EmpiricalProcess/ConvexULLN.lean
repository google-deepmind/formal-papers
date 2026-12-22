/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Convex Uniform Laws of Large Numbers (Shapiro–Dentcheva–Ruszczyński Theorem 7.48)

Uniform laws of large numbers for convex random integrands $F : E \times \Xi \to \mathbb{R}$ on
real normed and proper spaces: quantitative Lipschitz bounds on closed balls and compact subsets of
open domains, integrable Lipschitz envelopes, convexity and continuity of the expectation functional
$x \mapsto \mathbb{E}_P[F(x, \eta)]$, finite $L^1(P)$ bracketing numbers and Glivenko–Cantelli
convergence over compact sets, simultaneous almost-sure uniform convergence across all compact
subsets and diverging sample-size trajectories (variable-sample-size ULLN), and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.lipschitz_on_closedBall_of_convexOn`,
  `ProbabilityTheory.exists_lipschitzEnvelope_on_closedBall_of_ball`,
  `ProbabilityTheory.exists_lipschitzEnvelope_on_closedBall`,
  `ProbabilityTheory.exists_lipschitzEnvelope_on_isCompact`: quantitative Lipschitz bounds and
  nonnegative $P$-integrable Lipschitz envelopes on closed balls and compact subsets of open sets.
- `ProbabilityTheory.integrable_of_convexDom`,
  `ProbabilityTheory.convexOn_integral`,
  `ProbabilityTheory.convexOn_integral_of_convexDom`,
  `ProbabilityTheory.continuousOn_integral_of_convexOn_dominated`,
  `ProbabilityTheory.continuous_integral_of_convexDom`: $L^1(P)$-integrability, convexity, and
  continuity of the expectation function $x \mapsto \int F(x, \eta)\,\mathrm{d}P(\eta)$.
- `ProbabilityTheory.bracketingNumber_image_lt_top_of_convexOn`,
  `ProbabilityTheory.isGlivenkoCantelliAlong_of_convexOn`,
  `ProbabilityTheory.isGlivenkoCantelli_of_convexOn`,
  `ProbabilityTheory.ae_tendsto_sSup_empirical_sub_integral_of_convexOn`,
  `ProbabilityTheory.ae_tendsto_sSup_empirical_sub_integral_infinitePi_of_convexOn`:
  finite $L^1(P)$ bracketing numbers and Glivenko–Cantelli theorems on compact subsets of open
  convexity domains.
- `ProbabilityTheory.bracketingNumber_image_lt_top_of_convexDom`,
  `ProbabilityTheory.isGlivenkoCantelliAlong_of_convexDom`,
  `ProbabilityTheory.isGlivenkoCantelli_of_convexDom`: compact-set Glivenko–Cantelli theorems under
  compact-set integrable domination on proper spaces.
- `ProbabilityTheory.ae_forall_isCompact_tendsto_empiricalSupDiscrepancy`,
  `ProbabilityTheory.ae_forall_isCompact_tendsto_empiricalSupDiscrepancy_vss`,
  `ProbabilityTheory.ae_forall_isCompact_tendsto_empiricalSupDiscrepancy_vss_of_pos`:
  simultaneous almost-sure convergence over all compact subsets $S \subseteq E$ and all diverging
  sample-size schedules $N(k) \to \infty$ on a single full-measure event.
- `ProbabilityTheory.exists_convexULLN_integrability_sharpness`: sharpness counterexample
  $F(x, \eta) = x \eta^{-1}$ on $\mathrm{Uniform}(0, 1)$ showing failure of ULLN on $[0, 1]$
  when compact-set integrable domination is dropped.

## References

* A. Shapiro, *Asymptotic properties of statistical estimators in stochastic programming*,
  Ann. Statist. **17** (1989), 841–858, doi:10.1214/aos/1176347146.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming: Modeling and
  Theory* (2nd ed.), SIAM (2014), Theorem 7.48, doi:10.1137/1.9781611973433.
* R. T. Rockafellar, *Convex Analysis*, Princeton Univ. Press (1970),
  doi:10.1515/9781400873173.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer
  (1996), doi:10.1007/978-1-4757-2545-2.
* Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic, *Spectral Projected Subgradient Method
  for Nonsmooth Convex Optimization Problems*, arXiv:2203.12681 (2022) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Convex Lipschitz Bounds and Integrable Envelopes -/

section ConvexLipschitzBall

/-- A convex function $f : E \to \mathbb{R}$ on $B(0, R + 2)$ ($R \ge 0$) bounded in magnitude by
$M \ge 0$ on $B(0, R + 2)$ is $(2M)$-Lipschitz on the closed ball $\overline{B}(0, R)$. -/
theorem lipschitz_on_closedBall_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {R M : ℝ} (_hR : 0 ≤ R) (hM : 0 ≤ M)
    (hconv : ConvexOn ℝ (Metric.ball (0 : E) (R + 2)) f)
    (hbdd : ∀ x ∈ Metric.ball (0 : E) (R + 2), |f x| ≤ M) :
    ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      |f x - f y| ≤ 2 * M * dist x y := by
  have hlip := hconv.lipschitzOnWith_of_abs_le zero_lt_one
    fun a ha ↦ hbdd a (Metric.mem_ball.mpr ha)
  intro x hx y hy
  have hx_ball : x ∈ Metric.ball (0 : E) ((R + 2) - 1) :=
    Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hx])
  have hy_ball : y ∈ Metric.ball (0 : E) ((R + 2) - 1) :=
    Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hy])
  have hdist := hlip.dist_le_mul x hx_ball y hy_ball
  rw [Real.dist_eq, div_one, Real.coe_toNNReal _ (mul_nonneg zero_le_two hM)] at hdist
  exact hdist

/-- Given convexity in $x \in E$ and an integrable dominating bound $h$ on $\overline{B}(0, R + 2)$,
$L(\eta) := 2 \max(0, h(\eta))$ is a nonnegative $P$-integrable Lipschitz envelope for $F$ on
$\overline{B}(0, R)$. -/
theorem exists_lipschitzEnvelope_on_closedBall_of_ball {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ξ] (P : Measure Ξ) (F : E → Ξ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∃ h : Ξ → ℝ, Integrable h P ∧
      ∀ x ∈ Metric.closedBall (0 : E) (R + 2), ∀ η, |F x η| ≤ h η) :
    ∃ L : Ξ → ℝ, Integrable L P ∧ (∀ η, 0 ≤ L η) ∧
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R, ∀ η,
        |F x η - F y η| ≤ L η * dist x y := by
  obtain ⟨h, hh_int, hh_dom⟩ := hdom
  refine ⟨fun η ↦ 2 * max 0 (h η), ((integrable_zero Ξ ℝ P).sup hh_int).const_mul 2,
    fun η ↦ mul_nonneg zero_le_two (le_max_left 0 (h η)), fun x hx y hy η ↦ ?_⟩
  exact lipschitz_on_closedBall_of_convexOn hR (le_max_left 0 (h η))
    ((hconv η).subset (Set.subset_univ _) (convex_ball (0 : E) (R + 2)))
    (fun z hz ↦ (hh_dom z (Metric.ball_subset_closedBall hz) η).trans (le_max_right 0 (h η)))
    x hx y hy

/-- On a proper normed space $E$, convexity in $x$ together with compact-set integrable domination
yields a nonnegative $P$-integrable Lipschitz envelope $L : \Xi \to \mathbb{R}$ on every closed
ball $\overline{B}(0, R)$ ($R \ge 0$). -/
theorem exists_lipschitzEnvelope_on_closedBall {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace Ξ] (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : Ξ → ℝ, Integrable L P ∧ (∀ η, 0 ≤ L η) ∧
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R, ∀ η,
        |F x η - F y η| ≤ L η * dist x y :=
  exists_lipschitzEnvelope_on_closedBall_of_ball P F hR hconv
    (hdom (Metric.closedBall (0 : E) (R + 2)) (isCompact_closedBall (0 : E) (R + 2)))

/-- **Uniform Lipschitz envelope on compact subsets of open domains**: if $U \subseteq E$ is open in
a real normed space, $K \subseteq U$ is compact, $x \mapsto F(x, \eta)$ is convex on $U$ for each
$\eta \in \Xi$, and $|F(x, \eta)| \le G(\eta)$ on $U$, then there exists $L > 0$ such that
$|F(x, \eta) - F(y, \eta)| \le (L \cdot G(\eta))\,\mathrm{dist}(x, y)$ for all $x, y \in K$ and
$\eta \in \Xi$. -/
theorem exists_lipschitzEnvelope_on_isCompact {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ}
    (hconv : ∀ η : Ξ, ConvexOn ℝ U (fun x ↦ F x η))
    (hdom : ∀ x ∈ U, ∀ η : Ξ, |F x η| ≤ G η) :
    ∃ L > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, ∀ η : Ξ,
      |F x η - F y η| ≤ (L * G η) * dist x y := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨4 / δ, by positivity, fun x hx y hy η ↦ ?_⟩
  have hGη : 0 ≤ G η := (abs_nonneg (F x η)).trans (hdom x (hKU hx) η)
  rcases lt_or_ge (dist x y) (δ / 2) with hlt | hge
  · have hball : Metric.ball x δ ⊆ U :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_cthickening hx δ)).trans hKδ
    have hlip := ((hconv η).subset hball (convex_ball x δ)).lipschitzOnWith_of_abs_le
      (half_pos hδ) fun z hz ↦ hdom z (hball (Metric.mem_ball.mpr hz)) η
    have hx_ball : x ∈ Metric.ball x (δ - δ / 2) :=
      Metric.mem_ball_self (by linarith)
    have hy_ball : y ∈ Metric.ball x (δ - δ / 2) :=
      Metric.mem_ball.mpr (by rw [dist_comm]; linarith)
    have hdist := hlip.dist_le_mul x hx_ball y hy_ball
    have hnn : 0 ≤ 2 * G η / (δ / 2) := by positivity
    rw [Real.dist_eq, Real.coe_toNNReal _ hnn] at hdist
    have hcoef : 2 * G η / (δ / 2) = 4 / δ * G η := by ring
    rwa [hcoef] at hdist
  · have hsub : |F x η - F y η| ≤ 2 * G η := by
      calc |F x η - F y η| ≤ |F x η| + |F y η| := abs_sub _ _
        _ ≤ G η + G η := add_le_add (hdom x (hKU hx) η) (hdom y (hKU hy) η)
        _ = 2 * G η := by ring
    have hmul : 2 * G η ≤ (4 / δ * G η) * dist x y := by
      calc 2 * G η = (4 / δ * G η) * (δ / 2) := by field_simp [hδ.ne']; ring
        _ ≤ (4 / δ * G η) * dist x y := mul_le_mul_of_nonneg_left hge (by positivity)
    exact hsub.trans hmul

end ConvexLipschitzBall

/-! ### Expectation Integrability, Convexity, and Continuity -/

section ConvexExpectationRegularity

private theorem integrable_of_abs_le_on {E Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {S U : Set E} (hSU : S ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ}
    (hG_int : Integrable G P) (hmeas : ∀ x ∈ S, AEMeasurable (fun η ↦ F x η) P)
    (hdom : ∀ x ∈ U, ∀ η : Ξ, |F x η| ≤ G η) :
    ∀ x ∈ S, Integrable (fun η ↦ F x η) P := fun x hx ↦
  hG_int.mono' (hmeas x hx).aestronglyMeasurable
    (ae_of_all P fun η ↦ (Real.norm_eq_abs (F x η)).trans_le (hdom x (hSU hx) η))

/-- Under $P$-a.e. measurability and compact-set integrable domination, $F(x, \cdot) \in L^1(P)$
for every $x \in E$. -/
theorem integrable_of_convexDom {E Ξ : Type*} [TopologicalSpace E]
    [MeasurableSpace Ξ] (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η) :
    ∀ x : E, Integrable (F x) P := by
  intro x
  obtain ⟨h, hh_int, hh_dom⟩ := hdom {x} isCompact_singleton
  exact hh_int.mono' (hmeas x).aestronglyMeasurable
    (ae_of_all P fun η ↦ (Real.norm_eq_abs (F x η)).trans_le (hh_dom x rfl η))

/-- Convexity of the expectation function $x \mapsto \int F(x, \eta)\,\mathrm{d}P(\eta)$ on a
convex set $U \subseteq E$ when each $F(\cdot, \eta)$ is convex on $U$ and $P$-integrable at
every $x \in U$. -/
theorem convexOn_integral {E Ξ : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Ξ]
    {P : Measure Ξ} {U : Set E} (hU : Convex ℝ U) {F : E → Ξ → ℝ}
    (hconv : ∀ η : Ξ, ConvexOn ℝ U (fun x ↦ F x η))
    (hint : ∀ x ∈ U, Integrable (fun η ↦ F x η) P) :
    ConvexOn ℝ U (fun x ↦ ∫ η, F x η ∂P) := by
  refine ⟨hU, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ U := hU hx hy ha hb hab
  have hcomb : (fun η ↦ F (a • x + b • y) η) ≤ (fun η ↦ a * F x η + b * F y η) := fun η ↦ by
    simpa [smul_eq_mul] using (hconv η).2 hx hy ha hb hab
  have hint_rhs : Integrable (fun η ↦ a * F x η + b * F y η) P :=
    ((hint x hx).const_mul a).add ((hint y hy).const_mul b)
  calc
    ∫ η, F (a • x + b • y) η ∂P ≤ ∫ η, (a * F x η + b * F y η) ∂P :=
      integral_mono (hint _ hmem) hint_rhs hcomb
    _ = a * ∫ η, F x η ∂P + b * ∫ η, F y η ∂P := by
      rw [integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b),
        integral_const_mul, integral_const_mul]

/-- The expectation function $x \mapsto \int F(x, \eta)\,\mathrm{d}P(\eta)$ is convex on $E$. -/
theorem convexOn_integral_of_convexDom {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η) :
    ConvexOn ℝ Set.univ (fun x ↦ ∫ η, F x η ∂P) :=
  convexOn_integral convex_univ hconv fun x _ ↦ integrable_of_convexDom P F hmeas hdom x

/-- Continuity of the expectation $x \mapsto \int F(x, \eta)\,\mathrm{d}P(\eta)$ on an open set
$U \subseteq E$ in any real normed space under convex integrable domination on $U$. -/
theorem continuousOn_integral_of_convexOn_dominated {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ξ] {P : Measure Ξ} {U : Set E} (hU : IsOpen U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ η : Ξ, ConvexOn ℝ U (fun x ↦ F x η))
    (hmeas : ∀ x ∈ U, AEMeasurable (fun η ↦ F x η) P)
    (hdom : ∀ x ∈ U, ∀ η : Ξ, |F x η| ≤ G η) :
    ContinuousOn (fun x ↦ ∫ η, F x η ∂P) U := by
  have hint := integrable_of_abs_le_on Subset.rfl hG_int hmeas hdom
  intro x hx
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.1 hU x hx
  let M : ℝ := (4 / r) * ∫ η, G η ∂P
  have hG_nonneg : ∀ η, 0 ≤ G η := fun η ↦ (abs_nonneg (F x η)).trans (hdom x hx η)
  have hM_nonneg : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg hG_nonneg)
  refine Metric.continuousWithinAt_iff.2 fun ε hε ↦ ?_
  let δ : ℝ := min (r / 2) (ε / (M + 1))
  have hδ : 0 < δ := lt_min (half_pos hr) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y hyU hy_dist ↦ ?_⟩
  have hy_ball : y ∈ Metric.ball x (r - r / 2) :=
    Metric.mem_ball.mpr (by linarith [hy_dist.trans_le (min_le_left (r / 2) (ε / (M + 1)))])
  have hx_ball : x ∈ Metric.ball x (r - r / 2) := Metric.mem_ball_self (by linarith)
  have hsub_int : (∫ η, F y η ∂P) - (∫ η, F x η ∂P) = ∫ η, (F y η - F x η) ∂P :=
    (integral_sub (hint y hyU) (hint x hx)).symm
  rw [Real.dist_eq, hsub_int]
  have hnorm_int : ‖∫ η, (F y η - F x η) ∂P‖ ≤ ∫ η, ‖F y η - F x η‖ ∂P :=
    norm_integral_le_integral_norm _
  have hpt : ∀ η, |F y η - F x η| ≤ ((4 / r) * G η) * dist y x := fun η ↦ by
    have hlip := ((hconv η).subset hball_sub (convex_ball x r)).lipschitzOnWith_of_abs_le
      (half_pos hr) fun z hz ↦ hdom z (hball_sub (Metric.mem_ball.mpr hz)) η
    have hdist := hlip.dist_le_mul y hy_ball x hx_ball
    have hnn : 0 ≤ 2 * G η / (r / 2) :=
      div_nonneg (mul_nonneg zero_le_two (hG_nonneg η)) (half_pos hr).le
    rw [Real.dist_eq, Real.coe_toNNReal _ hnn] at hdist
    have hcoef : 2 * G η / (r / 2) = 4 / r * G η := by ring
    rwa [hcoef] at hdist
  have hint_bnd : ∫ η, ‖F y η - F x η‖ ∂P ≤ ∫ η, ((4 / r) * G η) * dist y x ∂P := by
    refine integral_mono ((hint y hyU).sub (hint x hx)).norm
      ((hG_int.const_mul (4 / r)).mul_const _) fun η ↦ ?_
    simpa only [Real.norm_eq_abs] using hpt η
  have hcalc : ∫ η, ((4 / r) * G η) * dist y x ∂P = M * dist y x := by
    rw [integral_mul_const, integral_const_mul]
  have hle : M * dist y x < ε := by
    have h1 : dist y x < ε / (M + 1) := hy_dist.trans_le (min_le_right _ _)
    calc
      M * dist y x ≤ M * (ε / (M + 1)) := by gcongr
      _ < (M + 1) * (ε / (M + 1)) := by
          have : 0 < ε / (M + 1) := div_pos hε (by positivity)
          linarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  simpa only [Real.norm_eq_abs] using hnorm_int.trans_lt (hint_bnd.trans_lt (hcalc ▸ hle))

/-- In finite dimensions, the expectation function $x \mapsto \int F(x, \eta)\,\mathrm{d}P(\eta)$
is continuous on $E$. -/
theorem continuous_integral_of_convexDom {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ξ] (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η) :
    Continuous (fun x ↦ ∫ η, F x η ∂P) :=
  (convexOn_integral_of_convexDom P F hmeas hconv hdom).locallyLipschitz.continuous

end ConvexExpectationRegularity

/-! ### Bracketing Glivenko–Cantelli on Open Domains and Compact Exhaustions -/

section ConvexBracketingULLN

/-- Finite $L^1(P)$-bracketing entropy for $F(K) = \{F(x, \cdot) : x \in K\}$ when $F(\cdot, \eta)$
is convex on an open set $U \supseteq K$ ($K$ compact) in a real normed space and dominated on $U$
by $G \in L^1(P)$. -/
theorem bracketingNumber_image_lt_top_of_convexOn {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ξ] {P : Measure Ξ} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ η : Ξ, ConvexOn ℝ U (fun x ↦ F x η))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun η ↦ F x η) P)
    (hdom : ∀ x ∈ U, ∀ η : Ξ, |F x η| ≤ G η) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε ((fun x η ↦ F x η) '' K) < ⊤ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [bracketingNumber_empty]
  obtain ⟨L, hL, hlip⟩ := exists_lipschitzEnvelope_on_isCompact hU hK hKU hconv hdom
  have hLG_nonneg : ∀ η, 0 ≤ L * G η := fun η ↦
    mul_nonneg hL.le ((abs_nonneg (F x₀ η)).trans (hdom x₀ (hKU hx₀) η))
  exact bracketingNumber_image_lt_top_of_lipschitz (hG_int.const_mul L) hLG_nonneg
    hK.totallyBounded (integrable_of_abs_le_on hKU hG_int hmeas hdom) hlip hε

/-- **Convex Uniform Law of Large Numbers (open-domain sequence form)**: along any pairwise
independent sequence $X_n : \Omega \to \Xi$ with common law $P$, $F(K)$ is $P$-Glivenko–Cantelli
along $X$ for every compact $K \subseteq U$. -/
theorem isGlivenkoCantelliAlong_of_convexOn {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ξ} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ η : Ξ, ConvexOn ℝ U (fun x ↦ F x η))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun η ↦ F x η) P)
    (hdom : ∀ x ∈ U, ∀ η : Ξ, |F x η| ≤ G η)
    {μ : Measure Ω} {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P ((fun x η ↦ F x η) '' K) μ X :=
  isGlivenkoCantelliAlong_of_bracketingNumber_lt_top
    (by rintro _ ⟨x, hx, rfl⟩; exact hmeas x hx)
    (fun _ hε ↦ bracketingNumber_image_lt_top_of_convexOn hU hK hKU hG_int hconv hmeas hdom hε)
    hX hmap hindep

/-- **Convex Uniform Law of Large Numbers (open-domain product-space form)** on
$P^{\otimes \mathbb{N}}$. -/
theorem isGlivenkoCantelli_of_convexOn {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P] {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ η : Ξ, ConvexOn ℝ U (fun x ↦ F x η))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun η ↦ F x η) P)
    (hdom : ∀ x ∈ U, ∀ η : Ξ, |F x η| ≤ G η) :
    IsGlivenkoCantelli P ((fun x η ↦ F x η) '' K) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (by rintro _ ⟨x, hx, rfl⟩; exact hmeas x hx)
    fun _ hε ↦ bracketingNumber_image_lt_top_of_convexOn hU hK hKU hG_int hconv hmeas hdom hε

private theorem empiricalSupDiscrepancy_image_eq_sSup {E Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {K : Set E} {F : E → Ξ → ℝ} {n : ℕ} (seq : ℕ → Ξ) :
    empiricalSupDiscrepancy P ((fun x η ↦ F x η) '' K) (fun k : Fin (n + 1) ↦ seq k) =
      sSup ((fun x : E ↦
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (seq k) -
          ∫ η, F x η ∂P|) '' K) := by
  rw [empiricalSupDiscrepancy_def, Set.image_image]
  congr 2
  ext x
  simp [empiricalExpectation_def, Fin.sum_univ_eq_sum_range (fun k ↦ F x (seq k))]

/-- Explicit uniform-supremum convergence of sample averages to expectations on compact
$K \subseteq U$ along any pairwise independent sequence $X : \mathbb{N} \to \Omega \to \Xi$ with
common law $P$. -/
theorem ae_tendsto_sSup_empirical_sub_integral_of_convexOn {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ξ} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ η : Ξ, ConvexOn ℝ U (fun x ↦ F x η))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun η ↦ F x η) P)
    (hdom : ∀ x ∈ U, ∀ η : Ξ, |F x η| ≤ G η)
    {μ : Measure Ω} {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦
        sSup ((fun x : E ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (X k ω) -
            ∫ η, F x η ∂P|) '' K))
      atTop (𝓝 0) := by
  have hgc := isGlivenkoCantelliAlong_of_convexOn hU hK hKU hG_int hconv hmeas hdom hX hmap hindep
  rw [isGlivenkoCantelliAlong_iff] at hgc
  filter_upwards [hgc] with ω hω
  exact hω.congr fun n ↦ empiricalSupDiscrepancy_image_eq_sSup (fun k ↦ X k ω)

/-- Product-space explicit uniform-supremum convergence on $P^{\otimes \mathbb{N}}$ for compact
subsets $K \subseteq U$ of an open convexity domain. -/
theorem ae_tendsto_sSup_empirical_sub_integral_infinitePi_of_convexOn {E Ξ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ η : Ξ, ConvexOn ℝ U (fun x ↦ F x η))
    (hmeas : ∀ x ∈ K, AEMeasurable (fun η ↦ F x η) P)
    (hdom : ∀ x ∈ U, ∀ η : Ξ, |F x η| ≤ G η) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto
      (fun n : ℕ ↦
        sSup ((fun x : E ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (ω k) -
            ∫ η, F x η ∂P|) '' K))
      atTop (𝓝 0) := by
  have hgc := isGlivenkoCantelli_of_convexOn hU hK hKU hG_int hconv hmeas hdom
  rw [isGlivenkoCantelli_iff] at hgc
  filter_upwards [hgc] with ω hω
  exact hω.congr fun n ↦ empiricalSupDiscrepancy_image_eq_sSup ω

/-- For every compact set $S \subseteq E$ and every scale $\varepsilon > 0$, the image class
$F(S) = \{F(x, \cdot) : x \in S\}$ has finite $L^1(P)$ bracketing number. -/
theorem bracketingNumber_image_lt_top_of_convexDom {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace Ξ] (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η)
    {S : Set E} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε (F '' S) < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hS.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hSR : S ⊆ Metric.closedBall (0 : E) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  obtain ⟨L, hL_int, hL_nonneg, hL_lip⟩ := exists_lipschitzEnvelope_on_closedBall P F hconv hdom hR
  exact bracketingNumber_image_lt_top_of_lipschitz hL_int hL_nonneg hS.totallyBounded
    (fun x _ ↦ integrable_of_convexDom P F hmeas hdom x)
    (fun x hx y hy η ↦ hL_lip x (hSR hx) y (hSR hy) η) hε

/-- **Convex Uniform Law of Large Numbers (compact-set sequence form)**: for any compact
$S \subseteq E$ and pairwise independent measurable sequence $\xi_n : \Omega \to \Xi$ with common
law $P$, the class $F(S)$ is $P$-Glivenko–Cantelli along $\xi$. -/
theorem isGlivenkoCantelliAlong_of_convexDom {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η)
    {S : Set E} (hS : IsCompact S)
    {μ : Measure Ω} {ξ : ℕ → Ω → Ξ} (hξ : ∀ n, Measurable (ξ n))
    (hmap : ∀ n, μ.map (ξ n) = P) (hindep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j) :
    IsGlivenkoCantelliAlong P (F '' S) μ ξ :=
  isGlivenkoCantelliAlong_of_bracketingNumber_lt_top
    (by rintro _ ⟨x, _, rfl⟩; exact hmeas x)
    (fun _ hε ↦ bracketingNumber_image_lt_top_of_convexDom P F hmeas hconv hdom hS hε)
    hξ hmap hindep

/-- **Convex Uniform Law of Large Numbers (product-space form)**: for every compact set
$S \subseteq E$, the class $F(S)$ is $P$-Glivenko–Cantelli on $P^{\otimes \mathbb{N}}$. -/
theorem isGlivenkoCantelli_of_convexDom {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (F : E → Ξ → ℝ) (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η)
    {S : Set E} (hS : IsCompact S) :
    IsGlivenkoCantelli P (F '' S) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (by rintro _ ⟨x, _, rfl⟩; exact hmeas x)
    fun _ hε ↦ bracketingNumber_image_lt_top_of_convexDom P F hmeas hconv hdom hS hε

end ConvexBracketingULLN

/-! ### Simultaneous Compact Exhaustion and Variable-Sample-Size ULLN -/

section SimultaneousAndVSS

/-- **Simultaneous Convex ULLN across all compact subsets** (Shapiro–Dentcheva–Ruszczyński
Theorem 7.48): exhausting $E = \bigcup_{m \in \mathbb{N}} \overline{B}(0, m)$ yields a single
$\mu$-full-measure event on which $\sup_{x \in S} |\hat{P}_{\xi(\omega), n} F(x, \cdot) -
\mathbb{E}_P[F(x, \cdot)]| \to 0$ simultaneously for every compact subset $S \subseteq E$. -/
theorem ae_forall_isCompact_tendsto_empiricalSupDiscrepancy {E Ξ Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η)
    {μ : Measure Ω} {ξ : ℕ → Ω → Ξ} (hξ : ∀ n, Measurable (ξ n))
    (hmap : ∀ n, μ.map (ξ n) = P) (hindep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j) :
    ∀ᵐ ω ∂μ, ∀ S : Set E, IsCompact S → Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P (F '' S) (fun i : Fin (n + 1) ↦ ξ i ω))
      atTop (𝓝 0) := by
  let B : ℕ → Set E := fun m ↦ Metric.closedBall (0 : E) (m : ℝ)
  have hB_comp : ∀ m : ℕ, IsCompact (B m) := fun m ↦ isCompact_closedBall (0 : E) (m : ℝ)
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalSupDiscrepancy P (F '' B m) (fun i : Fin (n + 1) ↦ ξ i ω))
      atTop (𝓝 0) := fun m ↦
    isGlivenkoCantelliAlong_iff.mp
      (isGlivenkoCantelliAlong_of_convexDom P F hmeas hconv hdom (hB_comp m) hξ hmap hindep)
  have hcov_m : ∀ m : ℕ, ∃ cov, IsBracketingCover P 1 (F '' B m) cov := fun m ↦
    bracketingNumber_lt_top_iff.mp
      (bracketingNumber_image_lt_top_of_convexDom P F hmeas hconv hdom (hB_comp m) zero_lt_one)
  filter_upwards [ae_all_iff.mpr hae_m] with ω hω S hS
  obtain ⟨R, hSR⟩ := hS.isBounded.subset_closedBall (0 : E)
  obtain ⟨m, hm⟩ := exists_nat_ge R
  have hSB : S ⊆ B m := hSR.trans (Metric.closedBall_subset_closedBall hm)
  obtain ⟨cov, hcov⟩ := hcov_m m
  have hbdd : ∀ n : ℕ, BddAbove
      ((fun f ↦ |empiricalExpectation (fun i : Fin (n + 1) ↦ ξ i ω) f - ∫ a, f a ∂P|) ''
        (F '' B m)) := fun n ↦
    bddAbove_empiricalSupDiscrepancy_of_isBracketingCover hcov
      (by rintro _ ⟨x, _, rfl⟩; exact hmeas x) (fun i : Fin (n + 1) ↦ ξ i ω)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω m)
    (fun n ↦ empiricalSupDiscrepancy_nonneg _ _ _)
    (fun n ↦ empiricalSupDiscrepancy_mono (Set.image_mono hSB) (hbdd n))

/-- **Variable-Sample-Size (VSS) Convex ULLN**: on the same $\mu$-full-measure event, uniform
convergence holds simultaneously for every compact $S \subseteq E$ and every sample-size
trajectory $N : \mathbb{N} \to \mathbb{N}$ with $N(k) \to \infty$ (indexed by `Fin ((N k - 1) + 1)`
so positive sample sizes require no side condition). -/
theorem ae_forall_isCompact_tendsto_empiricalSupDiscrepancy_vss {E Ξ Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η)
    {μ : Measure Ω} {ξ : ℕ → Ω → Ξ} (hξ : ∀ n, Measurable (ξ n))
    (hmap : ∀ n, μ.map (ξ n) = P) (hindep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j) :
    ∀ᵐ ω ∂μ, ∀ S : Set E, IsCompact S → ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
      Tendsto
        (fun k : ℕ ↦
          empiricalSupDiscrepancy P (F '' S) (fun i : Fin ((N k - 1) + 1) ↦ ξ i ω))
        atTop (𝓝 0) := by
  filter_upwards [ae_forall_isCompact_tendsto_empiricalSupDiscrepancy
    P F hmeas hconv hdom hξ hmap hindep] with ω hω S hS N hN
  have hN_sub : Tendsto (fun k : ℕ ↦ N k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      let ⟨K, hK⟩ := tendsto_atTop_atTop.mp hN (b + 1)
      ⟨K, fun k hk ↦ Nat.le_sub_of_add_le (hK k hk)⟩
  exact (hω S hS).comp hN_sub

/-- **Variable-Sample-Size (VSS) Convex ULLN** (`Fin (N k)` form for strictly positive sample
sizes $N(k) > 0$). -/
theorem ae_forall_isCompact_tendsto_empiricalSupDiscrepancy_vss_of_pos {E Ξ Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] (P : Measure Ξ) (F : E → Ξ → ℝ)
    (hmeas : ∀ x : E, AEMeasurable (F x) P)
    (hconv : ∀ η, ConvexOn ℝ Set.univ (fun x ↦ F x η))
    (hdom : ∀ K : Set E, IsCompact K →
      ∃ h : Ξ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η)
    {μ : Measure Ω} {ξ : ℕ → Ω → Ξ} (hξ : ∀ n, Measurable (ξ n))
    (hmap : ∀ n, μ.map (ξ n) = P) (hindep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j) :
    ∀ᵐ ω ∂μ, ∀ S : Set E, IsCompact S →
      ∀ N : ℕ → ℕ, (∀ k, 0 < N k) → Tendsto N atTop atTop →
        Tendsto
          (fun k : ℕ ↦ empiricalSupDiscrepancy P (F '' S) (fun i : Fin (N k) ↦ ξ i ω))
          atTop (𝓝 0) := by
  filter_upwards [ae_forall_isCompact_tendsto_empiricalSupDiscrepancy_vss
    P F hmeas hconv hdom hξ hmap hindep] with ω hω S hS N hN_pos hN
  refine (hω S hS N hN).congr fun k ↦ ?_
  exact empiricalSupDiscrepancy_comp_equiv P (F '' S)
    (finCongr (Nat.sub_add_cancel (hN_pos k))) (fun i : Fin (N k) ↦ ξ i ω)

end SimultaneousAndVSS

/-! ### Nontrivial Positive and Integrability-Sharpness Witnesses -/

section ConvexULLNWitnesses

-- Concrete `[Nontrivial]` positive witness for the Convex ULLN on `(ℝ, Leb|_{[0, 1]})`
-- with `F x η = |x - η|`, establishing `IsGlivenkoCantelli P (F '' S)` for every compact `S`.
example :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let F : ℝ → ℝ → ℝ := fun x η ↦ |x - η|
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
      (∀ x : ℝ, Measurable (F x)) ∧
      (∀ η : ℝ, ConvexOn ℝ Set.univ (fun x ↦ F x η)) ∧
      (∀ K : Set ℝ, IsCompact K →
        ∃ h : ℝ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η) ∧
      (∀ S : Set ℝ, IsCompact S → IsGlivenkoCantelli P (F '' S)) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let F : ℝ → ℝ → ℝ := fun x η ↦ |x - η|
  have hmeas : ∀ x : ℝ, Measurable (F x) :=
    fun x ↦ continuous_abs.measurable.comp (measurable_const.sub measurable_id)
  have hconv : ∀ η : ℝ, ConvexOn ℝ Set.univ (fun x ↦ F x η) := by
    intro η
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [F]
    have hsplit : a * x + b * y - η = a * (x - η) + b * (y - η) := by
      calc
        a * x + b * y - η = a * x + b * y - (a + b) * η := by rw [hab, one_mul]
        _ = a * (x - η) + b * (y - η) := by ring
    rw [hsplit]
    calc
      |a * (x - η) + b * (y - η)| ≤ |a * (x - η)| + |b * (y - η)| := abs_add_le _ _
      _ = a * |x - η| + b * |y - η| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a • |x - η| + b • |y - η| := rfl
  have hdom : ∀ K : Set ℝ, IsCompact K →
      ∃ h : ℝ → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η, |F x η| ≤ h η := by
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨fun η ↦ max R 0 + |η|, (integrable_const (max R 0)).add
      (continuous_abs.continuousOn.integrableOn_Icc : IntegrableOn (fun η : ℝ ↦ |η|)
        (Set.Icc (0 : ℝ) 1) volume), fun x hx η ↦ ?_⟩
    have hxR : |x| ≤ max R 0 := by
      have hdist := Metric.mem_closedBall.mp (hKR hx)
      rw [Real.dist_eq, sub_zero] at hdist
      exact hdist.trans (le_max_left R 0)
    dsimp [F]
    rw [abs_abs]
    calc
      |x - η| ≤ |x| + |η| := abs_sub x η
      _ ≤ max R 0 + |η| := add_le_add_left hxR |η|
  exact ⟨inferInstance, hP, hmeas, hconv, hdom, fun S hS ↦
    isGlivenkoCantelli_of_convexDom P F (fun x ↦ (hmeas x).aemeasurable) hconv hdom hS⟩

private lemma not_integrable_inv_restrict_Ioo :
    ¬ Integrable (fun η : ℝ ↦ η⁻¹) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  intro hint
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hint
  have hint_iv : IntervalIntegrable (fun η : ℝ ↦ η⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint
  rw [intervalIntegrable_inv_iff] at hint_iv
  rcases hint_iv with h01 | hnot
  · norm_num at h01
  · exact hnot Set.left_mem_uIcc

/-- Sharpness counterexample showing that dropping the compact-envelope integrability assumption
causes the Convex ULLN to fail on $S = [0, 1]$: for $P = \mathrm{Leb}|_{(0, 1)}$ and
$F(x, \eta) = x \eta^{-1}$, $F$ is linear (hence convex) in $x$, measurable in $\eta$, and
$P$-integrable at $x = 0$, yet fails compact-set integrable domination on $[0, 1]$ and fails
`IsGlivenkoCantelli P (F '' Set.Icc 0 1)`. -/
theorem exists_convexULLN_integrability_sharpness :
    let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let F : ℝ → ℝ → ℝ := fun x η ↦ x * η⁻¹
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
      (∀ x : ℝ, Measurable (F x)) ∧
      (∀ η : ℝ, ConvexOn ℝ Set.univ (fun x ↦ F x η)) ∧
      Integrable (F 0) P ∧
      ¬ (∃ h : ℝ → ℝ, Integrable h P ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ η, |F x η| ≤ h η) ∧
      ¬ IsGlivenkoCantelli P (F '' Set.Icc (0 : ℝ) 1) := by
  let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let F : ℝ → ℝ → ℝ := fun x η ↦ x * η⁻¹
  have hmeas : ∀ x : ℝ, Measurable (F x) := fun x ↦ measurable_const.mul measurable_inv
  have hconv : ∀ η : ℝ, ConvexOn ℝ Set.univ (fun x ↦ F x η) := by
    intro η
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    dsimp [F]
    exact le_of_eq (by ring)
  have hint0 : Integrable (F 0) P := by
    have hzero : F 0 = 0 := by ext η; simp [F]
    rw [hzero]
    exact integrable_zero ℝ ℝ P
  have hno_dom : ¬ ∃ h : ℝ → ℝ, Integrable h P ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ η, |F x η| ≤ h η := by
    rintro ⟨h, hh_int, hh_dom⟩
    apply not_integrable_inv_restrict_Ioo
    refine hh_int.mono' measurable_inv.aestronglyMeasurable (ae_of_all P fun η ↦ ?_)
    have h1 := hh_dom 1 ⟨zero_le_one, le_rfl⟩ η
    simpa [F, Real.norm_eq_abs] using h1
  have hint_eq_zero : ∀ x : ℝ, ∫ η, F x η ∂P = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [F]
    · apply integral_undef
      intro hintx
      apply not_integrable_inv_restrict_Ioo
      have hmul := hintx.const_mul x⁻¹
      have heq : (fun η : ℝ ↦ x⁻¹ * F x η) = fun η : ℝ ↦ η⁻¹ := by
        ext η
        dsimp [F]
        rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      rwa [heq] at hmul
  have hnot_gc : ¬ IsGlivenkoCantelli P (F '' Set.Icc (0 : ℝ) 1) := by
    intro hgc
    rw [isGlivenkoCantelli_iff] at hgc
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P
    have hae_Ioo : ∀ᵐ ω ∂μ, ∀ k : ℕ, ω k ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ae_all_iff.mpr fun k ↦ ?_
      have hmap : μ.map (fun ω : ℕ → ℝ ↦ ω k) = P :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) k).map_eq
      have hpre : {ω : ℕ → ℝ | ω k ∉ Set.Ioo (0 : ℝ) 1} =
          (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
      rw [ae_iff, hpre, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Ioo.compl, hmap]
      simp [P]
    obtain ⟨ω, hω_Ioo, hω_lim⟩ := (hae_Ioo.and hgc).exists
    have hge_one : ∀ n : ℕ, 1 ≤
        empiricalSupDiscrepancy P (F '' Set.Icc (0 : ℝ) 1) (fun k : Fin (n + 1) ↦ ω k) := by
      intro n
      let samp : Fin (n + 1) → ℝ := fun k ↦ ω k
      let S_n : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), (samp k)⁻¹
      have hS_nonneg : 0 ≤ S_n := by
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
        exact inv_nonneg.mpr (hω_Ioo k).1.le
      have hbdd : BddAbove ((fun f ↦ |empiricalExpectation samp f - ∫ a, f a ∂P|) ''
          (F '' Set.Icc (0 : ℝ) 1)) := by
        refine ⟨S_n, ?_⟩
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        dsimp only
        rw [hint_eq_zero x, sub_zero]
        have hemp_eq : empiricalExpectation samp (F x) = x * S_n := by
          rw [empiricalExpectation_def, Fintype.card_fin]
          dsimp [F, S_n, samp]
          rw [← Finset.mul_sum]
          ring
        rw [hemp_eq, abs_mul, abs_of_nonneg hS_nonneg]
        have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        exact mul_le_of_le_one_left hS_nonneg hx_abs
      have h1_mem : F 1 ∈ F '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have h1_ge : 1 ≤ |empiricalExpectation samp (F 1) - ∫ a, F 1 a ∂P| := by
        rw [hint_eq_zero 1, sub_zero]
        have hemp1 : empiricalExpectation samp (F 1) = S_n := by
          rw [empiricalExpectation_def, Fintype.card_fin]
          simp [F, S_n, samp]
        rw [hemp1, abs_of_nonneg hS_nonneg]
        have hsum_ge : ((n + 1 : ℕ) : ℝ) ≤ ∑ k : Fin (n + 1), (samp k)⁻¹ := by
          calc
            ((n + 1 : ℕ) : ℝ) = ∑ _k : Fin (n + 1), (1 : ℝ) := by simp
            _ ≤ ∑ k : Fin (n + 1), (samp k)⁻¹ := Finset.sum_le_sum fun k _ ↦ by
                have hk_pos : 0 < samp k := (hω_Ioo k).1
                have hk_lt : samp k < 1 := (hω_Ioo k).2
                exact (one_le_inv₀ hk_pos).mpr hk_lt.le
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        calc
          (1 : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) := (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), (samp k)⁻¹ :=
              mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hpos.le)
      exact h1_ge.trans (abs_sub_le_empiricalSupDiscrepancy hbdd h1_mem)
    have hlim_le : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hω_lim (Eventually.of_forall hge_one)
    norm_num at hlim_le
  exact ⟨inferInstance, hP, hmeas, hconv, hint0, hno_dom, hnot_gc⟩

end ConvexULLNWitnesses

end ProbabilityTheory
