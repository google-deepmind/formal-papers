module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableExitLaw
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Brownian Harmonic Measure, Stopped Reproduction, and Ball Exit Moments

This module constructs Brownian harmonic measure $\omega_D^x$ and the stochastic Dirichlet operator
$H_D f$ on open subsets $D \subseteq \mathbb{R}^d$, proves stopped harmonic reproduction
$(H_V u)(z) = u(z)$ for functions harmonic near $\overline{V}$, and establishes the exact ball
mean exit time $\mathbb{E}^x[\tau_{B(0, R)}] = (R^2 - \|x\|^2) / d$ together with bounded-domain
exit-time bounds, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.brownianHarmonicMeasure`, `ProbabilityTheory.brownianHarmonicMeasure_def`,
  `ProbabilityTheory.brownianHarmonicMeasure_isProbabilityMeasure`,
  `ProbabilityTheory.stableExitTime_ae_eval_mem_frontier`,
  `ProbabilityTheory.brownianHarmonicMeasure_compl_frontier_eq_zero`: Brownian harmonic measure and
  almost-sure frontier concentration.
* `ProbabilityTheory.brownianHarmonicOp`, `ProbabilityTheory.brownianHarmonicOp_def`,
  `ProbabilityTheory.brownianHarmonicOp_apply`, `ProbabilityTheory.abs_brownianHarmonicOp_le`,
  `ProbabilityTheory.brownianHarmonicOp_eq_self_of_harmonicOnNhd_closure`: stochastic Dirichlet
  operator $H_D f$, $L^\infty$ contraction, and stopped harmonic reproduction.
* `ProbabilityTheory.integral_stableExitTime_ball`,
  `ProbabilityTheory.integral_stableExitTime_ball_center`,
  `ProbabilityTheory.integrable_stableExitTime_toReal_of_isBounded`,
  `ProbabilityTheory.integral_stableExitTime_le_of_subset_ball`,
  `ProbabilityTheory.integral_stableExitTime_le_sq_div_dim`: ball mean exit time and bounds.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Brownian Harmonic Measure and Stochastic Dirichlet Operator -/
lemma continuousOn_stablePathEval_two (d : ℕ) (ω : StablePathSpace d) :
    ContinuousOn (fun t : ℝ ↦ stablePathEval d 2 t ω) (Ici 0) :=
  (continuousOn_const.add ((continuous_brownianEval_time d ω.2.1).comp
    continuous_real_toNNReal).continuousOn).congr fun t ht ↦ by
      have hnn : (⟨t, ht⟩ : ℝ≥0) = Real.toNNReal t := NNReal.eq (Real.coe_toNNReal t ht).symm
      rw [stablePathEval_two_of_nonneg d ht ω, hnn]; rfl

/-- Measurability of the stopped state $\omega \mapsto X_{\tau_D(\omega)}(\omega)$. -/
theorem measurable_stablePathEval_stableExitTime (d : ℕ) (α : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (fun ω ↦ stablePathEval d α (stableExitTime d α D ω).toReal ω) :=
  (measurable_uncurry_stablePathEval d α).comp
    (((measurable_stableExitTime d α D).ennreal_toReal).prodMk measurable_id)

/-- **Brownian harmonic measure** $\omega_D^x$ on $\mathbb{R}^d$, defined as the pushforward of
`(stablePathMeasure d 2 x).restrict {ω | stableExitTime d 2 D ω < ⊤}` under stopped evaluation. -/
noncomputable def brownianHarmonicMeasure (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((stablePathMeasure d 2 x).restrict {ω | stableExitTime d 2 D ω < ⊤}).map
    (fun ω ↦ stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)

/-- Explicit definitional unfolding of `ProbabilityTheory.brownianHarmonicMeasure`. -/
theorem brownianHarmonicMeasure_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    brownianHarmonicMeasure d D x =
      ((stablePathMeasure d 2 x).restrict {ω | stableExitTime d 2 D ω < ⊤}).map
        (fun ω ↦ stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω) := rfl

/-- `brownianHarmonicMeasure d D x` is always a finite measure. -/
instance instIsFiniteMeasureBrownianHarmonicMeasure (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : IsFiniteMeasure (brownianHarmonicMeasure d D x) := by
  rw [brownianHarmonicMeasure_def]; exact Measure.isFiniteMeasure_map _ _

/-- Total mass of `brownianHarmonicMeasure d D x` is at most $1$. -/
theorem brownianHarmonicMeasure_univ_le_one (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : brownianHarmonicMeasure d D x univ ≤ 1 := by
  rw [brownianHarmonicMeasure_def, Measure.map_apply (measurable_stablePathEval_stableExitTime
    d 2 D) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  exact prob_le_one

/-- On a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), `brownianHarmonicMeasure d D x`
is the unrestricted pushforward of `stablePathMeasure d 2 x`. -/
theorem brownianHarmonicMeasure_eq_map_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) :
    brownianHarmonicMeasure d D x = (stablePathMeasure d 2 x).map
      (fun ω ↦ stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω) := by
  rw [brownianHarmonicMeasure_def,
    Measure.restrict_eq_self_of_ae_mem (stableExitTime_lt_top_ae hd zero_lt_two le_rfl hD hbdd x)]

/-- On a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), `brownianHarmonicMeasure d D x`
is a probability measure. -/
theorem brownianHarmonicMeasure_isProbabilityMeasure {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (brownianHarmonicMeasure d D x) := by
  rw [brownianHarmonicMeasure_eq_map_of_isBounded hd hD hbdd x]
  exact ⟨by rw [Measure.map_apply (measurable_stablePathEval_stableExitTime d 2 D)
    MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- For Brownian motion starting at $x \in D$ in an open set $D \subseteq \mathbb{R}^d$, almost
surely whenever $\tau_D(\omega) < \infty$, $X_{\tau_D}(\omega) \in \mathrm{frontier}\,D$. -/
theorem stableExitTime_ae_eval_mem_frontier {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∀ᵐ ω ∂(stablePathMeasure d 2 x), stableExitTime d 2 D ω < ⊤ →
      stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω ∈ frontier D := by
  filter_upwards [stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x,
    stableExitTime_ae_eval_notMem zero_lt_two le_rfl hD x,
    stableExitTime_pos_of_mem_ae zero_lt_two le_rfl hD hx] with ω htrue hnot hpos hlt
  rw [hD.frontier_eq]; refine ⟨?_, hnot hlt⟩
  set t₀ : ℝ := (stableExitTime d 2 D ω).toReal
  have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos hpos.ne' hlt.ne
  let s (n : ℕ) : ℝ := t₀ * ((n : ℝ) / ((n : ℝ) + 1))
  have hs_nn (n : ℕ) : 0 ≤ s n := by positivity
  have hs_lt (n : ℕ) : s n < t₀ := by
    have h1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  have hs_lim : Tendsto s atTop (𝓝 t₀) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      rw [show (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) by
        ext n; field_simp; ring]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
        (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using (tendsto_const_nhds (x := t₀)).mul hdiv
  have hpath_lim : Tendsto (fun n ↦ stablePathEval d 2 (s n) ω) atTop
      (𝓝 (stablePathEval d 2 t₀ ω)) :=
    ((continuousOn_stablePathEval_two d ω t₀ ht₀_pos.le).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
        (Eventually.of_forall hs_nn))
  refine isClosed_closure.mem_of_tendsto hpath_lim (Eventually.of_forall fun n ↦ subset_closure ?_)
  by_contra hnotD
  have hle : trueExitTime d 2 D ω ≤ ENNReal.ofReal (s n) := sInf_le ⟨s n, hs_nn n, rfl, hnotD⟩
  have hlt_enn : ENNReal.ofReal (s n) < stableExitTime d 2 D ω := by
    rw [← ENNReal.ofReal_toReal hlt.ne]; exact (ENNReal.ofReal_lt_ofReal_iff ht₀_pos).mpr (hs_lt n)
  exact (hle.trans_lt (htrue ▸ hlt_enn)).false

/-- For $x \in D$ in an open set $D$, `brownianHarmonicMeasure d D x` assigns measure $0$ to
$(\mathrm{frontier}\,D)^c$. -/
theorem brownianHarmonicMeasure_compl_frontier_eq_zero {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) : brownianHarmonicMeasure d D x (frontier D)ᶜ = 0 := by
  rw [brownianHarmonicMeasure_def,
    Measure.map_apply (measurable_stablePathEval_stableExitTime d 2 D)
    isClosed_frontier.isOpen_compl.measurableSet, Measure.restrict_apply
    (isClosed_frontier.isOpen_compl.measurableSet.preimage
      (measurable_stablePathEval_stableExitTime d 2 D))]
  exact measure_mono_null (t := {ω | ¬ (stableExitTime d 2 D ω < ⊤ →
    stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω ∈ frontier D)})
    (fun _ ⟨h1, h2⟩ h3 ↦ h1 (h3 h2)) (ae_iff.mp (stableExitTime_ae_eval_mem_frontier hD hx))

lemma ae_mem_frontier_brownianHarmonicMeasure {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) : ∀ᵐ z ∂(brownianHarmonicMeasure d D x), z ∈ frontier D :=
  ae_iff.mpr (brownianHarmonicMeasure_compl_frontier_eq_zero hD hx)

/-- On a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), $\omega_D^x(\partial D) = 1$ for
every $x \in D$. -/
theorem brownianHarmonicMeasure_frontier_eq_one {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    brownianHarmonicMeasure d D x (frontier D) = 1 := by
  have := brownianHarmonicMeasure_isProbabilityMeasure hd hD hbdd x
  have h := measure_add_measure_compl (s := frontier D) (μ := brownianHarmonicMeasure d D x)
    isClosed_frontier.measurableSet
  rwa [brownianHarmonicMeasure_compl_frontier_eq_zero hD hx, add_zero, measure_univ] at h

/-- **Stochastic Dirichlet operator** $(H_D f)(x) = \int f(z)\,\mathrm{d}\omega_D^x(z)$. -/
noncomputable def brownianHarmonicOp (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, f z ∂(brownianHarmonicMeasure d D x)

/-- Explicit definitional unfolding of `ProbabilityTheory.brownianHarmonicOp`. -/
theorem brownianHarmonicOp_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    brownianHarmonicOp d D f = fun x ↦ ∫ z, f z ∂(brownianHarmonicMeasure d D x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.brownianHarmonicOp`. -/
@[simp, grind =]
theorem brownianHarmonicOp_apply (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianHarmonicOp d D f x = ∫ z, f z ∂(brownianHarmonicMeasure d D x) := rfl

/-- Unfolding `brownianHarmonicOp d D f x` to a set integral over `{τ_D < ⊤}` for measurable `f`. -/
theorem brownianHarmonicOp_eq_setIntegral {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (x : EuclideanSpace ℝ (Fin d)) :
    brownianHarmonicOp d D f x = ∫ ω in {ω | stableExitTime d 2 D ω < ⊤},
      f (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω) ∂(stablePathMeasure d 2 x) := by
  rw [brownianHarmonicOp_apply, brownianHarmonicMeasure_def,
    integral_map (measurable_stablePathEval_stableExitTime d 2 D).aemeasurable
      hf.aestronglyMeasurable]

/-- On a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), `brownianHarmonicOp d D f x`
equals $\mathbb{E}^x[f(X_{\tau_D})]$. -/
theorem brownianHarmonicOp_eq_integral_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (x : EuclideanSpace ℝ (Fin d)) :
    brownianHarmonicOp d D f x =
      ∫ ω, f (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω) ∂(stablePathMeasure d 2 x) := by
  rw [brownianHarmonicOp_apply, brownianHarmonicMeasure_eq_map_of_isBounded hd hD hbdd x,
    integral_map (measurable_stablePathEval_stableExitTime d 2 D).aemeasurable
      hf.aestronglyMeasurable]

/-- Frontier congruence for `brownianHarmonicOp` at $x \in D$. -/
theorem brownianHarmonicOp_congr_frontier {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : EqOn f₁ f₂ (frontier D)) :
    brownianHarmonicOp d D f₁ x = brownianHarmonicOp d D f₂ x :=
  integral_congr_ae ((ae_mem_frontier_brownianHarmonicMeasure hD hx).mono fun _ hz ↦ hf hz)

/-- On a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), `brownianHarmonicOp` reproduces
constants. -/
theorem brownianHarmonicOp_const_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : brownianHarmonicOp d D (fun _ ↦ c) x = c := by
  have := brownianHarmonicMeasure_isProbabilityMeasure hd hD hbdd x; simp [brownianHarmonicOp_apply]

/-- Nonnegativity of `brownianHarmonicOp` when $f \ge 0$ on $\mathrm{frontier}\,D$ ($x \in D$). -/
theorem brownianHarmonicOp_nonneg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ z ∈ frontier D, 0 ≤ f z) : 0 ≤ brownianHarmonicOp d D f x :=
  integral_nonneg_of_ae ((ae_mem_frontier_brownianHarmonicMeasure hD hx).mono hf)

/-- Monotonicity of `brownianHarmonicOp` for integrable data ordered on $\mathrm{frontier}\,D$. -/
theorem brownianHarmonicOp_mono {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f₁ (brownianHarmonicMeasure d D x))
    (hf₂ : Integrable f₂ (brownianHarmonicMeasure d D x))
    (hle : ∀ z ∈ frontier D, f₁ z ≤ f₂ z) :
    brownianHarmonicOp d D f₁ x ≤ brownianHarmonicOp d D f₂ x :=
  integral_mono_ae hf₁ hf₂ ((ae_mem_frontier_brownianHarmonicMeasure hD hx).mono hle)

/-- Additivity of `brownianHarmonicOp` for $\omega_D^x$-integrable functions. -/
theorem brownianHarmonicOp_add {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f₁ (brownianHarmonicMeasure d D x))
    (hf₂ : Integrable f₂ (brownianHarmonicMeasure d D x)) :
    brownianHarmonicOp d D (f₁ + f₂) x =
      brownianHarmonicOp d D f₁ x + brownianHarmonicOp d D f₂ x := integral_add hf₁ hf₂

/-- Subtraction of `brownianHarmonicOp` for $\omega_D^x$-integrable functions. -/
theorem brownianHarmonicOp_sub {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f₁ (brownianHarmonicMeasure d D x))
    (hf₂ : Integrable f₂ (brownianHarmonicMeasure d D x)) :
    brownianHarmonicOp d D (f₁ - f₂) x =
      brownianHarmonicOp d D f₁ x - brownianHarmonicOp d D f₂ x := integral_sub hf₁ hf₂

/-- Scalar multiplication of `brownianHarmonicOp`. -/
theorem brownianHarmonicOp_const_mul (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianHarmonicOp d D (fun z ↦ c * f z) x = c * brownianHarmonicOp d D f x :=
  integral_const_mul c f

/-- $L^\infty(\partial D)$ contraction bound $|(H_D f)(x)| \le M$ for $x \in D$. -/
theorem abs_brownianHarmonicOp_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ z ∈ frontier D, |f z| ≤ M) : |brownianHarmonicOp d D f x| ≤ M := by
  by_cases hint : Integrable f (brownianHarmonicMeasure d D x)
  · rw [brownianHarmonicOp_apply, ← Real.norm_eq_abs]
    have hae := (ae_mem_frontier_brownianHarmonicMeasure hD hx).mono fun z hz ↦ by
      simpa [Real.norm_eq_abs] using hM z hz
    calc ‖∫ z, f z ∂(brownianHarmonicMeasure d D x)‖ ≤ ∫ _z, M ∂(brownianHarmonicMeasure d D x) :=
          norm_integral_le_of_norm_le (integrable_const M) hae
      _ = (brownianHarmonicMeasure d D x).real univ * M := by rw [integral_const, smul_eq_mul]
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using brownianHarmonicMeasure_univ_le_one d D x)) hM0
      _ = M := one_mul M
  · rw [brownianHarmonicOp_apply, integral_undef hint, abs_zero]; exact hM0

/-! ### 2. Canonical Wiener Path Bridge and Stopped Harmonic Reproduction -/
private def wienerCoord (d : ℕ) (i : Fin d) (t : ℝ≥0) (w : Fin d → C(ℝ≥0, ℝ)) : ℝ := w i t

private lemma isBrownianVector_wienerCoord (d : ℕ) :
    IsBrownianVector (wienerCoord d) (wienerMeasureD d) := by
  rw [wienerMeasureD_def]
  exact isBrownianVector_pi fun _ ↦ isBrownianReal_eval_canonicalWienerMeasure

private def wienerEmbed (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(ℝ≥0, ℝ)) : StablePathSpace d := (x, (w, 0))

private lemma measurable_wienerEmbed (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (wienerEmbed d x) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

private lemma map_wienerEmbed_eq_stablePathMeasure (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (wienerMeasureD d).map (wienerEmbed d x) = stablePathMeasure d 2 x := by
  ext S hS
  rw [Measure.map_apply (measurable_wienerEmbed d x) hS, stablePathMeasure_def]
  simp only [lt_irrefl, ↓reduceIte]
  rw [Measure.prod_apply hS, lintegral_dirac,
    Measure.prod_apply (hS.preimage measurable_prodMk_left)]
  have h1 (w : Fin d → C(ℝ≥0, ℝ)) : Measure.dirac (0 : ℚ → ℝ) (Prod.mk w ⁻¹' (Prod.mk x ⁻¹' S)) =
      (wienerEmbed d x ⁻¹' S).indicator 1 w := by
    rw [Measure.dirac_apply' 0 ((hS.preimage measurable_prodMk_left).preimage
      measurable_prodMk_left)]; rfl
  simp_rw [h1]; rw [lintegral_indicator_one (hS.preimage (measurable_wienerEmbed d x))]

private lemma measurePreserving_wienerEmbed (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (wienerEmbed d x) (wienerMeasureD d) (stablePathMeasure d 2 x) :=
  ⟨measurable_wienerEmbed d x, map_wienerEmbed_eq_stablePathMeasure d x⟩

private lemma stablePathEval_wienerEmbed (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (w : Fin d → C(ℝ≥0, ℝ)) :
    stablePathEval d 2 (t : ℝ) (wienerEmbed d x w) =
      euclideanDisplacedProcess x (wienerCoord d) t w := by
  rw [stablePathEval_two_of_nonneg d t.coe_nonneg]; rfl

private lemma trueExitTime_wienerEmbed_eq_firstExitTime (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (w : Fin d → C(ℝ≥0, ℝ)) :
    trueExitTime d 2 U (wienerEmbed d x w) =
      firstExitTime (euclideanDisplacedProcess x (wienerCoord d)) U w := by
  rw [trueExitTime_def, firstExitTime_apply]; congr 1; ext r; constructor
  · rintro ⟨s, hs, rfl, hnot⟩
    exact ⟨⟨s, hs⟩, ENNReal.ofReal_eq_coe_nnreal hs,
      by rwa [← stablePathEval_wienerEmbed d x ⟨s, hs⟩ w]⟩
  · rintro ⟨u, rfl, hnot⟩
    exact ⟨(u : ℝ), u.coe_nonneg, ENNReal.ofReal_coe_nnreal.symm,
      by rwa [stablePathEval_wienerEmbed d x u w]⟩

private lemma trueExitTime_wienerEmbed_toReal (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (w : Fin d → C(ℝ≥0, ℝ)) :
    (trueExitTime d 2 U (wienerEmbed d x w)).toReal =
      (((firstExitTime (euclideanDisplacedProcess x (wienerCoord d)) U w).untopD 0 : ℝ≥0) : ℝ) := by
  rw [trueExitTime_wienerEmbed_eq_firstExitTime]
  cases firstExitTime (euclideanDisplacedProcess x (wienerCoord d)) U w <;> rfl

/-- **Stopped harmonic reproduction**: on a bounded open set $V \subseteq \mathbb{R}^d$ ($d \ge
1$), for every $z \in V$ and every $u$ harmonic near $\overline{V}$, $(H_V u)(z) = u(z)$. -/
theorem brownianHarmonicOp_eq_self_of_harmonicOnNhd_closure {d : ℕ} (hd : 1 ≤ d)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVo : IsOpen V) (hVb : IsBounded V)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ V)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HarmonicOnNhd u (closure V)) :
    brownianHarmonicOp d V u z = u z := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := (closure V).piecewise u 0
  have hu₀_meas : Measurable u₀ :=
    hu.continuousOn.measurable_piecewise continuousOn_const isClosed_closure.measurableSet
  rw [brownianHarmonicOp_congr_frontier hVo hz fun y hy ↦
      (Set.piecewise_eq_of_mem _ _ _ (frontier_subset_closure hy)).symm,
    brownianHarmonicOp_eq_integral_of_isBounded hd hVo hVb hu₀_meas z,
    ← map_wienerEmbed_eq_stablePathMeasure d z,
    integral_map (f := fun ω ↦ u₀ (stablePathEval d 2 (stableExitTime d 2 V ω).toReal ω))
      (measurable_wienerEmbed d z).aemeasurable
      (hu₀_meas.comp (measurable_stablePathEval_stableExitTime d 2 V)).aestronglyMeasurable]
  have hae_src : ∀ᵐ ω ∂(stablePathMeasure d 2 z), stableExitTime d 2 V ω = trueExitTime d 2 V ω ∧
      stablePathEval d 2 (stableExitTime d 2 V ω).toReal ω ∈ frontier V := by
    filter_upwards [stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hVo z,
      stableExitTime_lt_top_ae hd zero_lt_two le_rfl hVo hVb z,
      stableExitTime_ae_eval_mem_frontier hVo hz] with ω htr hlt hfr using ⟨htr, hfr hlt⟩
  have hae_eq : (fun w ↦ u₀ (stablePathEval d 2 (stableExitTime d 2 V (wienerEmbed d z w)).toReal
      (wienerEmbed d z w))) =ᵐ[wienerMeasureD d]
      fun w ↦ u (euclideanDisplacedProcess z (wienerCoord d)
        ((firstExitTime (euclideanDisplacedProcess z (wienerCoord d)) V w).untopD 0) w) :=
    ((measurePreserving_wienerEmbed d z).quasiMeasurePreserving.ae hae_src).mono
      fun w ⟨htr, hmem⟩ ↦ by
        dsimp only [u₀]; rw [Set.piecewise_eq_of_mem _ _ _ (frontier_subset_closure hmem), htr,
          trueExitTime_wienerEmbed_toReal, stablePathEval_wienerEmbed]
  rw [integral_congr_ae hae_eq]
  exact (isBrownianVector_wienerCoord d).integral_stopped_eq_of_harmonicOnNhd_closure hVo hVb hz hu

/-! ### 3. Ball Mean Exit Time and Bounded-Domain Exit Bounds -/
private lemma integral_firstExitTime_ball_eq {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianVector W P) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    Integrable (fun ω ↦
      (((firstExitTime (euclideanDisplacedProcess x W) (ball 0 R) ω).untopD 0 : ℝ≥0) : ℝ)) P ∧
    ∫ ω, (((firstExitTime (euclideanDisplacedProcess x W) (ball 0 R) ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      (R ^ 2 - ‖x‖ ^ 2) / (d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := euclideanDisplacedProcess x W'
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X (ball 0 R)
  have hX_cont (ω : Ω) : Continuous (X · ω) :=
    continuous_euclideanDisplacedProcess x fun i ↦ hW'_cont i ω
  have hX_zero (ω : Ω) : X 0 ω = x :=
    euclideanDisplacedProcess_zero_of_eq_zero x fun i ↦ hW'_zero i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess x fun i ↦ hW'_filt.2.2.1 i
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont isOpen_ball
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := hW'_ind.ae_firstExitTime_lt_top_of_isBounded x isBounded_ball
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ squaredBesselProcess x W' t ω - (d : ℝ) * (t : ℝ)
  have hM : Martingale M ℱ P := by
    simpa [M, Fintype.card_fin] using hW'_filt.martingale_squaredBesselProcess_sub x
  have hMH_int_eq (K : ℝ≥0) : ∫ ω, M K ω ∂P = ‖x‖ ^ 2 := by
    have h0K : (0 : ℝ≥0) ≤ K := K.val_nonneg
    have h1 := hM.setIntegral_eq h0K MeasurableSet.univ
    have hM0 (ω : Ω) : M 0 ω = ‖x‖ ^ 2 := by
      simp only [M, NNReal.coe_zero, mul_zero, sub_zero, ← norm_sq_euclideanDisplacedProcess]
      change ‖X 0 ω‖ ^ 2 = ‖x‖ ^ 2; rw [hX_zero ω]
    rw [Measure.restrict_univ] at h1; rw [← h1]; simp [hM0]
  let bH (H : ℕ) : ℝ≥0 := (H : ℝ≥0)
  have huntop_coe (r b : ℝ≥0) : (min (r : WithTop ℝ≥0) (b : WithTop ℝ≥0)).untopD 0 = min r b := by
    rcases le_total r b with h | h
    · rw [min_eq_left (WithTop.coe_le_coe.mpr h), min_eq_left h, WithTop.untopD_coe]
    · rw [min_eq_right (WithTop.coe_le_coe.mpr h), min_eq_right h, WithTop.untopD_coe]
  have hst_H (H : ℕ) : IsStoppingTime ℱ (fun ω ↦ min (τ ω) (bH H : WithTop ℝ≥0)) :=
    hτ_st.min (isStoppingTime_const ℱ (bH H))
  have hX_H_meas (H : ℕ) :
      Measurable (fun ω ↦ ‖X ((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0) ω‖ ^ 2) :=
    ((continuous_norm.pow 2).measurable).comp ((measurable_stopped_untopD hX_adp hX_cont
      (hst_H H)).mono (hst_H H).measurableSpace_le le_rfl)
  have hX_H_le (H : ℕ) (ω : Ω) :
      ‖X ((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0) ω‖ ^ 2 ≤ R ^ 2 := by
    have hle_τ : (((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
      cases hτw : τ ω with
      | top => exact le_top
      | coe r => rw [huntop_coe r (bH H)]; exact WithTop.coe_le_coe.mpr (min_le_left r (bH H))
    have hmem : X ((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0) ω ∈
        closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [← closure_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']
      exact mem_closure_of_le_firstExitTime (hX_cont ω) (subset_closure (by rwa [hX_zero ω])) hle_τ
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hmem) 2
  have hX_H_int (H : ℕ) :
      Integrable (fun ω ↦ ‖X ((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0) ω‖ ^ 2) P :=
    Integrable.of_bound (hX_H_meas H).aestronglyMeasurable (R ^ 2)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hX_H_le H ω)
  have hstep_H (H : ℕ) : ∫ ω, ‖X ((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0) ω‖ ^ 2 ∂P -
        (d : ℝ) * ∫ ω, (((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ) ∂P = ‖x‖ ^ 2 := by
    let τH_wt (ω : Ω) : WithTop ℝ≥0 := min (τ ω) (bH H : WithTop ℝ≥0)
    let K : ℝ≥0 := bH H + 1
    let σm (m : ℕ) (ω : Ω) : WithTop ℝ≥0 := TauCeti.dyadicCeilTime m (τH_wt ω)
    have hσm_st (m : ℕ) : IsStoppingTime ℱ (σm m) := (hst_H H).dyadicCeilTime m
    have hσm_le (m : ℕ) (ω : Ω) : σm m ω ≤ (K : WithTop ℝ≥0) :=
      (TauCeti.monotone_dyadicCeilTime m (min_le_right _ _)).trans
        ((TauCeti.dyadicCeilTime_lt m (bH H)).le.trans (WithTop.coe_le_coe.mpr
          (add_le_add_right (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)) _)))
    have hcond (m : ℕ) : stoppedValue M (σm m) =ᵐ[P] P[M K | (hσm_st m).measurableSpace] :=
      hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hσm_st m) (hσm_le m)
        (TauCeti.countable_range_dyadicCeilTime τH_wt m)
    have hUI : UniformIntegrable (fun m ↦ stoppedValue M (σm m)) 1 P :=
      ((hM.integrable K).uniformIntegrable_condExp
        fun m ↦ (hσm_st m).measurableSpace_le).ae_eq fun m ↦ (hcond m).symm
    let gH (ω : Ω) : ℝ := stoppedValue M τH_wt ω
    have hM_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ M t ω) := by
      rw [show (fun t : ℝ≥0 ↦ M t ω) = fun t : ℝ≥0 ↦ ‖X t ω‖ ^ 2 - (d : ℝ) * (t : ℝ) by
        ext t; simp [M, X, norm_sq_euclideanDisplacedProcess]]
      exact ((hX_cont ω).norm.pow 2).sub (continuous_const.mul NNReal.continuous_coe)
    have htend_pt (ω : Ω) : Tendsto (fun m ↦ stoppedValue M (σm m) ω) atTop (𝓝 (gH ω)) :=
      TauCeti.tendsto_stoppedValue_dyadicCeilTime M τH_wt ω
        (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top _)).ne
        (hM_cont ω).continuousWithinAt
    have hgH_memLp : MemLp gH 1 P :=
      hUI.memLp_of_ae_tendsto (Eventually.of_forall htend_pt) one_ne_zero
    have hgH_eq : ∫ ω, gH ω ∂P = ‖x‖ ^ 2 := tendsto_nhds_unique (tendsto_integral_of_L1' gH
          (Eventually.of_forall fun m ↦ memLp_one_iff_integrable.mp (hUI.memLp one_ne_zero m))
          (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hUI.aestronglyMeasurable
            hgH_memLp hUI.unifIntegrable (Eventually.of_forall htend_pt)))
        ((tendsto_const_nhds (x := ‖x‖ ^ 2)).congr fun m ↦ by
          rw [integral_congr_ae (hcond m), integral_condExp (hσm_st m).measurableSpace_le,
            hMH_int_eq K])
    let τH (ω : Ω) : ℝ≥0 := (τH_wt ω).untopD 0
    have hgH_val (ω : Ω) : gH ω = ‖X (τH ω) ω‖ ^ 2 - (d : ℝ) * ((τH ω : ℝ≥0) : ℝ) := by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
        (lt_of_le_of_lt (min_le_right (τ ω) (bH H : WithTop ℝ≥0)) (WithTop.coe_lt_top _)).ne
      simp only [gH, τH, τH_wt, stoppedValue, WithTop.untopA, ← hr, WithTop.untopD_coe, M, X,
        norm_sq_euclideanDisplacedProcess]
    have hτH_int : Integrable (fun ω ↦ (d : ℝ) * ((τH ω : ℝ≥0) : ℝ)) P := by
      rw [show (fun ω ↦ (d : ℝ) * ((τH ω : ℝ≥0) : ℝ)) = fun ω ↦ ‖X (τH ω) ω‖ ^ 2 - gH ω by
        ext ω; rw [hgH_val ω]; ring]
      exact (hX_H_int H).sub (memLp_one_iff_integrable.mp hgH_memLp)
    rw [funext hgH_val, integral_sub (hX_H_int H) hτH_int, integral_const_mul] at hgH_eq
    exact hgH_eq
  let τH_r (H : ℕ) (ω : Ω) : ℝ := (((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)
  have hτ_meas : Measurable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((measurable_stopped_untopD (X := fun t _ ↦ t)
      (fun _ ↦ measurable_const) (fun _ ↦ continuous_id) hτ_st).mono hτ_st.measurableSpace_le
      le_rfl)
  have hτH_meas_n (H : ℕ) : Measurable (τH_r H) :=
    NNReal.continuous_coe.measurable.comp ((measurable_stopped_untopD (X := fun t _ ↦ t)
      (fun _ ↦ measurable_const) (fun _ ↦ continuous_id) (hst_H H)).mono
      (hst_H H).measurableSpace_le le_rfl)
  have hτH_int_n (H : ℕ) : Integrable (τH_r H) P :=
    Integrable.of_bound (hτH_meas_n H).aestronglyMeasurable (H : ℝ) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      cases hτw : τ ω with
      | top => rw [min_top_left, WithTop.untopD_coe]; exact le_rfl
      | coe r => rw [huntop_coe r (bH H)]; exact NNReal.coe_le_coe.mpr (min_le_right r (bH H)))
  have hτH_bound (H : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (τH_r H ω) ∂P ≤ ENNReal.ofReal ((R ^ 2 - ‖x‖ ^ 2) / (d : ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hτH_int_n H)
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr ?_)
    have hX_le : ∫ ω, ‖X ((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0) ω‖ ^ 2 ∂P ≤ R ^ 2 :=
      (integral_mono (hX_H_int H) (integrable_const (R ^ 2)) (hX_H_le H)).trans_eq (by simp)
    linarith [hstep_H H]
  have hτH_mono : Monotone (fun H ω ↦ ENNReal.ofReal (τH_r H ω)) := fun H₁ H₂ h12 ω ↦ by
    refine ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr ?_)
    cases hτw : τ ω with
    | top =>
      rw [min_top_left, min_top_left, WithTop.untopD_coe, WithTop.untopD_coe]
      exact Nat.cast_le.mpr h12
    | coe r =>
      rw [huntop_coe r (bH H₁), huntop_coe r (bH H₂)]
      exact min_le_min_left r (Nat.cast_le.mpr h12)
  have hae_le_τ (H : ℕ) : ∀ᵐ ω ∂P, τH_r H ω ≤ (((τ ω).untopD 0 : ℝ≥0) : ℝ) :=
    hτ_fin.mono fun ω hlt ↦ by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      dsimp only [τH_r]; rw [← hr, huntop_coe r (bH H), WithTop.untopD_coe]
      exact NNReal.coe_le_coe.mpr (min_le_left r (bH H))
  have hae_ev : ∀ᵐ ω ∂P, ∀ᶠ H : ℕ in atTop,
      (min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0 = (τ ω).untopD 0 :=
    hτ_fin.mono fun ω hlt ↦ by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      obtain ⟨H₀, hH₀⟩ := exists_nat_ge (r : ℝ)
      filter_upwards [eventually_ge_atTop H₀] with H hH
      have hrH : r ≤ bH H := le_trans (by exact_mod_cast hH₀) (Nat.cast_le.mpr hH)
      rw [← hr, huntop_coe r (bH H), min_eq_left hrH, WithTop.untopD_coe]
  have hτ_ae_sup : ∀ᵐ ω ∂P,
      (⨆ H : ℕ, ENNReal.ofReal (τH_r H ω)) = ENNReal.ofReal (((τ ω).untopD 0 : ℝ≥0) : ℝ) := by
    filter_upwards [ae_all_iff.mpr hae_le_τ, hae_ev] with ω hle hev
    obtain ⟨H, hH⟩ := hev.exists
    exact le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hle k))
      (by simpa only [τH_r, hH] using le_iSup (fun k ↦ ENNReal.ofReal (τH_r k ω)) H)
  have hτ_int : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) P := by
    refine ⟨hτ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _),
      ← lintegral_congr_ae hτ_ae_sup,
      lintegral_iSup (fun H ↦ (hτH_meas_n H).ennreal_ofReal) hτH_mono]
    exact lt_of_le_of_lt (iSup_le hτH_bound) ENNReal.ofReal_lt_top
  have hae_W :
      (fun ω ↦ (((firstExitTime (euclideanDisplacedProcess x W) (ball 0 R) ω).untopD 0 : ℝ≥0) : ℝ))
      =ᵐ[P] fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ) :=
    hWW'.mono fun ω hω ↦ by
      have hpath (t : ℝ≥0) : euclideanDisplacedProcess x W t ω = X t ω := by
        ext i; simp [X, hω i t]
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
  refine ⟨hτ_int.congr hae_W.symm, ?_⟩
  rw [integral_congr_ae hae_W]
  have hlim_τ : Tendsto (fun H : ℕ ↦ ∫ ω, τH_r H ω ∂P) atTop
      (𝓝 (∫ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂P)) :=
    tendsto_integral_of_dominated_convergence
      (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) (fun H ↦ (hτH_meas_n H).aestronglyMeasurable) hτ_int
      (fun H ↦ (hae_le_τ H).mono fun ω h ↦ by rwa [Real.norm_of_nonneg (NNReal.coe_nonneg _)])
      (hae_ev.mono fun ω hev ↦ tendsto_const_nhds.congr'
        (hev.mono fun H hH ↦ by dsimp only [τH_r]; rw [hH]))
  have hlim_X : Tendsto (fun H : ℕ ↦
      ∫ ω, ‖X ((min (τ ω) (bH H : WithTop ℝ≥0)).untopD 0) ω‖ ^ 2 ∂P) atTop (𝓝 (R ^ 2)) := by
    rw [show R ^ 2 = ∫ _ω, R ^ 2 ∂P by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ R ^ 2)
      (fun H ↦ (hX_H_meas H).aestronglyMeasurable) (integrable_const (R ^ 2))
      (fun H ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hX_H_le H ω) ?_
    filter_upwards [hτ_fin, hae_ev] with ω hlt hev
    have hfr : X ((τ ω).untopD 0) ω ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [← frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']
      exact mem_frontier_of_firstExitTime_lt_top isOpen_ball (hX_cont ω) (by rwa [hX_zero ω]) hlt
    exact tendsto_const_nhds.congr' (hev.mono fun H hH ↦ by
      dsimp only; rw [hH, mem_sphere_zero_iff_norm.mp hfr])
  have heq_lim : R ^ 2 - (d : ℝ) * ∫ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ) ∂P = ‖x‖ ^ 2 :=
    tendsto_nhds_unique (hlim_X.sub (hlim_τ.const_mul (d : ℝ)))
      ((tendsto_const_nhds (x := ‖x‖ ^ 2)).congr fun H ↦ (hstep_H H).symm)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0)]; linarith

private lemma ae_stableExitTime_wienerEmbed_toReal {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (x : EuclideanSpace ℝ (Fin d)) :
    (fun w ↦ (stableExitTime d 2 U (wienerEmbed d x w)).toReal) =ᵐ[wienerMeasureD d]
      fun w ↦ (((firstExitTime (euclideanDisplacedProcess x (wienerCoord d)) U w).untopD
        0 : ℝ≥0) : ℝ) :=
  ((measurePreserving_wienerEmbed d x).quasiMeasurePreserving.ae
    (stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hU x)).mono fun _ hw ↦ by
      dsimp only; rw [hw, trueExitTime_wienerEmbed_toReal]

/-- **Exact ball mean exit time** (origin-centered): for $d \ge 1$, $R > 0$, and $x \in B(0, R)$,
$\mathbb{E}^x[\tau_{B(0, R)}] = (R^2 - \|x\|^2) / d$. -/
theorem integral_stableExitTime_ball {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∫ ω, (stableExitTime d 2 (ball 0 R) ω).toReal ∂(stablePathMeasure d 2 x) =
      (R ^ 2 - ‖x‖ ^ 2) / (d : ℝ) := by
  obtain ⟨_, hint_eq⟩ := integral_firstExitTime_ball_eq hd (isBrownianVector_wienerCoord d) hR hx
  rw [← map_wienerEmbed_eq_stablePathMeasure d x,
    integral_map (f := fun ω ↦ (stableExitTime d 2 (ball 0 R) ω).toReal)
      (measurable_wienerEmbed d x).aemeasurable
      (measurable_stableExitTime d 2 (ball 0 R)).ennreal_toReal.aestronglyMeasurable,
    integral_congr_ae (ae_stableExitTime_wienerEmbed_toReal isOpen_ball x), hint_eq]

/-- Integrability of `(stableExitTime d 2 (ball 0 R) ω).toReal` under `stablePathMeasure d 2 x`. -/
theorem integrable_stableExitTime_toReal_ball {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ (stableExitTime d 2 (ball 0 R) ω).toReal) (stablePathMeasure d 2 x) := by
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R
  · obtain ⟨hint, _⟩ := integral_firstExitTime_ball_eq hd (isBrownianVector_wienerCoord d) hR hx
    rw [← map_wienerEmbed_eq_stablePathMeasure d x,
      integrable_map_measure (g := fun ω ↦ (stableExitTime d 2 (ball 0 R) ω).toReal)
        (measurable_stableExitTime d 2 (ball 0 R)).ennreal_toReal.aestronglyMeasurable
        (measurable_wienerEmbed d x).aemeasurable]
    exact hint.congr (ae_stableExitTime_wienerEmbed_toReal isOpen_ball x).symm
  · exact (integrable_zero _ _ _).congr
      ((stableExitTime_eq_zero_of_notMem_ae zero_lt_two le_rfl isOpen_ball hx).mono fun ω hω ↦ by
        change 0 = (stableExitTime d 2 (ball 0 R) ω).toReal; rw [hω, ENNReal.toReal_zero])

/-- Exact ball mean exit time for $B(c, R)$ ($d \ge 1$, $R > 0$, $x \in B(c, R)$):
$\mathbb{E}^x[\tau_{B(c, R)}] = (R^2 - \|x - c\|^2) / d$. -/
theorem integral_stableExitTime_ball_center {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball c R) :
    ∫ ω, (stableExitTime d 2 (ball c R) ω).toReal ∂(stablePathMeasure d 2 x) =
      (R ^ 2 - ‖x - c‖ ^ 2) / (d : ℝ) := by
  have hx0 : x - c ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R := by simpa [dist_eq_norm] using hx
  rw [← integral_stableExitTime_ball hd hR hx0, ← map_wienerEmbed_eq_stablePathMeasure d x,
    ← map_wienerEmbed_eq_stablePathMeasure d (x - c),
    integral_map (f := fun ω ↦ (stableExitTime d 2 (ball c R) ω).toReal)
      (measurable_wienerEmbed d x).aemeasurable
      (measurable_stableExitTime d 2 (ball c R)).ennreal_toReal.aestronglyMeasurable,
    integral_map (f := fun ω ↦ (stableExitTime d 2 (ball 0 R) ω).toReal)
      (measurable_wienerEmbed d (x - c)).aemeasurable
      (measurable_stableExitTime d 2 (ball 0 R)).ennreal_toReal.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_wienerEmbed d x).quasiMeasurePreserving.ae
    (stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl isOpen_ball x),
    (measurePreserving_wienerEmbed d (x - c)).quasiMeasurePreserving.ae
      (stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl isOpen_ball (x - c))] with w hw1 hw2
  rw [hw1, hw2]; congr 1
  rw [trueExitTime_wienerEmbed_eq_firstExitTime, trueExitTime_wienerEmbed_eq_firstExitTime,
    firstExitTime_apply, firstExitTime_apply]
  congr 1; ext t; refine exists_congr fun r ↦ and_congr_right fun _ ↦ not_congr ?_
  simp only [mem_ball, dist_eq_norm, sub_zero]
  rw [show euclideanDisplacedProcess x (wienerCoord d) r w - c =
    euclideanDisplacedProcess (x - c) (wienerCoord d) r w by
      ext i; simp [euclideanDisplacedProcess_apply]; ring]

/-- For any bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$) and $x \in \mathbb{R}^d$,
`(stableExitTime d 2 D ω).toReal` is integrable under `stablePathMeasure d 2 x`. -/
theorem integrable_stableExitTime_toReal_of_isBounded {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ (stableExitTime d 2 D ω).toReal) (stablePathMeasure d 2 x) := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsub : D ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  refine (integrable_stableExitTime_toReal_ball hd hR x).mono'
    (measurable_stableExitTime d 2 D).ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards [stableExitTime_ae_mono zero_lt_two le_rfl hD isOpen_ball hsub x,
    stableExitTime_lt_top_ae hd zero_lt_two le_rfl isOpen_ball isBounded_ball x] with ω hle hlt
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_mono hlt.ne hle

/-- **Bounded-domain mean exit time bound**: if $D \subseteq B(0, R)$ is open ($d \ge 1$, $R > 0$)
and $x \in D$, then $\mathbb{E}^x[\tau_D] \le (R^2 - \|x\|^2) / d$. -/
theorem integral_stableExitTime_le_of_subset_ball {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hsub : D ⊆ ball 0 R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∫ ω, (stableExitTime d 2 D ω).toReal ∂(stablePathMeasure d 2 x) ≤
      (R ^ 2 - ‖x‖ ^ 2) / (d : ℝ) := by
  rw [← integral_stableExitTime_ball hd hR (hsub hx)]
  refine integral_mono_ae
    (integrable_stableExitTime_toReal_of_isBounded hd hD (isBounded_ball.subset hsub) x)
    (integrable_stableExitTime_toReal_ball hd hR x) ?_
  filter_upwards [stableExitTime_ae_mono zero_lt_two le_rfl hD isOpen_ball hsub x,
    stableExitTime_lt_top_ae hd zero_lt_two le_rfl isOpen_ball isBounded_ball x] with ω hle hlt
  exact ENNReal.toReal_mono hlt.ne hle

/-- Uniform domain mean exit bound $\mathbb{E}^x[\tau_D] \le R^2 / d$ for open $D \subseteq B(0,
R)$ ($d \ge 1$, $R > 0$) and any $x \in \mathbb{R}^d$. -/
theorem integral_stableExitTime_le_sq_div_dim {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hsub : D ⊆ ball 0 R)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (stableExitTime d 2 D ω).toReal ∂(stablePathMeasure d 2 x) ≤ R ^ 2 / (d : ℝ) := by
  by_cases hx : x ∈ D
  · exact (integral_stableExitTime_le_of_subset_ball hd hR hD hsub hx).trans
      (div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖x‖]) (Nat.cast_nonneg d))
  · rw [integral_eq_zero_of_ae ((stableExitTime_eq_zero_of_notMem_ae zero_lt_two le_rfl hD hx).mono
      fun ω hω ↦ by change (stableExitTime d 2 D ω).toReal = 0; rw [hω, ENNReal.toReal_zero])]
    positivity


end ProbabilityTheory

end
