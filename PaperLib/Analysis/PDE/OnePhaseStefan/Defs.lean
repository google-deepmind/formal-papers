module

public import PaperLib.Dynamics.HybridSystem.TimeDomain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-Dimensional One-Phase Stefan Free-Boundary Problem: Domains, Fluxes, and Traveling Waves

Foundational definitions, regularity projections, enthalpy continuity, and explicit traveling-wave
solutions for the classical one-dimensional one-phase Stefan free-boundary problem on $[0, \infty)$
under Neumann heat-flux actuation at $x = 0$, formalized under standard Lean axioms:

1. **Moving-boundary space-time domains**: `PDE.stefanClosedDomain`, `PDE.stefanOpenDomain`,
   `PDE.stefanPosTimeDomain`, and `PDE.stefanRightLateralDomain`, with membership APIs, inclusions,
   and openness.
2. **Piecewise continuous boundary fluxes on $[0, \infty)$**:
   `PDE.IsPiecewiseContinuousOnIci`, $[0, \infty)$-invariance, continuity bridge, vector-space and
   ring closure, compact-interval boundedness, Lebesgue interval integrability, Zero-Order Hold
   (ZOH) realization on unbounded event schedules, and benchmark witnesses.
3. **Classical one-phase Stefan solutions and total enthalpy**:
   `PDE.IsOnePhaseStefanSolution`, $C^1$ interface regularity, continuous-flux gradient extension,
   `PDE.stefanTotalEnthalpy`, and enthalpy continuity on $[0, \infty)$.
4. **Explicit exponential traveling-wave profiles and compatibility obstruction**:
   `PDE.stefanTravelingWaveInterface`, `PDE.stefanTravelingWaveTemp`,
   `PDE.stefanTravelingWaveFlux`, classical solvability for $c \ge 0$, strict positivity for
   $c > 0$, and nonexistence when $T_0(s_0) \ne T_{\mathrm{m}}$ or $s_0 \le 0$.

## Main declarations

- `PDE.stefanClosedDomain`, `PDE.stefanOpenDomain`, `PDE.stefanPosTimeDomain`,
  `PDE.stefanRightLateralDomain`: curvilinear space-time domains associated with a moving interface
  $s : \mathbb{R} \to \mathbb{R}$.
- `PDE.IsPiecewiseContinuousOnIci`,
  `PDE.IsPiecewiseContinuousOnIci.exists_abs_le_on_Icc`,
  `PDE.IsPiecewiseContinuousOnIci.intervalIntegrable`,
  `PDE.IsPiecewiseContinuousOnIci.of_eventSchedule_zoh`: piecewise continuous fluxes on
  $[0, \infty)$, compact boundedness, Lebesgue interval integrability, and ZOH realization.
- `PDE.IsOnePhaseStefanSolution`,
  `PDE.IsOnePhaseStefanSolution.exists_derivatives_of_continuousOn_q`,
  `PDE.stefanTotalEnthalpy`,
  `PDE.IsOnePhaseStefanSolution.continuousOn_stefanTotalEnthalpy`: classical one-phase Stefan
  solutions, boundary-gradient extension for continuous fluxes, and enthalpy continuity.
- `PDE.stefanTravelingWaveInterface`, `PDE.stefanTravelingWaveTemp`,
  `PDE.stefanTravelingWaveFlux`, `PDE.isOnePhaseStefanSolution_travelingWave`,
  `PDE.isOnePhaseStefanSolution_stationary`, `PDE.stefanTravelingWave_strict_pos`,
  `PDE.not_exists_isOnePhaseStefanSolution_of_ne`: exact exponential traveling-wave classical
  solutions and initial-compatibility nonexistence.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### Curvilinear space-time domains for moving interfaces -/

section Domains

/-- The closed curvilinear Stefan space-time domain
$\overline{\Omega}_s = \{(x, t) \in \mathbb{R}^2 \mid t \ge 0,\; 0 \le x \le s(t)\}$. -/
def stefanClosedDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.1 ∈ Set.Icc 0 (s p.2)}

lemma stefanClosedDomain_def (s : ℝ → ℝ) :
    stefanClosedDomain s = {p | 0 ≤ p.2 ∧ p.1 ∈ Set.Icc 0 (s p.2)} := rfl

@[simp, grind =] lemma mem_stefanClosedDomain_iff {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stefanClosedDomain s ↔ 0 ≤ p.2 ∧ p.1 ∈ Set.Icc 0 (s p.2) := Iff.rfl

/-- The open parabolic Stefan interior
$\Omega_s = \{(x, t) \in \mathbb{R}^2 \mid t > 0,\; 0 < x < s(t)\}$. -/
def stefanOpenDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ∈ Set.Ioo 0 (s p.2)}

lemma stefanOpenDomain_def (s : ℝ → ℝ) :
    stefanOpenDomain s = {p | 0 < p.2 ∧ p.1 ∈ Set.Ioo 0 (s p.2)} := rfl

@[simp, grind =] lemma mem_stefanOpenDomain_iff {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stefanOpenDomain s ↔ 0 < p.2 ∧ p.1 ∈ Set.Ioo 0 (s p.2) := Iff.rfl

/-- The positive-time spatially closed Stefan domain
$\Omega_s^+ = \{(x, t) \in \mathbb{R}^2 \mid t > 0,\; 0 \le x \le s(t)\}$. -/
def stefanPosTimeDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ∈ Set.Icc 0 (s p.2)}

lemma stefanPosTimeDomain_def (s : ℝ → ℝ) :
    stefanPosTimeDomain s = {p | 0 < p.2 ∧ p.1 ∈ Set.Icc 0 (s p.2)} := rfl

@[simp, grind =] lemma mem_stefanPosTimeDomain_iff {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stefanPosTimeDomain s ↔ 0 < p.2 ∧ p.1 ∈ Set.Icc 0 (s p.2) := Iff.rfl

/-- The right-lateral positive-time Stefan domain
$\Omega_s^{\mathrm{R}} = \{(x, t) \in \mathbb{R}^2 \mid t > 0,\; 0 < x \le s(t)\}$. -/
def stefanRightLateralDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ∈ Set.Ioc 0 (s p.2)}

lemma stefanRightLateralDomain_def (s : ℝ → ℝ) :
    stefanRightLateralDomain s = {p | 0 < p.2 ∧ p.1 ∈ Set.Ioc 0 (s p.2)} := rfl

@[simp, grind =] lemma mem_stefanRightLateralDomain_iff {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stefanRightLateralDomain s ↔ 0 < p.2 ∧ p.1 ∈ Set.Ioc 0 (s p.2) := Iff.rfl

/-- `stefanOpenDomain s` is contained in `stefanPosTimeDomain s`. -/
lemma stefanOpenDomain_subset_stefanPosTimeDomain (s : ℝ → ℝ) :
    stefanOpenDomain s ⊆ stefanPosTimeDomain s := fun _ hp ↦ ⟨hp.1, Set.Ioo_subset_Icc_self hp.2⟩

/-- `stefanRightLateralDomain s` is contained in `stefanPosTimeDomain s`. -/
lemma stefanRightLateralDomain_subset_stefanPosTimeDomain (s : ℝ → ℝ) :
    stefanRightLateralDomain s ⊆ stefanPosTimeDomain s :=
  fun _ hp ↦ ⟨hp.1, Set.Ioc_subset_Icc_self hp.2⟩

/-- `stefanPosTimeDomain s` is contained in `stefanClosedDomain s`. -/
lemma stefanPosTimeDomain_subset_stefanClosedDomain (s : ℝ → ℝ) :
    stefanPosTimeDomain s ⊆ stefanClosedDomain s := fun _ hp ↦ ⟨hp.1.le, hp.2⟩

/-- `stefanOpenDomain s` is contained in `stefanClosedDomain s`. -/
lemma stefanOpenDomain_subset_stefanClosedDomain (s : ℝ → ℝ) :
    stefanOpenDomain s ⊆ stefanClosedDomain s :=
  (stefanOpenDomain_subset_stefanPosTimeDomain s).trans
    (stefanPosTimeDomain_subset_stefanClosedDomain s)

/-- `stefanClosedDomain s` depends only on the values of $s$ on $[0, \infty)$. -/
lemma stefanClosedDomain_congr {s₁ s₂ : ℝ → ℝ} (hs : Set.EqOn s₁ s₂ (Set.Ici 0)) :
    stefanClosedDomain s₁ = stefanClosedDomain s₂ := by
  ext p; exact ⟨fun ⟨ht, hx⟩ ↦ ⟨ht, hs ht ▸ hx⟩, fun ⟨ht, hx⟩ ↦ ⟨ht, (hs ht).symm ▸ hx⟩⟩

/-- Whenever $s$ is continuous on $(0, \infty)$, `stefanOpenDomain s` is open in
$\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_stefanOpenDomain_of_continuousOn {s : ℝ → ℝ} (hs : ContinuousOn s (Set.Ioi 0)) :
    IsOpen (stefanOpenDomain s) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ ⟨ht, hx0, hxs⟩
  have hs_at : ContinuousAt s t := (hs t ht).continuousAt (Ioi_mem_nhds ht)
  have hdiff : ContinuousAt (fun q : ℝ × ℝ ↦ s q.2 - q.1) (x, t) :=
    (hs_at.comp continuous_snd.continuousAt).sub continuous_fst.continuousAt
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht,
    (isOpen_lt continuous_const continuous_fst).mem_nhds hx0,
    hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hxs))] with ⟨y, τ⟩ hτ hy hys
  exact ⟨hτ, hy, sub_pos.mp hys⟩

end Domains

/-! ### Piecewise continuous boundary fluxes on `[0, ∞)` -/

section PiecewiseContinuousFlux

/-- A function $q : \mathbb{R} \to \mathbb{R}$ is *piecewise continuous on $[0, \infty)$* if on
every compact horizon $[0, b]$ ($b \ge 0$) there exists a finite set $D \subseteq \mathbb{R}$
outside which $q$ is continuous relative to $[0, \infty)$, and $q$ admits finite right-hand limits
on $[0, b)$ and finite left-hand limits on $(0, b]$. -/
def IsPiecewiseContinuousOnIci (q : ℝ → ℝ) : Prop :=
  ∀ ⦃b : ℝ⦄, 0 ≤ b →
    ∃ D : Finset ℝ,
      (∀ t ∈ Set.Icc 0 b, t ∉ D → ContinuousWithinAt q (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ico 0 b, ∃ L : ℝ, Filter.Tendsto q (nhdsWithin t (Set.Ioi t)) (nhds L)) ∧
      (∀ t ∈ Set.Ioc 0 b, ∃ L : ℝ, Filter.Tendsto q (nhdsWithin t (Set.Iio t)) (nhds L))

lemma isPiecewiseContinuousOnIci_def (q : ℝ → ℝ) :
    IsPiecewiseContinuousOnIci q =
      (∀ ⦃b : ℝ⦄, 0 ≤ b → ∃ D : Finset ℝ,
        (∀ t ∈ Set.Icc 0 b, t ∉ D → ContinuousWithinAt q (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ico 0 b, ∃ L : ℝ, Filter.Tendsto q (nhdsWithin t (Set.Ioi t)) (nhds L)) ∧
        (∀ t ∈ Set.Ioc 0 b, ∃ L : ℝ, Filter.Tendsto q (nhdsWithin t (Set.Iio t)) (nhds L))) := rfl

@[simp, grind =] lemma isPiecewiseContinuousOnIci_iff {q : ℝ → ℝ} :
    IsPiecewiseContinuousOnIci q ↔
      ∀ ⦃b : ℝ⦄, 0 ≤ b → ∃ D : Finset ℝ,
        (∀ t ∈ Set.Icc 0 b, t ∉ D → ContinuousWithinAt q (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ico 0 b, ∃ L : ℝ, Filter.Tendsto q (nhdsWithin t (Set.Ioi t)) (nhds L)) ∧
        (∀ t ∈ Set.Ioc 0 b, ∃ L : ℝ, Filter.Tendsto q (nhdsWithin t (Set.Iio t)) (nhds L)) :=
  Iff.rfl

/-- `IsPiecewiseContinuousOnIci` is invariant under functions agreeing on $[0, \infty)$. -/
theorem IsPiecewiseContinuousOnIci.congr_on_Ici {q₁ q₂ : ℝ → ℝ}
    (hq : IsPiecewiseContinuousOnIci q₁) (heq : Set.EqOn q₁ q₂ (Set.Ici 0)) :
    IsPiecewiseContinuousOnIci q₂ := by
  intro b hb
  obtain ⟨D, hcont, hright, hleft⟩ := hq hb
  refine ⟨D, fun t ht htD ↦ (hcont t ht htD).congr (fun τ hτ ↦ (heq hτ).symm) (heq ht.1).symm,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨L, hL⟩ := hright t ht
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact heq (ht.1.trans (mem_Ioi.mp hτ).le)
  · obtain ⟨L, hL⟩ := hleft t ht
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1)] with τ hτ
    exact heq (mem_Ioi.mp hτ).le

/-- Pointwise agreement on $[0, \infty)$ preserves `IsPiecewiseContinuousOnIci` symmetrically. -/
theorem isPiecewiseContinuousOnIci_congr_on_Ici {q₁ q₂ : ℝ → ℝ}
    (heq : Set.EqOn q₁ q₂ (Set.Ici 0)) :
    IsPiecewiseContinuousOnIci q₁ ↔ IsPiecewiseContinuousOnIci q₂ :=
  ⟨fun h ↦ h.congr_on_Ici heq, fun h ↦ h.congr_on_Ici heq.symm⟩

/-- Every function continuous on $[0, \infty)$ is piecewise continuous on $[0, \infty)$. -/
theorem IsPiecewiseContinuousOnIci.of_continuousOn {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Ici 0)) :
    IsPiecewiseContinuousOnIci q := by
  intro b _
  refine ⟨∅, fun t ht _ ↦ hq t ht.1, fun t ht ↦ ⟨q t, ?_⟩, fun t ht ↦ ⟨q t, ?_⟩⟩
  · exact (hq t ht.1).mono fun τ (hτ : t < τ) ↦ ht.1.trans hτ.le
  · exact ((hq t ht.1.le).continuousAt (Ici_mem_nhds ht.1)).continuousWithinAt

/-- Every globally continuous function $q : \mathbb{R} \to \mathbb{R}$ is piecewise continuous on
$[0, \infty)$. -/
theorem IsPiecewiseContinuousOnIci.of_continuous {q : ℝ → ℝ} (hq : Continuous q) :
    IsPiecewiseContinuousOnIci q := IsPiecewiseContinuousOnIci.of_continuousOn hq.continuousOn

/-- Every constant function on $\mathbb{R}$ is piecewise continuous on $[0, \infty)$. -/
theorem isPiecewiseContinuousOnIci_const (c : ℝ) :
    IsPiecewiseContinuousOnIci (fun _ ↦ c) :=
  IsPiecewiseContinuousOnIci.of_continuousOn continuousOn_const

/-- Piecewise continuous functions on $[0, \infty)$ are closed under pointwise addition. -/
theorem IsPiecewiseContinuousOnIci.add {q₁ q₂ : ℝ → ℝ}
    (hq₁ : IsPiecewiseContinuousOnIci q₁) (hq₂ : IsPiecewiseContinuousOnIci q₂) :
    IsPiecewiseContinuousOnIci (fun t ↦ q₁ t + q₂ t) := by
  classical
  intro b hb
  obtain ⟨D₁, hc₁, hr₁, hl₁⟩ := hq₁ hb; obtain ⟨D₂, hc₂, hr₂, hl₂⟩ := hq₂ hb
  refine ⟨D₁ ∪ D₂, fun t ht htD ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Finset.mem_union, not_or] at htD; exact (hc₁ t ht htD.1).add (hc₂ t ht htD.2)
  · obtain ⟨L₁, hL₁⟩ := hr₁ t ht; obtain ⟨L₂, hL₂⟩ := hr₂ t ht; exact ⟨L₁ + L₂, hL₁.add hL₂⟩
  · obtain ⟨L₁, hL₁⟩ := hl₁ t ht; obtain ⟨L₂, hL₂⟩ := hl₂ t ht; exact ⟨L₁ + L₂, hL₁.add hL₂⟩

/-- Piecewise continuous functions on $[0, \infty)$ are closed under scalar multiplication. -/
theorem IsPiecewiseContinuousOnIci.const_mul {q : ℝ → ℝ} (c : ℝ)
    (hq : IsPiecewiseContinuousOnIci q) :
    IsPiecewiseContinuousOnIci (fun t ↦ c * q t) := by
  intro b hb
  obtain ⟨D, hc, hr, hl⟩ := hq hb
  refine ⟨D, fun t ht htD ↦ (hc t ht htD).const_mul c, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨L, hL⟩ := hr t ht; exact ⟨c * L, hL.const_mul c⟩
  · obtain ⟨L, hL⟩ := hl t ht; exact ⟨c * L, hL.const_mul c⟩

/-- Piecewise continuous functions on $[0, \infty)$ are closed under pointwise negation. -/
theorem IsPiecewiseContinuousOnIci.neg {q : ℝ → ℝ} (hq : IsPiecewiseContinuousOnIci q) :
    IsPiecewiseContinuousOnIci (fun t ↦ -q t) := by simpa using hq.const_mul (-1)

/-- Piecewise continuous functions on $[0, \infty)$ are closed under pointwise subtraction. -/
theorem IsPiecewiseContinuousOnIci.sub {q₁ q₂ : ℝ → ℝ}
    (hq₁ : IsPiecewiseContinuousOnIci q₁) (hq₂ : IsPiecewiseContinuousOnIci q₂) :
    IsPiecewiseContinuousOnIci (fun t ↦ q₁ t - q₂ t) := by
  simpa only [sub_eq_add_neg] using hq₁.add hq₂.neg

/-- Piecewise continuous functions on $[0, \infty)$ are closed under pointwise multiplication. -/
theorem IsPiecewiseContinuousOnIci.mul {q₁ q₂ : ℝ → ℝ}
    (hq₁ : IsPiecewiseContinuousOnIci q₁) (hq₂ : IsPiecewiseContinuousOnIci q₂) :
    IsPiecewiseContinuousOnIci (fun t ↦ q₁ t * q₂ t) := by
  classical
  intro b hb
  obtain ⟨D₁, hc₁, hr₁, hl₁⟩ := hq₁ hb; obtain ⟨D₂, hc₂, hr₂, hl₂⟩ := hq₂ hb
  refine ⟨D₁ ∪ D₂, fun t ht htD ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Finset.mem_union, not_or] at htD; exact (hc₁ t ht htD.1).mul (hc₂ t ht htD.2)
  · obtain ⟨L₁, hL₁⟩ := hr₁ t ht; obtain ⟨L₂, hL₂⟩ := hr₂ t ht; exact ⟨L₁ * L₂, hL₁.mul hL₂⟩
  · obtain ⟨L₁, hL₁⟩ := hl₁ t ht; obtain ⟨L₂, hL₂⟩ := hl₂ t ht; exact ⟨L₁ * L₂, hL₁.mul hL₂⟩

/-- On any horizon $(0, b]$ ($b \ge 0$), a piecewise continuous function $q$ on $[0, \infty)$ is
two-sidedly continuous (`ContinuousAt q t`) outside a finite subset $D \subseteq \mathbb{R}$. -/
theorem IsPiecewiseContinuousOnIci.exists_finset_continuousAt_Ioc {q : ℝ → ℝ}
    (hq : IsPiecewiseContinuousOnIci q) {b : ℝ} (hb : 0 ≤ b) :
    ∃ D : Finset ℝ, ∀ t ∈ Set.Ioc 0 b, t ∉ D → ContinuousAt q t := by
  obtain ⟨D, hc, _, _⟩ := hq hb
  exact ⟨D, fun t ht htD ↦ (hc t ⟨ht.1.le, ht.2⟩ htD).continuousAt (Ici_mem_nhds ht.1)⟩

private lemma eventually_abs_le_of_tendsto_nhdsWithin {q : ℝ → ℝ} {x L : ℝ} {S : Set ℝ}
    (hL : Filter.Tendsto q (nhdsWithin x S) (nhds L)) :
    ∀ᶠ y in 𝓝 x, y ∈ S → |q y| ≤ |L| + 1 := by
  filter_upwards [eventually_nhdsWithin_iff.mp
    (hL.eventually (Metric.ball_mem_nhds L zero_lt_one))] with y hy hyS
  have hd : |q y - L| < 1 := by simpa [Real.dist_eq] using hy hyS
  linarith [abs_sub_abs_le_abs_sub (q y) L]

/-- Compact-interval boundedness: every piecewise continuous function $q$ on $[0, \infty)$ is
bounded in absolute value on $[0, b]$ for every $b \ge 0$. -/
theorem IsPiecewiseContinuousOnIci.exists_abs_le_on_Icc {q : ℝ → ℝ}
    (hq : IsPiecewiseContinuousOnIci q) {b : ℝ} (hb : 0 ≤ b) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 b, |q t| ≤ M := by
  obtain ⟨_, _, hright, hleft⟩ := hq hb
  have hloc : ∀ x : ℝ, ∃ M : ℝ, 0 ≤ M ∧
      (x ∈ Set.Icc 0 b → ∀ᶠ y in 𝓝 x, y ∈ Set.Icc 0 b → |q y| ≤ M) := by
    intro x
    by_cases hx : x ∈ Set.Icc 0 b; swap
    · exact ⟨0, le_rfl, fun h ↦ (hx h).elim⟩
    have h_gt : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ᶠ y in 𝓝 x, y ∈ Set.Icc 0 b → x < y → |q y| ≤ M₁ := by
      rcases lt_or_eq_of_le hx.2 with hxb | rfl
      · obtain ⟨L, hL⟩ := hright x ⟨hx.1, hxb⟩
        refine ⟨|L| + 1, by positivity, ?_⟩
        filter_upwards [eventually_abs_le_of_tendsto_nhdsWithin hL] with y hy _ hxy
        exact hy hxy
      · exact ⟨0, le_rfl, Eventually.of_forall fun y hy hxy ↦ by linarith [hy.2]⟩
    have h_lt : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ᶠ y in 𝓝 x, y ∈ Set.Icc 0 b → y < x → |q y| ≤ M₂ := by
      rcases lt_or_eq_of_le hx.1 with hx0 | h0x
      · obtain ⟨L, hL⟩ := hleft x ⟨hx0, hx.2⟩
        refine ⟨|L| + 1, by positivity, ?_⟩
        filter_upwards [eventually_abs_le_of_tendsto_nhdsWithin hL] with y hy _ hyx
        exact hy hyx
      · exact ⟨0, le_rfl, Eventually.of_forall fun y hy hyx ↦ by linarith [hy.1, h0x]⟩
    obtain ⟨M₁, _, hM₁⟩ := h_gt; obtain ⟨M₂, _, hM₂⟩ := h_lt
    refine ⟨max |q x| (max M₁ M₂), le_trans (abs_nonneg _) (le_max_left _ _), fun _ ↦ ?_⟩
    filter_upwards [hM₁, hM₂] with y hy₁ hy₂ hyIcc
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · exact (hy₂ hyIcc hyx).trans ((le_max_right M₁ M₂).trans (le_max_right _ _))
    · exact le_max_left _ _
    · exact (hy₁ hyIcc hxy).trans ((le_max_left M₁ M₂).trans (le_max_right _ _))
  choose Mloc hMloc_nn hMloc using hloc
  obtain ⟨F, _, hcover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun x ↦ {y | y ∈ Set.Icc 0 b → |q y| ≤ Mloc x}) hMloc
  refine ⟨∑ x ∈ F, Mloc x, Finset.sum_nonneg fun x _ ↦ hMloc_nn x, fun t ht ↦ ?_⟩
  obtain ⟨x, hxF, htx⟩ := mem_iUnion₂.mp (hcover ht)
  exact (htx ht).trans (Finset.single_le_sum (fun y _ ↦ hMloc_nn y) hxF)

/-- Lebesgue interval integrability: every piecewise continuous function $q$ on $[0, \infty)$ is
interval-integrable on $[a, b]$ whenever $0 \le a \le b$. -/
theorem IsPiecewiseContinuousOnIci.intervalIntegrable {q : ℝ → ℝ}
    (hq : IsPiecewiseContinuousOnIci q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable q MeasureTheory.volume a b := by
  have hb : 0 ≤ b := ha.trans hab
  obtain ⟨M, _, hM⟩ := hq.exists_abs_le_on_Icc hb
  obtain ⟨D, hD⟩ := hq.exists_finset_continuousAt_Ioc hb
  let S : Set ℝ := Set.Ioo a b \ ↑D
  have hS_meas : MeasurableSet S := measurableSet_Ioo.diff D.measurableSet
  have hq_cont_S : ContinuousOn q S :=
    fun t ⟨htIoo, htD⟩ ↦ (hD t ⟨ha.trans_lt htIoo.1, htIoo.2.le⟩ htD).continuousWithinAt
  have hS_ae : S =ᵐ[volume] Set.uIoc a b := by
    rw [Set.uIoc_of_le hab, Filter.eventuallyEqSet_iff]
    have hdiff_null : volume (Set.Ioc a b \ S) = 0 := by
      refine Set.Finite.measure_zero
        ((D.finite_toSet.union (Set.finite_singleton b)).subset fun t ht ↦ ?_) volume
      rcases eq_or_lt_of_le ht.1.2 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl (by by_contra htD; exact ht.2 ⟨⟨ht.1.1, hlt⟩, htD⟩)
    have hsub : S ⊆ Set.Ioc a b := fun t ht ↦ ⟨ht.1.1, ht.1.2.le⟩
    have hsymm : {x | ¬ (x ∈ S ↔ x ∈ Set.Ioc a b)} = Set.Ioc a b \ S := by
      ext x
      exact ⟨fun hx ↦ ⟨by
          by_contra hxI; exact hx ⟨fun h ↦ (hxI (hsub h)).elim, fun h ↦ (hxI h).elim⟩,
        fun hxS ↦ hx ⟨fun _ ↦ hsub hxS, fun _ ↦ hxS⟩⟩, fun ⟨hxI, hxS⟩ hiff ↦ hxS (hiff.mpr hxI)⟩
    refine ae_iff.mpr ?_
    rwa [hsymm]
  have haesm : AEStronglyMeasurable q (volume.restrict (Set.uIoc a b)) := by
    rw [← Measure.restrict_congr_set hS_ae]; exact hq_cont_S.aestronglyMeasurable hS_meas
  refine (intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := M)).mono_fun' haesm ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
  rw [Set.uIoc_of_le hab] at ht
  simpa only [Real.norm_eq_abs] using hM t ⟨ha.trans ht.1.le, ht.2⟩

/-- Symmetric interval integrability on $[0, \infty)$ between any $a \ge 0$ and $b \ge 0$. -/
theorem IsPiecewiseContinuousOnIci.intervalIntegrable_of_nonneg {q : ℝ → ℝ}
    (hq : IsPiecewiseContinuousOnIci q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable q MeasureTheory.volume a b := by
  rcases le_total a b with hab | hba
  · exact hq.intervalIntegrable ha hab
  · exact (hq.intervalIntegrable hb hba).symm

/-- Zero-Order Hold (ZOH) realization: if $\tau : \mathbb{N} \to \mathbb{R}$ is an unbounded event
schedule ($\tau_0 = 0$, $\tau$ nondecreasing, and $\tau_j \to +\infty$) and $q(t) = v_j$ on every
half-open inter-event interval $[\tau_j, \tau_{j+1})$, then $q$ is piecewise continuous on
$[0, \infty)$. -/
theorem IsPiecewiseContinuousOnIci.of_eventSchedule_zoh {τ v : ℕ → ℝ} {q : ℝ → ℝ}
    (hτ : PaperLib.Dynamics.IsEventSchedule τ) (hdiv : Filter.Tendsto τ Filter.atTop Filter.atTop)
    (hq : ∀ j : ℕ, ∀ t ∈ Set.Ico (τ j) (τ (j + 1)), q t = v j) :
    IsPiecewiseContinuousOnIci q := by
  classical
  intro b hb
  obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop b).exists
  have hb_lt : b < τ (N + 1) := hN.trans_le (hτ.monotone (Nat.le_succ N))
  let D : Finset ℝ := (Finset.range (N + 2)).image τ
  have hright_idx : ∀ t : ℝ, 0 ≤ t → t ≤ b → ∃ k ≤ N, τ k ≤ t ∧ t < τ (k + 1) := by
    intro t ht0 htb
    let Sr : Finset ℕ := (Finset.range (N + 1)).filter fun j ↦ τ j ≤ t
    have h0 : 0 ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N),
      hτ.zero_eq.trans_le ht0⟩
    let k : ℕ := Sr.max' ⟨0, h0⟩
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem Sr ⟨0, h0⟩)
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
    refine ⟨k, hk_le, hk_mem.2, ?_⟩
    rcases eq_or_lt_of_le hk_le with hk_eq | hlt
    · rw [hk_eq]; exact htb.trans_lt hb_lt
    · by_contra hge; push Not at hge
      have := Finset.le_max' Sr (k + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hlt), hge⟩)
      omega
  refine ⟨D, fun t ht htD ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨k, hk_le, hτk_le, ht_lt⟩ := hright_idx t ht.1 ht.2
    have hτk_mem : τ k ∈ D := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    have hτk_lt : τ k < t := lt_of_le_of_ne hτk_le fun heq ↦ htD (heq ▸ hτk_mem)
    have hev : q =ᶠ[𝓝 t] fun _ ↦ v k := by
      filter_upwards [Ioo_mem_nhds hτk_lt ht_lt] with s hs; exact hq k s ⟨hs.1.le, hs.2⟩
    exact ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ v k) t).congr
      hev.symm).continuousWithinAt
  · obtain ⟨k, _, hτk_le, ht_lt⟩ := hright_idx t ht.1 ht.2.le
    refine ⟨v k, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi t) (Iio_mem_nhds ht_lt)] with s hs
    exact (hq k s ⟨hτk_le.trans hs.1.le, hs.2⟩).symm
  · let Sl : Finset ℕ := (Finset.range (N + 1)).filter fun j ↦ τ j < t
    have h0 : 0 ∈ Sl := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N),
      hτ.zero_eq.trans_lt ht.1⟩
    let k : ℕ := Sl.max' ⟨0, h0⟩
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem Sl ⟨0, h0⟩)
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
    have ht_le : t ≤ τ (k + 1) := by
      rcases eq_or_lt_of_le hk_le with hk_eq | hlt
      · rw [hk_eq]; exact (ht.2.trans_lt hb_lt).le
      · by_contra hgt; push Not at hgt
        have := Finset.le_max' Sl (k + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hlt), hgt⟩)
        omega
    refine ⟨v k, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [inter_mem_nhdsWithin (Set.Iio t) (Ioi_mem_nhds hk_mem.2)] with s hs
    exact (hq k s ⟨hs.2.le, hs.1.trans_le ht_le⟩).symm

/-- Non-vacuity benchmark: the unit step at $t = 1$ (realized as a ZOH signal on $\tau_j = j$) is
piecewise continuous on $[0, \infty)$ yet not continuous on $[0, \infty)$. -/
theorem exists_isPiecewiseContinuousOnIci_not_continuousOn :
    ∃ q : ℝ → ℝ, IsPiecewiseContinuousOnIci q ∧ ¬ ContinuousOn q (Set.Ici 0) := by
  let q : ℝ → ℝ := (Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)
  have hτ : PaperLib.Dynamics.IsEventSchedule (fun j : ℕ ↦ (j : ℝ)) :=
    ⟨Nat.cast_zero, fun _ _ hij ↦ Nat.cast_le.mpr hij⟩
  have hq_pc : IsPiecewiseContinuousOnIci q :=
    IsPiecewiseContinuousOnIci.of_eventSchedule_zoh hτ tendsto_natCast_atTop_atTop
      (v := fun j ↦ if j = 0 then 0 else 1) fun j t ht ↦ by
        cases j with
        | zero => simp [q, not_le.mpr (by simpa using ht.2)]
        | succ m =>
          have h1 : (1 : ℝ) ≤ t :=
            (by exact_mod_cast Nat.succ_pos m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)).trans ht.1
          simp [q, h1]
  refine ⟨q, hq_pc, fun hc ↦ ?_⟩
  have hcont1 : ContinuousAt q 1 := (hc 1 zero_le_one).continuousAt (Ici_mem_nhds zero_lt_one)
  have hlim1 : Tendsto q (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa [q] using hcont1.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto q (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs; simp [q, not_le.mpr (mem_Iio.mp hs)]
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

/-- Negative benchmark: $t \mapsto t^{-1}$ is not piecewise continuous on $[0, \infty)$. -/
theorem not_isPiecewiseContinuousOnIci_inv :
    ¬ IsPiecewiseContinuousOnIci (fun t : ℝ ↦ t⁻¹) := by
  intro hq
  obtain ⟨M, _, hM⟩ := hq.exists_abs_le_on_Icc zero_le_one
  have hδ_pos : 0 < (M + 2)⁻¹ := inv_pos.mpr (by linarith [abs_nonneg (0 : ℝ)⁻¹, hM 0 ⟨le_rfl,
    zero_le_one⟩])
  have hbound := hM (M + 2)⁻¹ ⟨hδ_pos.le, inv_le_one_of_one_le₀
    (by linarith [abs_nonneg (0 : ℝ)⁻¹, hM 0 ⟨le_rfl, zero_le_one⟩])⟩
  rw [abs_of_pos (inv_pos.mpr hδ_pos), inv_inv] at hbound; linarith

end PiecewiseContinuousFlux

/-! ### Classical one-phase Stefan solutions and total enthalpy -/

section ClassicalSolution

/-- Classical solution predicate for the one-dimensional one-phase Stefan free-boundary problem on
$[0, \infty)$ with diffusivity $\alpha$, reciprocal volumetric latent-heat parameter $\beta$,
conductivity $k$, melting temperature $T_{\mathrm{m}}$, initial interface position $s_0$, initial
temperature $T_0$, and boundary heat flux $q$:
$T_t = \alpha T_{xx}$ on $\Omega_s$, $T(x, 0) = T_0(x)$ on $[0, s_0]$,
$T(s(t), t) = T_{\mathrm{m}}$ and $\dot{s}(t) = -\beta T_x(s(t), t)$ on $[0, \infty)$, and
$-k T_x(0, t) = q(t)$ at every continuity instant $t > 0$ of $q$. -/
def IsOnePhaseStefanSolution (α β k Tm s₀ : ℝ) (T₀ q : ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  s 0 = s₀ ∧
  (∀ t ≥ 0, 0 < s t) ∧
  ContinuousOn (Function.uncurry T) (stefanClosedDomain s) ∧
  (∀ x ∈ Set.Icc 0 s₀, T x 0 = T₀ x) ∧
  (∀ t ≥ 0, T (s t) t = Tm) ∧
  ∃ Tx Txx Tt : ℝ → ℝ → ℝ,
    ContinuousOn (Function.uncurry Txx) (stefanOpenDomain s) ∧
    ContinuousOn (Function.uncurry Tt) (stefanOpenDomain s) ∧
    ContinuousOn (Function.uncurry Tx) (stefanRightLateralDomain s) ∧
    ContinuousOn (fun t ↦ Tx (s t) t) (Set.Ici 0) ∧
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
      HasDerivAt (fun y ↦ T y t) (Tx x t) x ∧
      HasDerivAt (fun y ↦ Tx y t) (Txx x t) x ∧
      HasDerivAt (fun τ ↦ T x τ) (Tt x t) t ∧
      Tt x t = α * Txx x t) ∧
    (∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Set.Icc 0 (s t)) (s t) ∧
      HasDerivWithinAt s (-β * Tx (s t) t) (Set.Ici 0) t) ∧
    (∀ t > 0, ContinuousAt q t →
      ContinuousWithinAt (Function.uncurry Tx) (stefanPosTimeDomain s) (0, t) ∧
      HasDerivWithinAt (fun y ↦ T y t) (Tx 0 t) (Set.Icc 0 (s t)) 0 ∧
      -k * Tx 0 t = q t)

lemma isOnePhaseStefanSolution_def (α β k Tm s₀ : ℝ) (T₀ q : ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s =
      (s 0 = s₀ ∧ (∀ t ≥ 0, 0 < s t) ∧ ContinuousOn (Function.uncurry T) (stefanClosedDomain s) ∧
      (∀ x ∈ Set.Icc 0 s₀, T x 0 = T₀ x) ∧ (∀ t ≥ 0, T (s t) t = Tm) ∧
      ∃ Tx Txx Tt : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry Txx) (stefanOpenDomain s) ∧
        ContinuousOn (Function.uncurry Tt) (stefanOpenDomain s) ∧
        ContinuousOn (Function.uncurry Tx) (stefanRightLateralDomain s) ∧
        ContinuousOn (fun t ↦ Tx (s t) t) (Set.Ici 0) ∧
        (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
          HasDerivAt (fun y ↦ T y t) (Tx x t) x ∧ HasDerivAt (fun y ↦ Tx y t) (Txx x t) x ∧
          HasDerivAt (fun τ ↦ T x τ) (Tt x t) t ∧ Tt x t = α * Txx x t) ∧
        (∀ t ≥ 0,
          HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Set.Icc 0 (s t)) (s t) ∧
          HasDerivWithinAt s (-β * Tx (s t) t) (Set.Ici 0) t) ∧
        (∀ t > 0, ContinuousAt q t →
          ContinuousWithinAt (Function.uncurry Tx) (stefanPosTimeDomain s) (0, t) ∧
          HasDerivWithinAt (fun y ↦ T y t) (Tx 0 t) (Set.Icc 0 (s t)) 0 ∧
          -k * Tx 0 t = q t)) := rfl

@[simp, grind =] lemma isOnePhaseStefanSolution_iff {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ} :
    IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s ↔
      s 0 = s₀ ∧ (∀ t ≥ 0, 0 < s t) ∧ ContinuousOn (Function.uncurry T) (stefanClosedDomain s) ∧
      (∀ x ∈ Set.Icc 0 s₀, T x 0 = T₀ x) ∧ (∀ t ≥ 0, T (s t) t = Tm) ∧
      ∃ Tx Txx Tt : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry Txx) (stefanOpenDomain s) ∧
        ContinuousOn (Function.uncurry Tt) (stefanOpenDomain s) ∧
        ContinuousOn (Function.uncurry Tx) (stefanRightLateralDomain s) ∧
        ContinuousOn (fun t ↦ Tx (s t) t) (Set.Ici 0) ∧
        (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
          HasDerivAt (fun y ↦ T y t) (Tx x t) x ∧ HasDerivAt (fun y ↦ Tx y t) (Txx x t) x ∧
          HasDerivAt (fun τ ↦ T x τ) (Tt x t) t ∧ Tt x t = α * Txx x t) ∧
        (∀ t ≥ 0,
          HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Set.Icc 0 (s t)) (s t) ∧
          HasDerivWithinAt s (-β * Tx (s t) t) (Set.Ici 0) t) ∧
        (∀ t > 0, ContinuousAt q t →
          ContinuousWithinAt (Function.uncurry Tx) (stefanPosTimeDomain s) (0, t) ∧
          HasDerivWithinAt (fun y ↦ T y t) (Tx 0 t) (Set.Icc 0 (s t)) 0 ∧
          -k * Tx 0 t = q t) := Iff.rfl

section Projections

variable {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}

/-- Initial interface position $s(0) = s_0$. -/
lemma IsOnePhaseStefanSolution.s_zero
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) : s 0 = s₀ := hsol.1

/-- Strict positivity $s(t) > 0$ of the moving interface at every $t \ge 0$. -/
lemma IsOnePhaseStefanSolution.s_pos
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 ≤ t) :
    0 < s t := hsol.2.1 t ht

/-- Nonnegativity $s(t) \ge 0$ of the moving interface at every $t \ge 0$. -/
lemma IsOnePhaseStefanSolution.s_nonneg
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ s t := (hsol.s_pos ht).le

/-- Strict positivity $s_0 > 0$ of the initial interface position. -/
lemma IsOnePhaseStefanSolution.s₀_pos
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) : 0 < s₀ :=
  hsol.s_zero ▸ hsol.s_pos le_rfl

/-- Joint continuity of $T$ on `stefanClosedDomain s`. -/
lemma IsOnePhaseStefanSolution.continuousOn_T
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) :
    ContinuousOn (Function.uncurry T) (stefanClosedDomain s) := hsol.2.2.1

/-- Spatial slice continuity of $x \mapsto T(x, t)$ on $[0, s(t)]$ at every $t \ge 0$. -/
lemma IsOnePhaseStefanSolution.continuousOn_T_slice
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ T x t) (Set.Icc 0 (s t)) :=
  hsol.continuousOn_T.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨ht, hx⟩

/-- Spatial slice interval integrability of $x \mapsto T(x, t)$ on $[0, s(t)]$ for $t \ge 0$. -/
lemma IsOnePhaseStefanSolution.intervalIntegrable_T_slice
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun x ↦ T x t) MeasureTheory.volume 0 (s t) :=
  (hsol.continuousOn_T_slice ht).intervalIntegrable_of_Icc (hsol.s_nonneg ht)

/-- Initial temperature condition $T(x, 0) = T_0(x)$ for $x \in [0, s_0]$. -/
lemma IsOnePhaseStefanSolution.init_eq
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {x : ℝ} (hx : x ∈ Set.Icc 0 s₀) :
    T x 0 = T₀ x := hsol.2.2.2.1 x hx

/-- Isothermal melting-interface condition $T(s(t), t) = T_{\mathrm{m}}$ for $t \ge 0$. -/
lemma IsOnePhaseStefanSolution.interface_eq
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 ≤ t) :
    T (s t) t = Tm := hsol.2.2.2.2.1 t ht

/-- Initial interface compatibility $T_0(s_0) = T_{\mathrm{m}}$ forced by continuity at $(s_0, 0)$.
-/
theorem IsOnePhaseStefanSolution.init_interface_compat
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) : T₀ s₀ = Tm := by
  rw [← hsol.init_eq ⟨hsol.s₀_pos.le, le_rfl⟩, ← hsol.s_zero, hsol.interface_eq le_rfl]

/-- Extraction of the derivative witnesses $(T_x, T_{xx}, T_t)$ of a classical Stefan solution. -/
lemma IsOnePhaseStefanSolution.exists_derivatives
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) :
    ∃ Tx Txx Tt : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Txx) (stefanOpenDomain s) ∧
      ContinuousOn (Function.uncurry Tt) (stefanOpenDomain s) ∧
      ContinuousOn (Function.uncurry Tx) (stefanRightLateralDomain s) ∧
      ContinuousOn (fun t ↦ Tx (s t) t) (Set.Ici 0) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
        HasDerivAt (fun y ↦ T y t) (Tx x t) x ∧ HasDerivAt (fun y ↦ Tx y t) (Txx x t) x ∧
        HasDerivAt (fun τ ↦ T x τ) (Tt x t) t ∧ Tt x t = α * Txx x t) ∧
      (∀ t ≥ 0,
        HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Set.Icc 0 (s t)) (s t) ∧
        HasDerivWithinAt s (-β * Tx (s t) t) (Set.Ici 0) t) ∧
      (∀ t > 0, ContinuousAt q t →
        ContinuousWithinAt (Function.uncurry Tx) (stefanPosTimeDomain s) (0, t) ∧
        HasDerivWithinAt (fun y ↦ T y t) (Tx 0 t) (Set.Icc 0 (s t)) 0 ∧
        -k * Tx 0 t = q t) := hsol.2.2.2.2.2

/-- The moving interface $s$ of any classical one-phase Stefan solution is continuous on
$[0, \infty)$. -/
theorem IsOnePhaseStefanSolution.continuousOn_s
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) : ContinuousOn s (Set.Ici 0) := by
  obtain ⟨Tx, _, _, _, _, _, _, _, hstefan, _⟩ := hsol.exists_derivatives
  exact fun t ht ↦ (hstefan t ht).2.continuousWithinAt

/-- For any classical one-phase Stefan solution, `stefanOpenDomain s` is open in
$\mathbb{R} \times \mathbb{R}$. -/
theorem IsOnePhaseStefanSolution.isOpen_stefanOpenDomain
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) : IsOpen (stefanOpenDomain s) :=
  isOpen_stefanOpenDomain_of_continuousOn (hsol.continuousOn_s.mono Set.Ioi_subset_Ici_self)

/-- Canonical Stefan interface law within $[0, \infty)$ expressed via `derivWithin`. -/
theorem IsOnePhaseStefanSolution.hasDerivWithinAt_s
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt s (-β * derivWithin (fun y ↦ T y t) (Set.Icc 0 (s t)) (s t))
      (Set.Ici 0) t := by
  obtain ⟨Tx, _, _, _, _, _, _, _, hstefan, _⟩ := hsol.exists_derivatives
  have huniq := uniqueDiffOn_Icc (hsol.s_pos ht) (s t) ⟨(hsol.s_pos ht).le, le_rfl⟩
  exact ((hstefan t ht).1.derivWithin huniq).symm ▸ (hstefan t ht).2

/-- Two-sided differentiability of $s$ at every $t > 0$, with derivative
$-\beta\,\partial_x T(s(t)^-, t)$. -/
theorem IsOnePhaseStefanSolution.hasDerivAt_s
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (-β * derivWithin (fun y ↦ T y t) (Set.Icc 0 (s t)) (s t)) t :=
  (hsol.hasDerivWithinAt_s ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Explicit formula for `deriv s t` at strictly positive times $t > 0$. -/
lemma IsOnePhaseStefanSolution.deriv_s_eq
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) {t : ℝ} (ht : 0 < t) :
    deriv s t = -β * derivWithin (fun y ↦ T y t) (Set.Icc 0 (s t)) (s t) :=
  (hsol.hasDerivAt_s ht).deriv

/-- Continuity of the relative interface velocity on $[0, \infty)$. -/
theorem IsOnePhaseStefanSolution.continuousOn_derivWithin_s
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) :
    ContinuousOn (fun t ↦ derivWithin s (Set.Ici 0) t) (Set.Ici 0) := by
  obtain ⟨Tx, _, _, _, _, _, hTx_s, _, hstefan, _⟩ := hsol.exists_derivatives
  exact (hTx_s.const_mul (-β)).congr fun t ht ↦
    (hstefan t ht).2.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Continuity of `deriv s` on $(0, \infty)$. -/
theorem IsOnePhaseStefanSolution.continuousOn_deriv_s
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) :
    ContinuousOn (deriv s) (Set.Ioi 0) := by
  refine (hsol.continuousOn_derivWithin_s.mono Set.Ioi_subset_Ici_self).congr fun t ht ↦ ?_
  rw [hsol.deriv_s_eq ht]
  exact ((hsol.hasDerivWithinAt_s ht.le).derivWithin (uniqueDiffOn_Ici 0 t ht.le)).symm

/-- When the boundary flux $q$ is continuous on $(0, \infty)$, the spatial gradient witness $T_x$
is jointly continuous on `stefanPosTimeDomain s`, represents the relative spatial derivative across
all $x \in [0, s(t)]$, and satisfies Fourier's law $-k\,T_x(0, t) = q(t)$ at every $t > 0$. -/
theorem IsOnePhaseStefanSolution.exists_derivatives_of_continuousOn_q
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) (hq : ContinuousOn q (Set.Ioi 0)) :
    ∃ Tx Txx Tt : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Tx) (stefanPosTimeDomain s) ∧
      ContinuousOn (Function.uncurry Txx) (stefanOpenDomain s) ∧
      ContinuousOn (Function.uncurry Tt) (stefanOpenDomain s) ∧
      ContinuousOn (fun t ↦ Tx (s t) t) (Set.Ici 0) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
        HasDerivAt (fun y ↦ T y t) (Tx x t) x ∧ HasDerivAt (fun y ↦ Tx y t) (Txx x t) x ∧
        HasDerivAt (fun τ ↦ T x τ) (Tt x t) t ∧ Tt x t = α * Txx x t) ∧
      (∀ t > 0, ∀ x ∈ Set.Icc 0 (s t),
        HasDerivWithinAt (fun y ↦ T y t) (Tx x t) (Set.Icc 0 (s t)) x) ∧
      (∀ t ≥ 0,
        HasDerivWithinAt (fun y ↦ T y t) (Tx (s t) t) (Set.Icc 0 (s t)) (s t) ∧
        HasDerivWithinAt s (-β * Tx (s t) t) (Set.Ici 0) t) ∧
      (∀ t > 0, -k * Tx 0 t = q t) := by
  obtain ⟨Tx, Txx, Tt, hTxx, hTt, hTx_rlat, hTx_s, hint, hstefan, hleft⟩ :=
    hsol.exists_derivatives
  have hq_at : ∀ t > 0, ContinuousAt q t := fun t ht ↦ (hq t ht).continuousAt (Ioi_mem_nhds ht)
  refine ⟨Tx, Txx, Tt, ?_, hTxx, hTt, hTx_s, hint, ?_, hstefan,
    fun t ht ↦ (hleft t ht (hq_at t ht)).2.2⟩
  · rintro ⟨x, t⟩ ⟨ht, hx0, hxs⟩
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · exact (hleft t ht (hq_at t ht)).1
    · have hrlat := hTx_rlat (x, t) ⟨ht, hx_pos, hxs⟩
      have heq_set : {p : ℝ × ℝ | 0 < p.1} ∩ stefanPosTimeDomain s =
          stefanRightLateralDomain s := by
        ext ⟨y, τ⟩
        simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_stefanPosTimeDomain_iff, mem_Icc,
          mem_stefanRightLateralDomain_iff, mem_Ioc]
        exact ⟨fun ⟨hy, hτ, _, hys⟩ ↦ ⟨hτ, hy, hys⟩, fun ⟨hτ, hy, hys⟩ ↦ ⟨hy, hτ, hy.le, hys⟩⟩
      have hmem : {p : ℝ × ℝ | 0 < p.1} ∈ nhdsWithin (x, t) (stefanPosTimeDomain s) :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hx_pos)
      rwa [ContinuousWithinAt, ← nhdsWithin_inter_of_mem hmem, heq_set]
  · intro t ht x ⟨hx0, hxs⟩
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · exact (hleft t ht (hq_at t ht)).2.1
    · rcases eq_or_lt_of_le hxs with rfl | hx_lt
      · exact (hstefan t ht.le).1
      · exact (hint t ht x ⟨hx_pos, hx_lt⟩).1.hasDerivWithinAt

/-- Data congruence: `IsOnePhaseStefanSolution` depends on $T_0$ only on $[0, s_0]$ and on $q$
only on $[0, \infty)$. -/
theorem IsOnePhaseStefanSolution.congr_data {T₀₁ T₀₂ q₁ q₂ : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀₁ q₁ T s)
    (hT₀ : Set.EqOn T₀₁ T₀₂ (Set.Icc 0 s₀)) (hq : Set.EqOn q₁ q₂ (Set.Ici 0)) :
    IsOnePhaseStefanSolution α β k Tm s₀ T₀₂ q₂ T s := by
  obtain ⟨Tx, Txx, Tt, hTxx, hTt, hTx_rlat, hTx_s, hint, hstefan, hleft⟩ :=
    hsol.exists_derivatives
  refine ⟨hsol.s_zero, fun t ht ↦ hsol.s_pos ht, hsol.continuousOn_T,
    fun x hx ↦ (hsol.init_eq hx).trans (hT₀ hx), fun t ht ↦ hsol.interface_eq ht,
    Tx, Txx, Tt, hTxx, hTt, hTx_rlat, hTx_s, hint, hstefan, fun t ht hq₂_at ↦ ?_⟩
  have hev : q₁ =ᶠ[𝓝 t] q₂ := by filter_upwards [Ici_mem_nhds ht] with τ hτ; exact hq hτ
  obtain ⟨h1, h2, h3⟩ := hleft t ht (hq₂_at.congr hev.symm)
  exact ⟨h1, h2, h3.trans (hq ht.le)⟩

/-- Bidirectional data congruence for `IsOnePhaseStefanSolution`. -/
theorem isOnePhaseStefanSolution_congr_data {T₀₁ T₀₂ q₁ q₂ : ℝ → ℝ}
    (hT₀ : Set.EqOn T₀₁ T₀₂ (Set.Icc 0 s₀)) (hq : Set.EqOn q₁ q₂ (Set.Ici 0)) :
    IsOnePhaseStefanSolution α β k Tm s₀ T₀₁ q₁ T s ↔
      IsOnePhaseStefanSolution α β k Tm s₀ T₀₂ q₂ T s :=
  ⟨fun h ↦ h.congr_data hT₀ hq, fun h ↦ h.congr_data hT₀.symm hq.symm⟩

end Projections

/-- Total enthalpy functional
$H(t) = \frac{k}{\alpha}\int_0^{s(t)} (T(x, t) - T_{\mathrm{m}})\,\mathrm{d}x + \frac{k}{\beta}
s(t)$ combining sensible thermal energy and latent phase-change energy. -/
noncomputable def stefanTotalEnthalpy (α β k Tm : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  (k / α) * (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) + (k / β) * s t

lemma stefanTotalEnthalpy_def (α β k Tm : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    stefanTotalEnthalpy α β k Tm T s =
      fun t ↦ (k / α) * (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) + (k / β) * s t := rfl

@[simp, grind =] lemma stefanTotalEnthalpy_apply (α β k Tm : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (t : ℝ) :
    stefanTotalEnthalpy α β k Tm T s t =
      (k / α) * (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) + (k / β) * s t := rfl

/-- Initial total enthalpy of any classical one-phase Stefan solution in terms of $(T_0, s_0)$. -/
theorem stefanTotalEnthalpy_zero_of_isOnePhaseStefanSolution
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) :
    stefanTotalEnthalpy α β k Tm T s 0 =
      (k / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (k / β) * s₀ := by
  rw [stefanTotalEnthalpy_apply, hsol.s_zero]
  congr 2
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hsol.s₀_pos.le] at hx; rw [hsol.init_eq hx]

/-- Continuity of the total enthalpy functional $t \mapsto H(t)$ on $[0, \infty)$ for every
classical one-phase Stefan solution. -/
theorem IsOnePhaseStefanSolution.continuousOn_stefanTotalEnthalpy
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) :
    ContinuousOn (stefanTotalEnthalpy α β k Tm T s) (Set.Ici 0) := by
  intro t₀ ht₀
  set b : ℝ := t₀ + 1
  have hb_pos : 0 < b := by dsimp [b]; linarith [mem_Ici.mp ht₀]
  have ht₀_lt : t₀ < b := by dsimp [b]; linarith
  have hs_Icc : ContinuousOn s (Set.Icc 0 b) := hsol.continuousOn_s.mono Set.Icc_subset_Ici_self
  obtain ⟨tmax, htmax_mem, htmax_le⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hb_pos.le⟩ hs_Icc
  set B : ℝ := s tmax
  have h0B : (0 : ℝ) ∈ Set.Icc 0 B := ⟨le_rfl, (hsol.s_pos htmax_mem.1).le⟩
  have hs_maps : MapsTo s (Set.Icc 0 b) (Set.Icc 0 B) :=
    fun t ht ↦ ⟨hsol.s_nonneg ht.1, isMaxOn_iff.mp htmax_le t ht⟩
  let F : ℝ → ℝ → ℝ := fun x t ↦ T (max 0 (min x (s t))) t - Tm
  have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) (Set.Icc 0 B ×ˢ Set.Icc 0 b) :=
    hs_Icc.comp continuousOn_snd mapsTo_snd_prod
  have hclamp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (max 0 (min p.1 (s p.2)), p.2))
      (Set.Icc 0 B ×ˢ Set.Icc 0 b) :=
    (continuousOn_const.sup (continuousOn_fst.inf hs_snd)).prodMk continuousOn_snd
  have hclamp_maps : MapsTo (fun p : ℝ × ℝ ↦ (max 0 (min p.1 (s p.2)), p.2))
      (Set.Icc 0 B ×ˢ Set.Icc 0 b) (stefanClosedDomain s) :=
    fun p hp ↦ ⟨hp.2.1, le_max_left _ _, max_le (hsol.s_nonneg hp.2.1) (min_le_right _ _)⟩
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 B ×ˢ Set.Icc 0 b) :=
    (hsol.continuousOn_T.comp hclamp_cont hclamp_maps).sub continuousOn_const
  have hint_cont : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..(s t), (T x t - Tm)) (Set.Icc 0 b) := by
    refine (intervalIntegral.continuousOn_integral_upper_of_continuousOn
      hF_cont h0B hs_Icc hs_maps).congr fun t ht ↦
      intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (hsol.s_nonneg ht.1)] at hx
    dsimp [F]; rw [min_eq_left hx.2, max_eq_right hx.1]
  have hH_Icc : ContinuousOn (stefanTotalEnthalpy α β k Tm T s) (Set.Icc 0 b) :=
    (hint_cont.const_mul (k / α)).add (hs_Icc.const_mul (k / β))
  have hIcc_mem : Set.Icc 0 b ∈ nhdsWithin t₀ (Set.Ici 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, ht₀_lt, fun τ ⟨hτb, hτ0⟩ ↦ ⟨hτ0, hτb.le⟩⟩
  exact (hH_Icc t₀ ⟨ht₀, ht₀_lt.le⟩).mono_of_mem_nhdsWithin hIcc_mem

end ClassicalSolution

/-! ### Explicit traveling-wave solutions and initial-compatibility nonexistence -/

section TravelingWave

/-- Constant-speed traveling-wave interface trajectory $s(t) = s_0 + c t$. -/
def stefanTravelingWaveInterface (s₀ c t : ℝ) : ℝ := s₀ + c * t

lemma stefanTravelingWaveInterface_def (s₀ c : ℝ) :
    stefanTravelingWaveInterface s₀ c = fun t ↦ s₀ + c * t := rfl

@[simp, grind =] lemma stefanTravelingWaveInterface_apply (s₀ c t : ℝ) :
    stefanTravelingWaveInterface s₀ c t = s₀ + c * t := rfl

/-- `stefanTravelingWaveInterface s₀ c` has constant derivative $c$ at every $t \in \mathbb{R}$. -/
lemma hasDerivAt_stefanTravelingWaveInterface (s₀ c t : ℝ) :
    HasDerivAt (stefanTravelingWaveInterface s₀ c) c t := by
  simpa [stefanTravelingWaveInterface_def] using ((hasDerivAt_id t).const_mul c).const_add s₀

@[simp, grind =] lemma deriv_stefanTravelingWaveInterface (s₀ c t : ℝ) :
    deriv (stefanTravelingWaveInterface s₀ c) t = c :=
  (hasDerivAt_stefanTravelingWaveInterface s₀ c t).deriv

/-- Exponential traveling-wave temperature profile
$T(x, t) = T_{\mathrm{m}} + \frac{\alpha}{\beta}\bigl(\exp(\frac{c}{\alpha}(s_0 + c t - x))
- 1\bigr)$ for the one-phase Stefan problem. -/
noncomputable def stefanTravelingWaveTemp (α β Tm s₀ c x t : ℝ) : ℝ :=
  Tm + (α / β) * (Real.exp ((c / α) * (s₀ + c * t - x)) - 1)

lemma stefanTravelingWaveTemp_def (α β Tm s₀ c : ℝ) :
    stefanTravelingWaveTemp α β Tm s₀ c =
      fun x t ↦ Tm + (α / β) * (Real.exp ((c / α) * (s₀ + c * t - x)) - 1) := rfl

@[simp, grind =] lemma stefanTravelingWaveTemp_apply (α β Tm s₀ c x t : ℝ) :
    stefanTravelingWaveTemp α β Tm s₀ c x t =
      Tm + (α / β) * (Real.exp ((c / α) * (s₀ + c * t - x)) - 1) := rfl

/-- Along $x = s_0 + c t$, `stefanTravelingWaveTemp` equals $T_{\mathrm{m}}$. -/
lemma stefanTravelingWaveTemp_interface (α β Tm s₀ c t : ℝ) :
    stefanTravelingWaveTemp α β Tm s₀ c (stefanTravelingWaveInterface s₀ c t) t = Tm := by simp

/-- Exponential boundary heat flux
$q(t) = \frac{k c}{\beta}\exp\bigl(\frac{c}{\alpha}(s_0 + c t)\bigr)$ driving the speed-$c$
traveling-wave solution at $x = 0$. -/
noncomputable def stefanTravelingWaveFlux (α β k s₀ c t : ℝ) : ℝ :=
  (k * c / β) * Real.exp ((c / α) * (s₀ + c * t))

lemma stefanTravelingWaveFlux_def (α β k s₀ c : ℝ) :
    stefanTravelingWaveFlux α β k s₀ c =
      fun t ↦ (k * c / β) * Real.exp ((c / α) * (s₀ + c * t)) := rfl

@[simp, grind =] lemma stefanTravelingWaveFlux_apply (α β k s₀ c t : ℝ) :
    stefanTravelingWaveFlux α β k s₀ c t =
      (k * c / β) * Real.exp ((c / α) * (s₀ + c * t)) := rfl

/-- `stefanTravelingWaveFlux` is globally continuous on $\mathbb{R}$. -/
lemma continuous_stefanTravelingWaveFlux (α β k s₀ c : ℝ) :
    Continuous (stefanTravelingWaveFlux α β k s₀ c) := by
  unfold stefanTravelingWaveFlux; fun_prop

/-- `stefanTravelingWaveFlux` is piecewise continuous on $[0, \infty)$. -/
lemma isPiecewiseContinuousOnIci_stefanTravelingWaveFlux (α β k s₀ c : ℝ) :
    IsPiecewiseContinuousOnIci (stefanTravelingWaveFlux α β k s₀ c) :=
  IsPiecewiseContinuousOnIci.of_continuous (continuous_stefanTravelingWaveFlux α β k s₀ c)

/-- Nonnegativity of `stefanTravelingWaveFlux` when $\beta \ge 0$, $k \ge 0$, and $c \ge 0$. -/
lemma stefanTravelingWaveFlux_nonneg (α : ℝ) {β k : ℝ} (hβ : 0 ≤ β) (hk : 0 ≤ k)
    (s₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ stefanTravelingWaveFlux α β k s₀ c t := by rw [stefanTravelingWaveFlux_apply]; positivity

/-- Strict positivity of `stefanTravelingWaveFlux` when $\beta > 0$, $k > 0$, and $c > 0$. -/
lemma stefanTravelingWaveFlux_pos (α : ℝ) {β k : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (s₀ : ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    0 < stefanTravelingWaveFlux α β k s₀ c t := by rw [stefanTravelingWaveFlux_apply]; positivity

/-- For $\alpha > 0$, $\beta > 0$, $s_0 > 0$, and $c \ge 0$ (and arbitrary $k, T_{\mathrm{m}} \in
\mathbb{R}$), the exponential traveling-wave pair
`(stefanTravelingWaveTemp α β Tm s₀ c, stefanTravelingWaveInterface s₀ c)` is a classical solution
of the one-phase Stefan problem on $[0, \infty)$. -/
theorem isOnePhaseStefanSolution_travelingWave {α β : ℝ} (k Tm : ℝ) {s₀ c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs₀ : 0 < s₀) (hc : 0 ≤ c) :
    IsOnePhaseStefanSolution α β k Tm s₀
      (fun x ↦ stefanTravelingWaveTemp α β Tm s₀ c x 0)
      (stefanTravelingWaveFlux α β k s₀ c)
      (stefanTravelingWaveTemp α β Tm s₀ c)
      (stefanTravelingWaveInterface s₀ c) := by
  let E : ℝ → ℝ → ℝ := fun x t ↦ Real.exp ((c / α) * (s₀ + c * t - x))
  let Tx : ℝ → ℝ → ℝ := fun x t ↦ -(c / β) * E x t
  let Txx : ℝ → ℝ → ℝ := fun x t ↦ (c ^ 2 / (α * β)) * E x t
  let Tt : ℝ → ℝ → ℝ := fun x t ↦ (c ^ 2 / β) * E x t
  have hT_cont : Continuous (Function.uncurry (stefanTravelingWaveTemp α β Tm s₀ c)) := by
    change Continuous fun p : ℝ × ℝ ↦
      Tm + (α / β) * (Real.exp ((c / α) * (s₀ + c * p.2 - p.1)) - 1)
    fun_prop
  have hE_cont : Continuous (Function.uncurry E) := by
    change Continuous fun p : ℝ × ℝ ↦ Real.exp ((c / α) * (s₀ + c * p.2 - p.1))
    fun_prop
  have hTx_cont : Continuous (Function.uncurry Tx) := continuous_const.mul hE_cont
  have hTxx_cont : Continuous (Function.uncurry Txx) := continuous_const.mul hE_cont
  have hTt_cont : Continuous (Function.uncurry Tt) := continuous_const.mul hE_cont
  have hlin_x : ∀ x t : ℝ, HasDerivAt (fun y ↦ (c / α) * (s₀ + c * t - y)) (-(c / α)) x :=
    fun x t ↦ by simpa using ((hasDerivAt_id x).const_sub (s₀ + c * t)).const_mul (c / α)
  have hderiv_x : ∀ x t : ℝ,
      HasDerivAt (fun y ↦ stefanTravelingWaveTemp α β Tm s₀ c y t) (Tx x t) x := fun x t ↦ by
    refine ((((Real.hasDerivAt_exp _).comp x (hlin_x x t) |>.sub_const 1).const_mul
      (α / β)).const_add Tm).congr_deriv ?_
    dsimp [Tx, E]; field_simp [hα.ne', hβ.ne']
  have hderiv_xx : ∀ x t : ℝ, HasDerivAt (fun y ↦ Tx y t) (Txx x t) x := fun x t ↦ by
    refine (((Real.hasDerivAt_exp _).comp x (hlin_x x t)).const_mul (-(c / β))).congr_deriv ?_
    dsimp [Txx, E]; field_simp [hα.ne', hβ.ne']
  have hderiv_t : ∀ x t : ℝ,
      HasDerivAt (fun τ ↦ stefanTravelingWaveTemp α β Tm s₀ c x τ) (Tt x t) t := fun x t ↦ by
    have h1 : HasDerivAt (fun τ ↦ s₀ + c * τ - x) c t := by
      simpa using (((hasDerivAt_id t).const_mul c).const_add s₀).sub_const x
    refine ((((Real.hasDerivAt_exp _).comp t (h1.const_mul (c / α)) |>.sub_const 1).const_mul
      (α / β)).const_add Tm).congr_deriv ?_
    dsimp [Tt, E]; field_simp [hα.ne', hβ.ne']
  refine ⟨by simp, fun t ht ↦ by simp; nlinarith, hT_cont.continuousOn, fun _ _ ↦ rfl,
    fun t _ ↦ stefanTravelingWaveTemp_interface α β Tm s₀ c t,
    Tx, Txx, Tt, hTxx_cont.continuousOn, hTt_cont.continuousOn, hTx_cont.continuousOn,
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ -(c / β)) (Set.Ici 0)).congr
      (fun t _ ↦ by simp [Tx, E]), ?_, ?_, ?_⟩
  · intro t _ x _; refine ⟨hderiv_x x t, hderiv_xx x t, hderiv_t x t, ?_⟩
    dsimp [Tt, Txx]; field_simp [hα.ne', hβ.ne']
  · intro t _; refine ⟨(hderiv_x _ t).hasDerivWithinAt, ?_⟩
    refine (hasDerivAt_stefanTravelingWaveInterface s₀ c t).hasDerivWithinAt.congr_deriv ?_
    simp [Tx, E]; field_simp [hβ.ne']
  · intro t _ _; refine ⟨hTx_cont.continuousWithinAt, (hderiv_x 0 t).hasDerivWithinAt, ?_⟩
    dsimp [Tx, E, stefanTravelingWaveFlux]; rw [sub_zero]; ring

/-- Stationary equilibrium classical solution ($c = 0$): for any $\alpha, \beta, k, T_{\mathrm{m}}
\in \mathbb{R}$ and $s_0 > 0$, $(T \equiv T_{\mathrm{m}}, s \equiv s_0)$ solves the one-phase
Stefan problem with $T_0 \equiv T_{\mathrm{m}}$ and $q \equiv 0$. -/
theorem isOnePhaseStefanSolution_stationary (α β k Tm : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    IsOnePhaseStefanSolution α β k Tm s₀ (fun _ ↦ Tm) 0 (fun _ _ ↦ Tm) (fun _ ↦ s₀) := by
  refine ⟨rfl, fun _ _ ↦ hs₀, continuousOn_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, continuousOn_const, continuousOn_const,
    continuousOn_const, continuousOn_const, ?_, ?_, ?_⟩
  · intro t _ x _; exact ⟨hasDerivAt_const x Tm, hasDerivAt_const x 0, hasDerivAt_const t Tm,
      by simp⟩
  · intro t _; exact ⟨hasDerivWithinAt_const s₀ (Set.Icc 0 s₀) Tm, by
      simpa using hasDerivWithinAt_const t (Set.Ici 0) s₀⟩
  · intro t _ _; exact ⟨continuousWithinAt_const, hasDerivWithinAt_const 0 (Set.Icc 0 s₀) Tm,
      by simp⟩

/-- Strict superheating and strictly advancing front for positive speed $c > 0$: whenever
$\alpha > 0$, $\beta > 0$, $c > 0$, and $x < s_0 + c t$, the traveling-wave temperature strictly
exceeds $T_{\mathrm{m}}$ and the interface velocity is strictly positive. -/
theorem stefanTravelingWave_strict_pos {α β : ℝ} (Tm s₀ : ℝ) {c x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hx : x < s₀ + c * t) :
    Tm < stefanTravelingWaveTemp α β Tm s₀ c x t ∧
      0 < deriv (stefanTravelingWaveInterface s₀ c) t := by
  refine ⟨?_, by simpa using hc⟩
  rw [stefanTravelingWaveTemp_apply]
  have hexp_gt : 1 < Real.exp ((c / α) * (s₀ + c * t - x)) :=
    Real.one_lt_exp_iff.mpr (mul_pos (div_pos hc hα) (sub_pos.mpr hx))
  linarith [mul_pos (div_pos hα hβ) (sub_pos.mpr hexp_gt)]

/-- Initial-compatibility nonexistence: if $T_0(s_0) \ne T_{\mathrm{m}}$, no classical solution of
the one-phase Stefan problem exists. -/
theorem not_exists_isOnePhaseStefanSolution_of_ne (α β k : ℝ) {Tm s₀ : ℝ} {T₀ : ℝ → ℝ}
    (q : ℝ → ℝ) (hne : T₀ s₀ ≠ Tm) :
    ¬ ∃ T s, IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s := by
  rintro ⟨T, s, hsol⟩; exact hne hsol.init_interface_compat

/-- Initial-domain nonexistence: if $s_0 \le 0$, no classical solution of the one-phase Stefan
problem exists. -/
theorem not_exists_isOnePhaseStefanSolution_of_nonpos (α β k Tm : ℝ) {s₀ : ℝ}
    (T₀ q : ℝ → ℝ) (hs₀ : s₀ ≤ 0) :
    ¬ ∃ T s, IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s := by
  rintro ⟨T, s, hsol⟩; exact not_lt_of_ge hs₀ hsol.s₀_pos

end TravelingWave

end PDE
