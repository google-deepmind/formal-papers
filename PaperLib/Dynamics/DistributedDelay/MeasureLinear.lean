module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Measure-Distributed Linear Delay Differential Equations

This module introduces the foundational Banach-space definitions and Volterra integral
characterizations for autonomous linear delay differential equations with feedback distributed
against a finite Borel measure $\mu$ on $[0, \infty)$:
$$u'(t) = \alpha \int u(t - \tau)\,\mathrm{d}\mu(\tau) \quad (t \ge 0), \qquad
  u(t) = \phi(t) \quad (t \le 0).$$
Global existence, uniqueness via Bielecki contraction, canonical solution constructors, and
delay-uniform growth bounds live in `PaperLib.Dynamics.DistributedDelay.BieleckiWellPosedness`.

## Main declarations

* `Dynamics.pointDelayOp`: linear point-delay operator
  $(L_{\alpha, \delta} w)(t) = \alpha w(t - \delta)$.
* `Dynamics.IsConstantDelaySol`: solution predicate for
  $v'(t) = \alpha v(t - \delta)$ on $[0, \infty)$.
* `Dynamics.IsMeasureDelaySol`: solution predicate for the $\mu$-distributed delay equation.
* `Dynamics.isConstantDelaySol_iff_integral`, `Dynamics.isMeasureDelaySol_iff_integral`:
  equivalences with the Volterra integral equations.

## References

* Philip Doldo, Jamol Pender, *A Note on the Interpretation of Distributed Delay Equations*,
  arXiv:2106.11413 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Dynamics

/-! ### Point-delay linear operators -/

section PointDelayOp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The linear point-delay operator $L_{\alpha, \delta}$ mapping $w : \mathbb{R} \to E$ to
$t \mapsto \alpha \cdot w(t - \delta)$. -/
noncomputable def pointDelayOp (α δ : ℝ) : (ℝ → E) →ₗ[ℝ] (ℝ → E) where
  toFun w t := α • w (t - δ)
  map_add' _ _ := by ext t; simp [smul_add]
  map_smul' c _ := by ext t; exact smul_comm α c _

/-- Definitional unfolding of `Dynamics.pointDelayOp`. -/
theorem pointDelayOp_def (α δ : ℝ) (w : ℝ → E) :
    pointDelayOp α δ w = fun t ↦ α • w (t - δ) := by rfl

/-- Pointwise evaluation of `Dynamics.pointDelayOp`. -/
@[simp, grind =]
theorem pointDelayOp_apply (α δ : ℝ) (w : ℝ → E) (t : ℝ) :
    pointDelayOp α δ w t = α • w (t - δ) := by rfl

/-- When the scalar gain $\alpha$ vanishes, `Dynamics.pointDelayOp` is the zero operator. -/
@[simp, grind =]
theorem pointDelayOp_zero_coeff (δ : ℝ) : (pointDelayOp 0 δ : (ℝ → E) →ₗ[ℝ] (ℝ → E)) = 0 := by
  ext w t; simp [pointDelayOp_apply]

end PointDelayOp

/-! ### Constant-delay and measure-distributed solution predicates -/

section SolutionPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory $v : \mathbb{R} \to E$ solves the constant-delay linear differential equation
$v'(t) = \alpha \cdot v(t - \delta)$ on $[0, \infty)$ with initial history $\phi$ if $v$ is
continuous on $\mathbb{R}$, agrees with $\phi$ on $(-\infty, 0]$, and has right-hand derivative
within $[0, \infty)$ equal to $\alpha \cdot v(t - \delta)$ at every $t \ge 0$. -/
def IsConstantDelaySol (α δ : ℝ) (φ v : ℝ → E) : Prop :=
  Continuous v ∧ (∀ t ≤ 0, v t = φ t) ∧
    ∀ t ≥ 0, HasDerivWithinAt v (α • v (t - δ)) (Set.Ici 0) t

/-- Definitional unfolding of `Dynamics.IsConstantDelaySol`. -/
theorem isConstantDelaySol_def (α δ : ℝ) (φ v : ℝ → E) :
    IsConstantDelaySol α δ φ v =
      (Continuous v ∧ (∀ t ≤ 0, v t = φ t) ∧
        ∀ t ≥ 0, HasDerivWithinAt v (α • v (t - δ)) (Set.Ici 0) t) := by rfl

/-- Equivalence characterization of `Dynamics.IsConstantDelaySol`. -/
@[simp, grind =]
theorem isConstantDelaySol_iff (α δ : ℝ) (φ v : ℝ → E) :
    IsConstantDelaySol α δ φ v ↔
      Continuous v ∧ (∀ t ≤ 0, v t = φ t) ∧
        ∀ t ≥ 0, HasDerivWithinAt v (α • v (t - δ)) (Set.Ici 0) t := by rfl

theorem IsConstantDelaySol.continuous {α δ : ℝ} {φ v : ℝ → E}
    (hv : IsConstantDelaySol α δ φ v) : Continuous v := hv.1

theorem IsConstantDelaySol.eq_history {α δ : ℝ} {φ v : ℝ → E}
    (hv : IsConstantDelaySol α δ φ v) {t : ℝ} (ht : t ≤ 0) : v t = φ t := hv.2.1 t ht

theorem IsConstantDelaySol.hasDerivWithinAt_Ici {α δ : ℝ} {φ v : ℝ → E}
    (hv : IsConstantDelaySol α δ φ v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt v (α • v (t - δ)) (Set.Ici 0) t := hv.2.2 t ht

/-- At every strictly positive time $t > 0$, a constant-delay solution has two-sided derivative
$\alpha \cdot v(t - \delta)$. -/
theorem IsConstantDelaySol.hasDerivAt_of_pos {α δ : ℝ} {φ v : ℝ → E}
    (hv : IsConstantDelaySol α δ φ v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt v (α • v (t - δ)) t :=
  (hv.hasDerivWithinAt_Ici ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- The zero trajectory solves the constant-delay equation with zero history. -/
theorem isConstantDelaySol_zero (α δ : ℝ) : IsConstantDelaySol α δ (0 : ℝ → E) 0 := by
  refine ⟨continuous_zero, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩
  simpa only [Pi.zero_def, smul_zero] using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : E)

/-- Linearity of `IsConstantDelaySol`: sum of solutions solves for the sum of histories. -/
theorem IsConstantDelaySol.add {α δ : ℝ} {φ₁ φ₂ v₁ v₂ : ℝ → E}
    (hv₁ : IsConstantDelaySol α δ φ₁ v₁) (hv₂ : IsConstantDelaySol α δ φ₂ v₂) :
    IsConstantDelaySol α δ (φ₁ + φ₂) (v₁ + v₂) := by
  refine ⟨hv₁.continuous.add hv₂.continuous, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [hv₁.eq_history ht, hv₂.eq_history ht]
  · simpa [smul_add] using (hv₁.hasDerivWithinAt_Ici ht).add (hv₂.hasDerivWithinAt_Ici ht)

/-- Linearity of `IsConstantDelaySol`: scalar multiple of a solution solves for the scaled history.
-/
theorem IsConstantDelaySol.smul {α δ : ℝ} (c : ℝ) {φ v : ℝ → E}
    (hv : IsConstantDelaySol α δ φ v) : IsConstantDelaySol α δ (c • φ) (c • v) := by
  refine ⟨hv.continuous.const_smul c, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [hv.eq_history ht]
  · simpa [smul_comm c α] using (hv.hasDerivWithinAt_Ici ht).const_smul c

/-- Negation of a constant-delay solution solves for the negated history. -/
theorem IsConstantDelaySol.neg {α δ : ℝ} {φ v : ℝ → E}
    (hv : IsConstantDelaySol α δ φ v) : IsConstantDelaySol α δ (-φ) (-v) := by
  simpa using hv.smul (-1 : ℝ)

/-- Difference of constant-delay solutions solves for the difference of histories. -/
theorem IsConstantDelaySol.sub {α δ : ℝ} {φ₁ φ₂ v₁ v₂ : ℝ → E}
    (hv₁ : IsConstantDelaySol α δ φ₁ v₁) (hv₂ : IsConstantDelaySol α δ φ₂ v₂) :
    IsConstantDelaySol α δ (φ₁ - φ₂) (v₁ - v₂) := by
  simpa [sub_eq_add_neg] using hv₁.add hv₂.neg

/-- A trajectory $u : \mathbb{R} \to E$ solves the measure-distributed linear delay differential
equation $u'(t) = \alpha \int u(t - \tau)\,\mathrm{d}\mu(\tau)$ on $[0, \infty)$ with initial
history $\phi$ if $u$ is continuous on $\mathbb{R}$, agrees with $\phi$ on $(-\infty, 0]$,
$\tau \mapsto u(t - \tau)$ is $\mu$-Bochner-integrable for every $t \ge 0$, and $u$ has right-hand
derivative within $[0, \infty)$ equal to $\alpha \int u(t - \tau)\,\mathrm{d}\mu(\tau)$ at every
$t \ge 0$. -/
def IsMeasureDelaySol (α : ℝ) (μ : Measure ℝ) (φ u : ℝ → E) : Prop :=
  Continuous u ∧ (∀ t ≤ 0, u t = φ t) ∧
    (∀ t ≥ 0, Integrable (fun τ : ℝ ↦ u (t - τ)) μ) ∧
    ∀ t ≥ 0, HasDerivWithinAt u (α • ∫ τ : ℝ, u (t - τ) ∂μ) (Set.Ici 0) t

/-- Definitional unfolding of `Dynamics.IsMeasureDelaySol`. -/
theorem isMeasureDelaySol_def (α : ℝ) (μ : Measure ℝ) (φ u : ℝ → E) :
    IsMeasureDelaySol α μ φ u =
      (Continuous u ∧ (∀ t ≤ 0, u t = φ t) ∧
        (∀ t ≥ 0, Integrable (fun τ : ℝ ↦ u (t - τ)) μ) ∧
        ∀ t ≥ 0, HasDerivWithinAt u (α • ∫ τ : ℝ, u (t - τ) ∂μ) (Set.Ici 0) t) := by rfl

/-- Equivalence characterization of `Dynamics.IsMeasureDelaySol`. -/
@[simp, grind =]
theorem isMeasureDelaySol_iff (α : ℝ) (μ : Measure ℝ) (φ u : ℝ → E) :
    IsMeasureDelaySol α μ φ u ↔
      Continuous u ∧ (∀ t ≤ 0, u t = φ t) ∧
        (∀ t ≥ 0, Integrable (fun τ : ℝ ↦ u (t - τ)) μ) ∧
        ∀ t ≥ 0, HasDerivWithinAt u (α • ∫ τ : ℝ, u (t - τ) ∂μ) (Set.Ici 0) t := by rfl

theorem IsMeasureDelaySol.continuous {α : ℝ} {μ : Measure ℝ} {φ u : ℝ → E}
    (hu : IsMeasureDelaySol α μ φ u) : Continuous u := hu.1

theorem IsMeasureDelaySol.eq_history {α : ℝ} {μ : Measure ℝ} {φ u : ℝ → E}
    (hu : IsMeasureDelaySol α μ φ u) {t : ℝ} (ht : t ≤ 0) : u t = φ t := hu.2.1 t ht

theorem IsMeasureDelaySol.integrable_sub {α : ℝ} {μ : Measure ℝ} {φ u : ℝ → E}
    (hu : IsMeasureDelaySol α μ φ u) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun τ : ℝ ↦ u (t - τ)) μ := hu.2.2.1 t ht

theorem IsMeasureDelaySol.hasDerivWithinAt_Ici {α : ℝ} {μ : Measure ℝ} {φ u : ℝ → E}
    (hu : IsMeasureDelaySol α μ φ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt u (α • ∫ τ : ℝ, u (t - τ) ∂μ) (Set.Ici 0) t := hu.2.2.2 t ht

/-- At every strictly positive time $t > 0$, a measure-distributed delay solution has two-sided
derivative $\alpha \int u(t - \tau)\,\mathrm{d}\mu(\tau)$. -/
theorem IsMeasureDelaySol.hasDerivAt_of_pos {α : ℝ} {μ : Measure ℝ} {φ u : ℝ → E}
    (hu : IsMeasureDelaySol α μ φ u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt u (α • ∫ τ : ℝ, u (t - τ) ∂μ) t :=
  (hu.hasDerivWithinAt_Ici ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- The zero trajectory solves the measure-distributed delay equation with zero history. -/
theorem isMeasureDelaySol_zero (α : ℝ) (μ : Measure ℝ) :
    IsMeasureDelaySol α μ (0 : ℝ → E) 0 := by
  refine ⟨continuous_zero, fun _ _ ↦ rfl, fun _ _ ↦ integrable_zero _ _ _, fun t _ ↦ ?_⟩
  simpa only [Pi.zero_def, integral_zero, smul_zero] using
    hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : E)

/-- Linearity of `IsMeasureDelaySol`: sum of solutions solves for the sum of histories. -/
theorem IsMeasureDelaySol.add {α : ℝ} {μ : Measure ℝ} {φ₁ φ₂ u₁ u₂ : ℝ → E}
    (hu₁ : IsMeasureDelaySol α μ φ₁ u₁) (hu₂ : IsMeasureDelaySol α μ φ₂ u₂) :
    IsMeasureDelaySol α μ (φ₁ + φ₂) (u₁ + u₂) := by
  refine ⟨hu₁.continuous.add hu₂.continuous, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [hu₁.eq_history ht, hu₂.eq_history ht]
  · exact (hu₁.integrable_sub ht).add (hu₂.integrable_sub ht)
  · have hadd : (∫ τ : ℝ, (u₁ + u₂) (t - τ) ∂μ) =
        (∫ τ : ℝ, u₁ (t - τ) ∂μ) + (∫ τ : ℝ, u₂ (t - τ) ∂μ) :=
      integral_add (hu₁.integrable_sub ht) (hu₂.integrable_sub ht)
    rw [hadd, smul_add]
    exact (hu₁.hasDerivWithinAt_Ici ht).add (hu₂.hasDerivWithinAt_Ici ht)

/-- Linearity of `IsMeasureDelaySol`: scalar multiple of a solution solves for the scaled history.
-/
theorem IsMeasureDelaySol.smul {α : ℝ} {μ : Measure ℝ} (c : ℝ) {φ u : ℝ → E}
    (hu : IsMeasureDelaySol α μ φ u) : IsMeasureDelaySol α μ (c • φ) (c • u) := by
  refine ⟨hu.continuous.const_smul c, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp [hu.eq_history ht]
  · exact (hu.integrable_sub ht).smul c
  · have hsmul : (∫ τ : ℝ, (c • u) (t - τ) ∂μ) = c • (∫ τ : ℝ, u (t - τ) ∂μ) :=
      integral_smul c _
    rw [hsmul, smul_comm α c]
    exact (hu.hasDerivWithinAt_Ici ht).const_smul c

/-- Negation of a measure-distributed delay solution solves for the negated history. -/
theorem IsMeasureDelaySol.neg {α : ℝ} {μ : Measure ℝ} {φ u : ℝ → E}
    (hu : IsMeasureDelaySol α μ φ u) : IsMeasureDelaySol α μ (-φ) (-u) := by
  simpa using hu.smul (-1 : ℝ)

/-- Difference of measure-distributed delay solutions solves for the difference of histories. -/
theorem IsMeasureDelaySol.sub {α : ℝ} {μ : Measure ℝ} {φ₁ φ₂ u₁ u₂ : ℝ → E}
    (hu₁ : IsMeasureDelaySol α μ φ₁ u₁) (hu₂ : IsMeasureDelaySol α μ φ₂ u₂) :
    IsMeasureDelaySol α μ (φ₁ - φ₂) (u₁ - u₂) := by
  simpa [sub_eq_add_neg] using hu₁.add hu₂.neg

end SolutionPredicates

/-! ### Volterra integral characterization -/

section VolterraEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ae_nonneg_of_Iio_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ τ : ℝ ∂μ, 0 ≤ τ := by
  rw [ae_iff]
  simpa only [not_le, Set.Iio_def] using hμ

private lemma continuous_delayIntegral_of_bounded {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {u : ℝ → E} (hu_cont : Continuous u)
    (hu_bdd : ∃ C, ∀ s ≤ 0, ‖u s‖ ≤ C) :
    Continuous (fun t : ℝ ↦ ∫ τ : ℝ, u (t - τ) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set T : ℝ := max t₀ 0 + 1
  obtain ⟨C₀, hC₀⟩ := hu_bdd
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.bddAbove_image ((continuous_norm.comp hu_cont).continuousOn)
  let M : ℝ := max (max C₀ M₀) 0
  have hbound_le : ∀ s ≤ T, ‖u s‖ ≤ M := fun s hs ↦ by
    rcases le_or_gt s 0 with hs0 | hs0
    · exact (hC₀ s hs0).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hmem : ‖u s‖ ∈ (fun x ↦ ‖u x‖) '' Set.Icc (0 : ℝ) T := ⟨s, ⟨hs0.le, hs⟩, rfl⟩
      exact (hM₀ hmem).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hlt : t₀ < T := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  refine (continuousWithinAt_of_dominated (F := fun t τ ↦ u (t - τ)) (x₀ := t₀)
    (s := Set.Iio T) (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_).continuousAt
    (Iio_mem_nhds hlt)
  · exact Filter.Eventually.of_forall fun t ↦
      (hu_cont.comp (continuous_const.sub continuous_id')).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with t (ht : t < T)
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ
    exact hbound_le (t - τ) (by linarith)
  · exact Filter.Eventually.of_forall fun τ ↦
      (hu_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const)).continuousWithinAt

variable [CompleteSpace E]

/-- Integral characterization of `IsConstantDelaySol`: any continuous trajectory agreeing with
$\phi$ on $(-\infty, 0]$ solves the constant-delay equation iff $v(t) = \phi(0) + \alpha \int_0^t
v(s - \delta)\,\mathrm{d}s$ for all $t \ge 0$. -/
theorem isConstantDelaySol_iff_integral {α δ : ℝ} {φ v : ℝ → E}
    (hv_cont : Continuous v) (hv_hist : ∀ t ≤ 0, v t = φ t) :
    IsConstantDelaySol α δ φ v ↔
      ∀ t ≥ 0, v t = φ 0 + α • ∫ s in (0 : ℝ)..t, v (s - δ) := by
  have hg_cont : Continuous (fun s : ℝ ↦ α • v (s - δ)) :=
    (hv_cont.comp (continuous_id'.sub continuous_const)).const_smul α
  constructor
  · intro hv t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hv_hist 0 le_rfl]
    · have hint : IntervalIntegrable (fun s : ℝ ↦ α • v (s - δ)) volume 0 t :=
        hg_cont.intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        hv_cont.continuousOn (fun s hs ↦ hv.hasDerivAt_of_pos hs.1) hint
      rw [intervalIntegral.integral_smul, hv_hist 0 le_rfl] at hftc
      exact eq_add_of_sub_eq' hftc.symm
  · intro hint_eq
    refine ⟨hv_cont, hv_hist, fun t ht ↦ ?_⟩
    let G : ℝ → E := fun r ↦ φ 0 + α • ∫ s in (0 : ℝ)..r, v (s - δ)
    have hG_deriv : HasDerivAt G (α • v (t - δ)) t := by
      have hderiv := (intervalIntegral.integral_hasStrictDerivAt_right
        (hg_cont.intervalIntegrable 0 t) hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt).hasDerivAt
      simpa [G, intervalIntegral.integral_smul] using hderiv.const_add (φ 0)
    exact hG_deriv.hasDerivWithinAt.congr (fun s hs ↦ hint_eq s hs) (hint_eq t ht)

/-- Projection extracting the Volterra integral identity from `IsConstantDelaySol`. -/
theorem IsConstantDelaySol.eq_integral {α δ : ℝ} {φ v : ℝ → E}
    (hv : IsConstantDelaySol α δ φ v) {t : ℝ} (ht : 0 ≤ t) :
    v t = φ 0 + α • ∫ s in (0 : ℝ)..t, v (s - δ) :=
  (isConstantDelaySol_iff_integral hv.continuous hv.2.1).mp hv t ht

/-- Integral characterization of `IsMeasureDelaySol` when $\mu((-\infty, 0)) = 0$ and $\phi$ is
bounded on $(-\infty, 0]$. -/
theorem isMeasureDelaySol_iff_integral {α : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {φ u : ℝ → E} (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    (hu_cont : Continuous u) (hu_hist : ∀ t ≤ 0, u t = φ t)
    (hu_int : ∀ t ≥ 0, Integrable (fun τ : ℝ ↦ u (t - τ)) μ) :
    IsMeasureDelaySol α μ φ u ↔
      ∀ t ≥ 0, u t = φ 0 + α • ∫ s in (0 : ℝ)..t, ∫ τ : ℝ, u (s - τ) ∂μ := by
  obtain ⟨C, hC⟩ := hφ_bdd
  have hu_bdd : ∃ C, ∀ s ≤ 0, ‖u s‖ ≤ C := ⟨C, fun s hs ↦ by rw [hu_hist s hs]; exact hC s hs⟩
  have hg_cont : Continuous (fun s : ℝ ↦ α • ∫ τ : ℝ, u (s - τ) ∂μ) :=
    (continuous_delayIntegral_of_bounded hμ hu_cont hu_bdd).const_smul α
  constructor
  · intro hu t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hu_hist 0 le_rfl]
    · have hint : IntervalIntegrable (fun s : ℝ ↦ α • ∫ τ : ℝ, u (s - τ) ∂μ) volume 0 t :=
        hg_cont.intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        hu_cont.continuousOn (fun s hs ↦ hu.hasDerivAt_of_pos hs.1) hint
      rw [intervalIntegral.integral_smul, hu_hist 0 le_rfl] at hftc
      exact eq_add_of_sub_eq' hftc.symm
  · intro hint_eq
    refine ⟨hu_cont, hu_hist, hu_int, fun t ht ↦ ?_⟩
    let G : ℝ → E := fun r ↦ φ 0 + α • ∫ s in (0 : ℝ)..r, ∫ τ : ℝ, u (s - τ) ∂μ
    have hG_deriv : HasDerivAt G (α • ∫ τ : ℝ, u (t - τ) ∂μ) t := by
      have hderiv := (intervalIntegral.integral_hasStrictDerivAt_right
        (hg_cont.intervalIntegrable 0 t) hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt).hasDerivAt
      simpa [G, intervalIntegral.integral_smul] using hderiv.const_add (φ 0)
    exact hG_deriv.hasDerivWithinAt.congr (fun s hs ↦ hint_eq s hs) (hint_eq t ht)

/-- Projection extracting the Volterra integral identity from `IsMeasureDelaySol` when $\phi$ is
bounded on $(-\infty, 0]$. -/
theorem IsMeasureDelaySol.eq_integral {α : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {φ u : ℝ → E} (hφ_bdd : ∃ C, ∀ s ≤ 0, ‖φ s‖ ≤ C)
    (hu : IsMeasureDelaySol α μ φ u) {t : ℝ} (ht : 0 ≤ t) :
    u t = φ 0 + α • ∫ s in (0 : ℝ)..t, ∫ τ : ℝ, u (s - τ) ∂μ :=
  (isMeasureDelaySol_iff_integral hμ hφ_bdd hu.continuous hu.2.1 hu.2.2.1).mp hu t ht

end VolterraEquivalence

end Dynamics
