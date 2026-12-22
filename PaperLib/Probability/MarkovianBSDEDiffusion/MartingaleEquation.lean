module

public import TauCeti.Probability.Finance.Bond.Approximation
public import TauCeti.Probability.Finance.Bond.Density
public import TauCeti.Probability.Finance.Bond.PathwiseApproximation

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Filtered Backward Martingale Equations, Discounted Linear Pricing, and Grönwall Comparison

Real-valued backward stochastic differential equations in martingale form on an arbitrary
$\mathbb{R}_{\ge 0}$-filtered measure space:
$Y_t(\omega) = \xi(\omega) + \int_t^T g(s, \omega, Y_s(\omega))\,\mathrm{d}s -
(M_T(\omega) - M_t(\omega))$ for $0 \le t \le T$.

## Main declarations

* `ProbabilityTheory.bsdeForwardCompensated`, `ProbabilityTheory.IsBSDEMartingaleSolution`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.terminal_ae_eq`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.integrable_terminal`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.condExp_ae_eq`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.setIntegral_eval_eq`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.integral_eval_eq`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.restrict_horizon`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.ae_eq_of_le_of_le`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.condExp_intermediate_ae_eq`,
  `ProbabilityTheory.IsBSDEMartingaleSolution.bsdeForwardCompensated_sub_ae_eq`,
  `ProbabilityTheory.isBSDEMartingaleSolution_condExp_zero`, `ProbabilityTheory.boolStepFiltration`,
  `ProbabilityTheory.boolUniformMeasure`, `ProbabilityTheory.boolAnticipativeProcess`,
  `ProbabilityTheory.exists_isBSDEMartingaleSolution_bool`,
  `ProbabilityTheory.not_isBSDEMartingaleSolution_anticipative_bool`,
  `ProbabilityTheory.linearRateBSDEDriver`,
  `ProbabilityTheory.ae_eq_bondPrice_mul_condExp_of_isBSDEMartingaleSolution`,
  `ProbabilityTheory.ae_eq_condExp_exp_neg_integral_of_isBSDEMartingaleSolution`,
  `ProbabilityTheory.bsdeDriverDiscrepancy`,
  `ProbabilityTheory.integral_abs_sub_le_of_isBSDEMartingaleSolution`,
  `ProbabilityTheory.ae_eq_of_isBSDEMartingaleSolution`,
  `ProbabilityTheory.ae_le_of_isBSDEMartingaleSolution`.
-/

@[expose] public section

namespace ProbabilityTheory
open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology

section BasicDefs
variable {Ω : Type*}

/-- Forward BSDE compensated process
$N_t^{g, Y}(\omega) = Y_t(\omega) + \int_0^t g(s, \omega, Y_s(\omega))\,\mathrm{d}s$. -/
noncomputable def bsdeForwardCompensated (g : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y t ω + ∫ s in (0 : ℝ)..(t : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)

/-- Definitional equality for `bsdeForwardCompensated`. -/
lemma bsdeForwardCompensated_def (g : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) :
    bsdeForwardCompensated g Y = fun t ω ↦
      Y t ω + ∫ s in (0 : ℝ)..(t : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω) := rfl

/-- Pointwise evaluation of `bsdeForwardCompensated` at $(t, \omega)$. -/
@[simp, grind =] lemma bsdeForwardCompensated_apply (g : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : bsdeForwardCompensated g Y t ω =
      Y t ω + ∫ s in (0 : ℝ)..(t : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω) := rfl

/-- At time $t = 0$, the forward compensated process equals $Y_0(\omega)$. -/
lemma bsdeForwardCompensated_zero (g : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bsdeForwardCompensated g Y 0 ω = Y 0 ω := by simp [bsdeForwardCompensated_apply]

/-- Under the zero driver, `bsdeForwardCompensated` reduces to $Y_t(\omega)$. -/
lemma bsdeForwardCompensated_zero_driver (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    bsdeForwardCompensated 0 Y t ω = Y t ω := by simp [bsdeForwardCompensated_apply]

/-- Pathwise increment identity for `ProbabilityTheory.bsdeForwardCompensated` over $[t, r]$. -/
lemma bsdeForwardCompensated_sub (g : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) {t r : ℝ≥0} {ω : Ω}
    (ht : IntervalIntegrable
      (fun s : ℝ ↦ g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) volume 0 (t : ℝ))
    (htr : IntervalIntegrable
      (fun s : ℝ ↦ g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) volume (t : ℝ) (r : ℝ)) :
    bsdeForwardCompensated g Y r ω - bsdeForwardCompensated g Y t ω = Y r ω - Y t ω +
      ∫ s in (t : ℝ)..(r : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω) := by
  rw [bsdeForwardCompensated_apply, bsdeForwardCompensated_apply,
    ← intervalIntegral.integral_add_adjacent_intervals ht htr]; ring

/-- Linear discounting BSDE driver $g_{\mathrm{lin}}(t, \omega, y) = -r(t)\,y$ associated with a
deterministic short-rate function $r : \mathbb{R} \to \mathbb{R}$. -/
def linearRateBSDEDriver (r : ℝ → ℝ) (t : ℝ≥0) : Ω → ℝ → ℝ := fun _ y ↦ -r (t : ℝ) * y

/-- Definitional equality for `linearRateBSDEDriver`. -/
lemma linearRateBSDEDriver_def (r : ℝ → ℝ) :
    linearRateBSDEDriver (Ω := Ω) r = fun (t : ℝ≥0) (_ : Ω) (y : ℝ) ↦ -r (t : ℝ) * y := rfl

/-- Pointwise evaluation of `linearRateBSDEDriver` at $(t, \omega, y)$. -/
@[simp, grind =] lemma linearRateBSDEDriver_apply (r : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    linearRateBSDEDriver r t ω y = -r (t : ℝ) * y := rfl

variable {mΩ : MeasurableSpace Ω}
/-- A pair $(Y, M)$ solves the filtered backward martingale equation on $[0, T]$ with terminal
condition $\xi$ and driver $g$ under $(\mathcal{F}, P)$ if $Y$ is strongly $\mathcal{F}$-adapted and
$L^1(P)$ on $[0, T]$, $M$ is an $\mathcal{F}$-martingale under $P$, and for every $t \le T$ the
driver trajectory is $P$-a.e. interval-integrable on $[t, T]$ with $L^1(P)$ integral and
$Y_t = \xi + \int_t^T g(s, \cdot, Y_s)\,\mathrm{d}s - (M_T - M_t)$ $P$-a.e. -/
def IsBSDEMartingaleSolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (ξ : Ω → ℝ)
    (g : ℝ≥0 → Ω → ℝ → ℝ) (Y M : ℝ≥0 → Ω → ℝ) : Prop :=
  (StronglyAdapted ℱ Y ∧ ∀ t ≤ T, Integrable (Y t) P) ∧ Martingale M ℱ P ∧
    ∀ t ≤ T, (∀ᵐ ω ∂P, IntervalIntegrable
        (fun s : ℝ ↦ g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) volume (t : ℝ) (T : ℝ)) ∧
      Integrable (fun ω ↦
        ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) P ∧
      (Y t =ᵐ[P] fun ω ↦ ξ ω +
        (∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) - (M T ω - M t ω))

/-- Explicit definitional equivalence for `IsBSDEMartingaleSolution`. -/
lemma isBSDEMartingaleSolution_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (ξ : Ω → ℝ)
    (g : ℝ≥0 → Ω → ℝ → ℝ) (Y M : ℝ≥0 → Ω → ℝ) : IsBSDEMartingaleSolution ℱ P T ξ g Y M ↔
      (StronglyAdapted ℱ Y ∧ ∀ t ≤ T, Integrable (Y t) P) ∧ Martingale M ℱ P ∧
        ∀ t ≤ T, (∀ᵐ ω ∂P, IntervalIntegrable
            (fun s : ℝ ↦ g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) volume (t : ℝ) (T : ℝ)) ∧
          Integrable (fun ω ↦
            ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) P ∧
          (Y t =ᵐ[P] fun ω ↦ ξ ω + (∫ s in (t : ℝ)..(T : ℝ),
            g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) - (M T ω - M t ω)) := Iff.rfl

/-- Simp characterization of `IsBSDEMartingaleSolution`. -/
@[simp, grind =] lemma isBSDEMartingaleSolution_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {ξ : Ω → ℝ} {g : ℝ≥0 → Ω → ℝ → ℝ} {Y M : ℝ≥0 → Ω → ℝ} :
    IsBSDEMartingaleSolution ℱ P T ξ g Y M ↔
      (StronglyAdapted ℱ Y ∧ ∀ t ≤ T, Integrable (Y t) P) ∧ Martingale M ℱ P ∧
        ∀ t ≤ T, (∀ᵐ ω ∂P, IntervalIntegrable
            (fun s : ℝ ↦ g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) volume (t : ℝ) (T : ℝ)) ∧
          Integrable (fun ω ↦
            ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) P ∧
          (Y t =ᵐ[P] fun ω ↦ ξ ω + (∫ s in (t : ℝ)..(T : ℝ),
            g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) - (M T ω - M t ω)) := Iff.rfl

/-- The zero pair $(0, 0)$ solves the backward martingale equation with zero data. -/
lemma isBSDEMartingaleSolution_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    IsBSDEMartingaleSolution ℱ P T 0 0 0 0 :=
  ⟨⟨stronglyAdapted_zero ℝ ℱ, fun _ _ ↦ integrable_zero _ _ _⟩, martingale_zero ℝ ℱ P,
    fun _ _ ↦ ⟨.of_forall fun _ ↦ IntervalIntegrable.zero,
      by simp only [Pi.zero_apply, intervalIntegral.integral_zero]; exact integrable_zero _ _ _,
      .of_forall fun _ ↦ by simp⟩⟩

/-- Integrated $L^1(P)$ driver discrepancy $\Delta_g(t) = \int_\Omega (\int_t^T |g_1(s, \omega,
Y_{1, s}(\omega)) - g_2(s, \omega, Y_{1, s}(\omega))|\,\mathrm{d}s)\,\mathrm{d}P$. -/
noncomputable def bsdeDriverDiscrepancy (P : Measure Ω) (T : ℝ≥0) (g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ)
    (Y₁ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, (∫ s in (t : ℝ)..(T : ℝ), |g₁ (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω) -
    g₂ (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω)|) ∂P

/-- Definitional equality for `bsdeDriverDiscrepancy`. -/
lemma bsdeDriverDiscrepancy_def (P : Measure Ω) (T : ℝ≥0) (g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ)
    (Y₁ : ℝ≥0 → Ω → ℝ) : bsdeDriverDiscrepancy P T g₁ g₂ Y₁ = fun t : ℝ≥0 ↦
      ∫ ω, (∫ s in (t : ℝ)..(T : ℝ), |g₁ (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω) -
        g₂ (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω)|) ∂P := rfl

/-- Pointwise evaluation of `bsdeDriverDiscrepancy` at $t$. -/
@[simp, grind =] lemma bsdeDriverDiscrepancy_apply (P : Measure Ω) (T : ℝ≥0)
    (g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ) (Y₁ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    bsdeDriverDiscrepancy P T g₁ g₂ Y₁ t = ∫ ω, (∫ s in (t : ℝ)..(T : ℝ),
      |g₁ (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω) -
        g₂ (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω)|) ∂P := rfl

/-- The driver discrepancy vanishes when both drivers coincide. -/
lemma bsdeDriverDiscrepancy_self (P : Measure Ω) (T : ℝ≥0) (g : ℝ≥0 → Ω → ℝ → ℝ)
    (Y₁ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : bsdeDriverDiscrepancy P T g g Y₁ t = 0 := by
  simp [bsdeDriverDiscrepancy_apply]

/-- The driver discrepancy vanishes at the terminal horizon $t = T$. -/
lemma bsdeDriverDiscrepancy_at_horizon (P : Measure Ω) (T : ℝ≥0)
    (g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ) (Y₁ : ℝ≥0 → Ω → ℝ) : bsdeDriverDiscrepancy P T g₁ g₂ Y₁ T = 0 := by
  simp [bsdeDriverDiscrepancy_apply]
end BasicDefs

namespace IsBSDEMartingaleSolution
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {T : ℝ≥0} {ξ ξ₁ ξ₂ : Ω → ℝ} {g g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ} {Y Y₁ Y₂ M M₁ M₂ : ℝ≥0 → Ω → ℝ}

/-- The value process $Y$ is strongly $\mathcal{F}$-adapted. -/
lemma stronglyAdapted (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) : StronglyAdapted ℱ Y := h.1.1

/-- For every $t \ge 0$, $Y_t$ is strongly $\mathcal{F}_t$-measurable. -/
lemma stronglyMeasurable (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (Y t) := h.1.1 t

/-- For every $t \le T$, $Y_t$ is $P$-integrable. -/
lemma integrable_eval (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (Y t) P := h.1.2 t ht

/-- The martingale component $M$ is an $\mathcal{F}$-martingale under $P$. -/
lemma martingale (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) : Martingale M ℱ P := h.2.1

/-- Pathwise $P$-a.e. interval-integrability of the driver along $Y$ on $[t, T]$. -/
lemma ae_intervalIntegrable (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, IntervalIntegrable
      (fun s : ℝ ↦ g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) volume (t : ℝ) (T : ℝ) :=
  (h.2.2 t ht).1

/-- Pathwise $P$-a.e. `IntegrableOn` regularity of the driver along $Y$ on $[t, T]$. -/
lemma ae_integrableOn_Icc (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) (Icc (t : ℝ) (T : ℝ)) volume :=
  (h.ae_intervalIntegrable ht).mono fun _ hω ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_le_coe.mpr ht)).mp hω

/-- $L^1(P)$ integrability of the driver time integral over $[t, T]$. -/
lemma integrable_driver_integral (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {t : ℝ≥0}
    (ht : t ≤ T) : Integrable
      (fun ω ↦ ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) P :=
  (h.2.2 t ht).2.1

/-- Almost-everywhere backward martingale identity at time $t \le T$. -/
lemma ae_eq (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {t : ℝ≥0} (ht : t ≤ T) :
    Y t =ᵐ[P] fun ω ↦ ξ ω +
      (∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) -
        (M T ω - M t ω) := (h.2.2 t ht).2.2

/-- Congruence under almost-everywhere equal terminal random variables. -/
lemma congr_terminal (h : IsBSDEMartingaleSolution ℱ P T ξ₁ g Y M) (hξ : ξ₁ =ᵐ[P] ξ₂) :
    IsBSDEMartingaleSolution ℱ P T ξ₂ g Y M :=
  ⟨⟨h.stronglyAdapted, fun _ ht ↦ h.integrable_eval ht⟩, h.martingale, fun _ ht ↦
    ⟨h.ae_intervalIntegrable ht, h.integrable_driver_integral ht,
      (h.ae_eq ht).trans (hξ.mono fun _ hξω ↦ by dsimp only; rw [hξω])⟩⟩

/-- Congruence when two drivers agree almost surely along $Y$ on $[0, T]$. -/
lemma congr_driver (h : IsBSDEMartingaleSolution ℱ P T ξ g₁ Y M)
    (hg : ∀ᵐ ω ∂P, ∀ s ≤ T, g₁ s ω (Y s ω) = g₂ s ω (Y s ω)) :
    IsBSDEMartingaleSolution ℱ P T ξ g₂ Y M := by
  refine ⟨⟨h.stronglyAdapted, fun _ ht ↦ h.integrable_eval ht⟩, h.martingale, fun t ht ↦ ?_⟩
  have heq_on : ∀ᵐ ω ∂P, EqOn (fun s : ℝ ↦ g₁ (Real.toNNReal s) ω (Y (Real.toNNReal s) ω))
      (fun s : ℝ ↦ g₂ (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) (uIcc (t : ℝ) (T : ℝ)) :=
    hg.mono fun _ hω _ hs ↦ hω _
      (Real.toNNReal_le_iff_le_coe.mpr ((uIcc_of_le (NNReal.coe_le_coe.mpr ht) ▸ hs).2))
  have hint_eq := heq_on.mono fun _ hω ↦ intervalIntegral.integral_congr (μ := volume) hω
  refine ⟨(h.ae_intervalIntegrable ht).and heq_on |>.mono fun _ ⟨h₁, h₂⟩ ↦
    h₁.congr (h₂.mono uIoc_subset_uIcc), (h.integrable_driver_integral ht).congr hint_eq, ?_⟩
  filter_upwards [h.ae_eq ht, hint_eq] with ω h₁ h₂
  have h₂' : (∫ s in (t : ℝ)..(T : ℝ), g₁ (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) =
      ∫ s in (t : ℝ)..(T : ℝ), g₂ (Real.toNNReal s) ω (Y (Real.toNNReal s) ω) := h₂
  rw [h₁, h₂']

/-- Scalar multiplication when $g'(s, \omega, c Y_s(\omega)) = c g(s, \omega, Y_s(\omega))$. -/
lemma smul {g' : ℝ≥0 → Ω → ℝ → ℝ} (c : ℝ) (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M)
    (hg : ∀ s ≤ T, ∀ ω, g' s ω (c * Y s ω) = c * g s ω (Y s ω)) :
    IsBSDEMartingaleSolution ℱ P T (c • ξ) g' (c • Y) (c • M) :=
  IsBSDEMartingaleSolution.congr_driver (g₁ := fun s ω _ ↦ c * g s ω (Y s ω))
    ⟨⟨h.stronglyAdapted.smul c, fun _ ht ↦ (h.integrable_eval ht).smul c⟩, h.martingale.smul c,
      fun _ ht ↦ ⟨(h.ae_intervalIntegrable ht).mono fun _ hω ↦ hω.const_mul c,
        by simpa only [intervalIntegral.integral_const_mul] using
          (h.integrable_driver_integral ht).const_mul c,
        (h.ae_eq ht).mono fun _ hω ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
          rw [hω]; ring⟩⟩ (.of_forall fun ω s hs ↦ (hg s hs ω).symm)

/-- Negation under $(s, \omega, y) \mapsto -g(s, \omega, -y)$. -/
lemma neg (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) :
    IsBSDEMartingaleSolution ℱ P T (-ξ) (fun s ω y ↦ -g s ω (-y)) (-Y) (-M) := by
  simpa only [neg_one_smul] using h.smul (-1) (g' := fun s ω y ↦ -g s ω (-y)) (fun _ _ _ ↦ by simp)

/-- Addition when $g'$ agrees with $g_1 + g_2$ along $(Y_1, Y_2)$ on $[0, T]$. -/
lemma add {g' : ℝ≥0 → Ω → ℝ → ℝ} (h₁ : IsBSDEMartingaleSolution ℱ P T ξ₁ g₁ Y₁ M₁)
    (h₂ : IsBSDEMartingaleSolution ℱ P T ξ₂ g₂ Y₂ M₂)
    (hg : ∀ s ≤ T, ∀ ω, g' s ω (Y₁ s ω + Y₂ s ω) = g₁ s ω (Y₁ s ω) + g₂ s ω (Y₂ s ω)) :
    IsBSDEMartingaleSolution ℱ P T (ξ₁ + ξ₂) g' (Y₁ + Y₂) (M₁ + M₂) := by
  refine IsBSDEMartingaleSolution.congr_driver
    (g₁ := fun s ω _ ↦ g₁ s ω (Y₁ s ω) + g₂ s ω (Y₂ s ω))
    ⟨⟨h₁.stronglyAdapted.add h₂.stronglyAdapted,
      fun _ ht ↦ (h₁.integrable_eval ht).add (h₂.integrable_eval ht)⟩,
      h₁.martingale.add h₂.martingale, fun t ht ↦ ?_⟩ (.of_forall fun ω s hs ↦ (hg s hs ω).symm)
  have hint_eq :
      ((fun ω ↦ ∫ s in (t : ℝ)..(T : ℝ), g₁ (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω)) +
        (fun ω ↦ ∫ s in (t : ℝ)..(T : ℝ), g₂ (Real.toNNReal s) ω (Y₂ (Real.toNNReal s) ω))) =ᵐ[P]
      fun ω ↦ ∫ s in (t : ℝ)..(T : ℝ), (g₁ (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω) +
        g₂ (Real.toNNReal s) ω (Y₂ (Real.toNNReal s) ω)) :=
    (h₁.ae_intervalIntegrable ht).and (h₂.ae_intervalIntegrable ht) |>.mono fun _ ⟨hi₁, hi₂⟩ ↦ by
      simp only [Pi.add_apply, intervalIntegral.integral_add hi₁ hi₂]
  refine ⟨(h₁.ae_intervalIntegrable ht).and (h₂.ae_intervalIntegrable ht) |>.mono
    fun _ ⟨hi₁, hi₂⟩ ↦ hi₁.add hi₂,
    ((h₁.integrable_driver_integral ht).add (h₂.integrable_driver_integral ht)).congr hint_eq, ?_⟩
  filter_upwards [h₁.ae_eq ht, h₂.ae_eq ht, hint_eq] with _ he₁ he₂ hi
  simp only [Pi.add_apply] at hi ⊢; rw [← hi, he₁, he₂]; ring

/-- Subtraction when $g'$ agrees with $g_1 - g_2$ along $(Y_1, Y_2)$ on $[0, T]$. -/
lemma sub {g' : ℝ≥0 → Ω → ℝ → ℝ} (h₁ : IsBSDEMartingaleSolution ℱ P T ξ₁ g₁ Y₁ M₁)
    (h₂ : IsBSDEMartingaleSolution ℱ P T ξ₂ g₂ Y₂ M₂)
    (hg : ∀ s ≤ T, ∀ ω, g' s ω (Y₁ s ω - Y₂ s ω) = g₁ s ω (Y₁ s ω) - g₂ s ω (Y₂ s ω)) :
    IsBSDEMartingaleSolution ℱ P T (ξ₁ - ξ₂) g' (Y₁ - Y₂) (M₁ - M₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg (g' := g') fun s hs ω ↦ by
    simpa only [Pi.neg_apply, neg_neg, ← sub_eq_add_neg] using hg s hs ω

/-- Terminal identity: at maturity $t = T$, $Y_T = \xi$ $P$-almost everywhere. -/
theorem terminal_ae_eq (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) : Y T =ᵐ[P] ξ :=
  (h.ae_eq le_rfl).mono fun _ hω ↦ by simpa using hω

/-- Integrability of the terminal condition $\xi \in L^1(P)$ on $[0, T]$. -/
theorem integrable_terminal (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) : Integrable ξ P :=
  (h.integrable_eval le_rfl).congr h.terminal_ae_eq

/-- Conditional-expectation representation: when $(\mathcal{F}_t)$ is $\sigma$-finite, for every
$t \le T$, $Y_t = P[\xi + \int_t^T g(s, \cdot, Y_s)\,\mathrm{d}s \mid \mathcal{F}_t]$ $P$-a.e. -/
theorem condExp_ae_eq [SigmaFiniteFiltration P ℱ] (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M)
    {t : ℝ≥0} (ht : t ≤ T) : Y t =ᵐ[P] P[fun ω ↦ ξ ω +
      ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω) | ℱ t] := by
  let G := fun ω ↦ ξ ω + ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)
  have hY_cond : P[Y t | ℱ t] =ᵐ[P] Y t := by
    rw [condExp_of_stronglyMeasurable (ℱ.le t) (h.stronglyMeasurable t) (h.integrable_eval ht)]
  have hMt_cond : P[M t | ℱ t] =ᵐ[P] M t := by
    rw [condExp_of_stronglyMeasurable (ℱ.le t) (h.martingale.stronglyMeasurable t)
      (h.martingale.integrable t)]
  filter_upwards [hY_cond, condExp_congr_ae (m := ℱ t) (h.ae_eq ht),
    condExp_sub (f := G) (h.integrable_terminal.add (h.integrable_driver_integral ht))
      ((h.martingale.integrable T).sub (h.martingale.integrable t)) (ℱ t),
    condExp_sub (h.martingale.integrable T) (h.martingale.integrable t) (ℱ t),
    h.martingale.condExp_ae_eq ht, hMt_cond] with ω hY hEq hsub hsubM hMT hMt
  change P[Y t | ℱ t] ω = P[G - (M T - M t) | ℱ t] ω at hEq
  simp only [Pi.sub_apply] at hsub hsubM; change Y t ω = P[G | ℱ t] ω; linarith

/-- Set-integral identity over any $\mathcal{F}_t$-measurable event $A$ for $t \le T$. -/
theorem setIntegral_eval_eq [SigmaFiniteFiltration P ℱ]
    (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {t : ℝ≥0} (ht : t ≤ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) : ∫ ω in A, Y t ω ∂P = (∫ ω in A, ξ ω ∂P) +
      ∫ ω in A, (∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) ∂P := by
  have hint : Integrable (fun ω ↦ ξ ω +
      ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) P :=
    h.integrable_terminal.add (h.integrable_driver_integral ht)
  rw [setIntegral_congr_ae (ℱ.le t A hA) ((h.condExp_ae_eq ht).mono fun _ hω _ ↦ hω),
    setIntegral_condExp (ℱ.le t) hint hA,
    integral_add h.integrable_terminal.integrableOn (h.integrable_driver_integral ht).integrableOn]

/-- Unconditional expectation identity on a finite measure space for $t \le T$. -/
theorem integral_eval_eq [IsFiniteMeasure P] (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M)
    {t : ℝ≥0} (ht : t ≤ T) : ∫ ω, Y t ω ∂P = (∫ ω, ξ ω ∂P) +
      ∫ ω, (∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) ∂P := by
  simpa using h.setIntegral_eval_eq ht MeasurableSet.univ

/-- Two-date pathwise-a.e. interval-integrability of the driver on $[t, r]$ ($t \le r \le T$). -/
lemma ae_intervalIntegrable_of_le_of_le (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M)
    {t r : ℝ≥0} (htr : t ≤ r) (hrT : r ≤ T) : ∀ᵐ ω ∂P, IntervalIntegrable
      (fun s : ℝ ↦ g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) volume (t : ℝ) (r : ℝ) :=
  (h.ae_integrableOn_Icc (htr.trans hrT)).mono fun _ hω ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_le_coe.mpr htr)).mpr
      (hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrT)))

/-- Two-date $L^1(P)$ integrability of the driver integral over $[t, r]$ for $t \le r \le T$. -/
lemma integrable_driver_integral_of_le_of_le (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M)
    {t r : ℝ≥0} (htr : t ≤ r) (hrT : r ≤ T) : Integrable
      (fun ω ↦ ∫ s in (t : ℝ)..(r : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) P := by
  refine ((h.integrable_driver_integral (htr.trans hrT)).sub
    (h.integrable_driver_integral hrT)).congr ?_
  filter_upwards [h.ae_intervalIntegrable_of_le_of_le htr hrT, h.ae_intervalIntegrable hrT]
    with _ h₁ h₂
  simp only [Pi.sub_apply]; rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]; ring

/-- Dynamic-programming two-time backward martingale relation for $0 \le t \le r \le T$. -/
theorem ae_eq_of_le_of_le (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {t r : ℝ≥0}
    (htr : t ≤ r) (hrT : r ≤ T) : Y t =ᵐ[P] fun ω ↦ Y r ω +
      (∫ s in (t : ℝ)..(r : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω)) -
        (M r ω - M t ω) := by
  filter_upwards [h.ae_eq (htr.trans hrT), h.ae_eq hrT,
    h.ae_intervalIntegrable_of_le_of_le htr hrT, h.ae_intervalIntegrable hrT]
    with _ ht_eq hr_eq h₁ h₂
  rw [ht_eq, hr_eq, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]; ring

/-- Semigroup / dynamic-programming horizon restriction: for every $r \le T$, $(Y, M)$ solves the
backward martingale equation on $[0, r]$ with terminal condition $Y_r$ and driver $g$. -/
theorem restrict_horizon (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {r : ℝ≥0} (hr : r ≤ T) :
    IsBSDEMartingaleSolution ℱ P r (Y r) g Y M :=
  ⟨⟨h.stronglyAdapted, fun _ ht ↦ h.integrable_eval (ht.trans hr)⟩, h.martingale,
    fun _ ht ↦ ⟨h.ae_intervalIntegrable_of_le_of_le ht hr,
      h.integrable_driver_integral_of_le_of_le ht hr, h.ae_eq_of_le_of_le ht hr⟩⟩

/-- Dynamic-programming conditional expectation identity for $0 \le t \le r \le T$. -/
theorem condExp_intermediate_ae_eq [SigmaFiniteFiltration P ℱ]
    (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M) {t r : ℝ≥0} (htr : t ≤ r) (hrT : r ≤ T) :
    Y t =ᵐ[P] P[fun ω ↦ Y r ω +
      ∫ s in (t : ℝ)..(r : ℝ), g (Real.toNNReal s) ω (Y (Real.toNNReal s) ω) | ℱ t] :=
  (h.restrict_horizon hrT).condExp_ae_eq htr

/-- Forward compensated increments equal martingale increments: for $0 \le t \le r \le T$,
$N_r^{g, Y} - N_t^{g, Y} = M_r - M_t$ $P$-almost everywhere. -/
theorem bsdeForwardCompensated_sub_ae_eq (h : IsBSDEMartingaleSolution ℱ P T ξ g Y M)
    {t r : ℝ≥0} (htr : t ≤ r) (hrT : r ≤ T) :
    (bsdeForwardCompensated g Y r - bsdeForwardCompensated g Y t) =ᵐ[P] (M r - M t) := by
  filter_upwards [h.ae_intervalIntegrable_of_le_of_le zero_le (htr.trans hrT),
    h.ae_intervalIntegrable_of_le_of_le htr hrT, h.ae_eq_of_le_of_le htr hrT]
    with _ hint0t hinttr hYt
  simp only [Pi.sub_apply]; rw [NNReal.coe_zero] at hint0t
  linarith [bsdeForwardCompensated_sub g Y hint0t hinttr, hYt]
end IsBSDEMartingaleSolution

/-- Doob conditional-expectation solution for the zero-driver backward martingale equation on a
finite measure space: for $\mathcal{F}_T$-strongly measurable $\xi \in L^1(P)$,
$Y_t := P[\xi \mid \mathcal{F}_{\min(t, T)}]$ and $M_t := P[\xi \mid \mathcal{F}_t]$ solve
`IsBSDEMartingaleSolution ℱ P T ξ 0`. -/
theorem isBSDEMartingaleSolution_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {P : Measure Ω} [IsFiniteMeasure P] (T : ℝ≥0) {ξ : Ω → ℝ}
    (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_int : Integrable ξ P) :
    IsBSDEMartingaleSolution ℱ P T ξ 0 (fun t ↦ P[ξ | ℱ (min t T)]) (fun t ↦ P[ξ | ℱ t]) := by
  have hM : Martingale (fun t ↦ P[ξ | ℱ t]) ℱ P := martingale_condExp ξ ℱ P
  have hY_mart : Martingale (fun t ↦ P[ξ | ℱ (min t T)]) ℱ P := by
    simpa only [min_comm] using hM.const_min T
  have hMT : P[ξ | ℱ T] =ᵐ[P] ξ := by rw [condExp_of_stronglyMeasurable (ℱ.le T) hξ_meas hξ_int]
  refine ⟨⟨hY_mart.stronglyAdapted, fun _ _ ↦ integrable_condExp⟩, hM, fun t ht ↦
    ⟨.of_forall fun _ ↦ IntervalIntegrable.zero,
      by simp only [Pi.zero_apply, intervalIntegral.integral_zero]; exact integrable_zero _ _ _,
      hMT.mono fun ω hω ↦ ?_⟩⟩
  change P[ξ | ℱ (min t T)] ω = ξ ω + (∫ s in (t : ℝ)..(T : ℝ), (0 : ℝ≥0 → Ω → ℝ → ℝ)
    (Real.toNNReal s) ω (P[ξ | ℱ (min (Real.toNNReal s) T)] ω)) - (P[ξ | ℱ T] ω - P[ξ | ℱ t] ω)
  rw [min_eq_left ht]; simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero]; linarith

/-- Two-stage `Bool` filtration with $\mathcal{F}_0 = \bot$ and $\mathcal{F}_t = \top$ ($t > 0$). -/
noncomputable def boolStepFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else ⊤
  mono' i j hij := by
    change (if i = 0 then ⊥ else ⊤) ≤ (if j = 0 then ⊥ else ⊤)
    split_ifs with hi hj hj <;>
      [exact le_rfl; exact bot_le; exact (hi (le_antisymm (hij.trans (hj ▸ le_rfl)) zero_le)).elim;
        exact le_rfl]
  le' _ := by split_ifs <;> [exact bot_le; exact le_rfl]

/-- Definitional equality for the underlying sequence of `boolStepFiltration`. -/
lemma boolStepFiltration_def :
    boolStepFiltration.seq = fun t : ℝ≥0 ↦ if t = 0 then ⊥ else ⊤ := rfl

/-- Pointwise evaluation of `boolStepFiltration` at time $t$. -/
@[simp, grind =] lemma boolStepFiltration_apply (t : ℝ≥0) :
    boolStepFiltration t = if t = 0 then ⊥ else ⊤ := rfl

/-- Uniform probability measure $\frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$
on `Bool`. -/
noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- Definitional equality for `boolUniformMeasure`. -/
lemma boolUniformMeasure_def :
    boolUniformMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) := rfl

/-- Evaluation of `boolUniformMeasure` on a subset $s \subseteq \mathrm{Bool}$. -/
@[simp, grind =] lemma boolUniformMeasure_apply (s : Set Bool) : boolUniformMeasure s =
    (2 : ℝ≥0∞)⁻¹ * ((Measure.dirac false) s + (Measure.dirac true) s) := by
  simp only [boolUniformMeasure_def, smul_apply, add_apply, smul_eq_mul]

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolUniformMeasure : IsProbabilityMeasure boolUniformMeasure where
  measure_univ := by
    simp only [boolUniformMeasure_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_of_mem (mem_univ _), Pi.one_apply]
    rw [show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two, ENNReal.inv_mul_cancel] <;> norm_num

/-- Constant-in-time anticipative indicator process on `Bool`. -/
def boolAnticipativeProcess : ℝ≥0 → Bool → ℝ := fun _ ω ↦ if ω then 1 else 0

/-- Definitional equality for `boolAnticipativeProcess`. -/
lemma boolAnticipativeProcess_def : boolAnticipativeProcess = fun _ ω ↦ if ω then 1 else 0 := rfl

/-- Pointwise evaluation of `boolAnticipativeProcess` at $(t, \omega)$. -/
@[simp, grind =] lemma boolAnticipativeProcess_apply (t : ℝ≥0) (ω : Bool) :
    boolAnticipativeProcess t ω = if ω then 1 else 0 := rfl

/-- Positive `[Nontrivial]` witness on `(Bool, boolStepFiltration, boolUniformMeasure)`: Doob's
conditional expectation process solves the zero-driver backward martingale equation at $T = 1$. -/
theorem exists_isBSDEMartingaleSolution_bool :
    ∃ Y M : ℝ≥0 → Bool → ℝ, IsBSDEMartingaleSolution boolStepFiltration boolUniformMeasure 1
      (boolAnticipativeProcess 1) 0 Y M := by
  have htop : boolStepFiltration 1 = (⊤ : MeasurableSpace Bool) := by
    rw [boolStepFiltration_apply, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim]
  have hmeas : StronglyMeasurable[boolStepFiltration 1] (boolAnticipativeProcess 1) := by
    rw [htop]; exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  exact ⟨_, _,
    isBSDEMartingaleSolution_condExp_zero boolStepFiltration 1 hmeas Integrable.of_finite⟩

/-- Negative `[Nontrivial]` witness on `(Bool, boolStepFiltration, boolUniformMeasure)`: the
constant anticipative process $Y_t(\omega) = \mathbf{1}_{\{\mathrm{true}\}}(\omega)$ fails to
solve the zero-driver backward martingale equation at horizon $T = 1$ for every $M$. -/
theorem not_isBSDEMartingaleSolution_anticipative_bool (M : ℝ≥0 → Bool → ℝ) :
    ¬ IsBSDEMartingaleSolution boolStepFiltration boolUniformMeasure 1
        (boolAnticipativeProcess 1) 0 boolAnticipativeProcess M := fun hsol ↦ by
  have hbot : boolStepFiltration 0 = (⊥ : MeasurableSpace Bool) := by
    simp [boolStepFiltration_apply]
  have hm0 : StronglyMeasurable[⊥] (boolAnticipativeProcess 0) := hbot ▸ hsol.stronglyMeasurable 0
  rcases MeasurableSpace.measurableSet_bot_iff.mp
      (hm0.measurable (measurableSet_singleton (1 : ℝ))) with hemp | huniv
  · have hmem : true ∈ boolAnticipativeProcess 0 ⁻¹' {(1 : ℝ)} := by simp
    exact Set.notMem_empty true (hemp ▸ hmem)
  · have hmem : false ∈ boolAnticipativeProcess 0 ⁻¹' {(1 : ℝ)} := by rw [huniv]; trivial
    simp at hmem

private lemma backward_gronwall_le_mul_exp {φ : ℝ → ℝ} {a b c K : ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hK : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, φ s ≤ c + K * ∫ u in s..b, φ u) :
    ∀ s ∈ Icc a b, φ s ≤ c * Real.exp (K * (b - s)) := fun s hs ↦ by
  have hψ_cont : ContinuousOn (fun τ ↦ φ (b - τ)) (Icc 0 (b - a)) :=
    hφ.comp (continuous_const.sub continuous_id).continuousOn
      fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hψ_ineq : ∀ τ ∈ Icc 0 (b - a), φ (b - τ) ≤ c + K * ∫ σ in (0 : ℝ)..τ, φ (b - σ) :=
    fun τ hτ ↦ by
      rw [intervalIntegral.integral_comp_sub_left, sub_zero]
      exact h (b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hmem : b - s ∈ Icc 0 (b - a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa using TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont.integrableOn_Icc hK
    ((ae_restrict_mem measurableSet_Icc).mono hψ_ineq) hmem (hψ_ineq (b - s) hmem)

private lemma fubini_intervalIntegral_of_integrableOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {f : ℝ → Ω → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P))
    {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ f u ω) volume s (T : ℝ)) ∧
      Integrable (fun ω ↦ ∫ u in s..(T : ℝ), f u ω) P ∧
      ∫ ω, (∫ u in s..(T : ℝ), f u ω) ∂P = ∫ u in s..(T : ℝ), (∫ ω, f u ω ∂P) := by
  have hprod : Integrable (Function.uncurry f) ((volume.restrict (uIoc s (T : ℝ))).prod P) := by
    have h1 := hf.mono_set (prod_mono_left (s₁ := uIoc s (T : ℝ))
      (uIoc_of_le hs.2 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)))
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  refine ⟨hprod.prod_left_ae.mono fun _ hω ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mpr (uIoc_of_le hs.2 ▸ hω), ?_,
    (intervalIntegral_integral_swap hprod).symm⟩
  simpa only [Function.uncurry_apply_pair, intervalIntegral.integral_of_le hs.2, uIoc_of_le hs.2]
    using hprod.integral_prod_right

private lemma sub_ae_eq_condExp_and_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {T : ℝ≥0}
    {ξ₁ ξ₂ : Ω → ℝ} {g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ} {Y₁ M₁ Y₂ M₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBSDEMartingaleSolution ℱ P T ξ₁ g₁ Y₁ M₁)
    (h₂ : IsBSDEMartingaleSolution ℱ P T ξ₂ g₂ Y₂ M₂) {s : ℝ≥0} (hs : s ≤ T) :
    let F : Ω → ℝ := fun ω ↦ (ξ₁ ω - ξ₂ ω) +
      ((∫ u in (s : ℝ)..(T : ℝ), g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)) -
        (∫ u in (s : ℝ)..(T : ℝ), g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)))
    Integrable F P ∧ (Y₁ s - Y₂ s =ᵐ[P] P[F | ℱ s]) := by
  intro F
  let G₁ := fun ω ↦ ξ₁ ω + ∫ u in (s : ℝ)..(T : ℝ), g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)
  let G₂ := fun ω ↦ ξ₂ ω + ∫ u in (s : ℝ)..(T : ℝ), g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)
  refine ⟨(h₁.integrable_terminal.sub h₂.integrable_terminal).add
    ((h₁.integrable_driver_integral hs).sub (h₂.integrable_driver_integral hs)), ?_⟩
  filter_upwards [h₁.condExp_ae_eq hs, h₂.condExp_ae_eq hs,
    condExp_sub (f := G₁) (g := G₂) (h₁.integrable_terminal.add (h₁.integrable_driver_integral hs))
      (h₂.integrable_terminal.add (h₂.integrable_driver_integral hs)) (ℱ s),
    condExp_congr_ae (μ := P) (m := ℱ s) (f := G₁ - G₂) (g := F)
      (.of_forall fun _ ↦ by simp only [Pi.sub_apply, G₁, G₂, F]; ring)] with ω e₁ e₂ es ec
  change Y₁ s ω = P[G₁ | ℱ s] ω at e₁; change Y₂ s ω = P[G₂ | ℱ s] ω at e₂
  simp only [Pi.sub_apply] at es ⊢; rw [e₁, e₂, ← es, ec]

private lemma integral_posPart_le_of_ae_eq_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)] {Z F : Ω → ℝ}
    (hZ_meas : StronglyMeasurable[m] Z) (hF_int : Integrable F P) (hEq : Z =ᵐ[P] P[F | m]) :
    ∫ ω, max (Z ω) 0 ∂P ≤ ∫ ω, max (F ω) 0 ∂P := by
  have hA_m : MeasurableSet[m] {ω | 0 ≤ Z ω} := hZ_meas.measurable measurableSet_Ici
  have hA : MeasurableSet {ω | 0 ≤ Z ω} := hm _ hA_m
  have hindZ : (fun ω ↦ max (Z ω) 0) = {ω | 0 ≤ Z ω}.indicator Z := by
    ext ω; by_cases hω : 0 ≤ Z ω
    · simp [hω]
    · push Not at hω; simp [hω.not_ge, hω.le]
  rw [hindZ, integral_indicator hA, setIntegral_congr_ae hA (hEq.mono fun _ hω _ ↦ hω),
    setIntegral_condExp hm hF_int hA_m]
  exact (setIntegral_mono_on hF_int.integrableOn hF_int.pos_part.integrableOn hA
    fun _ _ ↦ le_max_left _ _).trans
    (setIntegral_le_integral hF_int.pos_part (.of_forall fun _ ↦ le_max_right _ _))

private lemma joint_integrableOn_of_continuousOn_dom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {Y : ℝ≥0 → Ω → ℝ} {D : Ω → ℝ}
    (hY_meas : ∀ s ≤ T, StronglyMeasurable (Y s))
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ≥0 ↦ Y s ω) (Icc 0 T))
    (hD : Integrable D P) (hY_dom : ∀ s ≤ T, ∀ᵐ ω ∂P, |Y s ω| ≤ D ω) :
    (∀ᵐ ω ∂P, ∀ s ≤ T, |Y s ω| ≤ D ω) ∧ IntegrableOn
      (fun p : ℝ × Ω ↦ Y (Real.toNNReal p.1) p.2) (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P) := by
  let samp : ℕ → ℝ → ℝ≥0 := fun n u ↦ min ((⌈max u 0 * (n + 1)⌉₊ : ℝ≥0) / (n + 1)) T
  have hsamp_tendsto {u : ℝ} (hu : u ∈ Icc 0 (T : ℝ)) :
      Tendsto (fun n ↦ samp n u) atTop (𝓝 (Real.toNNReal u)) := by
    have hc : Tendsto (fun n : ℕ ↦ ((⌈max u 0 * (n + 1)⌉₊ : ℝ≥0) / (n + 1) : ℝ≥0))
        atTop (𝓝 (Real.toNNReal u)) := NNReal.tendsto_coe.mp (by
      simpa only [Function.comp_def, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
        NNReal.coe_one, Nat.cast_add, Nat.cast_one, max_eq_left hu.1, Real.coe_toNNReal u hu.1]
        using (tendsto_nat_ceil_mul_div_atTop (le_max_right u 0)).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
    simpa only [samp, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)] using
      hc.min (tendsto_const_nhds (x := T))
  have hFn_meas (n : ℕ) : StronglyMeasurable (fun p : ℝ × Ω ↦ Y (samp n p.1) p.2) := by
    have hs := stronglyMeasurable_uncurry_of_countable fun k : ℕ ↦
      hY_meas (min ((k : ℝ≥0) / (n + 1)) T) (min_le_right _ _)
    simpa only [Function.uncurry_def, Function.comp_def, samp] using hs.comp_measurable
      ((((measurable_fst.max measurable_const).mul_const (n + 1 : ℝ)).nat_ceil).prodMk
        measurable_snd)
  have hall_dom : ∀ᵐ ω ∂P, ∀ k n : ℕ, |Y (min ((k : ℝ≥0) / (n + 1)) T) ω| ≤ D ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro n; exact hY_dom _ (min_le_right _ _)
  have hunif_dom : ∀ᵐ ω ∂P, ∀ s ≤ T, |Y s ω| ≤ D ω := by
    filter_upwards [hY_cont, hall_dom] with ω hcont hdom s hs
    have ht := hsamp_tendsto (u := (s : ℝ)) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
    rw [Real.toNNReal_coe] at ht
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      ((hcont s ⟨zero_le, hs⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall fun _ ↦ ⟨zero_le, min_le_right _ _⟩⟩)))
      (.of_forall fun n ↦ hdom _ n)
  refine ⟨hunif_dom, ?_⟩
  let μ := ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod P
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  have hae_mem : ∀ᵐ p : ℝ × Ω ∂μ, p.1 ∈ Icc 0 (T : ℝ) :=
    QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_fst |>.eventually
      (ae_restrict_mem measurableSet_Icc)
  have haesm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ Y (Real.toNNReal p.1) p.2) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hFn_meas n).aestronglyMeasurable) ?_
    filter_upwards [hae_mem, QuasiMeasurePreserving.tendsto_ae
      Measure.quasiMeasurePreserving_snd |>.eventually hY_cont] with p hp hcont
    exact (hcont _ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hp.2⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hsamp_tendsto hp, .of_forall fun _ ↦ ⟨zero_le, min_le_right _ _⟩⟩)
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))) :=
    ⟨by simp [Real.volume_Icc]⟩
  refine (hD.comp_snd _).mono' haesm ?_
  filter_upwards [hae_mem, QuasiMeasurePreserving.tendsto_ae
    Measure.quasiMeasurePreserving_snd |>.eventually hunif_dom] with p hp hdom
  simpa only [Real.norm_eq_abs] using hdom _ (Real.toNNReal_le_iff_le_coe.mpr hp.2)

private lemma bondPrice_inv_mul_eq_of_integral_eq {r μ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hr : Continuous r) (hμ : ContinuousOn μ (Icc a b))
    (heq : ∀ s ∈ Icc a b, μ s = c - ∫ u in s..b, r u * μ u) :
    (TauCeti.Finance.bondPrice r 1 a)⁻¹ * μ a = (TauCeti.Finance.bondPrice r 1 b)⁻¹ * c := by
  let f : ℝ → ℝ := fun u ↦ μ (max a (min u b))
  have hf : Continuous f := hμ.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hf_eq {u : ℝ} (hu : u ∈ Icc a b) : f u = μ u := by
    simp only [f, min_eq_left hu.2, max_eq_right hu.1]
  let ν : ℝ → ℝ := fun s ↦ (c - ∫ u in a..b, r u * f u) + ∫ u in a..s, r u * f u
  have hν_eq {s : ℝ} (hs : s ∈ Icc a b) : ν s = μ s := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f := fun u ↦ r u * f u) ((hr.mul hf).intervalIntegrable a s)
      ((hr.mul hf).intervalIntegrable s b)
    have hc : ∫ u in s..b, r u * f u = ∫ u in s..b, r u * μ u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hs.2] at hu; rw [hf_eq ⟨hs.1.trans hu.1, hu.2⟩]
    dsimp only [ν]; rw [← hadj, hc, heq s hs]; ring
  have hν_deriv (s : ℝ) : HasDerivAt ν (r s * f s) s := by
    simpa [ν] using ((hr.mul hf).integral_hasStrictDerivAt a s).hasDerivAt.const_add
      (c - ∫ u in a..b, r u * f u)
  let B : ℝ → ℝ := fun u ↦ ν (u + a)
  have hB_cont : ContinuousOn B (Icc 0 (b - a)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hν_deriv s).continuousAt).comp
      (continuous_id.add continuous_const) |>.continuousOn
  have hB_deriv : ∀ u ∈ Ico 0 (b - a), HasDerivWithinAt B (r (u + a) * B u) (Ici u) u :=
    fun u hu ↦ by
      have hua : u + a ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd : HasDerivAt B (r (u + a) * f (u + a)) u := by
        simpa [B, Function.comp_def] using
          (hν_deriv (u + a)).scomp u ((hasDerivAt_id u).add_const a)
      rw [hf_eq hua, ← hν_eq hua] at hd; exact hd.hasDerivWithinAt
  have heqB := TauCeti.Finance.eqOn_bondPrice_of_hasDerivWithinAt (T := b - a)
    (r := fun u ↦ r (u + a)) (hr.comp (continuous_id.add continuous_const)).continuousOn
    hB_cont rfl hB_deriv ⟨sub_nonneg.mpr hab, le_rfl⟩
  have hB0 : B 0 = μ a := by simpa [B] using hν_eq ⟨le_rfl, hab⟩
  have hshift : ∫ u in (0 : ℝ)..(b - a), r (u + a) = ∫ u in a..b, r u := by
    simp [intervalIntegral.integral_comp_add_right]
  rw [show B (b - a) = c by simp [B, ν], TauCeti.Finance.bondPrice_def, hB0, hshift] at heqB
  have hb_a := (TauCeti.Finance.bondPrice_pos zero_lt_one r a).ne'
  have hb_b := (TauCeti.Finance.bondPrice_pos zero_lt_one r b).ne'
  rw [heqB, TauCeti.Finance.bondPrice_eq_mul_exp_integral (hr.intervalIntegrable 0 a)
    (hr.intervalIntegrable a b) 1]; field_simp

private lemma abs_bsde_diff_le {Ω : Type*} {T : ℝ≥0} {ξ₁ ξ₂ : Ω → ℝ} {g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ}
    {Y₁ Y₂ : ℝ≥0 → Ω → ℝ} {L t s : ℝ} {ω : Ω} (hts : t ≤ s) (hsT : s ≤ (T : ℝ))
    (htT : t ≤ (T : ℝ)) (hLip : ∀ u ≤ T, ∀ ω y₁ y₂, |g₂ u ω y₁ - g₂ u ω y₂| ≤ L * |y₁ - y₂|)
    (hi₁ : IntervalIntegrable
      (fun u : ℝ ↦ g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)) volume s (T : ℝ))
    (hi₂ : IntervalIntegrable
      (fun u : ℝ ↦ g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)) volume s (T : ℝ))
    (hiY : IntervalIntegrable
      (fun u : ℝ ↦ |Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω|) volume s (T : ℝ))
    (hig : IntervalIntegrable (fun u : ℝ ↦ |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
      g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) volume s (T : ℝ))
    (higt : IntervalIntegrable (fun u : ℝ ↦ |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
      g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) volume t (T : ℝ)) :
    |(ξ₁ ω - ξ₂ ω) + ((∫ u in s..(T : ℝ), g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)) -
        (∫ u in s..(T : ℝ), g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)))| ≤
      |ξ₁ ω - ξ₂ ω| + (∫ u in t..(T : ℝ), |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) +
        L * ∫ u in s..(T : ℝ), |Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω| := by
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  have htri2 : |∫ u in s..(T : ℝ), (g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω))| ≤
      ∫ u in s..(T : ℝ), |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun u : ℝ ↦ g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)) hsT
  have htri3 : ∫ u in s..(T : ℝ), |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)| ≤
      (∫ u in s..(T : ℝ), |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) +
      L * ∫ u in s..(T : ℝ), |Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω| := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hig (hiY.const_mul L)]
    refine intervalIntegral.integral_mono_on hsT (hi₁.sub hi₂).abs (hig.add (hiY.const_mul L))
      fun u hu ↦ ?_
    linarith [hLip _ (Real.toNNReal_le_iff_le_coe.mpr hu.2) ω
        (Y₁ (Real.toNNReal u) ω) (Y₂ (Real.toNNReal u) ω),
      abs_sub_le (g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω))
        (g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω))
        (g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω))]
  have hits : IntervalIntegrable (fun u ↦ |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
      g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) volume t s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mp higt).mono_set
        (Icc_subset_Icc_right hsT))
  linarith [abs_add_le (ξ₁ ω - ξ₂ ω) (∫ u in s..(T : ℝ),
      (g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω))),
    intervalIntegral.integral_nonneg (μ := volume)
      (f := fun u ↦ |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) hts (fun _ _ ↦ abs_nonneg _),
    intervalIntegral.integral_add_adjacent_intervals hits hig]

section LinearPricing
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] {T : ℝ≥0} {ξ : Ω → ℝ} {r : ℝ → ℝ} {Y M : ℝ≥0 → Ω → ℝ} {D : Ω → ℝ}

private lemma setIntegral_bondPrice_inv_eq (hr : Continuous r)
    (hsol : IsBSDEMartingaleSolution ℱ P T ξ (linearRateBSDEDriver r) Y M)
    (hY_meas : ∀ s ≤ T, StronglyMeasurable (Y s))
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ≥0 ↦ Y s ω) (Icc 0 T))
    (hD : Integrable D P) (hunif_dom : ∀ᵐ ω ∂P, ∀ s ≤ T, |Y s ω| ≤ D ω)
    (hY_joint : IntegrableOn (fun p : ℝ × Ω ↦ Y (Real.toNNReal p.1) p.2)
      (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P))
    {t : ℝ≥0} (ht : t ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    (TauCeti.Finance.bondPrice r 1 (t : ℝ))⁻¹ * ∫ ω in A, Y t ω ∂P =
      (TauCeti.Finance.bondPrice r 1 (T : ℝ))⁻¹ * ∫ ω in A, ξ ω ∂P := by
  have hA_m : MeasurableSet A := ℱ.le t A hA
  let μA : ℝ → ℝ := fun s ↦ ∫ ω, A.indicator (Y (Real.toNNReal s)) ω ∂P
  have hμA_cont : ContinuousOn μA (Icc (t : ℝ) (T : ℝ)) := by
    refine continuousOn_of_dominated (bound := fun ω ↦ |D ω|)
      (fun s hs ↦ ((hY_meas _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)).indicator
        hA_m).aestronglyMeasurable) (fun s hs ↦ hunif_dom.mono fun ω hdom ↦ ?_) hD.abs
      (hY_cont.mono fun ω hcont ↦ ?_)
    · by_cases hωA : ω ∈ A
      · simp only [indicator_of_mem hωA, Real.norm_eq_abs]
        exact (hdom _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans (le_abs_self _)
      · simp [indicator_of_notMem hωA]
    · by_cases hωA : ω ∈ A
      · simp only [indicator_of_mem hωA]
        exact hcont.comp continuous_real_toNNReal.continuousOn
          fun _ hs ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      · simp only [indicator_of_notMem hωA]; exact continuousOn_const
  obtain ⟨M_r, hM_r⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (T : ℝ)) hr.continuousOn
  have hlin_joint : IntegrableOn
      (Function.uncurry fun u ω ↦ -r u * A.indicator (Y (Real.toNNReal u)) ω)
      (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P) := by
    let ν := ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod P
    have hY_ν : Integrable (fun p : ℝ × Ω ↦ Y (Real.toNNReal p.1) p.2) ν := by
      rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hY_joint
    have hind := hY_ν.indicator (MeasurableSet.univ.prod hA_m)
    have heq : (Function.uncurry fun u ω ↦ -r u * A.indicator (Y (Real.toNNReal u)) ω) =
        fun p : ℝ × Ω ↦ -r p.1 *
          ((univ ×ˢ A).indicator (fun q : ℝ × Ω ↦ Y (Real.toNNReal q.1) q.2) p) := by
      ext ⟨_, ω⟩; by_cases hω : ω ∈ A <;> simp [hω]
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, heq]
    refine (hind.abs.const_mul (max M_r 0)).mono'
      (((hr.neg.measurable.comp measurable_fst).aestronglyMeasurable).mul
        hind.aestronglyMeasurable) ?_
    filter_upwards [QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_fst
      |>.eventually (ae_restrict_mem measurableSet_Icc)] with p hp
    simp only [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hM_r p.1 hp).trans (le_max_left _ _))
      (abs_nonneg _)
  have hμA_ode : ∀ s ∈ Icc (t : ℝ) (T : ℝ),
      μA s = (∫ ω in A, ξ ω ∂P) - ∫ u in s..(T : ℝ), r u * μA u := fun s hs ↦ by
    have hs0 : 0 ≤ s := t.coe_nonneg.trans hs.1
    let s_nn : ℝ≥0 := Real.toNNReal s
    have hs_coe : (s_nn : ℝ) = s := Real.coe_toNNReal s hs0
    have hts_nn : t ≤ s_nn := by rw [← NNReal.coe_le_coe, hs_coe]; exact hs.1
    have hset := hsol.setIntegral_eval_eq (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      (ℱ.mono hts_nn A hA)
    have hfub := (fubini_intervalIntegral_of_integrableOn hlin_joint ⟨hs0, hs.2⟩).2.2
    have hlhs : ∫ ω in A, (∫ u in (s_nn : ℝ)..(T : ℝ),
          linearRateBSDEDriver r (Real.toNNReal u) ω (Y (Real.toNNReal u) ω)) ∂P =
        ∫ ω, (∫ u in s..(T : ℝ), -r u * A.indicator (Y (Real.toNNReal u)) ω) ∂P := by
      rw [← integral_indicator hA_m, hs_coe]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hωA : ω ∈ A
      · simp only [indicator_of_mem hωA, linearRateBSDEDriver_apply]
        exact intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hs.2] at hu; simp only [Real.coe_toNNReal u (hs0.trans hu.1)]
      · simp [indicator_of_notMem hωA]
    have hrhs : ∫ u in s..(T : ℝ), (∫ ω, -r u * A.indicator (Y (Real.toNNReal u)) ω ∂P) =
        -∫ u in s..(T : ℝ), r u * μA u := by
      rw [intervalIntegral.integral_congr (μ := volume) (g := fun u ↦ -(r u * μA u))
        (fun _ _ ↦ by simp only [neg_mul, integral_neg, integral_const_mul, μA]),
        intervalIntegral.integral_neg]
    rw [show μA s = ∫ ω in A, Y s_nn ω ∂P from integral_indicator hA_m,
      hset, hlhs, hfub, hrhs, sub_eq_add_neg]
  simpa only [μA, Real.toNNReal_coe, integral_indicator hA_m] using
    bondPrice_inv_mul_eq_of_integral_eq (NNReal.coe_le_coe.mpr ht) hr hμA_cont hμA_ode

/-- Discounted conditional-expectation pricing representation in bond-numeraire form: if $(Y, M)$
solves the backward martingale equation on $[0, T]$ with continuous short rate $r$ and linear
driver $g_{\mathrm{lin}}(t, \omega, y) = -r(t)\,y$, $Y$ has $P$-a.e. continuous paths on $[0, T]$,
and $|Y_s| \le D \in L^1(P)$ on $[0, T]$, then for $t \le T$,
$Y_t = \beta(t)\,P[\beta(T)^{-1}\,\xi \mid \mathcal{F}_t]$ $P$-a.e., where
$\beta = \mathrm{bondPrice}\ r\ 1$. -/
theorem ae_eq_bondPrice_mul_condExp_of_isBSDEMartingaleSolution
    (hr : Continuous r) (hsol : IsBSDEMartingaleSolution ℱ P T ξ (linearRateBSDEDriver r) Y M)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ≥0 ↦ Y s ω) (Icc 0 T))
    (hD : Integrable D P) (hY_dom : ∀ s ≤ T, ∀ᵐ ω ∂P, |Y s ω| ≤ D ω) {t : ℝ≥0} (ht : t ≤ T) :
    Y t =ᵐ[P] fun ω ↦ TauCeti.Finance.bondPrice r 1 (t : ℝ) *
      P[fun ω' ↦ (TauCeti.Finance.bondPrice r 1 (T : ℝ))⁻¹ * ξ ω' | ℱ t] ω := by
  have hY_meas : ∀ s ≤ T, StronglyMeasurable (Y s) := fun s _ ↦
    (hsol.stronglyMeasurable s).mono (ℱ.le s)
  obtain ⟨hunif_dom, hY_joint⟩ := joint_integrableOn_of_continuousOn_dom hY_meas hY_cont hD hY_dom
  let β : ℝ → ℝ := TauCeti.Finance.bondPrice r 1
  have hcond_eq : (fun ω ↦ (β (t : ℝ))⁻¹ * Y t ω) =ᵐ[P] P[fun ω' ↦ (β (T : ℝ))⁻¹ * ξ ω' | ℱ t] :=
    ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t)
      (hsol.integrable_terminal.const_mul (β (T : ℝ))⁻¹)
      (fun _ _ _ ↦ ((hsol.integrable_eval ht).const_mul (β (t : ℝ))⁻¹).integrableOn)
      (fun _ hA _ ↦ by
        simp only [integral_const_mul]
        exact setIntegral_bondPrice_inv_eq hr hsol hY_meas hY_cont hD hunif_dom hY_joint ht hA)
      ((hsol.stronglyMeasurable t).const_mul (β (t : ℝ))⁻¹).aestronglyMeasurable
  filter_upwards [hcond_eq] with ω hω
  have hβ_ne : β (t : ℝ) ≠ 0 := (TauCeti.Finance.bondPrice_pos zero_lt_one r (t : ℝ)).ne'
  calc Y t ω = β (t : ℝ) * ((β (t : ℝ))⁻¹ * Y t ω) := by field_simp
    _ = β (t : ℝ) * P[fun ω' ↦ (β (T : ℝ))⁻¹ * ξ ω' | ℱ t] ω := by rw [hω]

/-- Discounted conditional-expectation pricing representation in exponential discount-factor form:
under the hypotheses of `ae_eq_bondPrice_mul_condExp_of_isBSDEMartingaleSolution`, for every
$t \le T$, $Y_t = P[\mathrm{e}^{-\int_t^T r(u)\,\mathrm{d}u}\,\xi \mid \mathcal{F}_t]$ $P$-a.e. -/
theorem ae_eq_condExp_exp_neg_integral_of_isBSDEMartingaleSolution
    (hr : Continuous r) (hsol : IsBSDEMartingaleSolution ℱ P T ξ (linearRateBSDEDriver r) Y M)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ≥0 ↦ Y s ω) (Icc 0 T))
    (hD : Integrable D P) (hY_dom : ∀ s ≤ T, ∀ᵐ ω ∂P, |Y s ω| ≤ D ω) {t : ℝ≥0} (ht : t ≤ T) :
    Y t =ᵐ[P] P[fun ω ↦ Real.exp (-∫ u in (t : ℝ)..(T : ℝ), r u) * ξ ω | ℱ t] := by
  have hbond := ae_eq_bondPrice_mul_condExp_of_isBSDEMartingaleSolution
    hr hsol hY_cont hD hY_dom ht
  have hratio : TauCeti.Finance.bondPrice r 1 (t : ℝ) *
      (TauCeti.Finance.bondPrice r 1 (T : ℝ))⁻¹ = Real.exp (-∫ u in (t : ℝ)..(T : ℝ), r u) := by
    rw [← div_eq_mul_inv, TauCeti.Finance.bondPrice_div_bondPrice (hr.intervalIntegrable 0 (T : ℝ))
      (hr.intervalIntegrable (T : ℝ) (t : ℝ)) one_ne_zero, intervalIntegral.integral_symm]
  have hsmul := condExp_smul (TauCeti.Finance.bondPrice r 1 (t : ℝ))
    (fun ω' ↦ (TauCeti.Finance.bondPrice r 1 (T : ℝ))⁻¹ * ξ ω') (ℱ t) (μ := P)
  have hcongr : P[TauCeti.Finance.bondPrice r 1 (t : ℝ) •
      (fun ω' ↦ (TauCeti.Finance.bondPrice r 1 (T : ℝ))⁻¹ * ξ ω') | ℱ t] =ᵐ[P]
      P[fun ω ↦ Real.exp (-∫ u in (t : ℝ)..(T : ℝ), r u) * ξ ω | ℱ t] :=
    condExp_congr_ae (.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hratio])
  filter_upwards [hbond, hsmul, hcongr] with _ h₁ h₂ h₃
  simp only [Pi.smul_apply, smul_eq_mul] at h₂; rw [h₁, ← h₂, h₃]
end LinearPricing

section StabilityAndComparison
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] {T : ℝ≥0} {ξ₁ ξ₂ : Ω → ℝ} {g g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ}
  {Y₁ M₁ Y₂ M₂ : ℝ≥0 → Ω → ℝ} {L : ℝ}

/-- Quantitative $L^1(P)$ Grönwall stability for filtered backward martingale equations: if
$(Y_1, M_1)$ and $(Y_2, M_2)$ solve the backward martingale equations on $[0, T]$ for
$(\xi_1, g_1)$ and $(\xi_2, g_2)$ on a finite measure space, $g_2$ is $L$-Lipschitz in $y$
($L \ge 0$), $s \mapsto \int_\Omega |Y_{1, s} - Y_{2, s}|\,\mathrm{d}P$ is continuous on $[0, T]$,
and both $Y_1 - Y_2$ and $g_1(\cdot, Y_1) - g_2(\cdot, Y_1)$ are jointly integrable on
$[0, T] \times \Omega$, then for $t \le T$, $\int_\Omega |Y_{1, t} - Y_{2, t}|\,\mathrm{d}P \le
\mathrm{e}^{L(T - t)}(\int_\Omega |\xi_1 - \xi_2|\,\mathrm{d}P + \Delta_g(t))$. -/
theorem integral_abs_sub_le_of_isBSDEMartingaleSolution
    (h₁ : IsBSDEMartingaleSolution ℱ P T ξ₁ g₁ Y₁ M₁)
    (h₂ : IsBSDEMartingaleSolution ℱ P T ξ₂ g₂ Y₂ M₂) (hL : 0 ≤ L)
    (hLip : ∀ s ≤ T, ∀ ω y₁ y₂, |g₂ s ω y₁ - g₂ s ω y₂| ≤ L * |y₁ - y₂|)
    (hcont : ContinuousOn (fun s : ℝ ↦ ∫ ω, |Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω| ∂P)
      (Icc 0 (T : ℝ)))
    (hY_joint : IntegrableOn (fun p : ℝ × Ω ↦ Y₁ (Real.toNNReal p.1) p.2 -
      Y₂ (Real.toNNReal p.1) p.2) (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P))
    (hg_joint : IntegrableOn (fun p : ℝ × Ω ↦ g₁ (Real.toNNReal p.1) p.2
      (Y₁ (Real.toNNReal p.1) p.2) - g₂ (Real.toNNReal p.1) p.2 (Y₁ (Real.toNNReal p.1) p.2))
      (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P)) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, |Y₁ t ω - Y₂ t ω| ∂P) ≤ Real.exp (L * ((T : ℝ) - (t : ℝ))) *
      ((∫ ω, |ξ₁ ω - ξ₂ ω| ∂P) + bsdeDriverDiscrepancy P T g₁ g₂ Y₁ t) := by
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, |Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω| ∂P
  let c : ℝ := (∫ ω, |ξ₁ ω - ξ₂ ω| ∂P) + bsdeDriverDiscrepancy P T g₁ g₂ Y₁ t
  have ht_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
  have hφ_ineq : ∀ s ∈ Icc (t : ℝ) (T : ℝ), φ s ≤ c + L * ∫ u in s..(T : ℝ), φ u := fun s hs ↦ by
    have hs0 : 0 ≤ s := t.coe_nonneg.trans hs.1
    let s_nn : ℝ≥0 := Real.toNNReal s
    have hs_coe : (s_nn : ℝ) = s := Real.coe_toNNReal s hs0
    have hsT_nn : s_nn ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    obtain ⟨hFs_int, hY_cond⟩ := sub_ae_eq_condExp_and_integrable h₁ h₂ hsT_nn
    let F_s : Ω → ℝ := fun ω ↦ (ξ₁ ω - ξ₂ ω) +
      ((∫ u in (s_nn : ℝ)..(T : ℝ), g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)) -
        (∫ u in (s_nn : ℝ)..(T : ℝ), g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)))
    have hjensen : φ s ≤ ∫ ω, |F_s ω| ∂P := by
      have heq_norm : (fun ω ↦ |Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω|) =ᵐ[P]
          fun ω ↦ ‖P[F_s | ℱ s_nn] ω‖ := hY_cond.mono fun ω hω ↦ by
        simp only [Pi.sub_apply] at hω
        change |Y₁ s_nn ω - Y₂ s_nn ω| = ‖P[F_s | ℱ s_nn] ω‖; rw [hω, Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using
        (integral_congr_ae heq_norm).le.trans (integral_norm_condExp_le F_s)
    obtain ⟨hae_Y, hint_Y, hfub_Y⟩ := fubini_intervalIntegral_of_integrableOn (f := fun u ω ↦
      |Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω|) hY_joint.abs ⟨hs0, hs.2⟩
    obtain ⟨hae_g, _, _⟩ := fubini_intervalIntegral_of_integrableOn (f := fun u ω ↦
      |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) hg_joint.abs ⟨hs0, hs.2⟩
    obtain ⟨hae_gt, hint_gt, _⟩ := fubini_intervalIntegral_of_integrableOn (f := fun u ω ↦
      |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) hg_joint.abs ⟨t.coe_nonneg, ht_coe⟩
    have hFs_bound : ∀ᵐ ω ∂P, |F_s ω| ≤ |ξ₁ ω - ξ₂ ω| +
        (∫ u in (t : ℝ)..(T : ℝ), |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
          g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) +
        L * ∫ u in s..(T : ℝ), |Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω| := by
      filter_upwards [h₁.ae_intervalIntegrable hsT_nn, h₂.ae_intervalIntegrable hsT_nn,
        hae_Y, hae_g, hae_gt] with ω hi₁ hi₂ hiY hig higt
      dsimp only [F_s]; rw [hs_coe] at hi₁ hi₂ ⊢
      exact abs_bsde_diff_le hs.1 hs.2 ht_coe hLip hi₁ hi₂ hiY hig higt
    have hξ_int : Integrable (fun ω ↦ |ξ₁ ω - ξ₂ ω|) P :=
      (h₁.integrable_terminal.sub h₂.integrable_terminal).abs
    have hsum1 : Integrable (fun ω ↦ |ξ₁ ω - ξ₂ ω| + ∫ u in (t : ℝ)..(T : ℝ),
        |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
          g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) P := hξ_int.add hint_gt
    refine hjensen.trans ((integral_mono_ae hFs_int.abs
      (hsum1.add (hint_Y.const_mul L)) hFs_bound).trans_eq ?_)
    change ∫ ω, ((|ξ₁ ω - ξ₂ ω| + ∫ u in (t : ℝ)..(T : ℝ),
        |g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
          g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) +
      L * ∫ u in s..(T : ℝ), |Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω|) ∂P = _
    rw [integral_add hsum1 (hint_Y.const_mul L), integral_add hξ_int hint_gt,
      integral_const_mul, hfub_Y]; rfl
  simpa only [φ, Real.toNNReal_coe, mul_comm c, c] using
    backward_gronwall_le_mul_exp (hcont.mono (Icc_subset_Icc_left t.coe_nonneg))
      hL hφ_ineq (t : ℝ) ⟨le_rfl, ht_coe⟩

/-- Uniqueness of solutions and martingale increments for Lipschitz filtered backward martingale
equations: if $(Y_1, M_1)$ and $(Y_2, M_2)$ solve the backward martingale equation on $[0, T]$ with
$\xi_1 = \xi_2$ $P$-a.e. and common $y$-Lipschitz driver $g$, then $Y_{1, t} = Y_{2, t}$ and
$M_{1, T} - M_{1, t} = M_{2, T} - M_{2, t}$ $P$-a.e. for $t \le T$. -/
theorem ae_eq_of_isBSDEMartingaleSolution
    (h₁ : IsBSDEMartingaleSolution ℱ P T ξ₁ g Y₁ M₁)
    (h₂ : IsBSDEMartingaleSolution ℱ P T ξ₂ g Y₂ M₂) (hξ : ξ₁ =ᵐ[P] ξ₂) (hL : 0 ≤ L)
    (hLip : ∀ s ≤ T, ∀ ω y₁ y₂, |g s ω y₁ - g s ω y₂| ≤ L * |y₁ - y₂|)
    (hcont : ContinuousOn (fun s : ℝ ↦ ∫ ω, |Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω| ∂P)
      (Icc 0 (T : ℝ)))
    (hY_joint : IntegrableOn (fun p : ℝ × Ω ↦ Y₁ (Real.toNNReal p.1) p.2 -
      Y₂ (Real.toNNReal p.1) p.2) (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P)) {t : ℝ≥0} (ht : t ≤ T) :
    (Y₁ t =ᵐ[P] Y₂ t) ∧ ((M₁ T - M₁ t) =ᵐ[P] (M₂ T - M₂ t)) := by
  have hY_eq_all : ∀ r ≤ T, Y₁ r =ᵐ[P] Y₂ r := fun r hr ↦ by
    have hg0 : IntegrableOn (fun p : ℝ × Ω ↦ g (Real.toNNReal p.1) p.2
        (Y₁ (Real.toNNReal p.1) p.2) - g (Real.toNNReal p.1) p.2 (Y₁ (Real.toNNReal p.1) p.2))
        (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P) := by simp only [sub_self]; exact integrableOn_zero
    have hstab := integral_abs_sub_le_of_isBSDEMartingaleSolution
      h₁ h₂ hL hLip hcont hY_joint hg0 hr
    rw [show ∫ ω, |ξ₁ ω - ξ₂ ω| ∂P = 0 from
      integral_eq_zero_of_ae (hξ.mono fun _ hω ↦ by simp [hω]),
      bsdeDriverDiscrepancy_self, add_zero, mul_zero] at hstab
    exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
      ((h₁.integrable_eval hr).sub (h₂.integrable_eval hr)).abs).mp
      (le_antisymm hstab (integral_nonneg fun _ ↦ abs_nonneg _))).mono
      fun _ hω ↦ sub_eq_zero.mp (abs_eq_zero.mp hω)
  have hYt : Y₁ t =ᵐ[P] Y₂ t := hY_eq_all t ht
  have hint_drv_eq : (fun ω ↦ ∫ s in (t : ℝ)..(T : ℝ),
        g (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω)) =ᵐ[P]
      (fun ω ↦ ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y₂ (Real.toNNReal s) ω)) := by
    have ht_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
    obtain ⟨hae_Y, hint_Y, hfub_Y⟩ := fubini_intervalIntegral_of_integrableOn (f := fun u ω ↦
      |Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω|) hY_joint.abs ⟨t.coe_nonneg, ht_coe⟩
    have hint0 : ∫ ω, (∫ s in (t : ℝ)..(T : ℝ),
        |Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω|) ∂P = 0 := by
      rw [hfub_Y, intervalIntegral.integral_congr fun u hu ↦ integral_eq_zero_of_ae
        ((hY_eq_all _ (Real.toNNReal_le_iff_le_coe.mpr ((uIcc_of_le ht_coe ▸ hu).2))).mono
          fun _ hω ↦ by simp [hω]), intervalIntegral.integral_zero]
    have hae_int_Y0 := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ ↦ intervalIntegral.integral_nonneg ht_coe fun _ _ ↦ abs_nonneg _)
      hint_Y).mp hint0
    filter_upwards [h₁.ae_intervalIntegrable ht, h₂.ae_intervalIntegrable ht, hae_Y, hae_int_Y0]
      with ω hi₁ hi₂ hiY hY0
    refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
    have hig0 : IntervalIntegrable (fun u : ℝ ↦ |g (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) -
        g (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)|) volume (t : ℝ) (T : ℝ) := by
      simp only [sub_self, abs_zero]; exact IntervalIntegrable.zero
    have hbd := abs_bsde_diff_le (ξ₁ := (0 : Ω → ℝ)) (ξ₂ := 0) le_rfl ht_coe ht_coe
      hLip hi₁ hi₂ hiY hig0 hig0
    simp only [Pi.zero_apply, sub_self, zero_add, abs_zero, intervalIntegral.integral_zero] at hbd
    rw [hY0, Pi.zero_apply, mul_zero] at hbd; exact hbd
  refine ⟨hYt, ?_⟩
  filter_upwards [h₁.ae_eq ht, h₂.ae_eq ht, hYt, hξ, hint_drv_eq] with ω e1 e2 ey eξ eg
  simp only [Pi.sub_apply]
  have eg' : (∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y₁ (Real.toNNReal s) ω)) =
      ∫ s in (t : ℝ)..(T : ℝ), g (Real.toNNReal s) ω (Y₂ (Real.toNNReal s) ω) := eg
  linarith

/-- Almost-sure monotone comparison principle for filtered backward martingale equations: if
$(Y_1, M_1)$ and $(Y_2, M_2)$ solve the backward martingale equations on $[0, T]$ for
$(\xi_1, g_1)$ and $(\xi_2, g_2)$ on a finite measure space with $\xi_1 \le \xi_2$ $P$-a.e.,
$g_1(s, \omega, Y_{1, s}(\omega)) \le g_2(s, \omega, Y_{1, s}(\omega))$ for
$(\mathrm{Leb}_{[0, T]} \otimes P)$-almost every $(s, \omega)$,
$y \mapsto g_2(s, \omega, y)$ nondecreasing and $L$-Lipschitz ($L \ge 0$), and $(Y_{1, s} -
Y_{2, s})^+$ has continuous $L^1(P)$-expectation on $[0, T]$ and is jointly integrable on
$[0, T] \times \Omega$, then $Y_{1, t} \le Y_{2, t}$ $P$-a.e. for $t \le T$. -/
theorem ae_le_of_isBSDEMartingaleSolution
    (h₁ : IsBSDEMartingaleSolution ℱ P T ξ₁ g₁ Y₁ M₁)
    (h₂ : IsBSDEMartingaleSolution ℱ P T ξ₂ g₂ Y₂ M₂) (hξ_le : ξ₁ ≤ᵐ[P] ξ₂)
    (hg_le : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))).prod P,
      g₁ (Real.toNNReal p.1) p.2 (Y₁ (Real.toNNReal p.1) p.2) ≤
        g₂ (Real.toNNReal p.1) p.2 (Y₁ (Real.toNNReal p.1) p.2))
    (hg₂_mono : ∀ s ≤ T, ∀ ω, Monotone (g₂ s ω)) (hL : 0 ≤ L)
    (hLip : ∀ s ≤ T, ∀ ω y₁ y₂, |g₂ s ω y₁ - g₂ s ω y₂| ≤ L * |y₁ - y₂|)
    (hcont : ContinuousOn
      (fun s : ℝ ↦ ∫ ω, max (Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω) 0 ∂P) (Icc 0 (T : ℝ)))
    (hpos_joint : IntegrableOn (fun p : ℝ × Ω ↦ max (Y₁ (Real.toNNReal p.1) p.2 -
      Y₂ (Real.toNNReal p.1) p.2) 0) (Icc 0 (T : ℝ) ×ˢ univ) (volume.prod P))
    {t : ℝ≥0} (ht : t ≤ T) : Y₁ t ≤ᵐ[P] Y₂ t := by
  have hg_ae : ∀ᵐ ω ∂P, ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) (T : ℝ)),
      g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) ≤
        g₂ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := P)
      (ν := volume.restrict (Icc (0 : ℝ) (T : ℝ)))).quasiMeasurePreserving.tendsto_ae.eventually
      hg_le)
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, max (Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω) 0 ∂P
  have ht_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
  have hφ_ineq : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), φ s ≤ 0 + L * ∫ u in s..(T : ℝ), φ u := fun s hs ↦ by
    let s_nn : ℝ≥0 := Real.toNNReal s
    have hs_coe : (s_nn : ℝ) = s := Real.coe_toNNReal s hs.1
    have hsT_nn : s_nn ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    obtain ⟨hFs_int, hY_cond⟩ := sub_ae_eq_condExp_and_integrable h₁ h₂ hsT_nn
    let F_s : Ω → ℝ := fun ω ↦ (ξ₁ ω - ξ₂ ω) +
      ((∫ u in (s_nn : ℝ)..(T : ℝ), g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)) -
        (∫ u in (s_nn : ℝ)..(T : ℝ), g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)))
    have hjensen : φ s ≤ ∫ ω, max (F_s ω) 0 ∂P :=
      integral_posPart_le_of_ae_eq_condExp (ℱ.le s_nn)
        ((h₁.stronglyMeasurable s_nn).sub (h₂.stronglyMeasurable s_nn)) hFs_int hY_cond
    obtain ⟨hae_pos, hint_pos, hfub_pos⟩ := fubini_intervalIntegral_of_integrableOn (f := fun u ω ↦
      max (Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω) 0) hpos_joint ⟨hs.1, hs.2⟩
    have hFs_pos_bound : ∀ᵐ ω ∂P, max (F_s ω) 0 ≤
        L * ∫ u in s..(T : ℝ), max (Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω) 0 := by
      filter_upwards [hξ_le, hg_ae, h₁.ae_intervalIntegrable hsT_nn,
        h₂.ae_intervalIntegrable hsT_nn, hae_pos] with ω hξω hgω hi₁ hi₂ hipos
      rw [hs_coe] at hi₁ hi₂
      refine max_le ?_ (mul_nonneg hL (intervalIntegral.integral_nonneg (μ := volume) hs.2
        fun (u : ℝ) _ ↦ le_max_right (Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω) 0))
      have hdrv_le : (∫ u in (s_nn : ℝ)..(T : ℝ), g₁ (Real.toNNReal u) ω (Y₁ (Real.toNNReal u) ω)) -
            (∫ u in (s_nn : ℝ)..(T : ℝ), g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω)) ≤
          L * ∫ u in s..(T : ℝ), max (Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω) 0 := by
        rw [hs_coe, ← intervalIntegral.integral_sub hi₁ hi₂, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict hs.2 (hi₁.sub hi₂) (hipos.const_mul L) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hgω,
          ae_restrict_mem measurableSet_Icc] with u hgu hu
        have huT : Real.toNNReal u ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
        have hstep1 :=
          sub_le_sub_right hgu (g₂ (Real.toNNReal u) ω (Y₂ (Real.toNNReal u) ω))
        rcases le_total (Y₁ (Real.toNNReal u) ω) (Y₂ (Real.toNNReal u) ω) with hle | hge
        · linarith [hg₂_mono _ huT ω hle,
            mul_nonneg hL (le_max_right (Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω) 0)]
        · have hmax_eq : max (Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω) 0 =
              |Y₁ (Real.toNNReal u) ω - Y₂ (Real.toNNReal u) ω| := by
            rw [max_eq_left (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hge)]
          exact hstep1.trans (hmax_eq.symm ▸ (le_abs_self _).trans
            (hLip _ huT ω (Y₁ (Real.toNNReal u) ω) (Y₂ (Real.toNNReal u) ω)))
      dsimp only [F_s]; linarith
    refine hjensen.trans ((integral_mono_ae hFs_int.pos_part
      (hint_pos.const_mul L) hFs_pos_bound).trans_eq ?_)
    rw [zero_add, integral_const_mul, hfub_pos]
  have hgr : ∫ ω, max (Y₁ t ω - Y₂ t ω) 0 ∂P ≤ 0 := by
    simpa only [φ, Real.toNNReal_coe, zero_mul] using
      backward_gronwall_le_mul_exp hcont hL hφ_ineq (t : ℝ) ⟨t.coe_nonneg, ht_coe⟩
  have hae0 : (fun ω ↦ max (Y₁ t ω - Y₂ t ω) 0) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ le_max_right _ _)
      ((h₁.integrable_eval ht).sub (h₂.integrable_eval ht)).pos_part).mp
      (le_antisymm hgr (integral_nonneg fun _ ↦ le_max_right _ _))
  filter_upwards [hae0] with ω hω
  linarith [le_max_left (Y₁ t ω - Y₂ t ω) 0, show max (Y₁ t ω - Y₂ t ω) 0 = 0 from hω]
end StabilityAndComparison

end ProbabilityTheory
