module

public import PaperLib.Probability.ReversibleDiffusion.Basic
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Probability.Diffusion.GaussianMollification
import PaperLib.Probability.Diffusion.MalaDiscrepancy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Gibbs Measure Invariance for Overdamped Langevin Diffusions under Linear Coercivity

This module establishes exponential integrability, polynomial moment bounds, and continuous-time
invariance of the normalized Boltzmann--Gibbs measure
`lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))` under the overdamped Langevin flow
$$\mathrm{d}X_t = -\nabla U(X_t)\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}W_t$$
for differentiable potentials $U : \mathbb{R}^d \to \mathbb{R}$ whose gradient $g = \nabla U$ is
globally $L$-Lipschitz and satisfies the outward linear coercivity condition
$c \|x - x^*\| \le \langle g(x), x - x^* \rangle$ outside a closed ball of radius $M \ge 0$
around $x^* \in \mathbb{R}^d$ ($c > 0$), entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProbabilityTheory.exists_linear_lower_bound_of_coercive_gradient`: radial mean-value
  integration showing $U(x) \ge c \|x - x^*\| - C_0$ globally on $\mathbb{R}^d$.
* `PaperLib.ProbabilityTheory.integrable_exp_mul_norm_gibbsMeasure_of_linear_coercive`:
  integrability of $x \mapsto \exp(\alpha \|x - x^*\|) \exp(-U(x))$ with respect to Lebesgue
  measure for every $\alpha < c$.
* `PaperLib.ProbabilityTheory.integrable_norm_pow_exp_neg_of_linear_coercive`: finite polynomial
  moments $\int \|x\|^k \exp(-U(x))\,\mathrm{d}x < \infty$ for every $k \in \mathbb{N}$.
* `PaperLib.ProbabilityTheory.invariant_langevinFlow_gibbsMeasure_of_linear_coercive`: invariance
  of `lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))` under the continuous-time pathwise
  overdamped Langevin flow at every $t \ge 0$, proved via MALA/ULA discrepancy for
  $C^2$-directional mollifications, Gaussian mollification approximation, and diffusive space-time
  rescaling.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace RealInnerProductSpace ProbabilityTheory

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Linear lower bound and exponential/polynomial moments -/

section Moments

private lemma continuous_of_forall_hasGradientAt {d : ℕ} {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    (hgrad : ∀ x, HasGradientAt U (g x) x) : Continuous U :=
  continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt

private lemma continuous_exp_neg_of_hasGradientAt {d : ℕ} {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    (hgrad : ∀ x, HasGradientAt U (g x) x) : Continuous (fun x ↦ Real.exp (-U x)) :=
  Real.continuous_exp.comp (continuous_of_forall_hasGradientAt hgrad).neg

private lemma integrable_of_abs_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ g x) :
    Integrable f μ :=
  hg.mono' hf (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))

private lemma integrable_of_nonneg_lintegral {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] {μ : Measure E} {f : E → ℝ} (hc : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    (hlt : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤) : Integrable f μ :=
  ⟨hc.aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr (by simpa [Real.eNorm_eq_ofReal (hnn _)] using hlt)⟩

/-- **Linear lower bound from outward gradient coercivity**: if $U : \mathbb{R}^d \to \mathbb{R}$
has gradient $g$ satisfying $c \|x - x^*\| \le \langle g(x), x - x^* \rangle$ for all
$\|x - x^*\| \ge M$ ($c > 0$, $M \ge 0$), then there exists $C_0 \in \mathbb{R}$ such that
$c \|x - x^*\| - C_0 \le U(x)$ for every $x \in \mathbb{R}^d$. -/
theorem exists_linear_lower_bound_of_coercive_gradient {d : ℕ}
    {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    (hgrad : ∀ x, HasGradientAt U (g x) x)
    (xStar : Euc(d)) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫) :
    ∃ C₀ : ℝ, ∀ x : Euc(d), c * ‖x - xStar‖ - C₀ ≤ U x := by
  have hUc : Continuous U := continuous_of_forall_hasGradientAt hgrad
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_closedBall xStar M).exists_isMinOn
    ⟨xStar, Metric.mem_closedBall_self hM⟩ hUc.continuousOn
  refine ⟨c * M - U x₀, fun x ↦ ?_⟩
  by_cases hle : ‖x - xStar‖ ≤ M
  · have hmem : x ∈ Metric.closedBall xStar M := by simpa [Metric.mem_closedBall, dist_eq_norm]
    have hmin : U x₀ ≤ U x := hx₀_min hmem
    nlinarith
  · push Not at hle
    set r : ℝ := ‖x - xStar‖
    have hr_pos : 0 < r := hM.trans_lt hle
    let u : Euc(d) := r⁻¹ • (x - xStar)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_mul_cancel₀ hr_pos.ne'
    let φ : ℝ → ℝ := fun t ↦ U (xStar + t • u)
    have hφ_cont : Continuous φ :=
      hUc.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (⟪g (xStar + t • u), u⟫) t := fun t ↦
      ((hgrad (xStar + t • u)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const u).const_add xStar)).congr_deriv (by simp)
    obtain ⟨t, ht_mem, ht_slope⟩ := exists_hasDerivAt_eq_slope φ
      (fun t ↦ ⟪g (xStar + t • u), u⟫) hle hφ_cont.continuousOn (fun t _ ↦ hφ_deriv t)
    have ht_pos : 0 < t := hM.trans_lt ht_mem.1
    let y : Euc(d) := xStar + t • u
    have hy_sub : y - xStar = t • u := by simp [y]
    have hy_norm : ‖y - xStar‖ = t := by
      rw [hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
    have hdy := hdrift y (hy_norm.symm ▸ ht_mem.1.le)
    rw [hy_norm, hy_sub, real_inner_smul_right] at hdy
    have hge_c : c ≤ ⟪g y, u⟫ := le_of_mul_le_mul_left (by linarith) ht_pos
    have hslope_ge : c ≤ (φ r - φ M) / (r - M) := hge_c.trans_eq ht_slope
    have hdiff_ge : c * (r - M) ≤ φ r - φ M :=
      (le_div_iff₀ (sub_pos.mpr hle)).mp hslope_ge
    have hφr : φ r = U x := by
      dsimp [φ, u]
      rw [smul_inv_smul₀ hr_pos.ne', add_sub_cancel]
    have hxM_mem : xStar + M • u ∈ Metric.closedBall xStar M := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hM, hu_norm, mul_one]
    have hφM : U x₀ ≤ φ M := hx₀_min hxM_mem
    linarith

private lemma exp_neg_mul_le_one_add_rpow {d : ℕ} {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-β * r) ≤ (min 1 (β / ((d + 1 : ℕ) : ℝ)))⁻¹ ^ (d + 1) *
      (1 + r) ^ (-((d + 1 : ℕ) : ℝ)) := by
  set m : ℕ := d + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  set δ : ℝ := min 1 (β / (m : ℝ))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hβ hm_pos)
  have h1 : δ * (1 + r) ≤ 1 + (β / (m : ℝ)) * r := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ β / (m : ℝ) := min_le_right _ _
    nlinarith
  have h2 : δ * (1 + r) ≤ Real.exp ((β / (m : ℝ)) * r) :=
    h1.trans (by linarith [Real.add_one_le_exp ((β / (m : ℝ)) * r)])
  have h3 : (δ * (1 + r)) ^ m ≤ Real.exp (β * r) := by
    have hpow := pow_le_pow_left₀ (by positivity) h2 m
    rw [← Real.exp_natCast_mul] at hpow
    have harg : (m : ℝ) * ((β / (m : ℝ)) * r) = β * r := by field_simp [hm_pos.ne']
    rwa [harg] at hpow
  rw [mul_pow] at h3
  have h1r_pos : 0 < 1 + r := by linarith
  have h4 : (1 + r) ^ m * Real.exp (-β * r) ≤ δ⁻¹ ^ m := by
    rw [neg_mul, Real.exp_neg, inv_pow]
    have hdiv := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ δ ^ m * Real.exp (β * r))
    have hlhs : δ ^ m * (1 + r) ^ m / (δ ^ m * Real.exp (β * r)) =
        (1 + r) ^ m * (Real.exp (β * r))⁻¹ := by
      field_simp [(pow_pos hδ_pos m).ne', (Real.exp_pos _).ne']
    have hrhs : Real.exp (β * r) / (δ ^ m * Real.exp (β * r)) = (δ ^ m)⁻¹ := by
      field_simp [(pow_pos hδ_pos m).ne', (Real.exp_pos _).ne']
    linarith [hdiv, hlhs, hrhs]
  rw [Real.rpow_neg h1r_pos.le, Real.rpow_natCast]
  calc Real.exp (-β * r)
      = ((1 + r) ^ m * Real.exp (-β * r)) * ((1 + r) ^ m)⁻¹ := by
        field_simp [(pow_pos h1r_pos m).ne']
    _ ≤ δ⁻¹ ^ m * ((1 + r) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right h4 (by positivity)

private lemma integrable_exp_neg_mul_norm_sub {d : ℕ} (xStar : Euc(d)) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : Euc(d) ↦ Real.exp (-β * ‖x - xStar‖)) volume := by
  have hint0 : Integrable (fun y : Euc(d) ↦ (1 + ‖y‖) ^ (-(((d + 1 : ℕ) : ℝ)))) volume := by
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    norm_cast
    omega
  let C : ℝ := Real.exp (β * ‖xStar‖) * (min 1 (β / ((d + 1 : ℕ) : ℝ)))⁻¹ ^ (d + 1)
  refine integrable_of_abs_le (hint0.const_mul C) (by fun_prop) fun x ↦ ?_
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have htri : ‖x‖ ≤ ‖x - xStar‖ + ‖xStar‖ := by
    have := norm_add_le (x - xStar) xStar
    rwa [sub_add_cancel] at this
  have hexp : Real.exp (-β * ‖x - xStar‖) ≤ Real.exp (β * ‖xStar‖) * Real.exp (-β * ‖x‖) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact hexp.trans ((mul_le_mul_of_nonneg_left (exp_neg_mul_le_one_add_rpow hβ (norm_nonneg x))
    (Real.exp_nonneg _)).trans_eq (by dsimp [C]; ring))

private lemma integrable_exp_mul_norm_of_linear_lower_bound {d : ℕ} {U : Euc(d) → ℝ}
    (hUc : Continuous U) (xStar : Euc(d)) {c C₀ α : ℝ} (hα : α < c)
    (hlb : ∀ x : Euc(d), c * ‖x - xStar‖ - C₀ ≤ U x) :
    Integrable (fun x ↦ Real.exp (α * ‖x - xStar‖) * Real.exp (-U x)) volume := by
  have hβ : 0 < c - α := sub_pos.mpr hα
  refine integrable_of_abs_le
    ((integrable_exp_neg_mul_norm_sub xStar hβ).const_mul (Real.exp C₀))
    (by fun_prop) fun x ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)), ← Real.exp_add,
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlb x])

/-- **Exponential moment integrability under linear coercivity**: if $g = \nabla U$ satisfies
outward linear coercivity with constant $c > 0$, then
$x \mapsto \exp(\alpha \|x - x^*\|) \exp(-U(x))$ is Lebesgue integrable on $\mathbb{R}^d$ for
every $\alpha < c$. -/
theorem integrable_exp_mul_norm_gibbsMeasure_of_linear_coercive {d : ℕ}
    {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    (hgrad : ∀ x, HasGradientAt U (g x) x)
    (xStar : Euc(d)) {c M α : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hα : α < c)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫) :
    Integrable (fun x ↦ Real.exp (α * ‖x - xStar‖) * Real.exp (-U x)) volume := by
  obtain ⟨C₀, hlb⟩ := exists_linear_lower_bound_of_coercive_gradient hgrad xStar hc hM hdrift
  exact integrable_exp_mul_norm_of_linear_lower_bound (continuous_of_forall_hasGradientAt hgrad)
    xStar hα hlb

private lemma integrable_norm_pow_exp_neg_of_linear_lower_bound {d : ℕ} {U : Euc(d) → ℝ}
    (hUc : Continuous U) (xStar : Euc(d)) {c C₀ : ℝ} (hc : 0 < c)
    (hlb : ∀ x : Euc(d), c * ‖x - xStar‖ - C₀ ≤ U x) (k : ℕ) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ k * Real.exp (-U x)) volume := by
  have hint_exp := integrable_exp_mul_norm_of_linear_lower_bound hUc xStar
    (α := c / 2) (by linarith) hlb
  set m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  set η : ℝ := c / (2 * (m : ℝ))
  have hη_pos : 0 < η := by positivity
  let C : ℝ := (max (1 + ‖xStar‖) η⁻¹) ^ k
  refine integrable_of_abs_le (hint_exp.const_mul C) (by fun_prop) fun x ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_nonneg _)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have htri : ‖x‖ ≤ ‖xStar‖ + ‖x - xStar‖ := by
    have := norm_add_le xStar (x - xStar)
    rwa [add_sub_cancel] at this
  have hlin : ‖x‖ ≤ max (1 + ‖xStar‖) η⁻¹ * (1 + η * ‖x - xStar‖) := by
    have h1 : 1 + ‖xStar‖ ≤ max (1 + ‖xStar‖) η⁻¹ := le_max_left _ _
    have h2 : η⁻¹ ≤ max (1 + ‖xStar‖) η⁻¹ := le_max_right _ _
    have h3 : ‖x - xStar‖ ≤ max (1 + ‖xStar‖) η⁻¹ * (η * ‖x - xStar‖) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη_pos.le (norm_nonneg (x - xStar)))
      rwa [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul] at this
    nlinarith [norm_nonneg xStar]
  have hpow : ‖x‖ ^ k ≤ C * (1 + η * ‖x - xStar‖) ^ k := by
    dsimp [C]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) hlin k
  have hexp1 : 1 + η * ‖x - xStar‖ ≤ Real.exp (η * ‖x - xStar‖) := by
    linarith [Real.add_one_le_exp (η * ‖x - xStar‖)]
  have hexp_k : (1 + η * ‖x - xStar‖) ^ k ≤ Real.exp ((c / 2) * ‖x - xStar‖) := by
    have hpk := pow_le_pow_left₀ (by positivity) hexp1 k
    rw [← Real.exp_natCast_mul] at hpk
    refine hpk.trans (Real.exp_le_exp.mpr ?_)
    have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ k
    have hle : (k : ℝ) * η ≤ c / 2 := by
      calc (k : ℝ) * η ≤ (m : ℝ) * η := mul_le_mul_of_nonneg_right hkm hη_pos.le
        _ = c / 2 := by dsimp [η]; field_simp [hm_pos.ne']
    exact (mul_assoc (k : ℝ) η ‖x - xStar‖).symm ▸
      mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  exact hpow.trans (mul_le_mul_of_nonneg_left hexp_k (by dsimp [C]; positivity))

/-- **Polynomial moment integrability under linear coercivity**: for every $k \in \mathbb{N}$,
$x \mapsto \|x\|^k \exp(-U(x))$ is Lebesgue integrable on $\mathbb{R}^d$. -/
theorem integrable_norm_pow_exp_neg_of_linear_coercive {d : ℕ}
    {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    (hgrad : ∀ x, HasGradientAt U (g x) x)
    (xStar : Euc(d)) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫) (k : ℕ) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ k * Real.exp (-U x)) volume := by
  obtain ⟨C₀, hlb⟩ := exists_linear_lower_bound_of_coercive_gradient hgrad xStar hc hM hdrift
  exact integrable_norm_pow_exp_neg_of_linear_lower_bound
    (continuous_of_forall_hasGradientAt hgrad) xStar hc hlb k

private lemma integral_lebesgueDensityMeasure_exp_neg {d : ℕ} {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hInt : Integrable (fun y ↦ Real.exp (-U y)) volume)
    (f : Euc(d) → ℝ) :
    (∫ x, f x ∂lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) =
      (∫ y, Real.exp (-U y) ∂volume)⁻¹ * ∫ x, Real.exp (-U x) * f x ∂volume := by
  have hUc0 : Continuous U := continuous_of_forall_hasGradientAt hgrad
  have hUc := continuous_exp_neg_of_hasGradientAt hgrad
  have hpos : 0 < ∫ y, Real.exp (-U y) ∂volume :=
    integral_pos_of_continuous_pos hUc (fun _ ↦ Real.exp_pos _) hInt
  have hmeas : Measurable (fun x : Euc(d) ↦
      ENNReal.ofReal ((∫ y, Real.exp (-U y) ∂volume)⁻¹ * Real.exp (-U x))) := by fun_prop
  rw [lebesgueDensityMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hpos.le) (Real.exp_nonneg _)),
    smul_eq_mul, mul_assoc]

private lemma integrable_norm_pow_lebesgueDensityMeasure {d : ℕ} {U : Euc(d) → ℝ}
    {g : Euc(d) → Euc(d)} (hgrad : ∀ x, HasGradientAt U (g x) x)
    (hInt0 : Integrable (fun y ↦ Real.exp (-U y)) volume)
    (k : ℕ) (hIntk : Integrable (fun x : Euc(d) ↦ ‖x‖ ^ k * Real.exp (-U x)) volume) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ k) (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) := by
  have hUc0 : Continuous U := continuous_of_forall_hasGradientAt hgrad
  have hUc := continuous_exp_neg_of_hasGradientAt hgrad
  have hpos : 0 < ∫ y, Real.exp (-U y) ∂volume :=
    integral_pos_of_continuous_pos hUc (fun _ ↦ Real.exp_pos _) hInt0
  have hmeas : Measurable (fun x : Euc(d) ↦
      ENNReal.ofReal ((∫ y, Real.exp (-U y) ∂volume)⁻¹ * Real.exp (-U x))) := by fun_prop
  refine integrable_of_nonneg_lintegral (by fun_prop) (fun x ↦ pow_nonneg (norm_nonneg x) k) ?_
  rw [lebesgueDensityMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hmeas (by fun_prop)]
  have hrew : ((fun x : Euc(d) ↦ ENNReal.ofReal ((∫ y, Real.exp (-U y))⁻¹ * Real.exp (-U x))) *
      fun x : Euc(d) ↦ ENNReal.ofReal (‖x‖ ^ k)) =
      fun x ↦ ENNReal.ofReal ((∫ y, Real.exp (-U y))⁻¹ * (‖x‖ ^ k * Real.exp (-U x))) := by
    ext x
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hpos.le) (Real.exp_nonneg _))]
    ring_nf
  rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (hIntk.const_mul _)
    (Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le)
      (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_nonneg _)))]
  exact ENNReal.ofReal_lt_top

private lemma map_smul_lebesgueDensityMeasure_exp_neg {d : ℕ} {U : Euc(d) → ℝ}
    (hUc : Continuous U) (hInt : Integrable (fun y ↦ Real.exp (-U y)) volume)
    {s : ℝ} (hs : 0 < s) :
    (lebesgueDensityMeasure (fun z : Euc(d) ↦ Real.exp (-U (s • z)))).map (fun z ↦ s • z) =
      lebesgueDensityMeasure (fun y ↦ Real.exp (-U y)) := by
  let L : Euc(d) ≃L[ℝ] Euc(d) :=
    (LinearEquiv.smulOfUnit (Units.mk0 s hs.ne')).toContinuousLinearEquiv
  have hL_apply : ∀ z : Euc(d), L z = s • z := fun _ ↦ rfl
  have hL_symm : ∀ y : Euc(d), L.symm y = s⁻¹ • y := fun _ ↦ rfl
  have hdet : LinearMap.det (L : Euc(d) →ₗ[ℝ] Euc(d)) = s ^ d := by
    have hlin : (L : Euc(d) →ₗ[ℝ] Euc(d)) = s • LinearMap.id := by ext z i; rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hZ_scale : (∫ z : Euc(d), Real.exp (-U (s • z)) ∂volume) =
      (s ^ d)⁻¹ * ∫ y : Euc(d), Real.exp (-U y) ∂volume := by
    simpa [finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc(d))))
        (fun y ↦ Real.exp (-U y)) s (hR := hs.le)
  have hZ_pos : 0 < ∫ y : Euc(d), Real.exp (-U y) ∂volume :=
    integral_pos_of_continuous_pos (Real.continuous_exp.comp hUc.neg) (fun _ ↦ Real.exp_pos _) hInt
  have hs_pow_pos : 0 < s ^ d := pow_pos hs d
  rw [lebesgueDensityMeasure_def, lebesgueDensityMeasure_def]
  have hmap := Measure.map_affine_withDensity (volume : Measure (Euc(d))) L 0
    (fun z ↦ ENNReal.ofReal ((∫ w, Real.exp (-U (s • w)))⁻¹ * Real.exp (-U (s • z))))
  simp only [zero_add, sub_zero] at hmap
  change ((volume : Measure (Euc(d))).withDensity _).map (fun x ↦ L x) = _
  rw [hmap]
  congr 1
  ext y
  rw [hdet, hL_symm, smul_inv_smul₀ hs.ne', hZ_scale,
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (inv_pos.mpr hs_pow_pos)]
  congr 1
  field_simp [hs_pow_pos.ne', hZ_pos.ne']

end Moments

/-! ### 2. Unit-time Gibbs stationarity for smooth potentials with finite third moment -/

section SmoothStationarity

private lemma norm_lipschitz_le {d : ℕ} {g : Euc(d) → Euc(d)} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x : Euc(d)) : ‖g x‖ ≤ ‖g 0‖ + (K : ℝ) * ‖x‖ := by
  have := norm_add_le (g 0) (g x - g 0)
  rw [add_sub_cancel] at this
  linarith [show ‖g x - g 0‖ ≤ (K : ℝ) * ‖x‖ by simpa [dist_eq_norm] using hg.dist_le_mul x 0]

private lemma norm_lip_sq_le {d : ℕ} {g : Euc(d) → Euc(d)} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x : Euc(d)) : ‖g x‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ‖x‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_lipschitz_le hg x) 2
  nlinarith [sq_nonneg (‖g 0‖ - (K : ℝ) * ‖x‖)]

private lemma norm_add_sq_le_lgi {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma poly_cube_dom {r : ℝ} (hr : 0 ≤ r) :
    r ≤ 1 + r ^ 3 ∧ r ^ 2 ≤ 1 + r ^ 3 ∧ (1 + r) ^ 3 ≤ 4 * (1 + r ^ 3) := by
  have := mul_nonneg (sq_nonneg (r - 1)) (by linarith : 0 ≤ r + 1)
  exact ⟨by nlinarith [sq_nonneg r], by nlinarith, by nlinarith [sq_nonneg r]⟩

private lemma potential_taylor_sub_le {d : ℕ} {U : Euc(d) → ℝ} {gradU : Euc(d) → Euc(d)}
    {K : ℝ≥0} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    (x v : Euc(d)) : |U (x + v) - U x - ⟪gradU x, v⟫| ≤ ((K : ℝ) / 2) * ‖v‖ ^ 2 := by
  let φ (t : ℝ) : ℝ := ⟪gradU (x + t • v), v⟫
  have hφc : Continuous φ := (hlip.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hd t : HasDerivAt (fun s ↦ U (x + s • v)) (φ t) t := ((hgrad (x + t • v)).hasFDerivAt
    |>.comp_hasDerivAt t (((hasDerivAt_id t).smul_const v).const_add x)).congr_deriv (by simp [φ])
  rw [show U (x + v) - U x - ⟪gradU x, v⟫ = ∫ s in (0 : ℝ)..1, (φ s - ⟪gradU x, v⟫) by
    rw [intervalIntegral.integral_sub (hφc.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hφc.intervalIntegrable 0 1)]
    simp]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one ((hφc.sub continuous_const).abs
      |>.intervalIntegrable 0 1) ((by fun_prop : Continuous fun s : ℝ ↦ s * ((K : ℝ) *
        ‖v‖ ^ 2)).intervalIntegrable 0 1) fun s hs ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_mul_const, integral_id]; norm_num; ring))
  have hdl : ‖gradU (x + s • v) - gradU x‖ ≤ (K : ℝ) * (s * ‖v‖) := by
    simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hs.1] using hlip.dist_le_mul (x + s • v) x
  dsimp [φ]
  rw [← inner_sub_left]
  exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hdl (norm_nonneg v))).trans_eq (by ring)

private lemma abs_potential_sub_le {d : ℕ} {U : Euc(d) → ℝ} {gradU : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU) (x z : Euc(d)) :
    |U (x - z) - U x| ≤ ‖gradU x‖ * ‖z‖ + ((K : ℝ) / 2) * ‖z‖ ^ 2 := by
  have ht := potential_taylor_sub_le hgrad hlip x (-z)
  rw [← sub_eq_add_neg, inner_neg_right, sub_neg_eq_add, norm_neg] at ht
  have h2 := abs_add_le (U (x - z) - U x + ⟪gradU x, z⟫) (-⟪gradU x, z⟫)
  rw [add_neg_cancel_right, abs_neg] at h2
  linarith [abs_real_inner_le_norm (gradU x) z, abs_le.mp ht]

private lemma integrable_of_abs_le_one {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  integrable_of_abs_le (integrable_const 1) hf.aestronglyMeasurable hb

private lemma abs_integral_le_one_of_abs_le_one {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ| ≤ 1 :=
  abs_integral_le_integral_abs.trans
    ((integral_mono (integrable_of_abs_le_one μ hf hb).abs (integrable_const 1) hb).trans_eq
      (by simp [probReal_univ]))

private lemma integrable_integral_kernel_of_abs_le_one {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ] {f : E → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Integrable (fun x ↦ ∫ y, f y ∂κ x) μ :=
  integrable_of_abs_le (integrable_const 1)
    hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    fun x ↦ abs_integral_le_one_of_abs_le_one (κ x) hf hb

private lemma abs_one_sub_malaAccept_le {d : ℕ} (U : Euc(d) → ℝ) (gradU : Euc(d) → Euc(d))
    (h : ℝ) (x y : Euc(d)) : |1 - malaAccept U gradU h x y| ≤ 1 := by
  have hp := malaAccept_pos U gradU h x y
  rw [abs_of_nonneg (sub_nonneg.mpr hp.2)]
  linarith [hp.1]

private lemma measurable_malaAccept_pair {d : ℕ} {U : Euc(d) → ℝ} {gradU : Euc(d) → Euc(d)}
    (hU : Measurable U) (hg : Measurable gradU) (h : ℝ) :
    Measurable (Function.uncurry (malaAccept U gradU h)) := by
  simp only [malaAccept_def, malaLogRatio_def]
  exact measurable_const.min (((hU.comp measurable_fst).sub (hU.comp measurable_snd)).add
    (((((measurable_snd.sub measurable_fst).add ((hg.comp measurable_fst).const_smul
      h)).norm.pow_const 2).sub (((measurable_fst.sub measurable_snd).add ((hg.comp
      measurable_snd).const_smul h)).norm.pow_const 2)).div_const (4 * h))).exp

private lemma measurable_one_sub_malaAccept {d : ℕ} {U : Euc(d) → ℝ} {gradU : Euc(d) → Euc(d)}
    (hU : Measurable U) (hg : Measurable gradU) (h : ℝ) (x : Euc(d)) :
    Measurable fun y ↦ 1 - malaAccept U gradU h x y :=
  (measurable_const (a := (1 : ℝ))).sub
    ((measurable_malaAccept_pair hU hg h).comp (measurable_const.prodMk measurable_id))

private lemma eq_measure_of_tendsto_unif_bound {d : ℕ} {μs : ℕ → Measure (Euc(d))}
    [∀ n, IsProbabilityMeasure (μs n)] {μ₁ μ₂ : Measure (Euc(d))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {E₁ E₂ : ℕ → ℝ}
    (hE₁ : Tendsto E₁ atTop (𝓝 0)) (hE₂ : Tendsto E₂ atTop (𝓝 0))
    (h₁ : ∀ n (f : Euc(d) → ℝ), LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
      |∫ x, f x ∂μs n - ∫ x, f x ∂μ₁| ≤ E₁ n)
    (h₂ : ∀ n (f : Euc(d) → ℝ), LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
      |∫ x, f x ∂μs n - ∫ x, f x ∂μ₂| ≤ E₂ n) : μ₁ = μ₂ := by
  let pm (ν : Measure (Euc(d))) [IsProbabilityMeasure ν] : ProbabilityMeasure (Euc(d)) := ⟨ν, ‹_›⟩
  have ht {μ : Measure (Euc(d))} [IsProbabilityMeasure μ] {E : ℕ → ℝ}
      (hE : Tendsto E atTop (𝓝 0))
      (hbd : ∀ n (f : Euc(d) → ℝ), LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
        |∫ x, f x ∂μs n - ∫ x, f x ∂μ| ≤ E n) :
      Tendsto (fun n ↦ pm (μs n)) atTop (𝓝 (pm μ)) :=
    (TauCeti.tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz
      (R := 1) zero_lt_one).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hE) (fun _ ↦ bot_le) fun n ↦ iSup_le fun f ↦
        iSup_le fun hfl ↦ iSup_le fun hfb ↦ ENNReal.ofReal_le_ofReal
          (hbd n f hfl fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hfb x)))
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (ht hE₁ h₁) (ht hE₂ h₂))

private lemma integrable_exp_neg_mul_of_integrable {d : ℕ} {V : Euc(d) → ℝ} {gV : Euc(d) → Euc(d)}
    (hgv : ∀ x, HasGradientAt V (gV x) x) (hInt : Integrable (fun y ↦ Real.exp (-V y)) volume)
    {φ : Euc(d) → ℝ} (hφm : Measurable φ) (hφb : ∀ x, |φ x| ≤ 1) :
    Integrable (fun y ↦ Real.exp (-V y) * φ y) volume :=
  integrable_of_abs_le hInt
    ((continuous_exp_neg_of_hasGradientAt hgv).measurable.mul hφm).aestronglyMeasurable fun y ↦ by
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (hφb y)

private lemma integrable_malaLogRatio_ulaNoise {d : ℕ} {U : Euc(d) → ℝ} {gradU : Euc(d) → Euc(d)}
    {K : ℝ≥0} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    {h : ℝ} (hh : 0 < h) (x : Euc(d)) :
    Integrable (fun z ↦ |malaLogRatio U gradU h x (ulaStep gradU h x z)|)
      (ulaGaussianNoise d h) := by
  have hUc := continuous_of_forall_hasGradientAt hgrad
  have hgc := hlip.continuous
  let A := h * ‖gradU x‖
  let c₁ := ‖gradU x‖ + (K : ℝ) / 2
  let c₂ := 2 * (1 + h * (K : ℝ)) ^ 2
  let D := 2 * (c₁ + c₂ / (4 * h)) + 1 / (4 * h)
  let C := ‖gradU x‖ + (c₁ + c₂ / (4 * h)) * (2 * A ^ 2) + 2 * A ^ 2 / (4 * h)
  refine integrable_of_abs_le ((integrable_const C).add ((ulaGaussianNoise_moments (d := d)
    hh.le).2.1.const_mul D)) (show Continuous fun z ↦ |malaLogRatio U gradU h x
      (ulaStep gradU h x z)| by simp only [malaLogRatio_def, ulaStep_def]; fun_prop
    ).aestronglyMeasurable fun z ↦ ?_
  let Δ := z - h • gradU x
  have hΔ2 : ‖Δ‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * A ^ 2 := by
    simpa [Δ, A, sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg hh.le] using
      norm_add_sq_le_lgi z (-(h • gradU x))
  have hU : |U x - U (x + Δ)| ≤ ‖gradU x‖ + c₁ * ‖Δ‖ ^ 2 := by
    have ht := abs_potential_sub_le hgrad hlip x (-Δ)
    rw [sub_neg_eq_add, abs_sub_comm, norm_neg] at ht
    dsimp [c₁]
    nlinarith [sq_nonneg (‖Δ‖ - 1), norm_nonneg (gradU x)]
  have hrev : ‖x - (x + Δ) + h • gradU (x + Δ)‖ ^ 2 ≤ c₂ * ‖Δ‖ ^ 2 + 2 * A ^ 2 := by
    rw [show x - (x + Δ) + h • gradU (x + Δ) = (-Δ + h • (gradU (x + Δ) - gradU x)) +
      h • gradU x by rw [smul_sub]; abel]
    have hdl : ‖gradU (x + Δ) - gradU x‖ ≤ (K : ℝ) * ‖Δ‖ := by
      simpa [dist_eq_norm, add_sub_cancel_left] using hlip.dist_le_mul (x + Δ) x
    have h2 : ‖-Δ + h • (gradU (x + Δ) - gradU x)‖ ≤ (1 + h * (K : ℝ)) * ‖Δ‖ :=
      (norm_add_le _ _).trans (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hh.le]; nlinarith)
    dsimp [c₂]
    nlinarith [norm_add_sq_le_lgi (-Δ + h • (gradU (x + Δ) - gradU x)) (h • gradU x),
      (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (mul_pow _ ‖Δ‖ 2),
      show ‖h • gradU x‖ ^ 2 = A ^ 2 by rw [norm_smul, Real.norm_of_nonneg hh.le]]
  rw [abs_abs, show ulaStep gradU h x z = x + Δ by rw [ulaStep_def]; dsimp [Δ]; abel,
    malaLogRatio_def]
  dsimp only
  rw [show x + Δ - x + h • gradU x = z by dsimp [Δ]; abel]
  have hs : |‖z‖ ^ 2 - ‖x - (x + Δ) + h • gradU (x + Δ)‖ ^ 2| ≤
      ‖z‖ ^ 2 + (c₂ * ‖Δ‖ ^ 2 + 2 * A ^ 2) := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; linarith)
  have hdiv := div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 4 * h)
  have hm := mul_le_mul_of_nonneg_left hΔ2 (by dsimp [c₁, c₂]; positivity : 0 ≤ c₁ + c₂ / (4 * h))
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * h)]
  dsimp [Pi.add_apply, C, D]
  linarith [show (‖z‖ ^ 2 + (c₂ * ‖Δ‖ ^ 2 + 2 * A ^ 2)) / (4 * h) =
    (c₂ / (4 * h)) * ‖Δ‖ ^ 2 + (1 / (4 * h)) * ‖z‖ ^ 2 + 2 * A ^ 2 / (4 * h) by ring]

private lemma ula_one_step_gibbs_discrepancy {d : ℕ} {U : Euc(d) → ℝ} {gradU : Euc(d) → Euc(d)}
    {K : ℝ≥0} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    (hInt0 : Integrable (fun x ↦ Real.exp (-U x)) volume)
    {h : ℝ} (hh : 0 < h) {φ : Euc(d) → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∀ x, |φ x| ≤ 1) :
    let π := lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))
    |∫ x, (∫ y, φ y ∂eulerMaruyamaUlaKernel gradU h x) ∂π - ∫ x, φ x ∂π| ≤
      2 * ∫ x, (∫ y, (1 - malaAccept U gradU h x y)
        ∂eulerMaruyamaUlaKernel gradU h x) ∂π := by
  intro π
  have hUc := continuous_of_forall_hasGradientAt hgrad
  have hgm := hlip.continuous.measurable
  let Z := ∫ y, Real.exp (-U y) ∂volume
  have hZ : 0 < Z := integral_pos_of_continuous_pos (continuous_exp_neg_of_hasGradientAt hgrad)
    (fun _ ↦ Real.exp_pos _) hInt0
  let μ2 : Measure (Euc(d) × Euc(d)) := volume.prod volume
  let q x y := Real.exp (-U x) * ulaDensity d gradU h x y
  have hq_nn x y : 0 ≤ q x y := mul_nonneg (Real.exp_nonneg _) (ulaDensity_nonneg gradU hh.le x y)
  have hq_c : Continuous (Function.uncurry q) := by
    have := hlip.continuous
    simp only [q, ulaDensity_def]
    fun_prop
  have hq_int : Integrable (Function.uncurry q) μ2 := integrable_of_nonneg_lintegral hq_c
    (fun p ↦ hq_nn p.1 p.2) <| by
      have hl : (∫⁻ p, ENNReal.ofReal (Function.uncurry q p) ∂μ2) = ENNReal.ofReal Z := by
        rw [lintegral_prod _ (by fun_prop),
          ofReal_integral_eq_lintegral_ofReal hInt0
            (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        have h1 : (∫⁻ y, ENNReal.ofReal (ulaDensity d gradU h x y) ∂volume) = 1 := by
          rw [← setLIntegral_univ, ← withDensity_apply _ .univ,
            ← eulerMaruyamaUlaKernel_eq_withDensity hgm hh x, measure_univ]
        simp_rw [Function.uncurry, q, ENNReal.ofReal_mul (Real.exp_nonneg _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]
      exact hl ▸ ENNReal.ofReal_lt_top
  have hdom {k : Euc(d) × Euc(d) → ℝ} (hkm : Measurable k) (hkb : ∀ p, |k p| ≤ 1) :
      Integrable (fun p ↦ q p.1 p.2 * k p) μ2 := integrable_of_abs_le hq_int
    (hq_c.measurable.mul hkm).aestronglyMeasurable fun p ↦ by
      rw [abs_mul, abs_of_nonneg (hq_nn p.1 p.2)]
      exact mul_le_of_le_one_right (hq_nn _ _) (hkb p)
  have hm_acc := measurable_malaAccept_pair hUc.measurable hgm h
  let acc (p : Euc(d) × Euc(d)) := malaAccept U gradU h p.1 p.2
  have hR_int := hdom ((measurable_const (a := (1 : ℝ))).sub hm_acc) fun p ↦
    abs_one_sub_malaAccept_le U gradU h p.1 p.2
  have hpair {ψ : Euc(d) × Euc(d) → ℝ} (hmψ : Measurable ψ) (hbψ : ∀ p, |ψ p| ≤ 1) :
      Integrable (fun p ↦ q p.1 p.2 * ψ p) μ2 ∧ |∫ p, q p.1 p.2 * ψ p ∂μ2 -
        ∫ p, q p.1 p.2 * (acc p * ψ p) ∂μ2| ≤ ∫ p, q p.1 p.2 * (1 - acc p) ∂μ2 := by
    have hi1 := hdom hmψ hbψ
    have hi2 := hdom (k := fun p ↦ acc p * ψ p) (hm_acc.mul hmψ) fun p ↦ by
      have hp := malaAccept_pos U gradU h p.1 p.2
      rw [abs_mul, abs_of_nonneg hp.1.le]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans (hbψ p)
    refine ⟨hi1, ?_⟩
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans (integral_mono (hi1.sub hi2).abs hR_int fun p ↦ ?_)
    have hnn := mul_nonneg (hq_nn p.1 p.2) (sub_nonneg.mpr (malaAccept_pos U gradU h p.1 p.2).2)
    rw [show q p.1 p.2 * ψ p - q p.1 p.2 * (acc p * ψ p) = q p.1 p.2 * (1 - acc p) * ψ p by ring,
      abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn (hbψ p)
  obtain ⟨hI₁, hsub1⟩ := hpair (ψ := fun p ↦ φ p.2) (hφ_meas.comp measurable_snd)
    fun p ↦ hφ_bdd p.2
  obtain ⟨hI₂, hsub2⟩ := hpair (ψ := fun p ↦ φ p.1) (hφ_meas.comp measurable_fst)
    fun p ↦ hφ_bdd p.1
  have hsymm : (∫ p, q p.1 p.2 * (acc p * φ p.2) ∂μ2) = ∫ p, q p.1 p.2 * (acc p * φ p.1) ∂μ2 :=
    (integral_prod_swap _).symm.trans (integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp [q, acc]
      rw [← mul_assoc, mala_detailed_balance U gradU hh p.2 p.1, mul_assoc]))
  have hker (ψ : Euc(d) → Euc(d) → ℝ) (hi : Integrable (fun p ↦ q p.1 p.2 * ψ p.1 p.2) μ2) :
      (∫ x, (∫ y, ψ x y ∂eulerMaruyamaUlaKernel gradU h x) ∂π) = Z⁻¹ * ∫ p, q p.1 p.2 *
        ψ p.1 p.2 ∂μ2 := by
    rw [integral_prod _ hi, integral_lebesgueDensityMeasure_exp_neg hgrad hInt0]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp_rw [q, mul_assoc, integral_const_mul,
        integral_eulerMaruyamaUlaKernel_eq_integral_ulaDensity hgm hh x])
  rw [hker (fun _ y ↦ φ y) hI₁, show ∫ x, φ x ∂π = Z⁻¹ * ∫ p, q p.1 p.2 * φ p.1 ∂μ2
    from (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [integral_const, probReal_univ])
      ).symm.trans (hker (fun x _ ↦ φ x) hI₂), ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hZ),
    hker (fun x y ↦ 1 - malaAccept U gradU h x y) hR_int]
  rw [← hsymm, abs_sub_comm] at hsub2
  exact (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add hsub1 hsub2))
    (inv_nonneg.mpr hZ.le)).trans_eq (by ring)

private lemma integrable_emState_sq {d N : ℕ} {gradU : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) (x₀ : Euc(d)) (k : ℕ) :
    Measurable (fun w ↦ emState N gradU x₀ w k) ∧
      Integrable (fun w ↦ ‖emState N gradU x₀ w k‖ ^ 2) (euclideanWienerMeasure d) := by
  let h : ℝ := 1 / (N : ℝ)
  let W₀ t w := euclideanWienerPath d w t - euclideanWienerPath d w 0
  induction k with
  | zero => exact ⟨measurable_const, by simp [emState_zero]⟩
  | succ k ih =>
    let dW w := euclideanWienerPath d w (emGridTime N (k + 1)) -
      euclideanWienerPath d w (emGridTime N k)
    have hm_inc : Measurable dW := (measurable_euclideanWienerPath d _).sub
      (measurable_euclideanWienerPath d _)
    have hm_succ : Measurable (fun w ↦ emState N gradU x₀ w (k + 1)) := by
      simp_rw [emState_succ, ulaStep_def]
      exact (ih.1.sub ((hlip.continuous.measurable.comp ih.1).const_smul h)).add
        (hm_inc.const_smul (Real.sqrt 2))
    have h_inc_sq : Integrable (fun w ↦ ‖Real.sqrt 2 • dW w‖ ^ 2) (euclideanWienerMeasure d) :=
      integrable_of_abs_le (((integrable_norm_sq_euclideanWienerPath_sub_zero d
        (emGridTime N (k + 1))).const_mul 4).add ((integrable_norm_sq_euclideanWienerPath_sub_zero
        d (emGridTime N k)).const_mul 4)) ((hm_inc.const_smul (Real.sqrt 2)).norm.pow_const
        2).aestronglyMeasurable fun w ↦ by
        rw [abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          mul_pow, Real.sq_sqrt zero_le_two]
        have hsq := norm_add_sq_le_lgi (W₀ (emGridTime N (k + 1)) w) (-(W₀ (emGridTime N k) w))
        rw [← sub_eq_add_neg, norm_neg, show W₀ (emGridTime N (k + 1)) w - W₀ (emGridTime N k) w =
          dW w by dsimp [W₀, dW]; abel] at hsq
        dsimp only [Pi.add_apply]
        linarith
    refine ⟨hm_succ, integrable_of_abs_le ((ih.2.const_mul (4 + 8 * h ^ 2 * (K : ℝ) ^ 2)).add
      ((integrable_const (8 * h ^ 2 * ‖gradU 0‖ ^ 2)).add (h_inc_sq.const_mul 2)))
      (hm_succ.norm.pow_const 2).aestronglyMeasurable fun w ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), emState_succ, ulaStep_def]
    have h2 := norm_add_sq_le_lgi (emState N gradU x₀ w k) (-(h • gradU (emState N gradU x₀ w k)))
    rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg (by dsimp [h]; positivity),
      mul_pow] at h2
    dsimp only [Pi.add_apply]
    nlinarith [norm_add_sq_le_lgi (emState N gradU x₀ w k -
      h • gradU (emState N gradU x₀ w k)) (Real.sqrt 2 • dW w),
      norm_lip_sq_le hlip (emState N gradU x₀ w k), sq_nonneg h]

private lemma measurable_odStep {d : ℕ} {b : Euc(d) → Euc(d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (σ : ℝ) (x : Euc(d)) : Measurable (overdampedLangevinStep b σ x) :=
  (measurable_overdampedLangevinStep hb σ).comp (measurable_const.prodMk measurable_id)

private lemma integrable_overdampedStep_sq {d : ℕ} {b : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : Euc(d)) :
    Integrable (fun w ↦ ‖overdampedLangevinStep b σ x₀ w‖ ^ 2) (euclideanWienerMeasure d) := by
  let K' : ℝ := 4 * (K : ℝ) ^ 2
  let c₀ := 4 * ‖x₀‖ ^ 2 + 4 * ‖b 0‖ ^ 2
  let W w (t : unitInterval) := euclideanWienerPath d w t - euclideanWienerPath d w 0
  let W2 w (r : ℝ) := ‖W w (clampUnitInterval r)‖ ^ 2
  have hcW : Continuous (Function.uncurry W2) := by dsimp [W2, W]; fun_prop
  have hW_int : Integrable (fun w ↦ ∫ r in (0 : ℝ)..1, W2 w r) (euclideanWienerMeasure d) := by
    simpa [intervalIntegral.integral_of_le zero_le_one] using (integrable_of_nonneg_lintegral
      (μ := (euclideanWienerMeasure d).prod (volume.restrict (Ioc (0 : ℝ) 1))) hcW
      (fun _ ↦ sq_nonneg _) <| by
        rw [lintegral_prod_symm _ hcW.measurable.ennreal_ofReal.aemeasurable]
        refine (lintegral_mono (g := fun _ : ℝ ↦ ENNReal.ofReal d) fun r ↦ ?_).trans_lt (by simp)
        dsimp only [Function.uncurry, W2]
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_euclideanWienerPath_sub_zero
          d _) (Eventually.of_forall fun _ ↦ sq_nonneg _),
          integral_norm_sq_euclideanWienerPath_sub_zero]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Nat.cast_nonneg d)
          (unitInterval.le_one _))).integral_prod_left
  refine integrable_of_abs_le ((integrable_const (c₀ * (1 + K' * Real.exp K'))).add
    (((integrable_norm_sq_euclideanWienerPath_sub_zero d 1).const_mul (4 * σ ^ 2)).add
      (hW_int.const_mul (4 * σ ^ 2 * (K' * Real.exp K'))))) ((measurable_odStep hb σ x₀).norm
      |>.pow_const 2).aestronglyMeasurable fun w ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _), overdampedLangevinStep_apply]
  let X := overdampedLangevinPath b σ x₀ w
  let g s := b (X (clampUnitInterval s))
  let u (r : ℝ) := ‖X (clampUnitInterval r)‖ ^ 2
  have hu_cont : Continuous u := by dsimp [u]; fun_prop
  have hu_le r (hr : r ∈ Icc (0 : ℝ) 1) :
      u r ≤ c₀ + 4 * σ ^ 2 * W2 w r + K' * ∫ s in (0 : ℝ)..r, u s := by
    let tr : unitInterval := ⟨r, hr⟩
    have htr : clampUnitInterval r = tr := Subtype.ext (coe_clampUnitInterval_of_mem hr)
    have hbX : Continuous g := hb.continuous.comp (X.continuous.comp continuous_clampUnitInterval)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := volume.restrict
      (Ioc 0 r)) (memLp_const (1 : ℝ)) ((memLp_two_iff_integrable_sq
      hbX.norm.aestronglyMeasurable).mpr ((hbX.norm.pow 2).integrableOn_Ioc))
    simp only [one_mul, one_pow, ← intervalIntegral.integral_of_le hr.1,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hcs
    have hmono : (∫ s in (0 : ℝ)..r, ‖g s‖ ^ 2) ≤ 2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 *
        ∫ s in (0 : ℝ)..r, u s := by
      refine (intervalIntegral.integral_mono_on hr.1 ((hbX.norm.pow 2).intervalIntegrable 0 r)
        ((by fun_prop : Continuous fun s ↦ 2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * u s
          ).intervalIntegrable 0 r) fun s _ ↦ norm_lip_sq_le hb _).trans ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hu_cont.const_mul _).intervalIntegrable 0 r), intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      nlinarith [hr.2, sq_nonneg ‖b 0‖]
    have hint_b2 : ‖∫ s in (0 : ℝ)..r, g s‖ ^ 2 ≤ 2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 *
        ∫ s in (0 : ℝ)..r, u s := ((pow_le_pow_left₀ (norm_nonneg _)
      (intervalIntegral.norm_integral_le_integral_norm hr.1) 2).trans hcs).trans
      ((mul_le_of_le_one_left (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _)
        hr.2).trans hmono)
    have hsol_eq : X tr = (x₀ + σ • W w tr) + ∫ s in (0 : ℝ)..r, g s := by
      rw [(solvesOverdampedLangevin_overdampedLangevinPath hb σ x₀ w).eq_at tr]
      dsimp [W, g]
      abel
    have hsq2 := norm_add_sq_le_lgi x₀ (σ • W w tr)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq2
    rw [show u r = ‖X tr‖ ^ 2 by simp [u, htr], hsol_eq, show W2 w r = ‖W w tr‖ ^ 2 by
      dsimp [W2]; rw [htr]]
    dsimp [K', c₀] at *
    linarith [norm_add_sq_le_lgi (x₀ + σ • W w tr) (∫ s in (0 : ℝ)..r, g s)]
  let I r := ∫ s in (0 : ℝ)..r, u s
  let F r := Real.exp (-K' * r) * I r
  have hF' r : HasDerivAt F (Real.exp (-K' * r) * (u r - K' * I r)) r :=
    (((hasDerivAt_id r).const_mul (-K')).exp.mul
      (hu_cont.integral_hasStrictDerivAt 0 r).hasDerivAt).congr_deriv (by dsimp [I]; ring)
  have hFc : Continuous (fun r ↦ Real.exp (-K' * r) * (u r - K' * I r)) := by fun_prop
  have hmono : Real.exp (-K') * I 1 ≤ c₀ + 4 * σ ^ 2 * ∫ s in (0 : ℝ)..1, W2 w s := by
    rw [show Real.exp (-K') * I 1 = F 1 - F 0 by simp [F, I],
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF' r)
        (hFc.intervalIntegrable 0 1)]
    refine (intervalIntegral.integral_mono_on zero_le_one (hFc.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun r ↦ c₀ + 4 * σ ^ 2 * W2 w r).intervalIntegrable 0 1)
      fun s hs ↦ (mul_le_mul_of_nonneg_left (by linarith [hu_le s hs]) (Real.exp_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by dsimp [K']; positivity)) hs.1)) (by dsimp [c₀, W2]; positivity)
          ).trans_eq (one_mul _))).trans_eq ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const ((by dsimp [W2, W]; fun_prop :
      Continuous fun s ↦ 4 * σ ^ 2 * W2 w s).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp
  have hI1 : I 1 ≤ Real.exp K' * (c₀ + 4 * σ ^ 2 * ∫ s in (0 : ℝ)..1, W2 w s) :=
    (inv_mul_le_iff₀ (Real.exp_pos K')).mp (by rw [← Real.exp_neg]; exact hmono)
  have hu1 := hu_le 1 ⟨zero_le_one, le_rfl⟩
  dsimp [u, W2] at hu1
  rw [show clampUnitInterval (1 : ℝ) = 1 from Subtype.ext (coe_clampUnitInterval_of_mem
    ⟨zero_le_one, le_rfl⟩)] at hu1
  dsimp only [Pi.add_apply]
  dsimp [I, W2] at hI1
  nlinarith [show 0 ≤ K' by dsimp [K']; positivity]

private lemma abs_integral_map_sub_le_wiener {d : ℕ} {f : Euc(d) → ℝ}
    (hfl : LipschitzWith 1 f) (hfb : ∀ x, |f x| ≤ 1)
    {φ₁ φ₂ : (Fin d → C(unitInterval, ℝ)) → Euc(d)} (hm₁ : Measurable φ₁) (hm₂ : Measurable φ₂)
    {g : (Fin d → C(unitInterval, ℝ)) → ℝ} (hg : Integrable g (euclideanWienerMeasure d))
    (hbd : ∀ w, ‖φ₁ w - φ₂ w‖ ≤ g w) :
    |(∫ y, f y ∂(euclideanWienerMeasure d).map φ₁) -
      (∫ y, f y ∂(euclideanWienerMeasure d).map φ₂)| ≤ ∫ w, g w ∂euclideanWienerMeasure d := by
  have hf {φ} (hm : Measurable φ) : Integrable (fun w ↦ f (φ w)) (euclideanWienerMeasure d) :=
    integrable_of_abs_le_one _ (hfl.continuous.measurable.comp hm) fun w ↦ hfb (φ w)
  rw [integral_map hm₁.aemeasurable hfl.continuous.aestronglyMeasurable, integral_map
    hm₂.aemeasurable hfl.continuous.aestronglyMeasurable, ← integral_sub (hf hm₁) (hf hm₂)]
  exact abs_integral_le_integral_abs.trans (integral_mono ((hf hm₁).sub (hf hm₂)).abs hg
    fun w ↦ by
      have h1 := hfl.dist_le_mul (φ₁ w) (φ₂ w)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans (hbd w))

private lemma ula_c2_one_step_pt_le {d : ℕ} {U : Euc(d) → ℝ} {gradU : Euc(d) → Euc(d)} {K : ℝ≥0}
    {M₃ : ℝ} (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    (hM₃ : 0 ≤ M₃) (hC2 : ∀ x Δ : Euc(d), ∃ g' g'' : ℝ → ℝ, Continuous g'' ∧
      (∀ s, HasDerivAt (fun t ↦ ⟪gradU (x + t • Δ), Δ⟫) (g' s) s) ∧
      (∀ s, HasDerivAt g' (g'' s) s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, |g'' s| ≤ M₃ * ‖Δ‖ ^ 3) :
    ∃ C_bd : ℝ, 0 ≤ C_bd ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ x,
      (∫ y, (1 - malaAccept U gradU h x y) ∂eulerMaruyamaUlaKernel gradU h x) ≤
        C_bd * (1 + ‖x‖ ^ 3) * (h * Real.sqrt h) := by
  let g2 := 2 * ‖gradU 0‖ ^ 2 + 2 * (K : ℝ) ^ 2
  let g3 := 4 * ‖gradU 0‖ ^ 3 + 4 * (K : ℝ) ^ 3
  let C_bd := (M₃ / 3) * (g3 + Real.sqrt (24 * (d : ℝ) ^ 3)) + (K : ℝ) * g2 + (K : ℝ) *
    Real.sqrt (2 * (d : ℝ)) / 2 * (‖gradU 0‖ + (K : ℝ)) + (K : ℝ) ^ 2 / 2 * (g2 + 2 * (d : ℝ))
  refine ⟨C_bd, by dsimp [C_bd, g2, g3]; positivity, fun {h} hh_pos hh_le x ↦ ?_⟩
  set P := 1 + ‖x‖ ^ 3
  set H := h * Real.sqrt h
  have hH_nn : 0 ≤ H := by positivity
  have hh_sq : h ≤ Real.sqrt h := by
    nlinarith [Real.sqrt_nonneg h, Real.sqrt_le_one.mpr hh_le, Real.mul_self_sqrt hh_pos.le]
  have h2_le : h ^ 2 ≤ H := by rw [sq]; exact mul_le_mul_of_nonneg_left hh_sq hh_pos.le
  have h3_le : h ^ 3 ≤ H := by nlinarith [mul_le_mul hh_le h2_le (by positivity) zero_le_one]
  have hsq3 : Real.sqrt (24 * (d : ℝ) ^ 3 * h ^ 3) = Real.sqrt (24 * (d : ℝ) ^ 3) * H := by
    rw [show 24 * (d : ℝ) ^ 3 * h ^ 3 = (24 * (d : ℝ) ^ 3) * (h ^ 2 * h) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh_pos.le]
  have hm_acc := measurable_one_sub_malaAccept (continuous_of_forall_hasGradientAt hgrad).measurable
    hlip.continuous.measurable h x
  rw [integral_eulerMaruyamaUlaKernel hlip.continuous.measurable h x hm_acc.aestronglyMeasurable]
  have hmono_z := integral_mono (integrable_of_abs_le_one _ (hm_acc.comp (show Continuous
    (ulaStep gradU h x) by simp only [ulaStep_def]; fun_prop).measurable) fun z ↦
    abs_one_sub_malaAccept_le U gradU h x (ulaStep gradU h x z))
    (integrable_malaLogRatio_ulaNoise hgrad hlip hh_pos x) fun z ↦ by
      dsimp only [Function.comp_def]
      rw [malaAccept_def]
      dsimp only
      rcases le_total 0 (malaLogRatio U gradU h x (ulaStep gradU h x z)) with hr | hr
      · rw [min_eq_left (Real.one_le_exp hr), sub_self]; exact abs_nonneg _
      · rw [min_eq_right (Real.exp_le_one_iff.mpr hr), abs_of_nonpos hr]
        linarith [Real.add_one_le_exp (malaLogRatio U gradU h x (ulaStep gradU h x z))]
  have h0x : (1 : ℝ) ≤ P := by dsimp [P]; linarith [pow_nonneg (norm_nonneg x) 3]
  have hgn := norm_lipschitz_le hlip x
  have hc := poly_cube_dom (norm_nonneg x)
  have hg1 : ‖gradU x‖ ≤ (‖gradU 0‖ + (K : ℝ)) * P := by
    nlinarith [norm_nonneg (gradU 0), K.coe_nonneg]
  have hg2 : ‖gradU x‖ ^ 2 ≤ g2 * P := by
    dsimp [g2]; nlinarith [norm_lip_sq_le hlip x, sq_nonneg ‖gradU 0‖, sq_nonneg (K : ℝ)]
  have hg3 : ‖gradU x‖ ^ 3 ≤ g3 * P := by
    have := pow_le_pow_left₀ (norm_nonneg _) hgn 3
    nlinarith [mul_nonneg (sq_nonneg (‖gradU 0‖ - (K : ℝ) * ‖x‖))
      (add_nonneg (norm_nonneg (gradU 0)) (mul_nonneg K.coe_nonneg (norm_nonneg x))),
      pow_nonneg (norm_nonneg (gradU 0)) 3, pow_nonneg K.coe_nonneg 3]
  have hm {a b c : ℝ} (hb : 0 ≤ b) (h1 : a ≤ H) (h2 : b ≤ c * P) : a * b ≤ c * P * H :=
    (mul_le_mul h1 h2 hb (by positivity)).trans_eq (by ring)
  have ht1 : (M₃ / 3) * (h ^ 3 * ‖gradU x‖ ^ 3 + Real.sqrt (24 * (d : ℝ) ^ 3 * h ^ 3)) ≤
      (M₃ / 3 * (g3 + Real.sqrt (24 * (d : ℝ) ^ 3))) * P * H := by
    rw [hsq3]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hm (by positivity) h3_le hg3)
      ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hH_nn h0x) (Real.sqrt_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm)) (by positivity : 0 ≤ M₃ / 3)).trans_eq (by ring)
  have ht2 : (K : ℝ) * h ^ 2 * ‖gradU x‖ ^ 2 ≤ ((K : ℝ) * g2) * P * H := by
    nlinarith [mul_le_mul h2_le hg2 (by positivity) hH_nn, K.coe_nonneg]
  have ht3 : (K : ℝ) * h * ‖gradU x‖ * Real.sqrt (2 * (d : ℝ) * h) / 2 ≤
      ((K : ℝ) * Real.sqrt (2 * (d : ℝ)) / 2 * (‖gradU 0‖ + (K : ℝ))) * P * H := by
    rw [Real.sqrt_mul (by positivity) h]
    nlinarith [mul_le_mul_of_nonneg_left hg1
      (by positivity : 0 ≤ (K : ℝ) * Real.sqrt (2 * d) / 2 * H)]
  have ht4 : (K : ℝ) ^ 2 * h * (h ^ 2 * ‖gradU x‖ ^ 2 + 2 * (d : ℝ) * h) / 2 ≤
      ((K : ℝ) ^ 2 / 2 * (g2 + 2 * (d : ℝ))) * P * H := by
    nlinarith [mul_le_mul_of_nonneg_left (hm (sq_nonneg _) h3_le hg2) (by positivity :
      0 ≤ (K : ℝ) ^ 2 / 2), mul_le_mul_of_nonneg_left (mul_le_mul h2_le h0x zero_le_one hH_nn)
      (by positivity : 0 ≤ (K : ℝ) ^ 2 * d)]
  exact hmono_z.trans ((malaLogRatio_integral_le hgrad hlip hM₃ hC2 hh_pos x).trans
    ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by dsimp [C_bd]; ring)))

private lemma em_sde_one_pt_bound {d : ℕ} {gradU : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) :
    ∃ D₀ D₂ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₂ ∧ ∀ (N : ℕ) (f : Euc(d) → ℝ),
      LipschitzWith 1 f → (∀ x, |f x| ≤ 1) → ∀ x₀,
        |∫ y, f y ∂(eulerMaruyamaUlaKernel gradU (1 / ((N + 1 : ℕ) : ℝ)) ^ (N + 1)) x₀ -
          ∫ y, f y ∂overdampedLangevinKernel (-gradU) (Real.sqrt 2) x₀| ≤
          (1 + D₀ + D₂ * ‖x₀‖ ^ 2) * Real.sqrt (1 / ((N + 1 : ℕ) : ℝ)) := by
  let A_sde := Real.exp (3 * (K : ℝ) + (K : ℝ) ^ 2) * ((K : ℝ) * (1 + (K : ℝ)) ^ 2 + (K : ℝ) ^ 2)
  let M₀ := 1 + 6 * (K : ℝ) ^ 2 * Real.exp (6 * (K : ℝ) ^ 2)
  let D₀ := A_sde * (6 * M₀ * (6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ)) * (K : ℝ) ^ 2 +
    6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ))
  let D₂ := A_sde * (6 * M₀ * 3 * (K : ℝ) ^ 2)
  refine ⟨D₀, D₂, by dsimp [D₀, M₀, A_sde]; positivity, by dsimp [D₂, M₀, A_sde]; positivity,
    fun N f hfl hfb x₀ ↦ ?_⟩
  let h : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
  let μW := euclideanWienerMeasure d
  let X_em w := emState (N + 1) gradU x₀ w (N + 1)
  let X_sde w := overdampedLangevinStep (-gradU) (Real.sqrt 2) x₀ w
  have hem := integrable_emState_sq (N := N + 1) hlip x₀ (N + 1)
  have hm_sde := measurable_odStep hlip.neg (Real.sqrt 2) x₀
  have hdiff_mem : MemLp (fun w ↦ ‖X_em w - X_sde w‖) 2 μW := (memLp_two_iff_integrable_sq
    (hem.1.sub hm_sde).norm.aestronglyMeasurable).mpr (integrable_of_abs_le ((hem.2.const_mul
    2).add ((integrable_overdampedStep_sq hlip.neg (Real.sqrt 2) x₀).const_mul 2))
    ((hem.1.sub hm_sde).norm.pow_const 2).aestronglyMeasurable fun w ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply]
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa [X_em, X_sde, sub_eq_add_neg, norm_neg] using norm_add_sq_le_lgi (X_em w) (-X_sde w))
  have hmap_bd : |∫ y, f y ∂(eulerMaruyamaUlaKernel gradU h ^ (N + 1)) x₀ -
      ∫ y, f y ∂overdampedLangevinKernel (-gradU) (Real.sqrt 2) x₀| ≤
      ∫ w, ‖X_em w - X_sde w‖ ∂μW := by
    rw [show h = 1 / ((N + 1 : ℕ) : ℝ) from rfl, ← map_emState_euclideanWienerMeasure
      (Nat.succ_pos N) hlip.continuous.measurable x₀ le_rfl, overdampedLangevinKernel_apply
      hlip.neg (Real.sqrt 2) x₀]
    exact abs_integral_map_sub_le_wiener hfl hfb hem.1 hm_sde (hdiff_mem.integrable one_le_two)
      fun _ ↦ le_rfl
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := μW) (memLp_const 1)
    hdiff_mem
  simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs
  have hsq_le : (∫ w, ‖X_em w - X_sde w‖ ∂μW) ^ 2 ≤ (D₀ + D₂ * ‖x₀‖ ^ 2) * h := hcs.trans
    ((integral_norm_emState_sub_overdampedLangevinStep_sq_le (Nat.succ_pos N) hlip x₀).trans_eq
      (by dsimp [A_sde, M₀, D₀, D₂, h]; ring))
  have hb₀ : 0 ≤ D₀ + D₂ * ‖x₀‖ ^ 2 := by dsimp [D₀, D₂, M₀, A_sde]; positivity
  have hr1 : Real.sqrt (D₀ + D₂ * ‖x₀‖ ^ 2) ≤ 1 + (D₀ + D₂ * ‖x₀‖ ^ 2) := (Real.sqrt_le_sqrt
    (by nlinarith [sq_nonneg (D₀ + D₂ * ‖x₀‖ ^ 2)])).trans_eq (Real.sqrt_sq (by linarith))
  have hsqrt : (∫ w, ‖X_em w - X_sde w‖ ∂μW) ≤ Real.sqrt (D₀ + D₂ * ‖x₀‖ ^ 2) * Real.sqrt h := by
    rw [← Real.sqrt_mul hb₀, ← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  rw [add_assoc]
  exact hmap_bd.trans (hsqrt.trans (mul_le_mul_of_nonneg_right hr1 (by positivity)))

private lemma invariant_overdampedLangevinKernel_gibbsMeasure_of_smooth_third_moments {d : ℕ}
    {U : Euc(d) → ℝ} {gradU : Euc(d) → Euc(d)} {K : ℝ≥0} {M₃ : ℝ}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hlip : LipschitzWith K gradU)
    (hInt0 : Integrable (fun x ↦ Real.exp (-U x)) volume)
    (hInt3 : Integrable (fun x : Euc(d) ↦ ‖x‖ ^ 3 * Real.exp (-U x)) volume)
    (hM₃ : 0 ≤ M₃)
    (hC2 : ∀ x Δ : Euc(d), ∃ g' g'' : ℝ → ℝ, Continuous g'' ∧
      (∀ s, HasDerivAt (fun t ↦ ⟪gradU (x + t • Δ), Δ⟫) (g' s) s) ∧
      (∀ s, HasDerivAt g' (g'' s) s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, |g'' s| ≤ M₃ * ‖Δ‖ ^ 3) :
    Kernel.Invariant (overdampedLangevinKernel (-gradU) (Real.sqrt 2))
      (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) := by
  let muPi := lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))
  let instP : IsProbabilityMeasure muPi :=
    isProbabilityMeasure_lebesgueDensityMeasure (continuous_exp_neg_of_hasGradientAt hgrad)
      (fun _ ↦ Real.exp_pos _) hInt0
  let κ := overdampedLangevinKernel (-gradU) (Real.sqrt 2)
  let h (N : ℕ) : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
  let κ_ula N := eulerMaruyamaUlaKernel gradU (h N) ^ (N + 1)
  have h_inv_sqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (h N)) atTop (𝓝 0) := by
    simpa [h, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rcases ula_c2_one_step_pt_le hgrad hlip hM₃ hC2 with ⟨C_bd, _, hpt_bd⟩
  have hInt3_pi : Integrable (fun x : Euc(d) ↦ ‖x‖ ^ 3) muPi :=
    integrable_norm_pow_lebesgueDensityMeasure hgrad hInt0 3 hInt3
  have hInt2_pi : Integrable (fun x : Euc(d) ↦ ‖x‖ ^ 2) muPi :=
    integrable_of_abs_le ((integrable_const (1 : ℝ)).add hInt3_pi) (by fun_prop) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (poly_cube_dom (norm_nonneg x)).2.1
  have hB_ula := ((integrable_const (1 : ℝ)).add hInt3_pi).const_mul C_bd
  let C_ula := 2 * ∫ x, C_bd * (1 + ‖x‖ ^ 3) ∂muPi
  rcases em_sde_one_pt_bound hlip with ⟨D₀, D₂, -, -, hsde_bd⟩
  have hB_sde := (integrable_const (1 + D₀)).add (hInt2_pi.const_mul D₂)
  let C_sde := ∫ x₀, (1 + D₀ + D₂ * ‖x₀‖ ^ 2) ∂muPi
  refine (eq_measure_of_tendsto_unif_bound (μs := fun N ↦ κ_ula N ∘ₘ muPi) (μ₁ := muPi)
    (μ₂ := κ ∘ₘ muPi) (by simpa using h_inv_sqrt.const_mul C_ula)
    (by simpa using h_inv_sqrt.const_mul C_sde) (fun N f hfl hfb ↦ ?_)
    (fun N f hfl hfb ↦ ?_)).symm
  · have hUc := continuous_of_forall_hasGradientAt hgrad
    have hgc := hlip.continuous
    rw [Measure.integral_bind (Kernel.aemeasurable _) (integrable_of_abs_le_one _
      hfl.continuous.measurable hfb)]
    have hm_acc x := measurable_one_sub_malaAccept hUc.measurable hgc.measurable (h N) x
    have hLHS : Integrable (fun x ↦ ∫ y, (1 - malaAccept U gradU (h N) x y)
        ∂eulerMaruyamaUlaKernel gradU (h N) x) muPi :=
      integrable_of_abs_le (integrable_const (1 : ℝ)) (by
        rw [show (fun x ↦ ∫ y, (1 - malaAccept U gradU (h N) x y)
              ∂eulerMaruyamaUlaKernel gradU (h N) x) =
            fun x ↦ ∫ z, (1 - malaAccept U gradU (h N) x (ulaStep gradU (h N) x z))
              ∂ulaGaussianNoise d (h N) from funext fun x ↦
            integral_eulerMaruyamaUlaKernel hgc.measurable (h N) x (hm_acc x).aestronglyMeasurable]
        exact ((show Continuous fun p : Euc(d) × Euc(d) ↦ 1 - malaAccept U gradU (h N) p.1
          (ulaStep gradU (h N) p.1 p.2) by
            simp only [malaAccept_def, malaLogRatio_def, ulaStep_def]; fun_prop
          ).stronglyMeasurable.integral_prod_right
          (ν := ulaGaussianNoise d (h N))).aestronglyMeasurable) fun x ↦
        abs_integral_le_one_of_abs_le_one _ (hm_acc x) (abs_one_sub_malaAccept_le U gradU (h N) x)
    have hstep φ (hφm : Measurable φ) (hφb : ∀ x, |φ x| ≤ 1) :
        |∫ x, (∫ y, φ y ∂eulerMaruyamaUlaKernel gradU (h N) x) ∂muPi - ∫ x, φ x ∂muPi| ≤
          C_ula * (h N * Real.sqrt (h N)) := by
      refine (ula_one_step_gibbs_discrepancy hgrad hlip hInt0 (by dsimp [h]; positivity)
        hφm hφb).trans ?_
      have := (integral_mono hLHS (hB_ula.mul_const (h N * Real.sqrt (h N))) fun x ↦ hpt_bd
        (by dsimp [h]; positivity) (by
          dsimp [h]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast N.succ_pos))
        x).trans_eq (integral_mul_const _ _)
      dsimp only [Pi.add_apply] at this
      dsimp [C_ula, muPi]
      linarith
    exact (abs_integral_eulerMaruyamaUlaKernel_pow_sub_integral_le muPi hstep (N + 1)
      hfl.continuous.measurable hfb).trans_eq
      (by dsimp [h]; rw [Nat.cast_add, Nat.cast_one]; field_simp)
  · have hg1 := integrable_integral_kernel_of_abs_le_one muPi (κ_ula N)
      hfl.continuous.measurable hfb
    have hg2 := integrable_integral_kernel_of_abs_le_one muPi κ hfl.continuous.measurable hfb
    rw [Measure.integral_bind (Kernel.aemeasurable _) (integrable_of_abs_le_one _
      hfl.continuous.measurable hfb), Measure.integral_bind (Kernel.aemeasurable _)
      (integrable_of_abs_le_one _ hfl.continuous.measurable hfb), ← integral_sub hg1 hg2]
    exact abs_integral_le_integral_abs.trans ((integral_mono (hg1.sub hg2).abs (hB_sde.mul_const
      (Real.sqrt (h N))) fun x₀ ↦ hsde_bd N f hfl hfb x₀).trans_eq (integral_mul_const _ _))

end SmoothStationarity

/-! ### 3. Gaussian mollification limit under linear coercivity -/

section MollificationLimit

private lemma linear_lower_bound_gaussianMollifyPotential {d : ℕ}
    {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (xStar : Euc(d)) {c C₀ ε : ℝ} (hc : 0 < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlb : ∀ x : Euc(d), c * ‖x - xStar‖ - C₀ ≤ U x) (x : Euc(d)) :
    c * ‖x - xStar‖ - (C₀ + c * Real.sqrt d) ≤ gaussianMollifyPotential U ε x := by
  have hUc := continuous_of_forall_hasGradientAt hgrad
  have hmom := ulaGaussianNoise_moments (d := d) (h := ε ^ 2 / 2) (by positivity)
  have hIntU : Integrable (fun z ↦ U (x - z)) (mollifierMeasure d ε) := by
    rw [mollifierMeasure_def]
    refine integrable_of_abs_le (((integrable_const |U x|).add
      (hmom.1.const_mul ‖g x‖)).add (hmom.2.1.const_mul ((L : ℝ) / 2)))
      (hUc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable fun z ↦ ?_
    have h1 := abs_potential_sub_le hgrad hlip x z
    have h2 : |U (x - z)| ≤ |U x| + |U (x - z) - U x| := by
      have := abs_add_le (U x) (U (x - z) - U x)
      rwa [add_sub_cancel] at this
    dsimp only [Pi.add_apply]
    linarith
  have hIntL : Integrable (fun z : Euc(d) ↦ c * ‖x - xStar‖ - C₀ - c * ‖z‖)
      (mollifierMeasure d ε) := by
    rw [mollifierMeasure_def]
    exact (integrable_const _).sub (hmom.1.const_mul c)
  have hmono : (∫ z, (c * ‖x - xStar‖ - C₀ - c * ‖z‖) ∂mollifierMeasure d ε) ≤
      gaussianMollifyPotential U ε x := by
    rw [gaussianMollifyPotential_apply]
    refine integral_mono hIntL hIntU fun z ↦ ?_
    have htri : ‖x - xStar‖ ≤ ‖(x - z) - xStar‖ + ‖z‖ := by
      have := norm_add_le ((x - z) - xStar) z
      rwa [show (x - z) - xStar + z = x - xStar by abel] at this
    nlinarith [hlb (x - z)]
  have hlhs : (∫ z, (c * ‖x - xStar‖ - C₀ - c * ‖z‖) ∂mollifierMeasure d ε) =
      c * ‖x - xStar‖ - C₀ - c * ∫ z, ‖z‖ ∂mollifierMeasure d ε := by
    rw [integral_sub (integrable_const _) (by rw [mollifierMeasure_def]; exact hmom.1.const_mul c),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hz_bd : (∫ z, ‖z‖ ∂mollifierMeasure d ε) ≤ Real.sqrt d := by
    rw [mollifierMeasure_def]
    refine hmom.2.2.2.1.trans ?_
    rw [show 2 * (d : ℝ) * (ε ^ 2 / 2) = (d : ℝ) * ε ^ 2 by ring,
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hε0]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hε1
  nlinarith

private lemma invariant_overdampedLangevinKernel_gibbsMeasure_of_linear_coercive {d : ℕ}
    {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (xStar : Euc(d)) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫) :
    Kernel.Invariant (overdampedLangevinKernel (-g) (Real.sqrt 2))
      (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) := by
  obtain ⟨C₀, hlb⟩ := exists_linear_lower_bound_of_coercive_gradient hgrad xStar hc hM hdrift
  let C₁ : ℝ := C₀ + c * Real.sqrt d
  let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hε_pos m : 0 < ε m := by dsimp [ε]; positivity
  have hε_le1 m : ε m ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let U_m m := gaussianMollifyPotential U (ε m)
  let g_m m := gaussianMollifyGrad g (ε m)
  let π_m m := lebesgueDensityMeasure (fun y ↦ Real.exp (-U_m m y))
  let π₀ := lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))
  have hgrad_m m := hasGradientAt_gaussianMollifyPotential hgrad hlip (ε m)
  have hlip_m m := lipschitzWith_gaussianMollifyGrad hlip (ε m)
  have hlb_m m x : c * ‖x - xStar‖ - C₁ ≤ U_m m x :=
    linear_lower_bound_gaussianMollifyPotential hgrad hlip xStar hc (hε_pos m).le (hε_le1 m) hlb x
  have hlb_U x : c * ‖x - xStar‖ - C₁ ≤ U x := by
    have := hlb x
    dsimp [C₁]
    nlinarith [Real.sqrt_nonneg d]
  have hInt0 : Integrable (fun y ↦ Real.exp (-U y)) volume := by
    simpa [Real.exp_zero] using
      integrable_exp_mul_norm_of_linear_lower_bound (continuous_of_forall_hasGradientAt hgrad)
        xStar (α := 0) hc hlb_U
  have hInt0_m m : Integrable (fun y ↦ Real.exp (-U_m m y)) volume := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      integrable_exp_mul_norm_of_linear_lower_bound (continuous_of_forall_hasGradientAt (hgrad_m m))
        xStar (α := 0) hc (hlb_m m)
  have hInt3_m m : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 3 * Real.exp (-U_m m y)) volume :=
    integrable_norm_pow_exp_neg_of_linear_lower_bound
      (continuous_of_forall_hasGradientAt (hgrad_m m)) xStar hc (hlb_m m) 3
  let instP : IsProbabilityMeasure π₀ :=
    isProbabilityMeasure_lebesgueDensityMeasure (continuous_exp_neg_of_hasGradientAt hgrad)
      (fun _ ↦ Real.exp_pos _) hInt0
  let instPm m : IsProbabilityMeasure (π_m m) :=
    isProbabilityMeasure_lebesgueDensityMeasure (continuous_exp_neg_of_hasGradientAt (hgrad_m m))
      (fun _ ↦ Real.exp_pos _) (hInt0_m m)
  have hinv_m m : (overdampedLangevinKernel (-g_m m) (Real.sqrt 2) ∘ₘ π_m m) = π_m m :=
    let ⟨M₃, hM₃, hC2⟩ := gaussianMollifyGrad_second_directional_deriv_bound hlip (hε_pos m)
    (invariant_overdampedLangevinKernel_gibbsMeasure_of_smooth_third_moments
      (hgrad_m m) (hlip_m m) (hInt0_m m) (hInt3_m m) hM₃ hC2).def
  let bound (y : Euc(d)) := Real.exp C₁ * Real.exp (-c * ‖y - xStar‖)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_norm_sub xStar hc).const_mul (Real.exp C₁)
  have hexp_pt m y : Real.exp (-U_m m y) ≤ bound y := by
    dsimp [bound]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlb_m m y])
  have hexp_U_pt y : Real.exp (-U y) ≤ bound y := by
    dsimp [bound]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlb_U y])
  have hexp_lim y : Tendsto (fun m ↦ Real.exp (-U_m m y)) atTop (𝓝 (Real.exp (-U y))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun k ↦ (Real.norm_eq_abs _).trans_le
        (abs_gaussianMollifyPotential_sub_le hgrad hlip (hε_pos k).le y)) (by simpa using
        ((hε_lim.const_mul _).add ((hε_lim.pow 2).const_mul (((L : ℝ) / 2) * (d : ℝ))))))).neg
  let Z := ∫ y, Real.exp (-U y) ∂volume
  let Z_m m := ∫ y, Real.exp (-U_m m y) ∂volume
  have hZ : 0 < Z := integral_pos_of_continuous_pos (continuous_exp_neg_of_hasGradientAt hgrad)
    (fun _ ↦ Real.exp_pos _) hInt0
  have hZ_m m : 0 < Z_m m :=
    integral_pos_of_continuous_pos (continuous_exp_neg_of_hasGradientAt (hgrad_m m))
      (fun _ ↦ Real.exp_pos _) (hInt0_m m)
  have hZ_lim : Tendsto Z_m atTop (𝓝 Z) :=
    tendsto_integral_of_dominated_convergence bound (fun m ↦
      (continuous_exp_neg_of_hasGradientAt (hgrad_m m)).aestronglyMeasurable) hbound_int
      (fun m ↦ Eventually.of_forall fun y ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le
        (hexp_pt m y)) (Eventually.of_forall hexp_lim)
  have hL1_lim : Tendsto (fun m ↦ ∫ y, |Real.exp (-U_m m y) - Real.exp (-U y)| ∂volume) atTop
      (𝓝 0) := (show (0 : ℝ) = ∫ _ : Euc(d), (0 : ℝ) ∂volume by simp) ▸
    tendsto_integral_of_dominated_convergence (fun y ↦ 2 * bound y) (fun m ↦
      ((continuous_exp_neg_of_hasGradientAt (hgrad_m m)).sub
        (continuous_exp_neg_of_hasGradientAt hgrad)).abs.aestronglyMeasurable)
      (hbound_int.const_mul 2) (fun m ↦ Eventually.of_forall fun y ↦ (Real.norm_of_nonneg
        (abs_nonneg _)).trans_le ((abs_sub _ _).trans (by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          linarith [hexp_pt m y, hexp_U_pt y]))) (Eventually.of_forall fun y ↦ by
        simpa using ((hexp_lim y).sub_const (Real.exp (-U y))).abs)
  let D m := Z⁻¹ * |Z - Z_m m| + Z⁻¹ * ∫ y, |Real.exp (-U_m m y) - Real.exp (-U y)| ∂volume
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    simpa [D] using
      (((tendsto_const_nhds (x := Z)).sub hZ_lim).abs.const_mul Z⁻¹).add (hL1_lim.const_mul Z⁻¹)
  have hD_unif m (φ : Euc(d) → ℝ) (hφm : Measurable φ) (hφb : ∀ x, |φ x| ≤ 1) :
      |∫ x, φ x ∂π_m m - ∫ x, φ x ∂π₀| ≤ D m := by
    have hi_bd := abs_integral_le_one_of_abs_le_one (π_m m) hφm hφb
    rw [integral_lebesgueDensityMeasure_exp_neg (hgrad_m m) (hInt0_m m)] at hi_bd ⊢
    rw [integral_lebesgueDensityMeasure_exp_neg hgrad hInt0]
    have hi_m := integrable_exp_neg_mul_of_integrable (hgrad_m m) (hInt0_m m) hφm hφb
    have hi_0 := integrable_exp_neg_mul_of_integrable hgrad hInt0 hφm hφb
    have hZ_ne : Z ≠ 0 := hZ.ne'
    have hZm_ne : Z_m m ≠ 0 := (hZ_m m).ne'
    rw [show (Z_m m)⁻¹ * (∫ y, Real.exp (-U_m m y) * φ y ∂volume) - Z⁻¹ * (∫ y, Real.exp (-U y) *
        φ y ∂volume) = Z⁻¹ * ((Z - Z_m m) * ((Z_m m)⁻¹ * ∫ y, Real.exp (-U_m m y) * φ y ∂volume)
        + ∫ y, (Real.exp (-U_m m y) * φ y - Real.exp (-U y) * φ y) ∂volume) by
      rw [integral_sub hi_m hi_0]
      field_simp [hZm_ne, hZ_ne]
      ring,
      abs_mul, abs_of_pos (inv_pos.mpr hZ)]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) hi_bd)) (abs_integral_le_integral_abs.trans
      (integral_mono (hi_m.sub hi_0).abs ((hInt0_m m).sub hInt0).abs fun y ↦ by
        dsimp only [Pi.sub_apply]
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hφb y))))) (inv_nonneg.mpr hZ.le)).trans_eq
      (by dsimp only [D, Z, U_m]; simp only [Pi.sub_apply]; ring)
  let κ_0 := overdampedLangevinKernel (-g) (Real.sqrt 2)
  let κ_m m := overdampedLangevinKernel (-g_m m) (Real.sqrt 2)
  refine (eq_measure_of_tendsto_unif_bound (μs := π_m) (μ₁ := π₀) (μ₂ := κ_0 ∘ₘ π₀) hD_lim
    (by simpa using (((hε_lim.const_mul ((L : ℝ) * Real.sqrt d)).const_mul
      (Real.exp (L : ℝ))).add hD_lim))
    (fun m f hfl hfb ↦ hD_unif m f hfl.continuous.measurable hfb) (fun m f hfl hfb ↦ ?_)).symm
  let G x := ∫ y, f y ∂κ_0 x
  let B_m := Real.exp (L : ℝ) * ((L : ℝ) * Real.sqrt d * ε m)
  have hm := hfl.continuous.measurable
  have hGm : Measurable G := hm.stronglyMeasurable.integral_kernel.measurable
  have hGb x : |G x| ≤ 1 := abs_integral_le_one_of_abs_le_one _ hm hfb
  have hGm_int := integrable_integral_kernel_of_abs_le_one (π_m m) (κ_m m) hm hfb
  rw [(congrArg (fun ν : Measure (Euc(d)) ↦ ∫ y, f y ∂ν) (hinv_m m).symm).trans
    (Measure.integral_bind (Kernel.aemeasurable _) (integrable_of_abs_le_one _ hm hfb)),
    show ∫ y, f y ∂(κ_0 ∘ₘ π₀) = ∫ x, G x ∂π₀ from
      Measure.integral_bind (Kernel.aemeasurable _) (integrable_of_abs_le_one _ hm hfb)]
  refine (abs_sub_le _ (∫ x, G x ∂π_m m) _).trans (add_le_add ?_ (hD_unif m G hGm hGb))
  rw [← integral_sub hGm_int (integrable_of_abs_le_one (π_m m) hGm hGb)]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hGm_int.sub
    (integrable_of_abs_le_one _ hGm hGb)).abs (integrable_const B_m) fun x ↦ by
    dsimp only [Pi.sub_apply, G, κ_0, κ_m]
    rw [overdampedLangevinKernel_apply (hlip_m m).neg _ x, overdampedLangevinKernel_apply
      hlip.neg _ x]
    exact (abs_integral_map_sub_le_wiener hfl hfb (measurable_odStep (hlip_m m).neg _ x)
      (measurable_odStep hlip.neg _ x) (integrable_const B_m) fun w ↦
      (norm_overdampedLangevinPath_drift_sub_le (hlip_m m).neg hlip.neg
        (C₀ := (L : ℝ) * Real.sqrt d * ε m) (C₁ := 0) le_rfl (fun z ↦ by
          rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev, zero_mul, add_zero]
          exact norm_gaussianMollifyGrad_sub_le hlip (hε_pos m).le z) (Real.sqrt 2) x w 1
        ).trans_eq (by simp [B_m])).trans_eq (by simp [probReal_univ])).trans_eq
    (by simp [B_m, probReal_univ]))

end MollificationLimit

/-! ### 4. Continuous-time Gibbs invariance via diffusive space-time rescaling -/

section ContinuousTimeInvariance

private lemma hasGradientAt_rescaledPotential {d : ℕ} {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (s : ℝ) :
    ∀ z, HasGradientAt (fun x ↦ U (s • x)) (s • g (s • z)) z := by
  intro z
  let T : Euc(d) →L[ℝ] Euc(d) := s • ContinuousLinearMap.id ℝ (Euc(d))
  refine hasGradientAt_iff_hasFDerivAt.mpr (((hgrad (s • z)).hasFDerivAt.comp z
    (T.hasFDerivAt (x := z))).congr_fderiv ?_)
  ext v
  simp [T, InnerProductSpace.toDual_apply_apply]

private lemma lipschitzWith_rescaledGrad {d : ℕ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hg : LipschitzWith L g) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith ⟨s * s * L, by positivity⟩ (fun z ↦ s • g (s • z)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs]
  have h1 : ‖g (s • x) - g (s • y)‖ ≤ (L : ℝ) * ‖s • x - s • y‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul (s • x) (s • y)
  have h2 : ‖s • x - s • y‖ = s * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs]
  calc s * ‖g (s • x) - g (s • y)‖
      ≤ s * ((L : ℝ) * (s * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq (by rw [h2])) hs
    _ = ((⟨s * s * L, by positivity⟩ : ℝ≥0) : ℝ) * ‖x - y‖ := by
        simp; ring

private lemma isPreBrownianReal_rescaledCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {B : ℝ → Ω → Euc(d)} (hB : IsStandardBrownianVec B P) {t : ℝ} (ht : 0 < t)
    (i : Fin d) :
    IsPreBrownianReal (fun (u : ℝ≥0) ω ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i) P := by
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_ne : t_nn ≠ 0 := NNReal.coe_ne_zero.mp ht.ne'
  have h := (hB.coord_preBrownian i).smul ht_ne
  have heq : (fun (u : ℝ≥0) ω ↦ (√(t_nn : ℝ))⁻¹ * B ((t_nn * u : ℝ≥0) : ℝ) ω i) =
      fun (u : ℝ≥0) ω ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i := by
    ext u ω
    rw [NNReal.coe_mul]
    rfl
  exact heq ▸ h

private lemma iIndepFun_rescaledWiener {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {B : ℝ → Ω → Euc(d)} (hB : IsStandardBrownianVec B P) {t : ℝ} (ht : 0 < t)
    (hcont : ∀ i : Fin d, ∀ ω, Continuous (fun u : ℝ≥0 ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i)) :
    iIndepFun (fun (i : Fin d) ω ↦
      unitIntervalRestrict
        (fun (u : ℝ≥0) ω' ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω' i) (hcont i) ω) P := by
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ P).mp hB.coord_indep) fun i ↦ ?_
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro u
  let r_u : ℝ≥0 := ⟨t * (u : ℝ), mul_nonneg ht.le (unitInterval.nonneg u)⟩
  have hcomp : (fun γ : C(unitInterval, ℝ) ↦ γ u) ∘
      (fun ω ↦ unitIntervalRestrict (fun (v : ℝ≥0) ω' ↦ (√t)⁻¹ * B (t * (v : ℝ)) ω' i)
        (hcont i) ω) =
      (fun g : ℝ≥0 → ℝ ↦ (√t)⁻¹ * g r_u) ∘ (fun ω (r : ℝ≥0) ↦ B r ω i) := by
    ext ω
    simp only [Function.comp_apply, unitIntervalRestrict_apply]
    rfl
  rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
  have hg : Measurable (fun g : ℝ≥0 → ℝ ↦ (√t)⁻¹ * g r_u) := by fun_prop
  exact MeasurableSpace.comap_mono hg.comap_le

private lemma solvesOverdampedLangevin_rescaledPath {d : ℕ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hlip : LipschitzWith L g) (w : ℝ → Euc(d)) (hw0 : w 0 = 0) (hw_cont : Continuous w)
    (y₀ : Euc(d)) {t : ℝ} (ht : 0 < t) (W_path : Fin d → C(unitInterval, ℝ))
    (hW : ∀ i (u : unitInterval), W_path i u = (√t)⁻¹ * w (t * (u : ℝ)) i) :
    let s : ℝ := √t
    let g_s : Euc(d) → Euc(d) := fun z ↦ s • g (s • z)
    let Z_path : C(unitInterval, Euc(d)) :=
      ⟨fun u : unitInterval ↦
          s⁻¹ • pathwiseFlow (-g) (fun r ↦ √2 • w r) y₀ (t * (u : ℝ)),
        ((continuous_pathwiseFlow (-g) (hw_cont.const_smul √2) y₀).comp
          (continuous_subtypeVal.const_mul t)).const_smul s⁻¹⟩
    SolvesOverdampedLangevin (-g_s) (√2) (s⁻¹ • y₀) W_path Z_path := by
  intro s g_s Z_path u
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  let Y : ℝ → Euc(d) := pathwiseFlow (-g) (fun r ↦ √2 • w r) y₀
  have hflow : Y (t * (u : ℝ)) =
      y₀ + (∫ r in (0 : ℝ)..(t * (u : ℝ)), (-g) (Y r)) +
        ((√2 • w) (t * (u : ℝ)) - (√2 • w) 0) :=
    pathwiseFlow_eq_integral hlip.neg (hw_cont.const_smul √2) y₀ (t * (u : ℝ))
  change s⁻¹ • Y (t * (u : ℝ)) = _
  rw [hflow, smul_add, smul_add]
  have hnoise : s⁻¹ • ((√2 • w) (t * (u : ℝ)) - (√2 • w) 0) =
      √2 • (euclideanWienerPath d W_path u - euclideanWienerPath d W_path 0) := by
    ext i
    simp [hW i u, hW i 0, hw0, s]
    ring
  have hdrift : s⁻¹ • (∫ r in (0 : ℝ)..(t * (u : ℝ)), (-g) (Y r)) =
      ∫ r in (0 : ℝ)..(u : ℝ), (-g_s) (Z_path (clampUnitInterval r)) := by
    have hcongr : ∫ r in (0 : ℝ)..(u : ℝ), (-g_s) (Z_path (clampUnitInterval r)) =
        ∫ r in (0 : ℝ)..(u : ℝ), s • (-g (Y (t * r))) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (unitInterval.nonneg u)] at hr
      have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (unitInterval.le_one u)⟩
      have hclamp : clampUnitInterval r = ⟨r, hr_mem⟩ :=
        Subtype.ext (coe_clampUnitInterval_of_mem hr_mem)
      dsimp only [Pi.neg_apply, g_s, Z_path, ContinuousMap.coe_mk]
      rw [hclamp, smul_inv_smul₀ hs_ne (Y (t * r)), smul_neg]
    rw [hcongr, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_mul_left (fun r ↦ -g (Y r)) ht.ne',
      mul_zero, smul_smul]
    congr 1
    rw [← hs_sq, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  rw [hnoise, hdrift]

private lemma toEuclideanLin_diffSqrt_one {d : ℕ} (v : Euc(d)) :
    Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)) v = √2 • v := by
  rw [diffSqrt_one]
  ext i
  simp [Matrix.toEuclideanLin]

/-- **Continuous-time Gibbs invariance for overdamped Langevin diffusions under linear coercivity**:
for any differentiable potential $U : \mathbb{R}^d \to \mathbb{R}$ with globally $L$-Lipschitz
gradient $g = \nabla U$ satisfying outward linear coercivity
$c \|x - x^*\| \le \langle g(x), x - x^* \rangle$ for $\|x - x^*\| \ge M$ ($c > 0$, $M \ge 0$),
the normalized Boltzmann--Gibbs probability measure
$\pi = Z^{-1} \exp(-U(x))\,\mathrm{d}x$ (`lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))`)
is invariant for the continuous-time pathwise overdamped Langevin flow at every $t \ge 0$. -/
theorem invariant_langevinFlow_gibbsMeasure_of_linear_coercive {d : ℕ}
    {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (xStar : Euc(d)) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫)
    {t : ℝ} (ht : 0 ≤ t) :
    let π := lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))
    π.bind (fun x ↦ (canonicalBrownianMeasure d).map fun a ↦
      pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x t) = π := by
  intro π
  have hB := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hstep : (fun x : Euc(d) ↦ (canonicalBrownianMeasure d).map fun a ↦
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x 0) = Measure.dirac := by
      ext x s hs
      simp [pathwiseFlow_zero, Measure.map_const]
    rw [hstep, Measure.bind_dirac]
  · have hInt0 : Integrable (fun y ↦ Real.exp (-U y)) volume := by
      simpa [Real.exp_zero] using
        integrable_exp_mul_norm_gibbsMeasure_of_linear_coercive hgrad xStar hc hM hc hdrift
    let s : ℝ := √t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht_pos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    let U_s : Euc(d) → ℝ := fun z ↦ U (s • z)
    let g_s : Euc(d) → Euc(d) := fun z ↦ s • g (s • z)
    let π_s : Measure (Euc(d)) := lebesgueDensityMeasure (fun z ↦ Real.exp (-U_s z))
    have hgrad_s : ∀ z, HasGradientAt U_s (g_s z) z := hasGradientAt_rescaledPotential hgrad s
    have hlip_s : LipschitzWith ⟨s * s * L, by positivity⟩ g_s :=
      lipschitzWith_rescaledGrad hlip hs_pos.le
    have hdrift_s : ∀ z, s⁻¹ * M ≤ ‖z - s⁻¹ • xStar‖ →
        (s * c) * ‖z - s⁻¹ • xStar‖ ≤ ⟪g_s z, z - s⁻¹ • xStar⟫ := by
      intro z hz
      have hsub : s • z - xStar = s • (z - s⁻¹ • xStar) := by
        rw [smul_sub, smul_inv_smul₀ hs_ne]
      have hnorm : ‖s • z - xStar‖ = s * ‖z - s⁻¹ • xStar‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hgeM : M ≤ ‖s • z - xStar‖ := by
        rw [hnorm]
        calc M = s * (s⁻¹ * M) := by field_simp [hs_ne]
          _ ≤ s * ‖z - s⁻¹ • xStar‖ := mul_le_mul_of_nonneg_left hz hs_pos.le
      have hd := hdrift (s • z) hgeM
      rw [hnorm, hsub, real_inner_smul_right] at hd
      dsimp [g_s]
      rw [real_inner_smul_left]
      linarith
    have hinv_s : π_s.bind (overdampedLangevinKernel (-g_s) (√2)) = π_s :=
      (invariant_overdampedLangevinKernel_gibbsMeasure_of_linear_coercive hgrad_s hlip_s
        (s⁻¹ • xStar) (mul_pos hs_pos hc) (by positivity) hdrift_s).def
    have hGibbs_map : π_s.map (fun z ↦ s • z) = π :=
      map_smul_lebesgueDensityMeasure_exp_neg (continuous_of_forall_hasGradientAt hgrad)
        hInt0 hs_pos
    let B_scaled : Fin d → ℝ≥0 → canonicalBrownianSpace d → ℝ :=
      fun i u a ↦ s⁻¹ * canonicalBrownianProcess d (t * (u : ℝ)) a i
    have hB_scaled : ∀ i : Fin d, IsPreBrownianReal (B_scaled i) (canonicalBrownianMeasure d) :=
      fun i ↦ isPreBrownianReal_rescaledCoord hB ht_pos i
    have hcont : ∀ i : Fin d, ∀ a, Continuous (fun u : ℝ≥0 ↦ B_scaled i u a) := fun i a ↦
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        ((hB.continuous_path a).comp (continuous_const.mul NNReal.continuous_coe)))
    let W : canonicalBrownianSpace d → (Fin d → C(unitInterval, ℝ)) :=
      fun a i ↦ unitIntervalRestrict (B_scaled i) (hcont i) a
    have hW_coord : ∀ i : Fin d,
        HasLaw (fun a ↦ W a i) (stdWienerMeasure : Measure C(unitInterval, ℝ))
          (canonicalBrownianMeasure d) :=
      fun i ↦ hasLaw_unitIntervalRestrict_stdWienerMeasure (hB_scaled i) (hcont i)
    have hW_indep : iIndepFun (fun i a ↦ W a i) (canonicalBrownianMeasure d) :=
      iIndepFun_rescaledWiener hB ht_pos hcont
    have hW_law : HasLaw W (euclideanWienerMeasure d) (canonicalBrownianMeasure d) :=
      hW_indep.hasLaw_pi hW_coord
    let F : Euc(d) × canonicalBrownianSpace d → Euc(d) := fun p ↦
      pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r p.2)) p.1 t
    have hF_meas : Measurable F :=
      hB.measurable_uncurry_pathwiseFlow hlip.neg (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)) ht
    let μ : Euc(d) → Measure (Euc(d)) :=
      fun x ↦ (canonicalBrownianMeasure d).map (fun a ↦ F (x, a))
    have hμ_meas : Measurable μ := by
      let κ₀ : Kernel (Euc(d)) (Euc(d) × canonicalBrownianSpace d) :=
        Kernel.id ×ₖ Kernel.const (Euc(d)) (canonicalBrownianMeasure d)
      have heq : μ = (κ₀.map F) := by
        ext x B hB_m
        dsimp only [μ, κ₀]
        rw [Kernel.map_apply _ hF_meas, Measure.map_apply hF_meas hB_m,
          Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
          Measure.map_apply measurable_prodMk_left (hF_meas hB_m)]
        exact Measure.map_apply (hF_meas.comp measurable_prodMk_left) hB_m
      rw [heq]
      exact (κ₀.map F).measurable
    have hm_scale : Measurable (fun z : Euc(d) ↦ s • z) := by fun_prop
    have hm_W : Measurable W := measurable_pi_iff.mpr fun i ↦
      measurable_unitIntervalRestrict (hcont i) fun u ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
          (hB.measurable_eval _)).const_mul s⁻¹
    have hμ_rescaled : ∀ z : Euc(d),
        μ (s • z) = (overdampedLangevinKernel (-g_s) (√2) z).map (fun y ↦ s • y) := by
      intro z
      have hpt : ∀ a : canonicalBrownianSpace d,
          F (s • z, a) = s • overdampedLangevinStep (-g_s) (√2) z (W a) := by
        intro a
        have hnoise_eq : (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) = fun r ↦ √2 • canonicalBrownianProcess d r a :=
          funext fun r ↦ toEuclideanLin_diffSqrt_one _
        have hsol := solvesOverdampedLangevin_rescaledPath hlip
          (fun r ↦ canonicalBrownianProcess d r a) (hB.init_zero a) (hB.continuous_path a)
          (s • z) ht_pos (W a) (fun i u ↦ unitIntervalRestrict_apply (B_scaled i) (hcont i) a u)
        have heq := eq_overdampedLangevinPath_of_solvesOverdampedLangevin hlip_s.neg hsol
        have heval := DFunLike.congr_fun heq (1 : unitInterval)
        change s⁻¹ • pathwiseFlow (-g) (fun r ↦ √2 • canonicalBrownianProcess d r a)
            (s • z) (t * 1) =
          overdampedLangevinPath (-g_s) (√2) (s⁻¹ • (s • z)) (W a) 1 at heval
        rw [inv_smul_smul₀ hs_ne, mul_one, ← overdampedLangevinStep_apply] at heval
        dsimp only [F]
        rw [hnoise_eq, ← heval, smul_inv_smul₀ hs_ne]
      have hm_step_z : Measurable (overdampedLangevinStep (-g_s) (√2) z) :=
        measurable_odStep hlip_s.neg (√2) z
      dsimp only [μ]
      simp_rw [hpt]
      change (canonicalBrownianMeasure d).map
          (((fun y ↦ s • y) ∘ overdampedLangevinStep (-g_s) (√2) z) ∘ W) = _
      rw [← Measure.map_map (hm_scale.comp hm_step_z) hm_W, hW_law.map_eq,
        ← Measure.map_map hm_scale hm_step_z,
        overdampedLangevinKernel_apply hlip_s.neg (√2) z]
    change π.bind μ = π
    rw [← hGibbs_map, Measure.bind_map hm_scale.aemeasurable hμ_meas.aemeasurable]
    simp_rw [hμ_rescaled]
    rw [← Measure.map_bind (Kernel.aemeasurable _) hm_scale.aemeasurable, hinv_s]

end ContinuousTimeInvariance

end PaperLib.ProbabilityTheory
