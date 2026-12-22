module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Carathéodory Nemytskii Potentials: $C^1$ Calculus and Joint Weak-Uniform Continuity

This module develops $C^1$ variational calculus and joint weak-state / locally-uniform-control
continuity for superlinear subcritical Nemytskii potentials on function spaces under standard Lean
axioms:

- **Carathéodory Nemytskii nonlinearities and primitives
  (`MeasureTheory.PDE.IsCaratheodoryNemytskii`, `MeasureTheory.PDE.nemytskiiPrimitive`)**:
  measurability in $x$, continuity in $t$, subcritical polynomial growth
  $|g(x, t)| \le a_1 + a_2 |t|^{q-1}$ ($q > 1$), fundamental-theorem-of-calculus differentiation
  of $G(x, t) = \int_0^t g(x, \tau)\,d\tau$, and joint Carathéodory measurability.
- **Nemytskii potential functionals (`MeasureTheory.PDE.nemytskiiPotential`,
  `MeasureTheory.PDE.contDiff_nemytskiiPotential`, `MeasureTheory.PDE.fderiv_nemytskiiPotential`)**:
  for a real normed space $V$ equipped with a bounded linear embedding
  $\iota : V \to_L L^q(\Omega)$, the potential $\Psi(u) = \int_\Omega G(x, (\iota u)(x))\,dx$ is
  of class $C^1$ with Fréchet derivative
  $D\Psi(u)[v] = \int_\Omega g(x, (\iota u)(x)) (\iota v)(x)\,dx$.
- **Joint weak-state and locally-uniform-control continuity
  (`MeasureTheory.PDE.tendsto_nemytskii_of_weak_of_tendstoUniformlyOn`)**: when $\iota$ is a compact
  operator on a real Banach space $V$, weak convergence $u_k \rightharpoonup u$ in $V$ combined
  with locally uniform convergence $g_k \to g$ on $\Omega \times (-M, M)$ and uniform subcritical
  growth yields convergence of both the Gateaux pairings and the Nemytskii potentials.

## Main declarations

* `MeasureTheory.PDE.IsCaratheodoryNemytskii`
* `MeasureTheory.PDE.nemytskiiPrimitive`, `MeasureTheory.PDE.nemytskiiPotential`
* `MeasureTheory.PDE.contDiff_nemytskiiPotential`, `MeasureTheory.PDE.fderiv_nemytskiiPotential`
* `MeasureTheory.PDE.tendsto_nemytskii_of_weak_of_tendstoUniformlyOn`

## References

* Joshua M. Siktar, *Existence of Solutions for Fractional Optimal Control Problems with
  Superlinear-subcritical Controls*, arXiv:2408.09586 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval

namespace MeasureTheory.PDE

/-! ### Carathéodory Nemytskii nonlinearities, primitives, and measurability -/

section Caratheodory

variable {E : Type*}

/-- A real-valued nonlinearity `g : E → ℝ → ℝ` is a *Carathéodory Nemytskii nonlinearity* on a
measurable set `Ω : Set E` with subcritical growth exponent `q > 1` and constants `a₁, a₂ ≥ 0` if
`x ↦ g x t` is measurable for every `t : ℝ`, `t ↦ g x t` is continuous for every `x ∈ Ω`, and
`|g x t| ≤ a₁ + a₂ * |t| ^ (q - 1)` for all `x ∈ Ω` and `t : ℝ`. -/
structure IsCaratheodoryNemytskii [MeasurableSpace E] (g : E → ℝ → ℝ) (Ω : Set E)
    (q a₁ a₂ : ℝ) : Prop where
  /-- Measurability of the spatial domain `Ω`. -/
  measurableSet : MeasurableSet Ω
  /-- Superlinear growth exponent `q > 1`. -/
  one_lt_q : 1 < q
  /-- Nonnegativity of the constant growth bound `a₁`. -/
  nonneg_a₁ : 0 ≤ a₁
  /-- Nonnegativity of the power-law growth constant `a₂`. -/
  nonneg_a₂ : 0 ≤ a₂
  /-- Measurability in the spatial variable `x` for each fixed `t : ℝ`. -/
  measurable_left : ∀ t : ℝ, Measurable fun x ↦ g x t
  /-- Continuity in the state variable `t` for each `x ∈ Ω`. -/
  continuous_right : ∀ x ∈ Ω, Continuous fun t ↦ g x t
  /-- Uniform subcritical polynomial growth bound on `Ω × ℝ`. -/
  growth : ∀ x ∈ Ω, ∀ t : ℝ, |g x t| ≤ a₁ + a₂ * |t| ^ (q - 1)

/-- Definitional expansion of `MeasureTheory.PDE.IsCaratheodoryNemytskii`. -/
theorem isCaratheodoryNemytskii_def [MeasurableSpace E] (g : E → ℝ → ℝ) (Ω : Set E)
    (q a₁ a₂ : ℝ) :
    IsCaratheodoryNemytskii g Ω q a₁ a₂ =
      (MeasurableSet Ω ∧ 1 < q ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
        (∀ t : ℝ, Measurable fun x ↦ g x t) ∧
        (∀ x ∈ Ω, Continuous fun t ↦ g x t) ∧
        (∀ x ∈ Ω, ∀ t : ℝ, |g x t| ≤ a₁ + a₂ * |t| ^ (q - 1))) := by
  ext; exact ⟨fun h ↦ ⟨h.measurableSet, h.one_lt_q, h.nonneg_a₁, h.nonneg_a₂, h.measurable_left,
    h.continuous_right, h.growth⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Simp characterization of `MeasureTheory.PDE.IsCaratheodoryNemytskii`. -/
@[simp, grind =] theorem isCaratheodoryNemytskii_iff [MeasurableSpace E] {g : E → ℝ → ℝ}
    {Ω : Set E} {q a₁ a₂ : ℝ} :
    IsCaratheodoryNemytskii g Ω q a₁ a₂ ↔
      MeasurableSet Ω ∧ 1 < q ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
        (∀ t : ℝ, Measurable fun x ↦ g x t) ∧
        (∀ x ∈ Ω, Continuous fun t ↦ g x t) ∧
        (∀ x ∈ Ω, ∀ t : ℝ, |g x t| ≤ a₁ + a₂ * |t| ^ (q - 1)) := by
  rw [isCaratheodoryNemytskii_def]

/-- The antiderivative *Nemytskii primitive* `G(x, t) := ∫ τ in (0 : ℝ)..t, g x τ`. -/
noncomputable def nemytskiiPrimitive (g : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, g x τ

/-- Definitional expansion of `MeasureTheory.PDE.nemytskiiPrimitive`. -/
theorem nemytskiiPrimitive_def (g : E → ℝ → ℝ) (x : E) (t : ℝ) :
    nemytskiiPrimitive g x t = ∫ τ in (0 : ℝ)..t, g x τ := rfl

/-- The Nemytskii primitive vanishes at `t = 0`. -/
@[simp] theorem nemytskiiPrimitive_zero (g : E → ℝ → ℝ) (x : E) :
    nemytskiiPrimitive g x 0 = 0 :=
  intervalIntegral.integral_same

/-- For `x ∈ Ω`, `t ↦ nemytskiiPrimitive g x t` is differentiable on `ℝ` with derivative `g x t`. -/
theorem hasDerivAt_nemytskiiPrimitive [MeasurableSpace E] {g : E → ℝ → ℝ} {Ω : Set E}
    {q a₁ a₂ : ℝ} (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) {x : E} (hx : x ∈ Ω) (t : ℝ) :
    HasDerivAt (nemytskiiPrimitive g x) (g x t) t :=
  intervalIntegral.integral_hasDerivAt_right ((hg.continuous_right x hx).intervalIntegrable 0 t)
    (hg.continuous_right x hx).stronglyMeasurable.stronglyMeasurableAtFilter
    (hg.continuous_right x hx).continuousAt

/-- Mean-value increment bound for `nemytskiiPrimitive g x` on `Ω`. -/
theorem abs_nemytskiiPrimitive_sub_le [MeasurableSpace E] {g : E → ℝ → ℝ} {Ω : Set E}
    {q a₁ a₂ : ℝ} (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) {x : E} (hx : x ∈ Ω)
    (t₁ t₂ : ℝ) :
    |nemytskiiPrimitive g x t₂ - nemytskiiPrimitive g x t₁| ≤
      (a₁ + a₂ * (|t₁| + |t₂|) ^ (q - 1)) * |t₂ - t₁| := by
  have hftc : nemytskiiPrimitive g x t₂ - nemytskiiPrimitive g x t₁ = ∫ s in t₁..t₂, g x s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_nemytskiiPrimitive hg hx s)
      ((hg.continuous_right x hx).intervalIntegrable t₁ t₂)).symm
  rw [hftc]
  have hbound : ∀ s ∈ uIcc t₁ t₂, |g x s| ≤ a₁ + a₂ * (|t₁| + |t₂|) ^ (q - 1) := by
    intro s hs; refine (hg.growth x hx s).trans ?_; gcongr
    · exact hg.nonneg_a₂
    · exact sub_nonneg.mpr hg.one_lt_q.le
    · rw [mem_uIcc] at hs; rw [abs_le]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [neg_abs_le t₁, abs_nonneg t₂],
          by linarith [le_abs_self t₂, abs_nonneg t₁]⟩
      · exact ⟨by linarith [neg_abs_le t₂, abs_nonneg t₁],
          by linarith [le_abs_self t₁, abs_nonneg t₂]⟩
  rcases le_total t₁ t₂ with h12 | h21
  · calc |∫ s in t₁..t₂, g x s| ≤ ∫ s in t₁..t₂, |g x s| :=
        intervalIntegral.abs_integral_le_integral_abs h12
      _ ≤ ∫ _ in t₁..t₂, (a₁ + a₂ * (|t₁| + |t₂|) ^ (q - 1)) :=
        intervalIntegral.integral_mono_on h12
          ((hg.continuous_right x hx).abs.intervalIntegrable _ _)
          intervalIntegrable_const fun s hs ↦ hbound s (uIcc_of_le h12 ▸ hs)
      _ = (a₁ + a₂ * (|t₁| + |t₂|) ^ (q - 1)) * |t₂ - t₁| := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          abs_of_nonneg (sub_nonneg.mpr h12), mul_comm]
  · rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ s in t₂..t₁, g x s| ≤ ∫ s in t₂..t₁, |g x s| :=
        intervalIntegral.abs_integral_le_integral_abs h21
      _ ≤ ∫ _ in t₂..t₁, (a₁ + a₂ * (|t₁| + |t₂|) ^ (q - 1)) :=
        intervalIntegral.integral_mono_on h21
          ((hg.continuous_right x hx).abs.intervalIntegrable _ _)
          intervalIntegrable_const fun s hs ↦ hbound s (uIcc_of_ge h21 ▸ hs)
      _ = (a₁ + a₂ * (|t₁| + |t₂|) ^ (q - 1)) * |t₂ - t₁| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr h21), mul_comm]

private lemma abs_nemytskiiPrimitive_le_integral_abs {g : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hg_cont : Continuous (g x)) {ψ : ℝ → ℝ} (hψ_int : IntervalIntegrable ψ volume 0 |t|)
    (hdom : ∀ s ∈ Icc (0 : ℝ) |t|, |g x s| ≤ ψ s ∧ |g x (-s)| ≤ ψ s) :
    |nemytskiiPrimitive g x t| ≤ ∫ s in (0 : ℝ)..|t|, ψ s := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hψ_int hdom ⊢
    exact (intervalIntegral.abs_integral_le_integral_abs ht).trans
      (intervalIntegral.integral_mono_on ht (hg_cont.abs.intervalIntegrable 0 t) hψ_int
        fun s hs ↦ (hdom s hs).1)
  · have hneg : nemytskiiPrimitive g x t = -∫ s in (0 : ℝ)..(-t), g x (-s) := by
      have hc := intervalIntegral.integral_comp_neg (fun s ↦ g x s) (a := 0) (b := -t)
      simp only [neg_neg, neg_zero] at hc
      rw [nemytskiiPrimitive_def, hc, intervalIntegral.integral_symm]
    rw [abs_of_nonpos ht] at hψ_int hdom ⊢
    rw [hneg, abs_neg]
    exact (intervalIntegral.abs_integral_le_integral_abs (neg_nonneg.mpr ht)).trans
      (intervalIntegral.integral_mono_on (neg_nonneg.mpr ht)
        ((hg_cont.comp continuous_neg).abs.intervalIntegrable 0 (-t)) hψ_int
        fun s hs ↦ (hdom s hs).2)

/-- Subcritical polynomial bound `|G(x, t)| ≤ a₁ |t| + (a₂ / q) |t|^q` for `x ∈ Ω`. -/
theorem abs_nemytskiiPrimitive_le [MeasurableSpace E] {g : E → ℝ → ℝ} {Ω : Set E}
    {q a₁ a₂ : ℝ} (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) {x : E} (hx : x ∈ Ω) (t : ℝ) :
    |nemytskiiPrimitive g x t| ≤ a₁ * |t| + (a₂ / q) * |t| ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hg.one_lt_q
  let ψ : ℝ → ℝ := fun s ↦ a₁ * s + (a₂ / q) * s ^ q
  have hψ_cont : ContinuousOn ψ (Icc 0 |t|) :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le))).continuousOn
  have hψ_deriv : ∀ s ∈ Ioo 0 |t|, HasDerivAt ψ (a₁ + a₂ * s ^ (q - 1)) s := fun s hs ↦ by
    have hd2 : HasDerivAt (fun r : ℝ ↦ (a₂ / q) * r ^ q) (a₂ * s ^ (q - 1)) s := by
      convert (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).const_mul (a₂ / q) using 1
      field_simp [hq0.ne']
    simpa [ψ] using ((hasDerivAt_id s).const_mul a₁).fun_add hd2
  have hmaj_int : IntervalIntegrable (fun s : ℝ ↦ a₁ + a₂ * s ^ (q - 1)) volume 0 |t| :=
    (continuous_const.add (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hg.one_lt_q.le)))).intervalIntegrable
      0 |t|
  refine (abs_nemytskiiPrimitive_le_integral_abs (hg.continuous_right x hx) hmaj_int fun s hs ↦
    ⟨by simpa [abs_of_nonneg hs.1] using hg.growth x hx s,
     by simpa [abs_neg, abs_of_nonneg hs.1] using hg.growth x hx (-s)⟩).trans_eq ?_
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (abs_nonneg t) hψ_cont hψ_deriv
    hmaj_int
  have hψ0 : ψ 0 = 0 := by simp [ψ, Real.zero_rpow hq0.ne']
  simpa [ψ, hψ0] using h

/-- Carathéodory composition measurability: if `x ↦ h x t` is measurable for every `t : ℝ`,
`t ↦ h x t` is continuous for every `x ∈ Ω`, and `u` is `AEStronglyMeasurable` w.r.t. a measure
`μ` concentrated on `Ω`, then `x ↦ h x (u x)` is `AEStronglyMeasurable` w.r.t. `μ`. -/
theorem aestronglyMeasurable_comp_of_caratheodory [MeasurableSpace E] {h : E → ℝ → ℝ}
    {Ω : Set E} {μ : Measure E} (hΩ : ∀ᵐ x ∂μ, x ∈ Ω)
    (h_left : ∀ t : ℝ, Measurable fun x ↦ h x t)
    (h_right : ∀ x ∈ Ω, Continuous fun t ↦ h x t)
    {u : E → ℝ} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ h x (u x)) μ := by
  let u₀ : E → ℝ := hu.mk u
  have hu₀_meas : Measurable u₀ := hu.stronglyMeasurable_mk.measurable
  let step : ℕ → E → ℝ := fun n x ↦ ((⌊(2 : ℝ) ^ n * u₀ x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n
  have hstep_meas : ∀ n : ℕ, Measurable fun x ↦ h x (step n x) := fun n s hs ↦ by
    have hfloor_meas : Measurable fun x ↦ ⌊(2 : ℝ) ^ n * u₀ x⌋ :=
      Int.floor_mono.measurable.comp (measurable_const.mul hu₀_meas)
    have heq : (fun x ↦ h x (step n x)) ⁻¹' s =
        ⋃ k : ℤ, ({x | ⌊(2 : ℝ) ^ n * u₀ x⌋ = k} ∩ {x | h x ((k : ℝ) / (2 : ℝ) ^ n) ∈ s}) := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, step]
      exact ⟨fun hx ↦ ⟨⌊(2 : ℝ) ^ n * u₀ x⌋, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
    rw [heq]; exact MeasurableSet.iUnion fun k ↦
      (hfloor_meas (measurableSet_singleton k)).inter (h_left ((k : ℝ) / (2 : ℝ) ^ n) hs)
  have hstep_lim : ∀ x : E, Tendsto (fun n ↦ step n x) atTop (𝓝 (u₀ x)) := fun x ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl1 : ((⌊(2 : ℝ) ^ n * u₀ x⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * u₀ x := Int.floor_le _
    have hfl2 : (2 : ℝ) ^ n * u₀ x - 1 < ((⌊(2 : ℝ) ^ n * u₀ x⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor _
    have hsub1 : step n x - u₀ x ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hpow_pos]; linarith
    have hsub2 : -(1 / (2 : ℝ) ^ n) ≤ step n x - u₀ x := by
      rw [neg_le_sub_iff_le_add, one_div]; refine le_of_mul_le_mul_left ?_ hpow_pos
      have hmul : (2 : ℝ) ^ n * (step n x + ((2 : ℝ) ^ n)⁻¹) =
          ((⌊(2 : ℝ) ^ n * u₀ x⌋ : ℤ) : ℝ) + 1 := by
        dsimp only [step]
        rw [mul_add, mul_div_cancel₀ _ hpow_pos.ne', mul_inv_cancel₀ hpow_pos.ne']
      linarith
    have habs : |step n x - u₀ x| ≤ (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow, abs_le]
      exact ⟨by simpa [one_div] using hsub2, hsub1.trans (by positivity)⟩
    exact habs.trans_lt ((pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hN)
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ h x (u₀ x)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hstep_meas n).aestronglyMeasurable) ?_
    filter_upwards [hΩ] with x hx; exact ((h_right x hx).tendsto (u₀ x)).comp (hstep_lim x)
  exact hcomp_meas.congr (hu.ae_eq_mk.mono fun x hx ↦ by dsimp only [u₀]; rw [hx])

private lemma riemann_sum_tendsto_interval_integral {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1),
      φ ((k : ℝ) / (n + 1 : ℝ))) atTop (𝓝 (∫ s in (0 : ℝ)..1, φ s)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  let bin : ℕ → ℕ → Set ℝ := fun n k ↦
    Ioc ((k : ℝ) / (n + 1 : ℝ)) (((k + 1 : ℕ) : ℝ) / (n + 1 : ℝ))
  let step : ℕ → ℝ → ℝ := fun n s ↦
    ∑ k ∈ Finset.range (n + 1), (bin n k).indicator (fun _ ↦ φ ((k : ℝ) / (n + 1 : ℝ))) s
  have hstep_eq_bin : ∀ (n k : ℕ) (_ : k ∈ Finset.range (n + 1)) {s : ℝ}, s ∈ bin n k →
      step n s = φ ((k : ℝ) / (n + 1 : ℝ)) := fun n k hk s hs ↦ by
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    dsimp only [step]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem (fun hsj ↦ hjk ?_) _)
      (fun h ↦ absurd hk h)]
    · exact Set.indicator_of_mem hs _
    · have h1 : j < k + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hn1).mp (hsj.1.trans_le hs.2)
      have h2 : k < j + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hn1).mp (hs.1.trans_le hsj.2)
      omega
  have hstep_int : ∀ n : ℕ, ∫ s in (0 : ℝ)..1, step n s =
      (1 / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), φ ((k : ℝ) / (n + 1 : ℝ)) := fun n ↦ by
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hpart := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := step n) (a := fun k : ℕ ↦ (k : ℝ) / (n + 1 : ℝ)) (n := n + 1) fun k _ ↦ by
        have hint := IntervalIntegrable.sum (s := Finset.range (n + 1))
          (f := fun j s ↦ (bin n j).indicator (fun _ ↦ φ ((j : ℝ) / (n + 1 : ℝ))) s) fun j _ ↦ by
            have hc := intervalIntegrable_const (μ := volume) (c := φ ((j : ℝ) / (n + 1 : ℝ)))
              (a := (k : ℝ) / (n + 1 : ℝ)) (b := ((k + 1 : ℕ) : ℝ) / (n + 1 : ℝ))
            exact ⟨hc.1.indicator measurableSet_Ioc, hc.2.indicator measurableSet_Ioc⟩
        convert hint using 1; ext s; simp [step]
    simp only [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one, div_self hn1.ne'] at hpart
    rw [← hpart]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ∫ s in ((k : ℝ) / (n + 1 : ℝ))..(((k + 1 : ℕ) : ℝ) / (n + 1 : ℝ)), step n s =
          (1 / (n + 1 : ℝ)) * φ ((k : ℝ) / (n + 1 : ℝ)) := fun k hk ↦ by
      have hk0 : (k : ℝ) / (n + 1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (n + 1 : ℝ) := by gcongr; omega
      have hcongr : ∫ s in ((k : ℝ) / (n + 1 : ℝ))..(((k + 1 : ℕ) : ℝ) / (n + 1 : ℝ)), step n s =
          ∫ _ in ((k : ℝ) / (n + 1 : ℝ))..(((k + 1 : ℕ) : ℝ) / (n + 1 : ℝ)),
            φ ((k : ℝ) / (n + 1 : ℝ)) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        have hs' : s ∈ bin n k := by dsimp only [bin]; rwa [← uIoc_of_le hk0]
        exact hstep_eq_bin n k hk hs'
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      push_cast; field_simp [hn1.ne']; ring
    simp only [Nat.cast_add, Nat.cast_one] at hterm
    rw [Finset.sum_congr rfl fun k hk ↦ hterm k hk, ← Finset.mul_sum]
  have hcell : ∀ (n : ℕ) {s : ℝ}, s ∈ Ioc (0 : ℝ) 1 → ∃ k ∈ Finset.range (n + 1), s ∈ bin n k := by
    intro n s hs; have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    let k := Nat.ceil ((n + 1 : ℝ) * s) - 1
    have hcp : 1 ≤ Nat.ceil ((n + 1 : ℝ) * s) :=
      Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hn1 hs.1))
    refine ⟨k, Finset.mem_range.mpr ?_, ?_, ?_⟩
    · have hcl : Nat.ceil ((n + 1 : ℝ) * s) ≤ n + 1 := by
        rw [Nat.ceil_le]; push_cast; exact mul_le_of_le_one_right hn1.le hs.2
      omega
    · rw [div_lt_iff₀ hn1]
      have h1 : ((k : ℕ) : ℝ) = (Nat.ceil ((n + 1 : ℝ) * s) : ℝ) - 1 := by
        dsimp only [k]; rw [Nat.cast_sub hcp]; norm_num
      linarith [Nat.ceil_lt_add_one (mul_pos hn1 hs.1).le]
    · rw [le_div_iff₀ hn1]
      have heq : (((k + 1 : ℕ) : ℝ)) = (Nat.ceil ((n + 1 : ℝ) * s) : ℝ) := by
        dsimp only [k]; exact_mod_cast Nat.sub_add_cancel hcp
      rw [heq, mul_comm s]; exact Nat.le_ceil _
  simp_rw [← hstep_int]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ max M 0)
    (Eventually.of_forall fun n ↦ (Finset.measurable_sum _ fun k _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ?_) intervalIntegrable_const ?_
  · filter_upwards with s hs
    obtain ⟨k, hk_r, hs_bin⟩ := hcell n (uIoc_of_le (zero_le_one (α := ℝ)) ▸ hs)
    rw [hstep_eq_bin n k hk_r hs_bin, Real.norm_eq_abs]
    exact (hM _ ⟨by positivity, (div_le_one (by positivity)).mpr
      (by exact_mod_cast le_of_lt (Finset.mem_range.mp hk_r))⟩).trans (le_max_left M 0)
  · filter_upwards with s hs; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hφ s ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    obtain ⟨k, hk_r, hs_bin⟩ := hcell n (uIoc_of_le (zero_le_one (α := ℝ)) ▸ hs)
    rw [hstep_eq_bin n k hk_r hs_bin]; refine hδ ((k : ℝ) / (n + 1 : ℝ)) ?_
    rw [Real.dist_eq, abs_lt]
    have h1 : (k : ℝ) < s * (n + 1 : ℝ) := (div_lt_iff₀ hn1).mp hs_bin.1
    have h2 : s * (n + 1 : ℝ) ≤ (k : ℝ) + 1 := by
      have := (le_div_iff₀ hn1).mp hs_bin.2; push_cast at this; linarith
    have hstep_small : 1 / (n + 1 : ℝ) < δ := by
      rw [div_lt_iff₀ hn1]
      have hN' : 1 / δ < (n + 1 : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
      calc 1 = δ * (1 / δ) := by field_simp [hδ_pos.ne']
        _ < δ * (n + 1 : ℝ) := mul_lt_mul_of_pos_left hN' hδ_pos
    have hsplit : ((k : ℝ) + 1) / (n + 1 : ℝ) = (k : ℝ) / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) :=
      add_div _ _ _
    exact ⟨by have := (le_div_iff₀ hn1).mpr h2; linarith,
      by have := (div_lt_iff₀ hn1).mpr h1; linarith⟩

/-- Spatial measurability of `Ω.indicator (fun x ↦ nemytskiiPrimitive g x t)` for every `t : ℝ`. -/
theorem measurable_indicator_nemytskiiPrimitive [MeasurableSpace E] {g : E → ℝ → ℝ} {Ω : Set E}
    {q a₁ a₂ : ℝ} (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (t : ℝ) :
    Measurable (Ω.indicator fun x ↦ nemytskiiPrimitive g x t) := by
  let riemann : ℕ → E → ℝ := fun n ↦ Ω.indicator fun x ↦
    (1 / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), (t * g x (t * ((k : ℝ) / (n + 1 : ℝ))))
  refine measurable_of_tendsto_metrizable (f := riemann)
    (fun n ↦ (measurable_const.mul (Finset.measurable_sum _
      fun k _ ↦ measurable_const.mul (hg.measurable_left _))).indicator hg.measurableSet)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp only [riemann, Set.indicator_of_mem hx]
    have hlim_int : ∫ s in (0 : ℝ)..1, t * g x (t * s) = nemytskiiPrimitive g x t := by
      rw [intervalIntegral.integral_const_mul]; by_cases ht : t = 0
      · simp [ht]
      · have hcomp := intervalIntegral.integral_comp_mul_left (fun s ↦ g x s) ht (a := 0) (b := 1)
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht, one_mul, nemytskiiPrimitive_def]
    rw [← hlim_int]; exact riemann_sum_tendsto_interval_integral
      (continuous_const.mul ((hg.continuous_right x hx).comp (continuous_const.mul continuous_id)))
  · simp [riemann, Set.indicator_of_notMem hx]

/-- Joint Carathéodory measurability of `x ↦ g x (u x)` on `Ω`. -/
theorem aestronglyMeasurable_comp [MeasureSpace E] {g : E → ℝ → ℝ} {Ω : Set E}
    {q a₁ a₂ : ℝ} (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂)
    {u : E → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict Ω) :=
  aestronglyMeasurable_comp_of_caratheodory (ae_restrict_mem hg.measurableSet)
    hg.measurable_left hg.continuous_right hu

/-- Joint Carathéodory measurability of `x ↦ nemytskiiPrimitive g x (u x)` on `Ω`. -/
theorem aestronglyMeasurable_nemytskiiPrimitive [MeasureSpace E] {g : E → ℝ → ℝ} {Ω : Set E}
    {q a₁ a₂ : ℝ} (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂)
    {u : E → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x ↦ nemytskiiPrimitive g x (u x)) (volume.restrict Ω) := by
  have h := aestronglyMeasurable_comp_of_caratheodory (ae_restrict_mem hg.measurableSet)
    (measurable_indicator_nemytskiiPrimitive hg)
    (fun x hx ↦ by
      simpa only [Set.indicator_of_mem hx] using
        Differentiable.continuous fun t : ℝ ↦
          (hasDerivAt_nemytskiiPrimitive hg hx t).differentiableAt)
    hu
  exact h.congr (by filter_upwards [ae_restrict_mem hg.measurableSet] with x hx; simp [hx])

end Caratheodory

/-! ### Integrability, Nemytskii potential functionals, and $C^1$ Fréchet calculus -/

section Potential

variable {E V : Type*} [MeasureSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma holderConjugate_conjExponent {q : ℝ} (hq : 1 < q) :
    q.HolderConjugate (q / (q - 1)) := by
  rw [Real.holderConjugate_iff]; refine ⟨hq, ?_⟩
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  field_simp [hq0, hq1]; ring

private lemma rpow_add_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith
    · rw [max_eq_left hba]; linarith
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity) hmax hp
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
      gcongr; rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
      · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)

private lemma eLpNorm_abs_rpow_sub_one {q : ℝ} (hq : 1 < q) {μ : Measure E} {f : E → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ |f x| ^ (q - 1)) (ENNReal.ofReal (q / (q - 1))) μ =
      (eLpNorm f (ENNReal.ofReal q) μ) ^ (q - 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let q' := q / (q - 1); have hq'0 : 0 < q' := div_pos hq0 hq1
  change eLpNorm (fun x ↦ |f x| ^ (q - 1)) (ENNReal.ofReal q') μ =
    (eLpNorm f (ENNReal.ofReal q) μ) ^ (q - 1)
  simp only [← Real.norm_eq_abs]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq'0).ne'
      ENNReal.ofReal_ne_top (hf.norm.aemeasurable.pow_const (q - 1)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hf]
  simp only [ENNReal.toReal_ofReal hq'0.le, ENNReal.toReal_ofReal hq0.le]
  rw [← ENNReal.rpow_mul,
    show 1 / q * (q - 1) = 1 / q' by dsimp only [q']; field_simp [hq0.ne', hq1.ne'] ]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (x := ‖f x‖) (p := q - 1) (norm_nonneg _) hq1.le,
    ← ENNReal.rpow_mul,
    show (q - 1) * q' = q by dsimp only [q']; field_simp [hq1.ne'] ]

private lemma memLp_of_integrable_norm_rpow {p : ℝ} (hp : 0 < p) {μ : Measure E} {f : E → ℝ}
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  have h1 : MemLp (fun x ↦ ‖f x‖ ^ (ENNReal.ofReal p).toReal)
      (ENNReal.ofReal p / ENNReal.ofReal p) μ := by
    rw [ENNReal.toReal_ofReal hp.le,
      ENNReal.div_self (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
    exact memLp_one_iff_integrable.mpr hint
  exact (memLp_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp h1

private lemma integrable_norm_rpow_of_lp {q : ℝ} (hq0 : 0 < q) {μ : Measure E}
    (f : Lp ℝ (ENNReal.ofReal q) μ) : Integrable (fun x ↦ ‖f x‖ ^ q) μ := by
  simpa only [ENNReal.toReal_ofReal hq0.le] using
    (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top

private lemma tendsto_const_mul_eLpNorm_toReal_zero {F : ℕ → E → ℝ} {p : ℝ≥0∞} {μ : Measure E}
    (c : ℝ) (hF : Tendsto (fun k ↦ eLpNorm (F k) p μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ c * (eLpNorm (F k) p μ).toReal) atTop (𝓝 0) := by
  rw [← mul_zero c, ← ENNReal.toReal_zero]
  exact Tendsto.const_mul _ ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF)

private lemma tendstoInMeasure_of_subseq_ae {μ : Measure E} [IsFiniteMeasure μ]
    {y_k : ℕ → E → ℝ} {y : E → ℝ}
    (hy_meas : TendstoInMeasure μ y_k atTop y) {F : ℕ → E → ℝ} {f : E → ℝ}
    (hFm : ∀ k, AEStronglyMeasurable (F k) μ)
    (hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      (∀ᵐ x ∂μ, Tendsto (fun i ↦ y_k (ns i) x) atTop (𝓝 (y x))) →
      ∀ᵐ x ∂μ, Tendsto (fun i ↦ F (ns i) x) atTop (𝓝 (f x))) :
    TendstoInMeasure μ F atTop f := fun ε hε ↦ by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms, hae⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    (fun δ hδ ↦ (hy_meas δ hδ).comp hns)
  exact ⟨ms, tendstoInMeasure_of_tendsto_ae (fun i ↦ hFm (ns (ms i)))
    (hsub (ns ∘ ms) (hns.comp hms.tendsto_atTop) hae) ε hε⟩

/-- If `f ∈ L^q(Ω)` (`1 < q`, `volume Ω < ⊤`), then `x ↦ g x (f x)` belongs to `L^{q/(q-1)}(Ω)`. -/
theorem memLp_nemytskii_conj {g : E → ℝ → ℝ} {Ω : Set E} {q a₁ a₂ : ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) :
    MemLp (fun x ↦ g x (f x)) (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ⟩
  have hq0 : 0 < q := zero_lt_one.trans hg.one_lt_q; have hq1 : 0 < q - 1 := sub_pos.mpr hg.one_lt_q
  let q' := q / (q - 1); have hq'0 : 0 < q' := div_pos hq0 hq1
  have hmeas := aestronglyMeasurable_comp hg (Lp.aestronglyMeasurable f)
  refine memLp_of_integrable_norm_rpow hq'0 hmeas
    ((((integrable_const (a₁ ^ q')).add
      ((integrable_norm_rpow_of_lp hq0 f).const_mul (a₂ ^ q'))).const_mul
      ((2 : ℝ) ^ q')).mono' (hmeas.norm.aemeasurable.pow_const q').aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
  have ha₁ := hg.nonneg_a₁; have ha₂ := hg.nonneg_a₂
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
  refine (Real.rpow_le_rpow (abs_nonneg _) (hg.growth x hx (f x)) hq'0.le).trans
    ((rpow_add_le_two_rpow ha₁ (mul_nonneg ha₂ (Real.rpow_nonneg (abs_nonneg _) _))
      hq'0.le).trans ?_)
  rw [Real.mul_rpow ha₂ (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
    show (q - 1) * q' = q by dsimp only [q']; field_simp [hq1.ne'], ← Real.norm_eq_abs]
  dsimp only [Pi.add_apply]; exact le_rfl

/-- For `f ∈ L^q(Ω)` (`1 < q`, `volume Ω < ⊤`), `x ↦ nemytskiiPrimitive g x (f x)` is integrable
on `Ω`. -/
theorem integrable_nemytskiiPrimitive {g : E → ℝ → ℝ} {Ω : Set E} {q a₁ a₂ : ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) :
    Integrable (fun x ↦ nemytskiiPrimitive g x (f x)) (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ⟩
  have hq0 : 0 < q := zero_lt_one.trans hg.one_lt_q
  have hf_int1 : Integrable (fun x ↦ ‖f x‖) μ :=
    ((Lp.memLp f).integrable (ENNReal.one_le_ofReal.mpr hg.one_lt_q.le)).norm
  refine ((hf_int1.const_mul a₁).add ((integrable_norm_rpow_of_lp hq0 f).const_mul (a₂ / q))).mono'
    (aestronglyMeasurable_nemytskiiPrimitive hg (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
  simpa only [Pi.add_apply, Real.norm_eq_abs] using abs_nemytskiiPrimitive_le hg hx (f x)

/-- Master Vitali convergence theorem for Nemytskii operators on finite-measure domains: if
`g_k → g` uniformly on `Ω ×ˢ Set.Ioo (-M) M` for every `M > 0` with uniform subcritical growth,
and `y_k → y` in `L^q(Ω)`, then `g_k(·, y_k) → g(·, y)` in `L^{q/(q-1)}(Ω)` and
`G_k(·, y_k) → G(·, y)` in `L^1(Ω)`. -/
theorem tendsto_nemytskii_Lp_of_tendsto_Lp {g_k : ℕ → E → ℝ → ℝ} {g : E → ℝ → ℝ}
    {Ω : Set E} {q a₁ a₂ : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] (hΩ : volume Ω < ⊤)
    (hg_k : ∀ k : ℕ, IsCaratheodoryNemytskii (g_k k) Ω q a₁ a₂)
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂)
    (hunif : ∀ M > 0, TendstoUniformlyOn (fun k (p : E × ℝ) ↦ g_k k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop (Ω ×ˢ Ioo (-M) M))
    {y_k : ℕ → Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)}
    {y : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)}
    (hy : Tendsto y_k atTop (𝓝 y)) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ g_k k x ((y_k k) x) - g x (y x))
      (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ eLpNorm (fun x ↦ nemytskiiPrimitive (g_k k) x ((y_k k) x) -
      nemytskiiPrimitive g x (y x)) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  let μ := volume.restrict Ω
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ⟩
  have hq0 : 0 < q := zero_lt_one.trans hg.one_lt_q; have hq1 : 0 < q - 1 := sub_pos.mpr hg.one_lt_q
  let q' := q / (q - 1); have hq'0 : 0 < q' := div_pos hq0 hq1
  have hpq_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hg.one_lt_q.le
  have hpq'_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q' :=
    ENNReal.one_le_ofReal.mpr ((one_le_div hq1).mpr (by linarith))
  have hy_eLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' y_k y).mp hy
  have hy_meas := tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hq0).ne' hy_eLp
  have hq_ui_t := unifIntegrable_iff_tendsto.mp (unifIntegrable_of_tendsto_Lp hpq_one
    ENNReal.ofReal_ne_top (fun k ↦ Lp.memLp (y_k k)) (Lp.memLp y) hy_eLp)
  have hg_ui : UnifIntegrable (fun k x ↦ g_k k x ((y_k k) x)) (ENNReal.ofReal q') μ := by
    rw [unifIntegrable_iff_tendsto]
    refine tendsto_nhds_bot_mono (f := fun ε : ℝ≥0∞ ↦ ENNReal.ofReal a₁ * ε ^ (1 / q') +
      ENNReal.ofReal a₂ * (⨆ (k : ℕ) (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
        eLpNorm (fun x ↦ (y_k k) x) (ENNReal.ofReal q) (μ.restrict s)) ^ (q - 1)) ?_
      (Eventually.of_forall fun ε ↦ iSup_le fun k ↦ iSup_le fun s ↦ iSup_le fun _ ↦
        iSup_le fun hsε ↦ ?_)
    · rw [bot_eq_zero]
      simpa only [add_zero, Function.comp_def] using Tendsto.add
        (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.ofReal_ne_top (by positivity))
        ((ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.ofReal_ne_top hq1).comp hq_ui_t)
    · have ha₁ := hg.nonneg_a₁; have ha₂ := hg.nonneg_a₂
      have h1 := (eLpNorm_mono_eNorm_ae (μ := μ.restrict s)
        (g := fun x ↦ a₁ + a₂ * |(y_k k) x| ^ (q - 1))
        (aestronglyMeasurable_comp (hg_k k) (Lp.aestronglyMeasurable (y_k k))).restrict
        (by filter_upwards [ae_restrict_of_ae (ae_restrict_mem hg.measurableSet)] with x hx
            rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
            exact (hg_k k).growth x hx ((y_k k) x))).trans
        (eLpNorm_add_le (μ := μ.restrict s) hpq'_one)
      have hc : eLpNorm (fun _ : E ↦ a₁) (ENNReal.ofReal q') (μ.restrict s) ≤
          ENNReal.ofReal a₁ * ε ^ (1 / q') := by
        by_cases hμs : μ.restrict s = 0
        · simp [hμs]
        · rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq'0).ne' hμs]
          simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq'0.le,
            ← ofReal_norm, Real.norm_of_nonneg ha₁]; gcongr
      have hp : eLpNorm (fun x ↦ a₂ * |(y_k k) x| ^ (q - 1)) (ENNReal.ofReal q') (μ.restrict s) ≤
          ENNReal.ofReal a₂ * (⨆ (k : ℕ) (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
            eLpNorm (fun x ↦ (y_k k) x) (ENNReal.ofReal q) (μ.restrict s)) ^ (q - 1) := by
        change eLpNorm (a₂ • fun x ↦ |(y_k k) x| ^ (q - 1)) (ENNReal.ofReal q') (μ.restrict s) ≤ _
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg ha₂,
          eLpNorm_abs_rpow_sub_one hg.one_lt_q (Lp.aestronglyMeasurable (y_k k)).restrict]
        gcongr; exact le_iSup₂_of_le k s (le_iSup₂_of_le ‹MeasurableSet s› hsε le_rfl)
      exact h1.trans (add_le_add hc hp)
  have hG_ui : UnifIntegrable (fun k x ↦ nemytskiiPrimitive (g_k k) x ((y_k k) x)) 1 μ := by
    rw [unifIntegrable_iff_tendsto]
    refine tendsto_nhds_bot_mono (f := fun ε : ℝ≥0∞ ↦ ENNReal.ofReal a₁ * ε ^ (1 - 1 / q) *
      (⨆ (k : ℕ) (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
        eLpNorm (fun x ↦ (y_k k) x) (ENNReal.ofReal q) (μ.restrict s)) +
      ENNReal.ofReal (a₂ / q) *
        (⨆ (k : ℕ) (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
          eLpNorm (fun x ↦ (y_k k) x) (ENNReal.ofReal q) (μ.restrict s)) ^ q) ?_
      (Eventually.of_forall fun ε ↦ iSup_le fun k ↦ iSup_le fun s ↦ iSup_le fun _ ↦
        iSup_le fun hsε ↦ ?_)
    · rw [bot_eq_zero]
      simpa only [add_zero, zero_mul, Function.comp_def, one_div] using Tendsto.add
        (ENNReal.Tendsto.mul
          (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.ofReal_ne_top
            (sub_pos.mpr (inv_lt_one_of_one_lt₀ hg.one_lt_q)))
          (.inr ENNReal.zero_ne_top) hq_ui_t (.inr ENNReal.zero_ne_top))
        ((ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.ofReal_ne_top hq0).comp hq_ui_t)
    · have ha₁ := hg.nonneg_a₁; have ha₂ := hg.nonneg_a₂
      have h1 := (eLpNorm_mono_eNorm_ae (μ := μ.restrict s)
        (g := fun x ↦ a₁ * |(y_k k) x| + (a₂ / q) * |(y_k k) x| ^ q)
        (aestronglyMeasurable_nemytskiiPrimitive (hg_k k)
          (Lp.aestronglyMeasurable (y_k k))).restrict
        (by filter_upwards [ae_restrict_of_ae (ae_restrict_mem hg.measurableSet)] with x hx
            rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
            exact abs_nemytskiiPrimitive_le (hg_k k) hx ((y_k k) x))).trans
        (eLpNorm_add_le (μ := μ.restrict s) le_rfl)
      have hlin : eLpNorm (fun x ↦ a₁ * |(y_k k) x|) 1 (μ.restrict s) ≤
          ENNReal.ofReal a₁ * ε ^ (1 - 1 / q) *
            (⨆ (k : ℕ) (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
              eLpNorm (fun x ↦ (y_k k) x) (ENNReal.ofReal q) (μ.restrict s)) := by
        change eLpNorm (a₁ • fun x ↦ |(y_k k) x|) 1 (μ.restrict s) ≤ _
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg ha₁, mul_assoc]
        simp only [← Real.norm_eq_abs]
        rw [eLpNorm_norm]
        · gcongr
          have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq_one
            ((Lp.aestronglyMeasurable (y_k k)).restrict (s := s))
          simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal hq0.le,
            inv_one, one_div] at hholder
          rw [mul_comm] at hholder; refine hholder.trans ?_; rw [one_div]; gcongr
          · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hg.one_lt_q.le)
          · exact le_iSup₂_of_le k s (le_iSup₂_of_le ‹MeasurableSet s› hsε le_rfl)
        · exact (Lp.aestronglyMeasurable (y_k k)).restrict
      have hqt : eLpNorm (fun x ↦ (a₂ / q) * |(y_k k) x| ^ q) 1 (μ.restrict s) ≤
          ENNReal.ofReal (a₂ / q) * (⨆ (k : ℕ) (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
            eLpNorm (fun x ↦ (y_k k) x) (ENNReal.ofReal q) (μ.restrict s)) ^ q := by
        change eLpNorm ((a₂ / q) • fun x ↦ |(y_k k) x| ^ q) 1 (μ.restrict s) ≤ _
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (div_nonneg ha₂ hq0.le)]; gcongr
        have hrpow : eLpNorm (fun x ↦ |(y_k k) x| ^ q) 1 (μ.restrict s) =
            (eLpNorm (fun x ↦ (y_k k) x) (ENNReal.ofReal q) (μ.restrict s)) ^ q := by
          simp only [← Real.norm_eq_abs]
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
              ((Lp.aestronglyMeasurable (y_k k)).restrict.norm.aemeasurable.pow_const
                q).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
              ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable (y_k k)).restrict]
          simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, ENNReal.toReal_ofReal hq0.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
          refine lintegral_congr fun x ↦ ?_
          rw [← ofReal_norm, ← ofReal_norm,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
        rw [hrpow]; gcongr; exact le_iSup₂_of_le k s (le_iSup₂_of_le ‹MeasurableSet s› hsε le_rfl)
      exact h1.trans (add_le_add hlin hqt)
  have hsubseq_ae : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      (∀ᵐ x ∂μ, Tendsto (fun i ↦ (y_k (ns i)) x) atTop (𝓝 (y x))) →
      (∀ᵐ x ∂μ, Tendsto (fun i ↦ g_k (ns i) x ((y_k (ns i)) x)) atTop (𝓝 (g x (y x)))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun i ↦ nemytskiiPrimitive (g_k (ns i)) x ((y_k (ns i)) x)) atTop
        (𝓝 (nemytskiiPrimitive g x (y x)))) := by
    intro ns hns_top hns_ae
    have hpt : ∀ᵐ x ∂μ,
        Tendsto (fun i ↦ g_k (ns i) x ((y_k (ns i)) x)) atTop (𝓝 (g x (y x))) ∧
        Tendsto (fun i ↦ nemytskiiPrimitive (g_k (ns i)) x ((y_k (ns i)) x)) atTop
          (𝓝 (nemytskiiPrimitive g x (y x))) := by
      filter_upwards [ae_restrict_mem hg.measurableSet, hns_ae] with x hx hxlim
      let M := 2 * |y x| + 2; have hM_pos : 0 < M := by dsimp only [M]; positivity
      have hev_mem : ∀ᶠ i in atTop, (y_k (ns i)) x ∈ Ioo (-M) M := by
        filter_upwards [Metric.tendsto_nhds.mp hxlim 1 zero_lt_one] with i hi
        rw [Real.dist_eq, abs_lt] at hi; rw [mem_Ioo]; dsimp only [M]
        exact ⟨by linarith [neg_abs_le (y x), abs_nonneg (y x)],
          by linarith [le_abs_self (y x), abs_nonneg (y x)]⟩
      have hunif_x : TendstoUniformlyOn (fun k t ↦ g_k k x t) (fun t ↦ g x t)
          atTop (Ioo (-M) M) := by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif M hM_pos) ε hε] with k hk t ht
        exact hk (x, t) ⟨hx, ht⟩
      have hg_lim : Tendsto (fun i ↦ g_k (ns i) x ((y_k (ns i)) x)) atTop (𝓝 (g x (y x))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (hg.continuous_right x hx) (y x) (ε / 2)
          (half_pos hε)
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hunif_x (ε / 2) (half_pos hε))
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hns_top (eventually_ge_atTop N₁))
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
          (hev_mem.and (Metric.tendsto_nhds.mp hxlim δ hδ_pos))
        refine ⟨max K₁ N₂, fun i hi ↦ ?_⟩
        obtain ⟨hmem_i, hdist_i⟩ := hN₂ i ((le_max_right K₁ N₂).trans hi)
        have hu1 := hN₁ (ns i) (hK₁ i ((le_max_left K₁ N₂).trans hi)) ((y_k (ns i)) x) hmem_i
        have hc1 := hδ ((y_k (ns i)) x) hdist_i
        rw [Real.dist_eq] at hu1 hc1 ⊢
        calc |g_k (ns i) x ((y_k (ns i)) x) - g x (y x)| ≤
              |g x ((y_k (ns i)) x) - g_k (ns i) x ((y_k (ns i)) x)| +
              |g x ((y_k (ns i)) x) - g x (y x)| := by
                rw [abs_sub_comm (g x _)]; exact abs_sub_le _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hu1 hc1
          _ = ε := add_halves ε
      have hG_lim : Tendsto (fun i ↦ nemytskiiPrimitive (g_k (ns i)) x ((y_k (ns i)) x)) atTop
          (𝓝 (nemytskiiPrimitive g x (y x))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let B := a₁ + a₂ * M ^ (q - 1)
        have hB_pos : 0 < B + 1 := by
          have : 0 ≤ B := add_nonneg hg.nonneg_a₁
            (mul_nonneg hg.nonneg_a₂ (Real.rpow_nonneg hM_pos.le _))
          linarith
        let η := min 1 (ε / (2 * (B + 1)))
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hunif_x (ε / (2 * M)) (div_pos hε (by positivity)))
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hns_top (eventually_ge_atTop N₁))
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hev_mem.and
          (Metric.tendsto_nhds.mp hxlim η (lt_min zero_lt_one (div_pos hε (by positivity)))))
        refine ⟨max K₁ N₂, fun i hi ↦ ?_⟩
        obtain ⟨hmem_i, hdist_i⟩ := hN₂ i ((le_max_right K₁ N₂).trans hi)
        have hunif_i := hN₁ (ns i) (hK₁ i ((le_max_left K₁ N₂).trans hi))
        have hsub : nemytskiiPrimitive (g_k (ns i)) x ((y_k (ns i)) x) -
            nemytskiiPrimitive g x ((y_k (ns i)) x) =
            ∫ τ in (0 : ℝ)..((y_k (ns i)) x), (g_k (ns i) x τ - g x τ) :=
          (intervalIntegral.integral_sub
            (((hg_k (ns i)).continuous_right x hx).intervalIntegrable _ _)
            ((hg.continuous_right x hx).intervalIntegrable _ _)).symm
        have hsub_uIcc : uIcc (0 : ℝ) ((y_k (ns i)) x) ⊆ Ioo (-M) M := fun τ hτ ↦ by
          rw [mem_uIcc] at hτ; rw [mem_Ioo]
          rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith [hmem_i.1], h2.trans_lt hmem_i.2⟩
          · exact ⟨hmem_i.1.trans_le h1, by linarith [hmem_i.2]⟩
        have hterm1 : |nemytskiiPrimitive (g_k (ns i)) x ((y_k (ns i)) x) -
            nemytskiiPrimitive g x ((y_k (ns i)) x)| ≤ (ε / (2 * M)) * |(y_k (ns i)) x| := by
          rw [hsub]
          have hsub_cont : Continuous fun τ : ℝ ↦ g_k (ns i) x τ - g x τ :=
            ((hg_k (ns i)).continuous_right x hx).sub (hg.continuous_right x hx)
          have hsub_le : ∀ τ ∈ uIcc (0 : ℝ) ((y_k (ns i)) x),
              |g_k (ns i) x τ - g x τ| ≤ ε / (2 * M) :=
            fun τ hτ ↦ by rw [abs_sub_comm]; exact (hunif_i τ (hsub_uIcc hτ)).le
          rcases le_total 0 ((y_k (ns i)) x) with h0 | h0
          · rw [abs_of_nonneg h0]
            calc |∫ τ in (0 : ℝ)..((y_k (ns i)) x), (g_k (ns i) x τ - g x τ)| ≤
                  ∫ τ in (0 : ℝ)..((y_k (ns i)) x), |g_k (ns i) x τ - g x τ| :=
                intervalIntegral.abs_integral_le_integral_abs h0
              _ ≤ ∫ _ in (0 : ℝ)..((y_k (ns i)) x), (ε / (2 * M)) :=
                intervalIntegral.integral_mono_on h0 (hsub_cont.abs.intervalIntegrable _ _)
                  intervalIntegrable_const fun τ hτ ↦ hsub_le τ (uIcc_of_le h0 ▸ hτ)
              _ = (ε / (2 * M)) * (y_k (ns i)) x := by
                rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
          · rw [abs_of_nonpos h0, intervalIntegral.integral_symm, abs_neg]
            calc |∫ τ in ((y_k (ns i)) x)..0, (g_k (ns i) x τ - g x τ)| ≤
                  ∫ τ in ((y_k (ns i)) x)..0, |g_k (ns i) x τ - g x τ| :=
                intervalIntegral.abs_integral_le_integral_abs h0
              _ ≤ ∫ _ in ((y_k (ns i)) x)..0, (ε / (2 * M)) :=
                intervalIntegral.integral_mono_on h0 (hsub_cont.abs.intervalIntegrable _ _)
                  intervalIntegrable_const fun τ hτ ↦ hsub_le τ (uIcc_of_ge h0 ▸ hτ)
              _ = (ε / (2 * M)) * -(y_k (ns i)) x := by
                rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, mul_comm]
        have hterm1' : |nemytskiiPrimitive (g_k (ns i)) x ((y_k (ns i)) x) -
            nemytskiiPrimitive g x ((y_k (ns i)) x)| < ε / 2 :=
          (hterm1.trans_lt (mul_lt_mul_of_pos_left (abs_lt.mpr hmem_i)
            (div_pos hε (by positivity)))).trans_eq (by field_simp [hM_pos.ne'])
        have hsum_le : |y x| + |(y_k (ns i)) x| ≤ M := by
          rw [Real.dist_eq] at hdist_i
          have := (abs_sub_abs_le_abs_sub ((y_k (ns i)) x) (y x)).trans
            (hdist_i.le.trans (min_le_left 1 _))
          dsimp only [M]; linarith
        have hcoeff_le : a₁ + a₂ * (|y x| + |(y_k (ns i)) x|) ^ (q - 1) ≤ B + 1 := by
          have h1 : a₁ + a₂ * (|y x| + |(y_k (ns i)) x|) ^ (q - 1) ≤ B := by
            dsimp only [B]; gcongr; exact hg.nonneg_a₂
          linarith
        have hterm2 : |nemytskiiPrimitive g x ((y_k (ns i)) x) -
            nemytskiiPrimitive g x (y x)| < ε / 2 := by
          calc |nemytskiiPrimitive g x ((y_k (ns i)) x) - nemytskiiPrimitive g x (y x)| ≤
                (a₁ + a₂ * (|y x| + |(y_k (ns i)) x|) ^ (q - 1)) * |(y_k (ns i)) x - y x| :=
              abs_nemytskiiPrimitive_sub_le hg hx (y x) ((y_k (ns i)) x)
            _ ≤ (B + 1) * |(y_k (ns i)) x - y x| :=
              mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
            _ < (B + 1) * η := mul_lt_mul_of_pos_left hdist_i hB_pos
            _ ≤ (B + 1) * (ε / (2 * (B + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le
            _ = ε / 2 := by field_simp [hB_pos.ne']
        rw [Real.dist_eq]
        exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hterm1' hterm2).trans_eq (add_halves ε))
      exact ⟨hg_lim, hG_lim⟩
    exact ⟨hpt.mono fun _ h ↦ h.1, hpt.mono fun _ h ↦ h.2⟩
  exact ⟨tendsto_Lp_finite_of_tendstoInMeasure hpq'_one ENNReal.ofReal_ne_top
      (fun k ↦ aestronglyMeasurable_comp (hg_k k) (Lp.aestronglyMeasurable (y_k k)))
      (memLp_nemytskii_conj hg hΩ y) hg_ui
      (tendstoInMeasure_of_subseq_ae hy_meas
        (fun k ↦ aestronglyMeasurable_comp (hg_k k) (Lp.aestronglyMeasurable (y_k k)))
        fun ns hns hae ↦ (hsubseq_ae ns hns hae).1),
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun k ↦ aestronglyMeasurable_nemytskiiPrimitive (hg_k k) (Lp.aestronglyMeasurable (y_k k)))
      (memLp_one_iff_integrable.mpr (integrable_nemytskiiPrimitive hg hΩ y)) hG_ui
      (tendstoInMeasure_of_subseq_ae hy_meas
        (fun k ↦ aestronglyMeasurable_nemytskiiPrimitive (hg_k k) (Lp.aestronglyMeasurable (y_k k)))
        fun ns hns hae ↦ (hsubseq_ae ns hns hae).2)⟩

/-- The *Nemytskii potential* `Ψ(u) := ∫ x in Ω, nemytskiiPrimitive g x ((ι u) x)` for a
nonlinearity `g` and bounded linear map
`ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)`. -/
noncomputable def nemytskiiPotential {Ω : Set E} {q : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)]
    (g : E → ℝ → ℝ) (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (u : V) : ℝ :=
  ∫ x in Ω, nemytskiiPrimitive g x ((ι u) x)

/-- Definitional expansion of `MeasureTheory.PDE.nemytskiiPotential`. -/
theorem nemytskiiPotential_def {Ω : Set E} {q : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)]
    (g : E → ℝ → ℝ) (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (u : V) :
    nemytskiiPotential g ι u = ∫ x in Ω, nemytskiiPrimitive g x ((ι u) x) := rfl

private lemma eLpNorm_ofReal_toReal_eq {p : ℝ} (hp : 0 < p) {μ : Measure E} {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private lemma holder_integral_mul {q : ℝ} (hq : 1 < q) {μ : Measure E} {f₁ f₂ : E → ℝ}
    (hm1 : MemLp f₁ (ENNReal.ofReal (q / (q - 1))) μ) (hm2 : MemLp f₂ (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ f₁ x * f₂ x) μ ∧
    |∫ x, f₁ x * f₂ x ∂μ| ≤
      ENNReal.toReal (eLpNorm f₁ (ENNReal.ofReal (q / (q - 1))) μ) *
        ENNReal.toReal (eLpNorm f₂ (ENNReal.ofReal q) μ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q / (q - 1) := div_pos hq0 (sub_pos.mpr hq)
  have hpq : (q / (q - 1)).HolderConjugate q := (holderConjugate_conjExponent hq).symm
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (q / (q - 1))) (ENNReal.ofReal q) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hq'0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hpq.inv_add_inv_eq_one,
      ENNReal.ofReal_one]; simp⟩
  refine ⟨hm1.integrable_mul hm2, ?_⟩
  calc |∫ x, f₁ x * f₂ x ∂μ| ≤ ∫ x, |f₁ x * f₂ x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, ‖f₁ x‖ * ‖f₂ x‖ ∂μ := by simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ (∫ x, ‖f₁ x‖ ^ (q / (q - 1)) ∂μ) ^ (1 / (q / (q - 1))) *
        (∫ x, ‖f₂ x‖ ^ q ∂μ) ^ (1 / q) := integral_mul_norm_le_Lp_mul_Lq hpq hm1 hm2
    _ = ENNReal.toReal (eLpNorm f₁ (ENNReal.ofReal (q / (q - 1))) μ) *
        ENNReal.toReal (eLpNorm f₂ (ENNReal.ofReal q) μ) := by
      rw [eLpNorm_ofReal_toReal_eq hq'0 hm1, eLpNorm_ofReal_toReal_eq hq0 hm2]

private lemma holder_integral_nemytskii_mul {g : E → ℝ → ℝ} {Ω : Set E} {q a₁ a₂ : ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (f₁ f₂ : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) :
    Integrable (fun x ↦ g x (f₁ x) * f₂ x) (volume.restrict Ω) ∧
    |∫ x in Ω, g x (f₁ x) * f₂ x| ≤
      ENNReal.toReal (eLpNorm (fun x ↦ g x (f₁ x)) (ENNReal.ofReal (q / (q - 1)))
        (volume.restrict Ω)) * ‖f₂‖ := by
  simpa only [Lp.norm_def] using
    holder_integral_mul hg.one_lt_q (memLp_nemytskii_conj hg hΩ f₁) (Lp.memLp f₂)

private lemma abs_integral_nemytskii_sub_mul_le {g₁ g₂ : E → ℝ → ℝ} {Ω : Set E} {q a₁ a₂ : ℝ}
    (hg₁ : IsCaratheodoryNemytskii g₁ Ω q a₁ a₂) (hg₂ : IsCaratheodoryNemytskii g₂ Ω q a₁ a₂)
    (hΩ : volume Ω < ⊤) (f₁ f₂ w : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) :
    |(∫ x in Ω, g₁ x (f₁ x) * w x) - (∫ x in Ω, g₂ x (f₂ x) * w x)| ≤
      ENNReal.toReal (eLpNorm (fun x ↦ g₁ x (f₁ x) - g₂ x (f₂ x))
        (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω)) * ‖w‖ := by
  rw [← integral_sub (holder_integral_nemytskii_mul hg₁ hΩ f₁ w).1
    (holder_integral_nemytskii_mul hg₂ hΩ f₂ w).1]
  have heq : (fun x ↦ g₁ x (f₁ x) * w x - g₂ x (f₂ x) * w x) =
      fun x ↦ (g₁ x (f₁ x) - g₂ x (f₂ x)) * w x := by ext x; ring
  rw [heq]
  have hh := (holder_integral_mul hg₁.one_lt_q
    ((memLp_nemytskii_conj hg₁ hΩ f₁).sub (memLp_nemytskii_conj hg₂ hΩ f₂)) (Lp.memLp w)).2
  dsimp only [Pi.sub_apply] at hh; rw [← Lp.norm_def] at hh; exact hh

/-- The candidate Fréchet derivative `v ↦ ∫ x in Ω, g x ((ι u) x) * (ι v) x` of
`nemytskiiPotential g ι` at `u : V`, packaged as a continuous linear functional `V →L[ℝ] ℝ`. -/
noncomputable def nemytskiiPotentialDeriv {Ω : Set E} {q a₁ a₂ : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] (g : E → ℝ → ℝ)
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (u : V) : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x in Ω, g x ((ι u) x) * (ι v) x
      map_add' := fun v₁ v₂ ↦ by
        have hae : (fun x ↦ g x ((ι u) x) * (ι (v₁ + v₂)) x) =ᵐ[volume.restrict Ω]
            fun x ↦ g x ((ι u) x) * (ι v₁) x + g x ((ι u) x) * (ι v₂) x := by
          rw [map_add]; filter_upwards [Lp.coeFn_add (ι v₁) (ι v₂)] with x hx
          dsimp only [Pi.add_apply] at hx; rw [hx, mul_add]
        rw [integral_congr_ae hae, integral_add
          (holder_integral_nemytskii_mul hg hΩ (ι u) (ι v₁)).1
          (holder_integral_nemytskii_mul hg hΩ (ι u) (ι v₂)).1]
      map_smul' := fun c v ↦ by
        have hae : (fun x ↦ g x ((ι u) x) * (ι (c • v)) x) =ᵐ[volume.restrict Ω]
            fun x ↦ c * (g x ((ι u) x) * (ι v) x) := by
          rw [map_smul]; filter_upwards [Lp.coeFn_smul c (ι v)] with x hx
          dsimp only [Pi.smul_apply] at hx; rw [hx]; ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι u) x)) (ENNReal.ofReal (q / (q - 1)))
      (volume.restrict Ω)) * ‖ι‖)
    fun v ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ x in Ω, g x ((ι u) x) * (ι v) x| ≤
            ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι u) x)) (ENNReal.ofReal (q / (q - 1)))
              (volume.restrict Ω)) * ‖ι v‖ := (holder_integral_nemytskii_mul hg hΩ (ι u) (ι v)).2
        _ ≤ ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι u) x)) (ENNReal.ofReal (q / (q - 1)))
              (volume.restrict Ω)) * (‖ι‖ * ‖v‖) := by gcongr; exact ι.le_opNorm v
        _ = ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι u) x)) (ENNReal.ofReal (q / (q - 1)))
              (volume.restrict Ω)) * ‖ι‖ * ‖v‖ := by ring

/-- Evaluation of `MeasureTheory.PDE.nemytskiiPotentialDeriv` on a direction `v : V`. -/
@[simp] theorem nemytskiiPotentialDeriv_apply {Ω : Set E} {q a₁ a₂ : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] (g : E → ℝ → ℝ)
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (u v : V) :
    nemytskiiPotentialDeriv g hg hΩ ι u v = ∫ x in Ω, g x ((ι u) x) * (ι v) x := rfl

/-- Fréchet differentiability of `MeasureTheory.PDE.nemytskiiPotential` at every `u : V`. -/
theorem hasFDerivAt_nemytskiiPotential {Ω : Set E} {q a₁ a₂ : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] {g : E → ℝ → ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (u : V) :
    HasFDerivAt (nemytskiiPotential g ι) (nemytskiiPotentialDeriv g hg hΩ ι u) u := by
  let μ := volume.restrict Ω
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ⟩
  have hq0 : 0 < q := zero_lt_one.trans hg.one_lt_q; have hq1 : 0 < q - 1 := sub_pos.mpr hg.one_lt_q
  let q' := q / (q - 1); have hq'0 : 0 < q' := div_pos hq0 hq1
  have hpq' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q' :=
    ENNReal.one_le_ofReal.mpr ((one_le_div hq1).mpr (by linarith))
  have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    rw [← Real.rpow_one_add' zero_le_two (by linarith : (1 : ℝ) + (q - 1) ≠ 0)]; ring_nf
  have hosc_meas_of : ∀ w : Lp ℝ (ENNReal.ofReal q) μ,
      AEStronglyMeasurable (fun x ↦ ∫ s in (0 : ℝ)..1,
        |g x ((ι u) x + s * w x) - g x ((ι u) x)|) μ := fun w ↦ by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ ↦ (aestronglyMeasurable_const (b := (1 : ℝ) / ((n : ℝ) + 1))).mul
        (Finset.aestronglyMeasurable_sum (Finset.range (n + 1)) fun k _ ↦
          ((aestronglyMeasurable_comp hg ((Lp.aestronglyMeasurable (ι u)).add
            ((aestronglyMeasurable_const (b := (k : ℝ) / ((n : ℝ) + 1))).mul
              (Lp.aestronglyMeasurable w)))).sub
            (aestronglyMeasurable_comp hg (Lp.aestronglyMeasurable (ι u)))).norm)) ?_
    filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
    simpa only [Finset.sum_apply, Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      id_eq, Real.norm_eq_abs, smul_eq_mul] using
      riemann_sum_tendsto_interval_integral (((hg.continuous_right x hx).comp
        ((continuous_const (y := (ι u) x)).add
          (continuous_id.mul (continuous_const (y := w x))))).sub
        (continuous_const (y := g x ((ι u) x)))).abs
  have hosc_pt_bound : ∀ (w : Lp ℝ (ENNReal.ofReal q) μ) {x : E}, x ∈ Ω →
      (∫ s in (0 : ℝ)..1, |g x ((ι u) x + s * w x) - g x ((ι u) x)|) ≤
        (2 * a₁ + a₂ * (2 : ℝ) ^ q * |(ι u) x| ^ (q - 1)) +
          a₂ * (2 : ℝ) ^ (q - 1) * |w x| ^ (q - 1) := by
    intro w x hx; have ha₁ := hg.nonneg_a₁; have ha₂ := hg.nonneg_a₂
    have hcont_s : Continuous fun τ : ℝ ↦ |g x ((ι u) x + τ * w x) - g x ((ι u) x)| :=
      (((hg.continuous_right x hx).comp
        (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const).abs
    have h2 : ∫ τ in (0 : ℝ)..1, |g x ((ι u) x + τ * w x) - g x ((ι u) x)| ≤
        ∫ _ in (0 : ℝ)..1, ((2 * a₁ + a₂ * (2 : ℝ) ^ q * |(ι u) x| ^ (q - 1)) +
          a₂ * (2 : ℝ) ^ (q - 1) * |w x| ^ (q - 1)) := by
      refine intervalIntegral.integral_mono_on zero_le_one (hcont_s.intervalIntegrable 0 1)
        intervalIntegrable_const fun τ hτ ↦ ?_
      have habs_τ : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
      have htri : |(ι u) x + τ * w x| ≤ |(ι u) x| + |w x| :=
        (abs_add_le _ _).trans (by
          rw [abs_mul]; exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) habs_τ) _)
      have hrp := rpow_add_le_two_rpow (abs_nonneg ((ι u) x)) (abs_nonneg (w x)) hq1.le
      have htwo_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := Real.one_le_rpow (by norm_num) hq1.le
      calc |g x ((ι u) x + τ * w x) - g x ((ι u) x)| ≤
            |g x ((ι u) x + τ * w x)| + |g x ((ι u) x)| := abs_sub _ _
        _ ≤ (a₁ + a₂ * |(ι u) x + τ * w x| ^ (q - 1)) + (a₁ + a₂ * |(ι u) x| ^ (q - 1)) :=
          add_le_add (hg.growth x hx _) (hg.growth x hx _)
        _ ≤ (a₁ + a₂ * (|(ι u) x| + |w x|) ^ (q - 1)) + (a₁ + a₂ * |(ι u) x| ^ (q - 1)) := by gcongr
        _ ≤ (a₁ + a₂ * ((2 : ℝ) ^ (q - 1) * (|(ι u) x| ^ (q - 1) + |w x| ^ (q - 1)))) +
            (a₁ + a₂ * (2 : ℝ) ^ (q - 1) * |(ι u) x| ^ (q - 1)) := by
          have hmul_le : a₂ * |(ι u) x| ^ (q - 1) ≤
              a₂ * (2 : ℝ) ^ (q - 1) * |(ι u) x| ^ (q - 1) := by
            have := mul_le_mul_of_nonneg_left htwo_ge ha₂
            nlinarith [Real.rpow_nonneg (abs_nonneg ((ι u) x)) (q - 1)]
          gcongr
        _ = (2 * a₁ + a₂ * (2 : ℝ) ^ q * |(ι u) x| ^ (q - 1)) +
              a₂ * (2 : ℝ) ^ (q - 1) * |w x| ^ (q - 1) := by rw [h2q]; ring
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using h2
  have hpow_memLp : ∀ w : Lp ℝ (ENNReal.ofReal q) μ,
      MemLp (fun x ↦ |w x| ^ (q - 1)) (ENNReal.ofReal q') μ := fun w ↦
    memLp_of_integrable_norm_rpow hq'0
      ((Lp.aestronglyMeasurable w).norm.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
      ((integrable_norm_rpow_of_lp hq0 w).congr (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
          Real.norm_eq_abs, show (q - 1) * q' = q by dsimp only [q']; field_simp [hq1.ne'] ]))
  let base : E → ℝ := fun x ↦ 2 * a₁ + a₂ * (2 : ℝ) ^ q * |(ι u) x| ^ (q - 1)
  have hbase_mem : MemLp base (ENNReal.ofReal q') μ :=
    (memLp_const (2 * a₁)).add ((hpow_memLp (ι u)).const_mul (a₂ * (2 : ℝ) ^ q))
  have hosc_memLp : ∀ w : Lp ℝ (ENNReal.ofReal q) μ,
      MemLp (fun x ↦ ∫ s in (0 : ℝ)..1, |g x ((ι u) x + s * w x) - g x ((ι u) x)|)
        (ENNReal.ofReal q') μ := fun w ↦ by
    refine (hbase_mem.add ((hpow_memLp w).const_mul (a₂ * (2 : ℝ) ^ (q - 1)))).mono'
      (hosc_meas_of w) ?_
    filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)]
    exact hosc_pt_bound w hx
  rw [hasFDerivAt_iff_tendsto]
  have hrem_bound : ∀ h : V,
      ‖nemytskiiPotential g ι (u + h) - nemytskiiPotential g ι u -
        nemytskiiPotentialDeriv g hg hΩ ι u h‖ ≤
      ‖ι‖ * ENNReal.toReal (eLpNorm (fun x ↦ ∫ s in (0 : ℝ)..1,
        |g x ((ι u) x + s * (ι h) x) - g x ((ι u) x)|) (ENNReal.ofReal q') μ) * ‖h‖ := fun h ↦ by
    rw [Real.norm_eq_abs, nemytskiiPotential_def, nemytskiiPotential_def,
      nemytskiiPotentialDeriv_apply]
    have hae_add : (fun x ↦ nemytskiiPrimitive g x ((ι (u + h)) x)) =ᵐ[μ]
        fun x ↦ nemytskiiPrimitive g x ((ι u) x + (ι h) x) := by
      rw [map_add]; filter_upwards [Lp.coeFn_add (ι u) (ι h)] with x hx
      dsimp only [Pi.add_apply] at hx; rw [hx]
    have hint_uh := (integrable_nemytskiiPrimitive hg hΩ (ι (u + h))).congr hae_add
    rw [integral_congr_ae hae_add]
    have hsub_all : (∫ x, nemytskiiPrimitive g x ((ι u) x + (ι h) x) ∂μ) -
        (∫ x, nemytskiiPrimitive g x ((ι u) x) ∂μ) - (∫ x, g x ((ι u) x) * (ι h) x ∂μ) =
        ∫ x, (nemytskiiPrimitive g x ((ι u) x + (ι h) x) -
          nemytskiiPrimitive g x ((ι u) x) - g x ((ι u) x) * (ι h) x) ∂μ := by
      rw [← integral_sub hint_uh (integrable_nemytskiiPrimitive hg hΩ (ι u))]
      exact (integral_sub (hint_uh.sub (integrable_nemytskiiPrimitive hg hΩ (ι u)))
        (holder_integral_nemytskii_mul hg hΩ (ι u) (ι h)).1).symm
    change |(∫ x, nemytskiiPrimitive g x ((ι u) x + (ι h) x) ∂μ) -
        (∫ x, nemytskiiPrimitive g x ((ι u) x) ∂μ) -
        (∫ x, g x ((ι u) x) * (ι h) x ∂μ)| ≤ _
    rw [hsub_all]
    let osc : E → ℝ := fun x ↦ ∫ s in (0 : ℝ)..1, |g x ((ι u) x + s * (ι h) x) - g x ((ι u) x)|
    have hpt_bound : ∀ᵐ x ∂μ,
        |nemytskiiPrimitive g x ((ι u) x + (ι h) x) - nemytskiiPrimitive g x ((ι u) x) -
          g x ((ι u) x) * (ι h) x| ≤ osc x * |(ι h) x| := by
      filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
      have hc1 : Continuous fun s : ℝ ↦ g x ((ι u) x + s * (ι h) x) * (ι h) x :=
        ((hg.continuous_right x hx).comp
          (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
      have hftc : nemytskiiPrimitive g x ((ι u) x + (ι h) x) - nemytskiiPrimitive g x ((ι u) x) =
          ∫ s in (0 : ℝ)..1, g x ((ι u) x + s * (ι h) x) * (ι h) x := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun τ ↦ nemytskiiPrimitive g x ((ι u) x + τ * (ι h) x))
              (g x ((ι u) x + s * (ι h) x) * (ι h) x) s := fun s _ ↦ by
          have h1 := hasDerivAt_nemytskiiPrimitive hg hx ((ι u) x + s * (ι h) x)
          have h2 : HasDerivAt (fun τ ↦ (ι u) x + τ * (ι h) x) ((ι h) x) s := by
            simpa using ((hasDerivAt_id s).mul_const ((ι h) x)).const_add ((ι u) x)
          simpa [Function.comp_def] using h1.comp s h2
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hc1.intervalIntegrable 0 1)).symm
      rw [hftc]
      have hconst_int : g x ((ι u) x) * (ι h) x = ∫ _ in (0 : ℝ)..1, g x ((ι u) x) * (ι h) x := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      conv_lhs => rw [hconst_int]
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) intervalIntegrable_const]
      calc |∫ s in (0 : ℝ)..1, (g x ((ι u) x + s * (ι h) x) * (ι h) x - g x ((ι u) x) * (ι h) x)| ≤
            ∫ s in (0 : ℝ)..1, |g x ((ι u) x + s * (ι h) x) * (ι h) x - g x ((ι u) x) * (ι h) x| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ = osc x * |(ι h) x| := by
          dsimp only [osc]; rw [← intervalIntegral.integral_mul_const]
          congr 1; ext s; rw [← sub_mul, abs_mul]
    have hholder_osc := holder_integral_mul hg.one_lt_q (hosc_memLp (ι h)) (Lp.memLp (ι h)).abs
    have hosc_nn : ∀ᵐ x ∂μ, 0 ≤ osc x * |(ι h) x| := Eventually.of_forall fun x ↦
      mul_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
        (abs_nonneg _)
    calc |∫ x, (nemytskiiPrimitive g x ((ι u) x + (ι h) x) - nemytskiiPrimitive g x ((ι u) x) -
          g x ((ι u) x) * (ι h) x) ∂μ| ≤
          ∫ x, |nemytskiiPrimitive g x ((ι u) x + (ι h) x) -
            nemytskiiPrimitive g x ((ι u) x) - g x ((ι u) x) * (ι h) x| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x, osc x * |(ι h) x| ∂μ :=
        integral_mono_ae ((hint_uh.sub (integrable_nemytskiiPrimitive hg hΩ (ι u))).sub
          (holder_integral_nemytskii_mul hg hΩ (ι u) (ι h)).1).abs hholder_osc.1 hpt_bound
      _ = |∫ x, osc x * |(ι h) x| ∂μ| := (abs_of_nonneg (integral_nonneg_of_ae hosc_nn)).symm
      _ ≤ ENNReal.toReal (eLpNorm osc (ENNReal.ofReal q') μ) *
          ENNReal.toReal (eLpNorm (fun x ↦ |(ι h) x|) (ENNReal.ofReal q) μ) := hholder_osc.2
      _ = ENNReal.toReal (eLpNorm osc (ENNReal.ofReal q') μ) * ‖ι h‖ := by
        simp only [← Real.norm_eq_abs, Lp.norm_def]
        rw [eLpNorm_norm]
        exact Lp.aestronglyMeasurable (ι h)
      _ ≤ ENNReal.toReal (eLpNorm osc (ENNReal.ofReal q') μ) * (‖ι‖ * ‖h‖) := by
        gcongr; exact ι.le_opNorm h
      _ = ‖ι‖ * ENNReal.toReal (eLpNorm osc (ENNReal.ofReal q') μ) * ‖h‖ := by ring
  have hosc_tendsto : Tendsto (fun h : V ↦ ‖ι‖ * ENNReal.toReal (eLpNorm (fun x ↦
      ∫ s in (0 : ℝ)..1, |g x ((ι u) x + s * (ι h) x) - g x ((ι u) x)|)
      (ENNReal.ofReal q') μ)) (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [Metric.nhds_basis_ball.eventually_iff]
    by_contra! hnot
    choose h_k hh_k_dist hh_k_ge using fun n : ℕ ↦ hnot ((1 : ℝ) / (n + 1 : ℝ)) (by positivity)
    have hh_k : Tendsto h_k atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn ↦ (hh_k_dist n).trans_le ?_⟩
      rw [one_div_le (by positivity) hδ]
      exact (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)).le
    have hseq_lim : Tendsto (fun k : ℕ ↦ ‖ι‖ * ENNReal.toReal (eLpNorm (fun x ↦
        ∫ s in (0 : ℝ)..1, |g x ((ι u) x + s * (ι (h_k k)) x) - g x ((ι u) x)|)
        (ENNReal.ofReal q') μ)) atTop (𝓝 0) := by
      refine tendsto_const_mul_eLpNorm_toReal_zero ‖ι‖ ?_
      let F_k : ℕ → E → ℝ := fun k x ↦
        ∫ s in (0 : ℝ)..1, |g x ((ι u) x + s * (ι (h_k k)) x) - g x ((ι u) x)|
      have hιh : Tendsto (fun k ↦ ι (h_k k)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (ι.continuous.tendsto 0).comp hh_k
      have hy_eLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k ↦ ι (h_k k)) 0).mp hιh
      have hy_meas : TendstoInMeasure μ (fun k (x : E) ↦ (ι (h_k k)) x) atTop 0 :=
        (tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hq0).ne' hy_eLp).congr'
          (Eventually.of_forall fun _ ↦ EventuallyEq.rfl) (Lp.coeFn_zero _ _ _)
      have hq_ui_t := unifIntegrable_iff_tendsto.mp (unifIntegrable_of_tendsto_Lp
        (ENNReal.one_le_ofReal.mpr hg.one_lt_q.le) ENNReal.ofReal_ne_top
        (fun k ↦ Lp.memLp (ι (h_k k))) (Lp.memLp 0) hy_eLp)
      have hF_ui : UnifIntegrable F_k (ENNReal.ofReal q') μ := by
        rw [unifIntegrable_iff_tendsto]
        have hbase_ui : Tendsto (fun ε : ℝ≥0∞ ↦
            ⨆ (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
              eLpNorm base (ENNReal.ofReal q') (μ.restrict s)) (𝓝 0) (𝓝 0) := by
          simpa using unifIntegrable_iff_tendsto.mp
            (unifIntegrable_const (ι := Unit) hpq' ENNReal.ofReal_ne_top hbase_mem)
        refine tendsto_nhds_bot_mono (f := fun ε : ℝ≥0∞ ↦
          (⨆ (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
            eLpNorm base (ENNReal.ofReal q') (μ.restrict s)) +
          ENNReal.ofReal (a₂ * (2 : ℝ) ^ (q - 1)) *
            (⨆ (k : ℕ) (s : Set E) (_ : MeasurableSet s) (_ : μ s ≤ ε),
              eLpNorm (fun x ↦ (ι (h_k k)) x) (ENNReal.ofReal q) (μ.restrict s)) ^ (q - 1)) ?_
          (Eventually.of_forall fun ε ↦ iSup_le fun k ↦ iSup_le fun s ↦ iSup_le fun _ ↦
            iSup_le fun hsε ↦ ?_)
        · rw [bot_eq_zero]
          simpa only [add_zero, Function.comp_def] using Tendsto.add hbase_ui
            ((ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
              ENNReal.ofReal_ne_top hq1).comp hq_ui_t)
        · have ha₁ := hg.nonneg_a₁; have ha₂ := hg.nonneg_a₂
          have hstep1 := (eLpNorm_mono_eNorm_ae (μ := μ.restrict s)
            (g := fun x ↦ base x + a₂ * (2 : ℝ) ^ (q - 1) * |(ι (h_k k)) x| ^ (q - 1))
            (hosc_meas_of (ι (h_k k))).restrict
            (by filter_upwards [ae_restrict_of_ae (ae_restrict_mem hg.measurableSet)] with x hx
                have hbase_nn : 0 ≤ base x := by dsimp only [base]; positivity
                rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
                rw [Real.norm_eq_abs,
                  abs_of_nonneg (intervalIntegral.integral_nonneg
                    zero_le_one fun _ _ ↦ abs_nonneg _),
                  Real.norm_of_nonneg (by positivity)]
                exact hosc_pt_bound (ι (h_k k)) hx)).trans
            (eLpNorm_add_le (μ := μ.restrict s) hpq')
          refine hstep1.trans (add_le_add
            (le_iSup₂_of_le s ‹MeasurableSet s› (le_iSup_of_le hsε le_rfl)) ?_)
          change eLpNorm ((a₂ * (2 : ℝ) ^ (q - 1)) • fun x ↦ |(ι (h_k k)) x| ^ (q - 1))
            (ENNReal.ofReal q') (μ.restrict s) ≤ _
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
            eLpNorm_abs_rpow_sub_one hg.one_lt_q (Lp.aestronglyMeasurable (ι (h_k k))).restrict]
          gcongr; exact le_iSup₂_of_le k s (le_iSup₂_of_le ‹MeasurableSet s› hsε le_rfl)
      have hF_in_meas : TendstoInMeasure μ F_k atTop 0 :=
        tendstoInMeasure_of_subseq_ae hy_meas (fun k ↦ hosc_meas_of (ι (h_k k))) fun ns hns hae ↦ by
          filter_upwards [ae_restrict_mem hg.measurableSet, hae] with x hx hxlim
          have hcont_x := hg.continuous_right x hx
          obtain ⟨N, hN⟩ := eventually_atTop.mp (by
            filter_upwards [Metric.tendsto_nhds.mp hxlim 1 zero_lt_one] with i hi
            simpa [Real.dist_eq] using hi.le)
          obtain ⟨MK, hMK⟩ := (isCompact_Icc (a := (ι u) x - 1)
            (b := (ι u) x + 1)).exists_bound_of_continuousOn hcont_x.continuousOn
          simp only [Real.norm_eq_abs] at hMK
          have htail : Tendsto (fun m ↦ F_k (ns (m + N)) x) atTop
              (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
            refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
              (bound := fun _ ↦ 2 * max MK 0)
              (Eventually.of_forall fun m ↦ (((hcont_x.comp
                (continuous_const.add (continuous_id.mul continuous_const))).sub
                continuous_const).abs).aestronglyMeasurable)
              (Eventually.of_forall fun m ↦ ?_) intervalIntegrable_const ?_
            · filter_upwards with s hs
              rw [uIoc_of_le zero_le_one, mem_Ioc] at hs
              have habs_s : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
              have hprod : |s * (ι (h_k (ns (m + N)))) x| ≤ 1 := by
                rw [abs_mul]
                calc |s| * |(ι (h_k (ns (m + N)))) x| ≤ 1 * 1 :=
                      mul_le_mul habs_s (hN (m + N) (Nat.le_add_left N m)) (abs_nonneg _)
                        zero_le_one
                  _ = 1 := one_mul 1
              rw [abs_le] at hprod; rw [Real.norm_eq_abs, abs_abs]
              exact (abs_sub _ _).trans ((add_le_add
                (hMK _ ⟨by linarith [hprod.1], by linarith [hprod.2]⟩)
                (hMK _ ⟨by linarith, by linarith⟩)).trans (by linarith [le_max_left MK 0]))
            · filter_upwards with s _
              have hlim_s : Tendsto (fun m ↦ (ι u) x + s * (ι (h_k (ns (m + N)))) x) atTop
                  (𝓝 ((ι u) x)) := by
                simpa only [Function.comp_def, Pi.zero_apply, mul_zero, add_zero] using
                  (tendsto_const_nhds (x := (ι u) x)).add
                    ((tendsto_const_nhds (x := s)).mul (hxlim.comp (tendsto_add_atTop_nat N)))
              simpa only [Function.comp_def, sub_self, abs_zero] using
                (((hcont_x.tendsto ((ι u) x)).comp hlim_s).sub
                  (tendsto_const_nhds (x := g x ((ι u) x)))).abs
          simp only [intervalIntegral.integral_zero] at htail
          exact (tendsto_add_atTop_iff_nat N).mp htail
      simpa only [F_k, sub_zero] using tendsto_Lp_finite_of_tendstoInMeasure hpq'
        ENNReal.ofReal_ne_top (fun k ↦ hosc_meas_of (ι (h_k k))) MemLp.zero hF_ui hF_in_meas
    obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hseq_lim ε hε)
    exact (hK K le_rfl).not_ge (hh_k_ge K)
  rw [Metric.tendsto_nhds]; intro ε hε; rw [Metric.nhds_basis_ball.eventually_iff]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    (Metric.tendsto_nhds.mp hosc_tendsto (ε / 2) (half_pos hε))
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hc_le : ‖ι‖ * ENNReal.toReal (eLpNorm (fun x ↦ ∫ s in (0 : ℝ)..1,
      |g x ((ι u) x + s * (ι (x' - u)) x) - g x ((ι u) x)|) (ENNReal.ofReal q') μ) ≤ ε / 2 := by
    have hdist := hδ (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hx'))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist; exact hdist.le
  calc ‖x' - u‖⁻¹ * ‖nemytskiiPotential g ι x' - nemytskiiPotential g ι u -
        nemytskiiPotentialDeriv g hg hΩ ι u (x' - u)‖ ≤
        ‖x' - u‖⁻¹ * ((‖ι‖ * ENNReal.toReal (eLpNorm (fun x ↦ ∫ s in (0 : ℝ)..1,
          |g x ((ι u) x + s * (ι (x' - u)) x) - g x ((ι u) x)|)
          (ENNReal.ofReal q') μ)) * ‖x' - u‖) :=
      mul_le_mul_of_nonneg_left (by simpa [add_sub_cancel] using hrem_bound (x' - u))
        (inv_nonneg.mpr (norm_nonneg _))
    _ ≤ ‖x' - u‖⁻¹ * ((ε / 2) * ‖x' - u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _))
        (inv_nonneg.mpr (norm_nonneg _))
    _ ≤ ε / 2 := by
      by_cases hxu : ‖x' - u‖ = 0
      · rw [hxu]; norm_num; exact (half_pos hε).le
      · rw [mul_comm (ε / 2), ← mul_assoc, inv_mul_cancel₀ hxu, one_mul]
    _ < ε := half_lt_self hε

/-- Exact Fréchet derivative of `MeasureTheory.PDE.nemytskiiPotential`. -/
theorem fderiv_nemytskiiPotential {Ω : Set E} {q a₁ a₂ : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] {g : E → ℝ → ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (u : V) :
    fderiv ℝ (nemytskiiPotential g ι) u = nemytskiiPotentialDeriv g hg hΩ ι u :=
  (hasFDerivAt_nemytskiiPotential hg hΩ ι u).fderiv

/-- Pointwise evaluation of the Fréchet derivative of `MeasureTheory.PDE.nemytskiiPotential`:
`fderiv ℝ (nemytskiiPotential g ι) u v = ∫ x in Ω, g x ((ι u) x) * (ι v) x`. -/
theorem fderiv_nemytskiiPotential_apply {Ω : Set E} {q a₁ a₂ : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] {g : E → ℝ → ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (u v : V) :
    fderiv ℝ (nemytskiiPotential g ι) u v = ∫ x in Ω, g x ((ι u) x) * (ι v) x := by
  rw [fderiv_nemytskiiPotential hg hΩ ι u, nemytskiiPotentialDeriv_apply]

/-- Continuous Fréchet differentiability (`C¹`) of `MeasureTheory.PDE.nemytskiiPotential`. -/
theorem contDiff_nemytskiiPotential {Ω : Set E} {q a₁ a₂ : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] {g : E → ℝ → ℝ}
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂) (hΩ : volume Ω < ⊤)
    (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) :
    ContDiff ℝ 1 (nemytskiiPotential g ι) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_nemytskiiPotential hg hΩ ι u).differentiableAt, ?_⟩
  rw [continuous_iff_seqContinuous]; intro u_k u hu
  have hfun : fderiv ℝ (nemytskiiPotential g ι) = nemytskiiPotentialDeriv g hg hΩ ι := by
    ext u v; exact fderiv_nemytskiiPotential_apply hg hΩ ι u v
  rw [hfun]
  have hvit := (tendsto_nemytskii_Lp_of_tendsto_Lp (g_k := fun _ ↦ g) hΩ (fun _ ↦ hg) hg
    (fun M _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by
      simpa using hε) ((ι.continuous.tendsto u).comp hu)).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_mul_eLpNorm_toReal_zero ‖ι‖ hvit) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) fun v ↦ ?_
  rw [sub_apply, Function.comp_apply, nemytskiiPotentialDeriv_apply,
    nemytskiiPotentialDeriv_apply, Real.norm_eq_abs]
  calc |(∫ x in Ω, g x ((ι (u_k k)) x) * (ι v) x) - (∫ x in Ω, g x ((ι u) x) * (ι v) x)| ≤
        ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι (u_k k)) x) - g x ((ι u) x))
          (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω)) * ‖ι v‖ :=
      abs_integral_nemytskii_sub_mul_le hg hg hΩ (ι (u_k k)) (ι u) (ι v)
    _ ≤ ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι (u_k k)) x) - g x ((ι u) x))
          (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω)) * (‖ι‖ * ‖v‖) := by
        gcongr; exact ι.le_opNorm v
    _ = ‖ι‖ * ENNReal.toReal (eLpNorm (fun x ↦ g x ((ι (u_k k)) x) - g x ((ι u) x))
          (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω)) * ‖v‖ := by ring

end Potential

/-! ### Joint weak-state and locally-uniform-control continuity -/

section WeakContinuity

variable {E V : Type*} [MeasureSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Joint weak-state and locally-uniform-control continuity of Nemytskii operators.**
If `ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)` is a compact operator on a real normed
space `V`, `u_k ⇀ u` weakly in `V`, and `g_k → g` uniformly on `Ω ×ˢ Set.Ioo (-M) M` for every
`M > 0` with uniform subcritical growth, then `∫ x in Ω, g_k x ((ι (u_k k)) x) * (ι v) x`
converges to `∫ x in Ω, g x ((ι u) x) * (ι v) x` for every `v : V`, and the Nemytskii potentials
`nemytskiiPotential (g_k k) ι (u_k k)` converge to `nemytskiiPotential g ι u`. -/
theorem tendsto_nemytskii_of_weak_of_tendstoUniformlyOn
    {Ω : Set E} {q a₁ a₂ : ℝ} [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q)] (hΩ : volume Ω < ⊤)
    (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (hι : IsCompactOperator ι)
    {g_k : ℕ → E → ℝ → ℝ} {g : E → ℝ → ℝ}
    (hg_k : ∀ k : ℕ, IsCaratheodoryNemytskii (g_k k) Ω q a₁ a₂)
    (hg : IsCaratheodoryNemytskii g Ω q a₁ a₂)
    (hunif : ∀ M > 0, TendstoUniformlyOn (fun k (p : E × ℝ) ↦ g_k k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop (Ω ×ˢ Ioo (-M) M))
    {u_k : ℕ → V} {u : V}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ V (u_k k)) atTop (𝓝 (toWeakSpace ℝ V u))) :
    (∀ v : V, Tendsto (fun k ↦ ∫ x in Ω, g_k k x ((ι (u_k k)) x) * (ι v) x) atTop
      (𝓝 (∫ x in Ω, g x ((ι u) x) * (ι v) x))) ∧
    Tendsto (fun k ↦ nemytskiiPotential (g_k k) ι (u_k k)) atTop
      (𝓝 (nemytskiiPotential g ι u)) := by
  have heval_weak : ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun k ↦ ℓ (u_k k)) atTop (𝓝 (ℓ u)) := fun ℓ ↦ by
    have : (WeakSpace.pairing ℝ V).IsWeak := WeakSpace.isWeak
    simpa [Function.comp_def, WeakSpace.pairing_apply_toWeakSpace_apply] using
      ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ V) ℓ).tendsto
        (toWeakSpace ℝ V u)).comp hu_weak
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun k : ℕ ↦ ContinuousLinearMap.apply ℝ ℝ (u_k k))
    fun ℓ ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (heval_weak ℓ) 1 zero_lt_one)
      let B₀ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        fun k ↦ ‖ℓ (u_k k)‖
      refine ⟨max B₀ (‖ℓ u‖ + 1), fun k ↦ ?_⟩
      by_cases hk : N ≤ k
      · have h1 := hN k hk; rw [Real.dist_eq] at h1
        have h2 := (abs_sub_abs_le_abs_sub (ℓ (u_k k)) (ℓ u)).trans h1.le
        rw [ContinuousLinearMap.apply_apply, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [le_max_right B₀ (|ℓ u| + 1)]
      · push Not at hk
        exact (Finset.le_sup' (fun j ↦ ‖ℓ (u_k j)‖)
          (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
  let R := max C' 0
  have hu_bdd : ∀ k : ℕ, ‖u_k k‖ ≤ R := fun k ↦ by
    by_cases hk0 : u_k k = 0
    · simp [hk0, R]
    · obtain ⟨ℓ, hℓ_norm, hℓ_x⟩ := exists_dual_vector ℝ (u_k k) (norm_ne_zero_iff.mpr hk0)
      have heq_norm : ‖u_k k‖ = ‖ℓ (u_k k)‖ := by rw [hℓ_x]; simp
      rw [heq_norm]
      exact ((ContinuousLinearMap.apply ℝ ℝ (u_k k)).le_opNorm ℓ).trans
        (by rw [hℓ_norm, mul_one]; exact (hC' k).trans (le_max_left C' 0))
  have hK : IsCompact (closure (ι '' Metric.closedBall (0 : V) R)) :=
    hι.isCompact_closure_image_closedBall R
  have hι_lim : Tendsto (fun k ↦ ι (u_k k)) atTop (𝓝 (ι u)) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨y, _, ms, hms, hy_lim⟩ := hK.tendsto_subseq fun i ↦
      subset_closure (mem_image_of_mem ι (Metric.mem_closedBall.mpr (by
        simpa [dist_zero_right] using hu_bdd (ns i))))
    have hy_eq : y = ι u := by
      by_contra hne
      obtain ⟨ℓ, _, hℓ_x⟩ :=
        exists_dual_vector ℝ (y - ι u) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have h_eq : ℓ y = ℓ (ι u) := tendsto_nhds_unique ((ℓ.continuous.tendsto y).comp hy_lim)
        ((heval_weak (ℓ ∘L ι)).comp (hns.comp hms.tendsto_atTop))
      have h0 : ℓ (y - ι u) = 0 := by rw [map_sub, h_eq, sub_self]
      simp only [hℓ_x, RCLike.ofReal_real_eq_id, id_eq, norm_eq_zero, sub_eq_zero] at h0
      exact hne h0
    exact ⟨ms, hy_eq ▸ hy_lim⟩
  obtain ⟨hvit_g, hvit_G⟩ := tendsto_nemytskii_Lp_of_tendsto_Lp hΩ hg_k hg hunif hι_lim
  let μ := volume.restrict Ω
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_rhs : Tendsto (fun k ↦ ‖ι v‖ * ENNReal.toReal (eLpNorm
        (fun x ↦ g_k k x ((ι (u_k k)) x) - g x ((ι u) x)) (ENNReal.ofReal (q / (q - 1))) μ))
        atTop (𝓝 0) := tendsto_const_mul_eLpNorm_toReal_zero ‖ι v‖ hvit_g
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, mul_comm ‖ι v‖]
    exact abs_integral_nemytskii_sub_mul_le (hg_k k) hg hΩ (ι (u_k k)) (ι u) (ι v)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_rhs : Tendsto (fun k ↦ 1 * ENNReal.toReal (eLpNorm
        (fun x ↦ nemytskiiPrimitive (g_k k) x ((ι (u_k k)) x) -
          nemytskiiPrimitive g x ((ι u) x)) 1 μ)) atTop (𝓝 0) :=
      tendsto_const_mul_eLpNorm_toReal_zero 1 hvit_G
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [one_mul, Real.norm_eq_abs, nemytskiiPotential_def, nemytskiiPotential_def,
      ← integral_sub (integrable_nemytskiiPrimitive (hg_k k) hΩ (ι (u_k k)))
        (integrable_nemytskiiPrimitive hg hΩ (ι u))]
    have hsub_meas : AEStronglyMeasurable
        (fun x ↦ nemytskiiPrimitive (g_k k) x ((ι (u_k k)) x) -
          nemytskiiPrimitive g x ((ι u) x)) μ :=
      (aestronglyMeasurable_nemytskiiPrimitive (hg_k k) (Lp.aestronglyMeasurable (ι (u_k k)))).sub
        (aestronglyMeasurable_nemytskiiPrimitive hg (Lp.aestronglyMeasurable (ι u)))
    have hle_abs : |∫ x in Ω, (nemytskiiPrimitive (g_k k) x ((ι (u_k k)) x) -
          nemytskiiPrimitive g x ((ι u) x))| ≤
          ∫ x in Ω, ‖nemytskiiPrimitive (g_k k) x ((ι (u_k k)) x) -
            nemytskiiPrimitive g x ((ι u) x)‖ :=
      abs_integral_le_integral_abs
    calc |∫ x in Ω, (nemytskiiPrimitive (g_k k) x ((ι (u_k k)) x) -
          nemytskiiPrimitive g x ((ι u) x))| ≤
          ∫ x in Ω, ‖nemytskiiPrimitive (g_k k) x ((ι (u_k k)) x) -
            nemytskiiPrimitive g x ((ι u) x)‖ := hle_abs
      _ = ENNReal.toReal (eLpNorm (fun x ↦ nemytskiiPrimitive (g_k k) x ((ι (u_k k)) x) -
            nemytskiiPrimitive g x ((ι u) x)) 1 μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hsub_meas,
          integral_eq_lintegral_of_nonneg_ae
            (f := fun x ↦ ‖nemytskiiPrimitive (g_k k) x ((ι (u_k k)) x) -
              nemytskiiPrimitive g x ((ι u) x)‖)
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub_meas.norm]
        congr 1; refine lintegral_congr fun x ↦ ?_; rw [ofReal_norm]

end WeakContinuity


end MeasureTheory.PDE
