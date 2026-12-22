/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PhaseReduction.DelayedCharacteristic
public import PaperLib.Dynamics.PhaseReduction.DelayedSpectrum
public import PaperLib.Dynamics.PhaseReduction.DelayedLocking
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Small-Delay Spectral Correspondence and Frequency Uniqueness

This module formalizes the small-delay asymptotic theory for delayed coupled-pair oscillators
:

- `Dynamics.unscaledDelayedPairCharQuasipoly`,
  `Dynamics.sq_mul_unscaledDelayedPairCharQuasipoly`,
  `Dynamics.unscaledDelayedPairCharQuasipoly_eq_zero_iff_of_pos`: unscaled characteristic
  quasipolynomial $P_{a,b}(\mu; \tau)$ and rescaling link to
  `Dynamics.delayedPairCharQuasipoly`.
- `Dynamics.tendstoUniformlyOn_unscaledDelayedPairCharQuasipoly`: compact uniform convergence
  $P_{a,b}(\cdot\,; \tau) \to \mu(\mu + a + b)$ as $\tau \to 0^+$.
- `Dynamics.isSpectrallyStableDelayedPair_smallDelay_of_pos_pos`,
  `Dynamics.isSpectrallyStableDelayedPair_smallDelay_of_mul_neg`,
  `Dynamics.exists_pos_real_root_unscaled_of_add_neg`: persistence of spectral stability and
  instability for small delays.
- `Dynamics.exists_smallDelay_eigenvalue_branch`: implicit-function small-delay eigenvalue branch
  $\mu(\tau) = -(a + b) - 2 a b \tau + O(\tau^2)$.
- `Dynamics.existsUnique_inPhase_freq_of_small_delay`,
  `Dynamics.existsUnique_antiPhase_freq_of_small_delay`: contraction uniqueness of in-phase and
  anti-phase collective frequencies for small $|\varepsilon \tau| M < 1$.

## Main declarations

- `Dynamics.unscaledDelayedPairCharQuasipoly`
- `Dynamics.sq_mul_unscaledDelayedPairCharQuasipoly`
- `Dynamics.tendstoUniformlyOn_unscaledDelayedPairCharQuasipoly`
- `Dynamics.isSpectrallyStableDelayedPair_smallDelay_of_pos_pos`
- `Dynamics.isSpectrallyStableDelayedPair_smallDelay_of_mul_neg`
- `Dynamics.exists_pos_real_root_unscaled_of_add_neg`
- `Dynamics.exists_smallDelay_eigenvalue_branch`
- `Dynamics.existsUnique_inPhase_freq_of_small_delay`
- `Dynamics.existsUnique_antiPhase_freq_of_small_delay`

## References

* Isam Al-Darabsah, Sue Ann Campbell, *A Phase Model with Large Time Delayed Coupling*,
  arXiv:1910.03435 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Dynamics

/-! ### Small-delay limit and frequency uniqueness -/

section SmallDelayLimit

/-- Unscaled characteristic quasipolynomial
$P_{a,b}(\mu; \tau) = (\mu + a)(\mu + b) - a b\,\mathrm{e}^{-2\tau\mu}$
for the physical eigenvalue parameter $\mu = \lambda / \tau$. -/
noncomputable def unscaledDelayedPairCharQuasipoly (a b τ : ℝ) (μ : ℂ) : ℂ :=
  (μ + (a : ℂ)) * (μ + (b : ℂ)) - (a : ℂ) * (b : ℂ) * Complex.exp (-2 * (τ : ℂ) * μ)

theorem unscaledDelayedPairCharQuasipoly_def (a b τ : ℝ) (μ : ℂ) :
    unscaledDelayedPairCharQuasipoly a b τ μ =
      (μ + (a : ℂ)) * (μ + (b : ℂ)) - (a : ℂ) * (b : ℂ) * Complex.exp (-2 * (τ : ℂ) * μ) :=
  rfl

@[simp, grind =]
theorem unscaledDelayedPairCharQuasipoly_apply (a b τ : ℝ) (μ : ℂ) :
    unscaledDelayedPairCharQuasipoly a b τ μ =
      (μ + (a : ℂ)) * (μ + (b : ℂ)) - (a : ℂ) * (b : ℂ) * Complex.exp (-2 * (τ : ℂ) * μ) :=
  rfl

theorem unscaledDelayedPairCharQuasipoly_eq_add (a b τ : ℝ) (μ : ℂ) :
    unscaledDelayedPairCharQuasipoly a b τ μ =
      μ ^ 2 + ((a : ℂ) + (b : ℂ)) * μ +
        (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * (τ : ℂ) * μ)) := by
  rw [unscaledDelayedPairCharQuasipoly_apply]
  ring

theorem unscaledDelayedPairCharQuasipoly_zero_delay (a b : ℝ) (μ : ℂ) :
    unscaledDelayedPairCharQuasipoly a b 0 μ = μ * (μ + (a : ℂ) + (b : ℂ)) := by
  simp only [unscaledDelayedPairCharQuasipoly_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one]
  ring

/-- Time-rescaling identity linking the unscaled and delay-rescaled characteristic
quasipolynomials: $\tau^2 P_{a,b}(\mu; \tau) = \Delta_{a,b}(\tau\mu; \tau)$. -/
theorem sq_mul_unscaledDelayedPairCharQuasipoly (a b τ : ℝ) (μ : ℂ) :
    (τ : ℂ) ^ 2 * unscaledDelayedPairCharQuasipoly a b τ μ =
      delayedPairCharQuasipoly a b τ ((τ : ℂ) * μ) := by
  rw [unscaledDelayedPairCharQuasipoly_apply, delayedPairCharQuasipoly_eq_sub]; ring_nf

/-- For $\tau > 0$, $\mu \in \mathbb{C}$ is a root of $P_{a,b}(\cdot\,; \tau)$ if and only if
$\tau\mu$ is a root of $\Delta_{a,b}(\cdot\,; \tau)$. -/
theorem unscaledDelayedPairCharQuasipoly_eq_zero_iff_of_pos {a b τ : ℝ} (hτ : 0 < τ) (μ : ℂ) :
    unscaledDelayedPairCharQuasipoly a b τ μ = 0 ↔
      delayedPairCharQuasipoly a b τ ((τ : ℂ) * μ) = 0 := by
  rw [← sq_mul_unscaledDelayedPairCharQuasipoly,
    mul_eq_zero_iff_left (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hτ.ne'))]

/-- Compact uniform convergence of `Dynamics.unscaledDelayedPairCharQuasipoly a b τ` to
$\mu \mapsto \mu(\mu + a + b)$ as $\tau \to 0^+$. -/
theorem tendstoUniformlyOn_unscaledDelayedPairCharQuasipoly (a b : ℝ)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun τ μ ↦ unscaledDelayedPairCharQuasipoly a b τ μ)
      (fun μ ↦ μ * (μ + (a : ℂ) + (b : ℂ))) (𝓝[>] (0 : ℝ)) K := by
  have hunif : TendstoUniformlyOn (fun τ μ ↦ unscaledDelayedPairCharQuasipoly a b τ μ)
      (fun μ ↦ μ * (μ + (a : ℂ) + (b : ℂ))) (𝓝 (0 : ℝ)) K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let R₀ := max R 0
    have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
    have hμ_bound : ∀ μ ∈ K, ‖μ‖ ≤ R₀ := fun μ hμ ↦
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hμ : ‖μ‖ ≤ R).trans
        (le_max_left R 0)
    let C := 4 * |a * b| * R₀
    have hC_nonneg : 0 ≤ C := by positivity
    let δ := min (1 / (2 * R₀ + 1)) (ε / (C + 1))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun {τ} hτ μ hμ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hτ
    have hτ_lt1 : |τ| < 1 / (2 * R₀ + 1) := lt_of_lt_of_le hτ (min_le_left _ _)
    have hτ_lt2 : |τ| < ε / (C + 1) := lt_of_lt_of_le hτ (min_le_right _ _)
    have hz_norm : ‖-2 * (τ : ℂ) * μ‖ ≤ 1 := by
      calc ‖-2 * (τ : ℂ) * μ‖ = 2 * |τ| * ‖μ‖ := by rw [norm_mul, norm_mul]; simp
      _ ≤ 2 * |τ| * R₀ := by gcongr; exact hμ_bound μ hμ
      _ ≤ |τ| * (2 * R₀ + 1) := by nlinarith [abs_nonneg τ]
      _ ≤ 1 := (le_div_iff₀ (by positivity)).mp hτ_lt1.le
    have hexp : ‖1 - Complex.exp (-2 * (τ : ℂ) * μ)‖ ≤ 4 * |τ| * R₀ := by
      rw [norm_sub_rev]
      calc ‖Complex.exp (-2 * (τ : ℂ) * μ) - 1‖ ≤ 2 * ‖-2 * (τ : ℂ) * μ‖ :=
          Complex.norm_exp_sub_one_le hz_norm
      _ = 4 * |τ| * ‖μ‖ := by rw [norm_mul, norm_mul]; simp; ring
      _ ≤ 4 * |τ| * R₀ := by gcongr; exact hμ_bound μ hμ
    have hdiff : dist (μ * (μ + (a : ℂ) + (b : ℂ))) (unscaledDelayedPairCharQuasipoly a b τ μ) =
        |a * b| * ‖1 - Complex.exp (-2 * (τ : ℂ) * μ)‖ := by
      rw [dist_eq_norm, unscaledDelayedPairCharQuasipoly_eq_add]
      have hsub : μ * (μ + (a : ℂ) + (b : ℂ)) -
          (μ ^ 2 + ((a : ℂ) + (b : ℂ)) * μ +
            (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * (τ : ℂ) * μ))) =
          -((a * b : ℝ) : ℂ) * (1 - Complex.exp (-2 * (τ : ℂ) * μ)) := by push_cast; ring
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [hdiff]
    calc
      |a * b| * ‖1 - Complex.exp (-2 * (τ : ℂ) * μ)‖ ≤ |a * b| * (4 * |τ| * R₀) := by gcongr
      _ = C * |τ| := by dsimp [C]; ring
      _ ≤ (C + 1) * |τ| := by nlinarith [abs_nonneg τ]
      _ < (C + 1) * (ε / (C + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).filter_mono nhdsWithin_le_nhds

/-- Small-delay spectral stability persistence in the non-oscillatory / same-sign regime:
if $a + b > 0$ and $a b \ge 0$, then `(a, b, τ)` is spectrally stable for every $\tau > 0$. -/
theorem isSpectrallyStableDelayedPair_smallDelay_of_pos_pos {a b τ : ℝ}
    (hadd : 0 < a + b) (hab : 0 ≤ a * b) (hτ : 0 < τ) :
    IsSpectrallyStableDelayedPair a b τ := by
  rw [isSpectrallyStableDelayedPair_iff_of_pos hτ]
  refine ⟨hadd, ?_⟩
  have h2 : 0 ≤ 2 * τ * a * b := by
    have : 2 * τ * a * b = 2 * τ * (a * b) := by ring
    rw [this]
    exact mul_nonneg (by linarith) hab
  linarith

/-- Small-delay spectral stability persistence in the opposite-sign regime: if $a + b > 0$ and
$a b < 0$, then `(a, b, τ)` is spectrally stable for all $0 < \tau < \tau_{\mathrm{crit}}(a, b)$.
-/
theorem isSpectrallyStableDelayedPair_smallDelay_of_mul_neg {a b τ : ℝ}
    (hadd : 0 < a + b) (hab : a * b < 0) (hτ_pos : 0 < τ)
    (hτ_lt : τ < critDelayRatio a b) :
    IsSpectrallyStableDelayedPair a b τ := by
  have hcrit_pos : 0 < critDelayRatio a b :=
    (critDelayRatio_pos_iff hab.ne).mpr (Or.inl ⟨hab, hadd⟩)
  rw [critDelayRatio_apply] at hτ_lt hcrit_pos
  have hneg : 2 * a * b < 0 := by linarith [hcrit_pos]
  have hmul : -(a + b) < τ * (2 * a * b) := (lt_div_iff_of_neg hneg).mp hτ_lt
  have hcrit : 0 < a + b + 2 * τ * a * b := by linarith
  exact isSpectrallyStableDelayedPair_of_mul_neg hτ_pos hab hcrit

/-- Small-delay instability: whenever $a + b < 0$, for every $\tau > 0$ the unscaled characteristic
quasipolynomial $P_{a,b}(\cdot\,; \tau)$ possesses a strictly positive real root $\mu > 0$. -/
theorem exists_pos_real_root_unscaled_of_add_neg {a b τ : ℝ}
    (hadd : a + b < 0) (hτ : 0 < τ) :
    ∃ μ : ℝ, 0 < μ ∧ unscaledDelayedPairCharQuasipoly a b τ (μ : ℂ) = 0 := by
  have hroot : ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b τ (x : ℂ) = 0 :=
    (exists_pos_real_root_iff hτ).mpr (Or.inl hadd)
  obtain ⟨x, hx_pos, hx_root⟩ := hroot
  refine ⟨x / τ, div_pos hx_pos hτ, ?_⟩
  rw [unscaledDelayedPairCharQuasipoly_eq_zero_iff_of_pos hτ]
  have hmul : (τ : ℂ) * ((x / τ : ℝ) : ℂ) = (x : ℂ) := by
    push_cast
    field_simp [hτ.ne']
  rw [hmul, hx_root]

/-- Implicit-function small-delay eigenvalue branch: assuming $a + b \neq 0$, there exists a real
eigenvalue branch $\tau \mapsto \mu(\tau)$ near $\tau = 0$ satisfying $\mu(0) = -(a + b)$,
$\mu'(0) = -2 a b$, $\mu(\tau) = -(a + b) - 2 a b\,\tau + O(\tau^2)$,
$P_{a,b}(\mu(\tau); \tau) = 0$ for $\tau$ near $0$, and local uniqueness near $(0, -(a + b))$.
-/
theorem exists_smallDelay_eigenvalue_branch {a b : ℝ} (hab_add : a + b ≠ 0) :
    ∃ μ : ℝ → ℝ,
      μ 0 = -(a + b) ∧
      HasDerivAt μ (-2 * a * b) 0 ∧
      (fun τ ↦ μ τ - (-(a + b) - 2 * a * b * τ)) =O[𝓝 (0 : ℝ)] (fun τ ↦ τ ^ 2) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), unscaledDelayedPairCharQuasipoly a b τ (μ τ : ℂ) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, -(a + b)),
        unscaledDelayedPairCharQuasipoly a b p.1 (p.2 : ℂ) = 0 → p.2 = μ p.1) := by
  let α := Set.Icc (0 : ℝ) 1
  have : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let m : Measure α := Measure.comap Subtype.val volume
  have hemb : MeasurableEmbedding (Subtype.val : α → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have hm_fin : IsFiniteMeasure m := ⟨by
    have hmeas : Measure.map Subtype.val m = volume.restrict α := by
      convert hemb.map_comap volume; simp
    have huniv : (Set.univ : Set α) = Subtype.val ⁻¹' Set.univ := rfl
    rw [huniv, ← Measure.map_apply measurable_subtypeVal MeasurableSet.univ, hmeas,
      Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let g : α → ℝ := fun _ ↦ 1
  have hg : Integrable g m := integrable_const _
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ Real.exp (-2 * q.2 * q.1.1 * q.1.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    dsimp only [F]
    exact Real.contDiff_exp.comp ((((contDiff_const (c := (-2 : ℝ))).mul contDiff_snd).mul
      (contDiff_fst.comp contDiff_fst)).mul (contDiff_snd.comp contDiff_fst))
  let I : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, Real.exp (-2 * t * p.1 * p.2)
  have hI_cd : ContDiff ℝ (⊤ : ℕ∞) I := by
    have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := m) (g := g)
      (ι := Subtype.val) (W := Set.univ) (U := Set.univ) hg continuous_subtypeVal isOpen_univ
      hF.contDiffOn (fun _ _ _ ↦ Set.mem_univ _)
    rw [← contDiffOn_univ]
    refine hcd.congr fun p _ ↦ ?_
    simp only [g, smul_eq_mul, one_mul, I]
    have hmeas : volume.restrict α = Measure.map Subtype.val m := by
      convert (hemb.map_comap volume).symm; simp
    have hsub : (∫ y : α, F (p, y.val) ∂m) = ∫ t in α, F (p, t) := by rw [hmeas, hemb.integral_map]
    rw [hsub, MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le zero_le_one]
  have hI_zero : ∀ y : ℝ, I (0, y) = 1 := fun y ↦ by simp [I]
  let Q : ℝ × ℝ → ℝ := fun p ↦ p.2 + a + b + 2 * a * b * p.1 * I p
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    dsimp only [Q]
    exact (((contDiff_snd.add (contDiff_const (c := a))).add (contDiff_const (c := b))).add
      (((contDiff_const (c := 2 * a * b)).mul contDiff_fst).mul hI_cd))
  let μ₀ := -(a + b)
  have hQ_pt : Q (0, μ₀) = 0 := by simp [Q, μ₀]
  let D : ℝ × ℝ →L[ℝ] ℝ :=
    (2 * a * b) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hQ_fderiv : HasFDerivAt Q D (0, μ₀) := by
    have hI_at : HasFDerivAt I (fderiv ℝ I (0, μ₀)) (0, μ₀) :=
      (hI_cd.differentiable (by decide) (0, μ₀)).hasFDerivAt
    have hmul : HasFDerivAt (fun p : ℝ × ℝ ↦ (2 * a * b * p.1) * I p)
        ((2 * a * b) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, μ₀) := by
      have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (2 * a * b)).mul hI_at
      refine h.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [hI_zero μ₀]
    have hfull := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add_const a).add_const b).add hmul
    refine hfull.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [D, add_comm]
  have hQ_strict : HasStrictFDerivAt Q D (0, μ₀) :=
    (hQ_cd.contDiffAt (n := (⊤ : ℕ∞)) (x := (0, μ₀))).hasStrictFDerivAt hQ_fderiv (by decide)
  let φ : ImplicitFunctionData ℝ (ℝ × ℝ) ℝ ℝ :=
    { leftFun := Q, leftDeriv := D, rightFun := Prod.fst,
      rightDeriv := ContinuousLinearMap.fst ℝ ℝ ℝ, pt := (0, μ₀),
      hasStrictFDerivAt_leftFun := hQ_strict,
      hasStrictFDerivAt_rightFun := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt,
      range_leftDeriv := LinearMap.range_eq_top.mpr fun y ↦ ⟨(0, y), by simp [D]⟩,
      range_rightDeriv := LinearMap.range_eq_top.mpr fun x ↦ ⟨(x, 0), by simp⟩,
      isCompl_ker := by
        rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, y⟩ h1 h2
          simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, D,
            add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            smul_eq_mul] at h1 h2
          rw [h2] at h1
          simp only [mul_zero, zero_add] at h1
          rw [h2, h1]
          rfl
        · rw [Submodule.eq_top_iff']
          rintro ⟨x, y⟩
          rw [Submodule.mem_sup]
          refine ⟨(x, -2 * a * b * x), ?_, (0, y + 2 * a * b * x), ?_, ?_⟩
          · simp [D]
          · simp
          · ext <;> simp }
  let μ : ℝ → ℝ := fun τ ↦ (φ.implicitFunction 0 τ).2
  have hμ0 : μ 0 = μ₀ := by
    have him := φ.implicitFunction_apply_image.self_of_nhds
    change φ.implicitFunction (Q (0, μ₀)) 0 = (0, μ₀) at him
    rw [hQ_pt] at him; simp [μ, him]
  have hμ_deriv : HasDerivAt μ (-2 * a * b) 0 := by
    let g'inv : ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).prod ((-2 * a * b) • ContinuousLinearMap.id ℝ ℝ)
    have hr : φ.rightDeriv.comp g'inv = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro x; simp [φ, g'inv]
    have hl : φ.leftDeriv.comp g'inv = 0 := by
      apply ContinuousLinearMap.ext; intro x; simp [φ, D, g'inv]
    have hstrict := φ.hasStrictFDerivAt_implicitFunction g'inv hr hl
    change HasStrictFDerivAt (φ.implicitFunction (Q (0, μ₀))) g'inv 0 at hstrict
    rw [hQ_pt] at hstrict
    simpa [g'inv] using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.comp 0 hstrict
      |>.hasFDerivAt.hasDerivAt)
  have hQ_unscaled : ∀ τ y : ℝ,
      ((Q (τ, y) : ℝ) : ℂ) * (y : ℂ) = unscaledDelayedPairCharQuasipoly a b τ (y : ℂ) := by
    intro τ y
    have hint_c : ((I (τ, y) : ℝ) : ℂ) =
        ∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * ((τ : ℂ) * (y : ℂ))) := by
      have hof : ((I (τ, y) : ℝ) : ℂ) =
          ∫ t in (0 : ℝ)..1, ((Real.exp (-2 * t * τ * y) : ℝ) : ℂ) := by
        simpa [I] using (intervalIntegral.integral_ofReal (a := (0 : ℝ)) (b := 1)
          (f := fun t ↦ Real.exp (-2 * t * τ * y))).symm
      rw [hof]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hftc_c : 2 * ((τ : ℂ) * (y : ℂ)) *
        (∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * ((τ : ℂ) * (y : ℂ)))) =
        1 - Complex.exp (-2 * (τ : ℂ) * (y : ℂ)) := by
      by_cases hty : τ * y = 0
      · have h0 : (τ : ℂ) * (y : ℂ) = 0 := by exact_mod_cast hty
        calc
          2 * ((τ : ℂ) * (y : ℂ)) *
              (∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * ((τ : ℂ) * (y : ℂ))))
            = 0 := by rw [h0, mul_zero, zero_mul]
          _ = 1 - Complex.exp (-2 * (τ : ℂ) * (y : ℂ)) := by
                rw [mul_assoc, h0, mul_zero, Complex.exp_zero, sub_self]
      · let c : ℂ := -2 * (τ : ℂ) * (y : ℂ)
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
              (c * Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
          simpa [Function.comp_def, smul_eq_mul] using
            (Complex.hasDerivAt_exp (c * (t : ℂ))).scomp t h1
        have hint_int : IntervalIntegrable
            (fun t : ℝ ↦ c * Complex.exp (c * (t : ℂ))) volume 0 1 :=
          (Continuous.mul continuous_const (Complex.continuous_exp.comp
            (by continuity))).intervalIntegrable 0 1
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_int
        rw [intervalIntegral.integral_const_mul] at hsub
        simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero] at hsub
        have hint_eq : (∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ))) =
            ∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * ((τ : ℂ) * (y : ℂ))) :=
          intervalIntegral.integral_congr fun t _ ↦ by congr 1; dsimp [c]; ring
        rw [hint_eq] at hsub
        calc
          2 * ((τ : ℂ) * (y : ℂ)) *
              (∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * ((τ : ℂ) * (y : ℂ))))
            = -(c * ∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * ((τ : ℂ) * (y : ℂ)))) := by
                dsimp [c]; ring
          _ = -(Complex.exp c - 1) := by rw [hsub]
          _ = 1 - Complex.exp (-2 * (τ : ℂ) * (y : ℂ)) := by dsimp [c]; ring
    calc
      ((Q (τ, y) : ℝ) : ℂ) * (y : ℂ)
        = ((y : ℂ) + (a : ℂ) + (b : ℂ)) * (y : ℂ) +
            (a : ℂ) * (b : ℂ) * (2 * ((τ : ℂ) * (y : ℂ)) * ((I (τ, y) : ℝ) : ℂ)) := by
              simp only [Q]; push_cast; ring
      _ = (y : ℂ) ^ 2 + ((a : ℂ) + (b : ℂ)) * (y : ℂ) +
            (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * (τ : ℂ) * (y : ℂ))) := by
              rw [hint_c, hftc_c]; ring
      _ = unscaledDelayedPairCharQuasipoly a b τ (y : ℂ) :=
            (unscaledDelayedPairCharQuasipoly_eq_add a b τ (y : ℂ)).symm
  have hQ_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), Q (τ, μ τ) = 0 := by
    have hL : ∀ᶠ τ in 𝓝 (0 : ℝ), Q (φ.implicitFunction 0 τ) = 0 := by
      simpa [φ, hQ_pt] using φ.leftFun_implicitFunction.curry_nhds.self_of_nhds
    have hR : ∀ᶠ τ in 𝓝 (0 : ℝ), (φ.implicitFunction 0 τ).1 = τ := by
      simpa [φ, hQ_pt] using φ.rightFun_implicitFunction.curry_nhds.self_of_nhds
    filter_upwards [hL, hR] with τ hq hr
    rw [show (τ, μ τ) = φ.implicitFunction 0 τ from Prod.ext hr.symm rfl]; exact hq
  have h_unscaled_ev : ∀ᶠ τ in 𝓝 (0 : ℝ),
      unscaledDelayedPairCharQuasipoly a b τ (μ τ : ℂ) = 0 := by
    filter_upwards [hQ_ev] with τ hq
    rw [← hQ_unscaled τ (μ τ), hq, Complex.ofReal_zero, zero_mul]
  have h_uniq_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, μ₀),
      unscaledDelayedPairCharQuasipoly a b p.1 (p.2 : ℂ) = 0 → p.2 = μ p.1 := by
    have hne : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, μ₀), p.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually_ne (neg_ne_zero.mpr hab_add)
    have hiff : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, μ₀), Q p = 0 ↔ φ.implicitFunction 0 p.1 = p := by
      simpa [φ, hQ_pt] using φ.leftFun_eq_iff_implicitFunction
    filter_upwards [hne, hiff] with p hp_ne hp_iff hp_root
    have hQp : Q p = 0 := by
      have hmul : ((Q p : ℝ) : ℂ) * (p.2 : ℂ) = 0 := by rw [hQ_unscaled p.1 p.2]; exact hp_root
      exact Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp hmul).resolve_right (Complex.ofReal_ne_zero.mpr hp_ne))
    exact congrArg Prod.snd (hp_iff.mp hQp).symm
  have h_bigO : (fun τ ↦ μ τ - (-(a + b) - 2 * a * b * τ)) =O[𝓝 (0 : ℝ)] (fun τ ↦ τ ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨8 * |a * b| * (|a + b| + 1), ?_⟩
    have hμ_bdd : ∀ᶠ τ in 𝓝 (0 : ℝ), |μ τ| ≤ |a + b| + 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hμ_deriv.continuousAt.tendsto 1 zero_lt_one] with τ hτ
      rw [hμ0, Real.dist_eq] at hτ
      calc |μ τ| = |(μ τ - -(a + b)) + -(a + b)| := by ring_nf
      _ ≤ |μ τ - -(a + b)| + |-(a + b)| := abs_add_le _ _
      _ ≤ 1 + |a + b| := by rw [abs_neg]; linarith
      _ = |a + b| + 1 := add_comm _ _
    have hτ_small : ∀ᶠ τ in 𝓝 (0 : ℝ), 2 * |τ| * (|a + b| + 1) ≤ 1 := by
      have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ - 0| < 1 / (2 * (|a + b| + 1)) :=
        Metric.tendsto_nhds.mp continuous_id.continuousAt _ (by positivity)
      filter_upwards [h1] with τ hτ
      rw [sub_zero] at hτ
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|a + b| + 1))).mp hτ.le]
    filter_upwards [hQ_ev, hμ_bdd, hτ_small] with τ hQτ hμb hτs
    have hrem : μ τ - (-(a + b) - 2 * a * b * τ) = 2 * a * b * τ * (1 - I (τ, μ τ)) := by
      dsimp [Q] at hQτ; linarith
    have hint_one : (1 : ℝ) - I (τ, μ τ) =
        ∫ t in (0 : ℝ)..1, (1 - Real.exp (-2 * t * τ * μ τ)) := by
      have h1 : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
      have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := volume)
        (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ Real.exp (-2 * t * τ * μ τ))
        (intervalIntegrable_const (c := (1 : ℝ)))
        ((Real.continuous_exp.comp (by continuity)).intervalIntegrable 0 1)
      simpa only [I, h1] using hsub.symm
    have hI_bound : |1 - I (τ, μ τ)| ≤ 4 * (|a + b| + 1) * |τ| := by
      rw [hint_one]
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |1 - Real.exp (-2 * t * τ * μ τ)| ≤ 4 * (|a + b| + 1) * |τ| := fun t ht ↦ by
        have hx_le : |-2 * t * τ * μ τ| ≤ 1 := by
          calc
            |-2 * t * τ * μ τ| = 2 * |t| * |τ| * |μ τ| := by
              rw [abs_mul, abs_mul, abs_mul]; norm_num
            _ ≤ 2 * 1 * |τ| * (|a + b| + 1) := by
              gcongr; rw [abs_of_nonneg ht.1]; exact ht.2
            _ ≤ 1 := by linarith
        have hexp_c : ‖1 - Complex.exp ((-2 * t * τ * μ τ : ℝ) : ℂ)‖ ≤
            2 * ‖((-2 * t * τ * μ τ : ℝ) : ℂ)‖ := by
          rw [norm_sub_rev]; exact Complex.norm_exp_sub_one_le (by simpa using hx_le)
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hexp_c
        calc
          |1 - Real.exp (-2 * t * τ * μ τ)| ≤ 2 * |-2 * t * τ * μ τ| := hexp_c
          _ = 4 * |t| * |τ| * |μ τ| := by rw [abs_mul, abs_mul, abs_mul]; norm_num; ring
          _ ≤ 4 * 1 * |τ| * (|a + b| + 1) := by gcongr; rw [abs_of_nonneg ht.1]; exact ht.2
          _ = 4 * (|a + b| + 1) * |τ| := by ring
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := 4 * (|a + b| + 1) * |τ|) fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs]
          exact hpt t ⟨ht.1.le, ht.2⟩
      simpa [Real.norm_eq_abs] using hle
    have h2ab : |2 * a| = 2 * |a| := by rw [abs_mul, abs_of_pos zero_lt_two]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hrem, abs_mul, abs_mul, abs_mul, h2ab, abs_sq]
    calc
      2 * |a| * |b| * |τ| * |1 - I (τ, μ τ)|
        ≤ 2 * |a| * |b| * |τ| * (4 * (|a + b| + 1) * |τ|) := by gcongr
      _ = 8 * |a * b| * (|a + b| + 1) * τ ^ 2 := by rw [abs_mul, ← sq_abs]; ring
  exact ⟨μ, hμ0, hμ_deriv, h_bigO, h_unscaled_ev, h_uniq_ev⟩

private theorem unique_fixed_point_of_lipschitz {g : ℝ → ℝ} {L : ℝ}
    (hL : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|) (hL_lt : L < 1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ = g x₁) (hx₂ : x₂ = g x₂) : x₁ = x₂ := by
  by_contra hne
  have hle : |x₁ - x₂| ≤ L * |x₁ - x₂| := by
    calc |x₁ - x₂| = |g x₁ - g x₂| := by rw [← hx₁, ← hx₂]
    _ ≤ L * |x₁ - x₂| := hL x₁ x₂
  linarith [mul_lt_mul_of_pos_right hL_lt (abs_sub_pos.mpr hne)]

private theorem existsUnique_constPhase_freq_of_small_delay (ω₀ ε τ c : ℝ) {M : ℝ} {H : ℝ → ℝ}
    (hH_diff : Differentiable ℝ H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hM : ∀ x : ℝ, |deriv H x| ≤ M) (hsmall : |ε * τ| * M < 1) :
    ∃! Ω : ℝ, Ω = ω₀ + ε * H (c - Ω * τ) := by
  obtain ⟨Ω, hΩ⟩ := exists_constPhase_freq_of_periodic ω₀ ε τ c hH_diff.continuous hH_per
  refine ⟨Ω, hΩ, fun Ω' hΩ' ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ ω₀ + ε * H (c - x * τ)
  have hlip : ∀ x y : ℝ, |g x - g y| ≤ (|ε * τ| * M) * |x - y| := fun x y ↦ by
    have hmvt : ‖H (c - x * τ) - H (c - y * τ)‖ ≤ M * ‖(c - x * τ) - (c - y * τ)‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hH_diff z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using hM z)
        (Set.mem_univ _) (Set.mem_univ _)
    simp only [Real.norm_eq_abs] at hmvt
    calc
      |g x - g y| = |ε * (H (c - x * τ) - H (c - y * τ))| := by dsimp [g]; congr 1; ring
      _ = |ε| * |H (c - x * τ) - H (c - y * τ)| := abs_mul _ _
      _ ≤ |ε| * (M * |(c - x * τ) - (c - y * τ)|) := by gcongr
      _ = (|ε * τ| * M) * |x - y| := by
            have heq : (c - x * τ) - (c - y * τ) = -τ * (x - y) := by ring
            rw [heq, abs_mul, abs_neg, abs_mul]; ring
  exact unique_fixed_point_of_lipschitz hlip hsmall hΩ' hΩ

/-- Small-delay frequency uniqueness for in-phase ($\psi = 0$) states: if $H$ is differentiable
and $2\pi$-periodic with $|H'(x)| \le M$ for all $x \in \mathbb{R}$, and $|\varepsilon \tau| M < 1$,
then there exists a unique collective frequency $\Omega \in \mathbb{R}$ solving the in-phase
locking equation. -/
theorem existsUnique_inPhase_freq_of_small_delay {ω₀ ε τ M : ℝ} {H : ℝ → ℝ}
    (hH_diff : Differentiable ℝ H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hM : ∀ x : ℝ, |deriv H x| ≤ M) (hsmall : |ε * τ| * M < 1) :
    ∃! Ω : ℝ, delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω 0 := by
  have h := existsUnique_constPhase_freq_of_small_delay ω₀ ε τ 0 hH_diff hH_per hM hsmall
  simp only [zero_sub] at h
  simpa [delayedPhaseLockResidual_iff, zero_sub, neg_zero] using h

/-- Small-delay frequency uniqueness for anti-phase ($\psi = \pi$) states: if $H$ is
differentiable and $2\pi$-periodic with $|H'(x)| \le M$ for all $x \in \mathbb{R}$, and
$|\varepsilon \tau| M < 1$, then there exists a unique collective frequency $\Omega \in \mathbb{R}$
solving the anti-phase locking equation. -/
theorem existsUnique_antiPhase_freq_of_small_delay {ω₀ ε τ M : ℝ} {H : ℝ → ℝ}
    (hH_diff : Differentiable ℝ H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hM : ∀ x : ℝ, |deriv H x| ≤ M) (hsmall : |ε * τ| * M < 1) :
    ∃! Ω : ℝ, delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω Real.pi := by
  have hper_pi : ∀ Ω : ℝ, H (-Real.pi - Ω * τ) = H (Real.pi - Ω * τ) := fun Ω ↦ by
    have hadd : -Real.pi - Ω * τ + 2 * Real.pi = Real.pi - Ω * τ := by ring
    have hper := hH_per (-Real.pi - Ω * τ)
    rw [hadd] at hper
    exact hper.symm
  simp_rw [delayedPhaseLockResidual_iff, hper_pi, and_self]
  exact existsUnique_constPhase_freq_of_small_delay ω₀ ε τ Real.pi hH_diff hH_per hM hsmall

end SmallDelayLimit

end Dynamics
