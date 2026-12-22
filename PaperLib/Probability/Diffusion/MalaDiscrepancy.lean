module

public import PaperLib.Probability.Diffusion.EulerMaruyamaLangevin
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Kernel.Composition.Power

/-!
# MALA Detailed Balance and $n$-Step ULA Discrepancy Bounds

This module establishes the Metropolis-adjusted Langevin algorithm (MALA) detailed balance
identity, $n$-step telescoping bounds for the ULA Markov kernel, and $O(h^{3/2})$ one-step
expected MALA log-acceptance-ratio estimates for $C^2$ potentials under standard Lean axioms:

1. `ProbabilityTheory.malaLogRatio`, `ProbabilityTheory.malaAccept`,
   `ProbabilityTheory.mala_detailed_balance`: pointwise detailed balance against $\exp(-U(x))$.
2. `ProbabilityTheory.abs_integral_eulerMaruyamaUlaKernel_pow_sub_integral_le`: $n$-step
   telescoping bound between $(Q_h)^n \circ_m \nu$ and $\nu$ for bounded measurable observables.
3. `ProbabilityTheory.malaLogRatio_integral_le`: trapezoidal quadrature and gradient-difference
   estimate yielding $\int |r_h(x, x - h\nabla U(x) + z)|\,\mathrm{d}\mathcal{N}(0, 2hI_d)(z) =
   O(h^{3/2})$.

## References

* Austin Brown, Jeffrey S. Rosenthal, *Weak convergence of adaptive Markov chain Monte Carlo*,
  arXiv:2406.00820 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section Helpers

private lemma integrable_nonneg_of_le_md {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hnn : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : Integrable f μ :=
  hg.mono' hf (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hnn x)]; exact hle x)

private lemma integral_lin2_le_md {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ g : α → ℝ} {c₁ c₂ : ℝ} (hg : Integrable g μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (hle : ∀ x, g x ≤ c₁ * f₁ x + c₂ * f₂ x) :
    (∫ x, g x ∂μ) ≤ c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) :=
  (integral_mono hg ((h₁.const_mul c₁).add (h₂.const_mul c₂)) hle).trans_eq <| by
    simpa [integral_const_mul] using integral_add (h₁.const_mul c₁) (h₂.const_mul c₂)

private lemma integral_lin3_le_md {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ g : α → ℝ} {c₁ c₂ c₃ : ℝ} (hg : Integrable g μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (hle : ∀ x, g x ≤ c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) :
    (∫ x, g x ∂μ) ≤ c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
  have h12 := (h₁.const_mul c₁).add (h₂.const_mul c₂)
  refine (integral_mono hg (h12.add (h₃.const_mul c₃)) hle).trans_eq ?_
  calc (∫ x, (c₁ * f₁ x + c₂ * f₂ x) + c₃ * f₃ x ∂μ)
      = (∫ x, c₁ * f₁ x + c₂ * f₂ x ∂μ) + ∫ x, c₃ * f₃ x ∂μ := integral_add h12 (h₃.const_mul c₃)
    _ = c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
        rw [integral_add (h₁.const_mul c₁) (h₂.const_mul c₂)]; simp [integral_const_mul]

private lemma norm_add_sq_le_md {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

end Helpers

section MALADiscrepancy

/-- Metropolis-adjusted Langevin algorithm (MALA) log acceptance ratio
$r_h(x, y) = U(x) - U(y) + (\|y - x + h\nabla U(x)\|^2 - \|x - y + h\nabla U(y)\|^2) / (4h)$. -/
@[expose] noncomputable def malaLogRatio {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  U x - U y + (‖y - x + h • gradU x‖ ^ 2 - ‖x - y + h • gradU y‖ ^ 2) / (4 * h)

/-- Definitional expansion of `ProbabilityTheory.malaLogRatio`. -/
lemma malaLogRatio_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    malaLogRatio U gradU h = fun x y ↦
      U x - U y + (‖y - x + h • gradU x‖ ^ 2 - ‖x - y + h • gradU y‖ ^ 2) / (4 * h) := rfl

/-- MALA Metropolis acceptance probability $\alpha_h(x, y) = \min(1, \exp(r_h(x, y)))$. -/
@[expose] noncomputable def malaAccept {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (Real.exp (malaLogRatio U gradU h x y))

/-- Definitional expansion of `ProbabilityTheory.malaAccept`. -/
lemma malaAccept_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    malaAccept U gradU h = fun x y ↦ min 1 (Real.exp (malaLogRatio U gradU h x y)) := rfl

/-- Range bounds $0 < \alpha_h(x, y) \le 1$. -/
lemma malaAccept_pos {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < malaAccept U gradU h x y ∧ malaAccept U gradU h x y ≤ 1 :=
  ⟨lt_min zero_lt_one (Real.exp_pos _), min_le_left _ _⟩

/-- Pointwise MALA detailed balance identity for the unnormalized Gibbs density $e^{-U(x)}$ and
the ULA transition density $q_h(x, y)$. -/
theorem mala_detailed_balance {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-U x) * ulaDensity d gradU h x y * malaAccept U gradU h x y =
      Real.exp (-U y) * ulaDensity d gradU h y x * malaAccept U gradU h y x := by
  have h4h : 4 * h ≠ 0 := by positivity
  have hlog_neg : malaLogRatio U gradU h y x = -malaLogRatio U gradU h x y := by
    dsimp [malaLogRatio]; ring
  have hbal : Real.exp (-U x) * ulaDensity d gradU h x y *
      Real.exp (malaLogRatio U gradU h x y) = Real.exp (-U y) * ulaDensity d gradU h y x := by
    rw [ulaDensity_def]; dsimp [malaLogRatio]
    rw [mul_left_comm (Real.exp (-U x)) ((4 * Real.pi * h) ^ (-(d : ℝ) / 2)),
      mul_assoc ((4 * Real.pi * h) ^ (-(d : ℝ) / 2)), mul_assoc (Real.exp (-U x)),
      ← Real.exp_add, ← Real.exp_add,
      show -U x + (-‖y - x + h • gradU x‖ ^ 2 / (4 * h) + (U x - U y +
          (‖y - x + h • gradU x‖ ^ 2 - ‖x - y + h • gradU y‖ ^ 2) / (4 * h))) =
          -U y + -‖x - y + h • gradU y‖ ^ 2 / (4 * h) from by field_simp [h4h]; ring,
      Real.exp_add]; ring
  dsimp [malaAccept]; rcases le_total 0 (malaLogRatio U gradU h x y) with hr | hr
  · rw [min_eq_left (Real.one_le_exp hr), hlog_neg,
      min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)), mul_one]
    have h3 := congrArg (· * Real.exp (-malaLogRatio U gradU h x y)) hbal
    rwa [mul_assoc (Real.exp (-U x) * ulaDensity d gradU h x y), ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one] at h3
  · rwa [min_eq_right (Real.exp_le_one_iff.mpr hr), hlog_neg,
      min_eq_left (Real.one_le_exp (neg_nonneg.mpr hr)), mul_one]

/-- Telescoping $n$-step ULA discrepancy bound under any invariant-comparison one-step bound
$\delta$ for bounded measurable observables. -/
theorem abs_integral_eulerMaruyamaUlaKernel_pow_sub_integral_le {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h δ : ℝ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hstep : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      |∫ x, (∫ y, g y ∂eulerMaruyamaUlaKernel gradU h x) ∂ν - ∫ x, g x ∂ν| ≤ δ)
    (n : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ x, |f x| ≤ 1) :
    |∫ x, (∫ y, f y ∂(eulerMaruyamaUlaKernel gradU h ^ n) x) ∂ν - ∫ x, f x ∂ν| ≤ (n : ℝ) * δ := by
  induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ z, f z ∂(eulerMaruyamaUlaKernel gradU h ^ n) y
    have hg_int : ∀ κ_m : Measure (EuclideanSpace ℝ (Fin d)), [IsProbabilityMeasure κ_m] →
        Integrable f κ_m := fun κ_m _ ↦ (integrable_const (1 : ℝ)).mono'
      hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact hf_bdd z)
    have hg_bdd : ∀ y, |g y| ≤ 1 := fun y ↦ (norm_integral_le_integral_norm f).trans
      ((integral_mono (hg_int _).norm (integrable_const 1) fun z ↦ by
        rw [Real.norm_eq_abs]; exact hf_bdd z).trans_eq (by simp [probReal_univ]))
    have hcomp_eq : ∀ x, (∫ z, f z ∂(eulerMaruyamaUlaKernel gradU h ^ (n + 1)) x) =
        ∫ y, g y ∂eulerMaruyamaUlaKernel gradU h x := fun x ↦ by
      rw [Kernel.pow_add, pow_one, Kernel.integral_comp (hg_int _)]
    simp_rw [hcomp_eq]
    calc |∫ x, (∫ y, g y ∂eulerMaruyamaUlaKernel gradU h x) ∂ν - ∫ x, f x ∂ν|
        ≤ |∫ x, (∫ y, g y ∂eulerMaruyamaUlaKernel gradU h x) ∂ν - ∫ y, g y ∂ν| +
            |∫ y, g y ∂ν - ∫ x, f x ∂ν| := abs_sub_le _ _ _
      _ ≤ δ + (n : ℝ) * δ := add_le_add (hstep g
          (hf_meas.stronglyMeasurable.integral_kernel (κ :=
            eulerMaruyamaUlaKernel gradU h ^ n)).measurable
          hg_bdd) ih
      _ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring

private lemma mala_trapezoid_bound {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ x, HasGradientAt U (gradU x) x) (hgrad_cont : Continuous gradU) {M₃ : ℝ}
    (hC2 : ∀ x Δ : EuclideanSpace ℝ (Fin d),
      ∃ g' g'' : ℝ → ℝ, Continuous g'' ∧
        (∀ s, HasDerivAt (fun t ↦ ⟪gradU (x + t • Δ), Δ⟫_ℝ) (g' s) s) ∧
        (∀ s, HasDerivAt g' (g'' s) s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, |g'' s| ≤ M₃ * ‖Δ‖ ^ 3)
    (x Δ : EuclideanSpace ℝ (Fin d)) :
    |U x - U (x + Δ) + (1 / 2 : ℝ) * ⟪gradU x + gradU (x + Δ), Δ⟫_ℝ| ≤
      (M₃ / 12) * ‖Δ‖ ^ 3 := by
  rcases hC2 x Δ with ⟨g', g'', hg''_cont, hg_deriv, hg'_deriv, hg''_bdd⟩
  let g : ℝ → ℝ := fun t ↦ ⟪gradU (x + t • Δ), Δ⟫_ℝ
  have hg_cont : Continuous g :=
    (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun s ↦ (hg'_deriv s).continuousAt
  have hU_diff : U (x + Δ) - U x = ∫ s in (0 : ℝ)..1, g s := by
    have hU_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ U (x + s • Δ)) (g t) t := fun t ↦ by
      have hf := (hgrad (x + t • Δ)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const Δ).const_add x :
          HasDerivAt (fun s : ℝ ↦ x + s • Δ) Δ t)
      change HasDerivAt (U ∘ fun s : ℝ ↦ x + s • Δ) (g t) t
      simpa [g, InnerProductSpace.toDual_apply_apply] using hf
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hU_deriv s) (hg_cont.intervalIntegrable 0 1)).symm
  have htrapezoid : ∫ s in (0 : ℝ)..1, (g s - (g 0 + g 1) / 2) =
      -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s * (1 - s) * g'' s := by
    let u : ℝ → ℝ := fun s ↦ g s - (g 0 + g 1) / 2; let w : ℝ → ℝ := fun s ↦ s * (s - 1) / 2
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun t : ℝ ↦ t - 1 / 2) (u' := fun _ ↦ (1 : ℝ)) (v := u) (v' := g')
      (fun s _ ↦ (hasDerivAt_id s).sub_const (1 / 2 : ℝ))
      (fun s _ ↦ by simpa [u] using (hg_deriv s).sub_const ((g 0 + g 1) / 2))
      intervalIntegrable_const (hg'_cont.intervalIntegrable 0 1)
    have hu1 : (1 - 1 / 2 : ℝ) * u 1 - (0 - 1 / 2 : ℝ) * u 0 = 0 := by dsimp [u]; ring
    have hw' : ∀ s : ℝ, HasDerivAt w (s - 1 / 2) s := fun s ↦ by
      convert (((hasDerivAt_pow 2 s).sub (hasDerivAt_id s)).div_const 2) using 1
      · ext t; dsimp [w]; ring
      · ring
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := w) (u' := fun s ↦ s - 1 / 2) (v := g') (v' := g'') (fun s _ ↦ hw' s)
      (fun s _ ↦ hg'_deriv s) ((continuous_id.sub continuous_const).intervalIntegrable 0 1)
      (hg''_cont.intervalIntegrable 0 1)
    rw [show w 1 * g' 1 - w 0 * g' 0 = 0 from by simp [w], zero_sub,
      show (fun s : ℝ ↦ w s * g'' s) = fun s ↦ -(1 / 2 : ℝ) * (s * (1 - s) * g'' s) from
        funext fun _ ↦ by dsimp [w]; ring, intervalIntegral.integral_const_mul] at hibp2
    simp only [one_mul] at hibp1; dsimp [u] at hibp1 ⊢; linarith
  have hsub_eq : U x - U (x + Δ) + (1 / 2 : ℝ) * ⟪gradU x + gradU (x + Δ), Δ⟫_ℝ =
      -(∫ s in (0 : ℝ)..1, (g s - (g 0 + g 1) / 2)) := by
    rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, ← hU_diff]
    have hg01 : (g 0 + g 1) / 2 = (1 / 2 : ℝ) * ⟪gradU x + gradU (x + Δ), Δ⟫_ℝ := by
      dsimp [g]; rw [zero_smul, add_zero, one_smul, inner_add_left]; ring
    simp [hg01]; ring
  rw [hsub_eq, htrapezoid, abs_neg, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hint_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
    (f := fun s ↦ s * (1 - s) * g'' s)
  have hint_mono : ∫ s in (0 : ℝ)..1, |s * (1 - s) * g'' s| ≤
      ∫ s in (0 : ℝ)..1, s * (1 - s) * (M₃ * ‖Δ‖ ^ 3) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_abs.comp (((continuous_id.mul (continuous_const.sub continuous_id)).mul
        hg''_cont))).intervalIntegrable 0 1)
      (((continuous_id.mul (continuous_const.sub continuous_id)).mul
        continuous_const).intervalIntegrable 0 1) fun s hs ↦ by
      have hsn : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
      rw [abs_mul, abs_of_nonneg hsn]; exact mul_le_mul_of_nonneg_left (hg''_bdd s hs) hsn
  have hint_16 : ∫ s in (0 : ℝ)..1, s * (1 - s) * (M₃ * ‖Δ‖ ^ 3) = (M₃ * ‖Δ‖ ^ 3) / 6 := by
    rw [intervalIntegral.integral_mul_const (μ := volume) (r := M₃ * ‖Δ‖ ^ 3)]
    have hsub : ∫ s : ℝ in (0 : ℝ)..1, (s - s ^ 2) = (∫ s : ℝ in (0 : ℝ)..1, s) -
        ∫ s : ℝ in (0 : ℝ)..1, s ^ 2 := intervalIntegral.integral_sub
      (continuous_id.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1)
    have hpoly : (∫ s : ℝ in (0 : ℝ)..1, s * (1 - s)) = 1 / 6 := by
      rw [intervalIntegral.integral_congr (fun _ _ ↦ by ring :
        ∀ s ∈ Set.uIcc (0 : ℝ) 1, s * (1 - s) = s - s ^ 2), hsub, integral_id, integral_pow]
      norm_num
    rw [hpoly]; ring
  linarith

private lemma ulaGaussianNoise_norm_cube_le {d : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 3) (ulaGaussianNoise d h) ∧
    (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 3 ∂ulaGaussianNoise d h) ≤
      Real.sqrt (24 * (d : ℝ) ^ 3 * h ^ 3) := by
  rcases ulaGaussianNoise_moments (d := d) hh with ⟨-, hz2_int, hz4_int, -, hz2_eq, hz4_le⟩
  have hz3_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 3) (ulaGaussianNoise d h) :=
    integrable_nonneg_of_le_md (by fun_prop) ((integrable_const (1 : ℝ)).add hz4_int)
      (fun _ ↦ by positivity) fun z ↦ by
        change ‖z‖ ^ 3 ≤ 1 + ‖z‖ ^ 4
        rcases le_total ‖z‖ 1 with h1 | h1
        · linarith [pow_le_one₀ (norm_nonneg z) h1 (n := 3), pow_nonneg (norm_nonneg z) 4]
        · nlinarith [mul_nonneg (pow_nonneg (norm_nonneg z) 3) (sub_nonneg.mpr h1)]
  have hz4_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ 2) ^ 2)
      (ulaGaussianNoise d h) := hz4_int.congr (Filter.Eventually.of_forall fun z ↦ by ring)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := ulaGaussianNoise d h)
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hz2_int)
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hz4_sq)
  have hprod : (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ * ‖z‖ ^ 2 ∂ulaGaussianNoise d h) ^ 2 ≤
      24 * (d : ℝ) ^ 3 * h ^ 3 := by
    refine hcs.trans ?_
    rw [hz2_eq, show (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ 2) ^ 2) = fun z ↦ ‖z‖ ^ 4 from
      funext fun z ↦ by ring]
    exact (mul_le_mul_of_nonneg_left hz4_le (by positivity)).trans_eq (by ring)
  refine ⟨hz3_int, ?_⟩
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 3) = fun z ↦ ‖z‖ * ‖z‖ ^ 2 from
    funext fun z ↦ by ring,
    ← Real.sqrt_sq (integral_nonneg fun z ↦ mul_nonneg (norm_nonneg z) (sq_nonneg _))]
  exact Real.sqrt_le_sqrt hprod

private lemma ulaNoise_shift_pow_le {d : ℕ} {h C₁ C₂ : ℝ} (k : ℕ)
    (v : EuclideanSpace ℝ (Fin d))
    (hz : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ k) (ulaGaussianNoise d h))
    (hpt : ∀ z : EuclideanSpace ℝ (Fin d), ‖v + z‖ ^ k ≤ C₁ * ‖v‖ ^ k + C₂ * ‖z‖ ^ k)
    {M : ℝ} (hM : C₁ * ‖v‖ ^ k + C₂ * ∫ z, ‖z‖ ^ k ∂ulaGaussianNoise d h ≤ M) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖v + z‖ ^ k) (ulaGaussianNoise d h) ∧
      (∫ z : EuclideanSpace ℝ (Fin d), ‖v + z‖ ^ k ∂ulaGaussianNoise d h) ≤ M := by
  have hi := integrable_nonneg_of_le_md (by fun_prop) ((integrable_const (C₁ * ‖v‖ ^ k)).add
    (hz.const_mul C₂)) (fun _ ↦ by positivity) hpt
  have hle := integral_lin2_le_md hi (integrable_const (1 : ℝ)) hz (fun z ↦ by simpa using hpt z)
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hle; exact ⟨hi, hle.trans hM⟩

/-- $O(h^{3/2})$ one-step MALA log-ratio expectation bound under $C^2$ directional derivatives
along line segments with $|g''(s)| \le M_3 \|\Delta\|^3$. -/
theorem malaLogRatio_integral_le {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : ℝ≥0} (hgrad : ∀ x, HasGradientAt U (gradU x) x)
    (hlip : LipschitzWith K gradU) {M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (hC2 : ∀ x Δ : EuclideanSpace ℝ (Fin d),
      ∃ g' g'' : ℝ → ℝ, Continuous g'' ∧
        (∀ s, HasDerivAt (fun t ↦ ⟪gradU (x + t • Δ), Δ⟫_ℝ) (g' s) s) ∧
        (∀ s, HasDerivAt g' (g'' s) s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, |g'' s| ≤ M₃ * ‖Δ‖ ^ 3)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ z, |malaLogRatio U gradU h x (ulaStep gradU h x z)| ∂ulaGaussianNoise d h) ≤
      (M₃ / 3) * (h ^ 3 * ‖gradU x‖ ^ 3 + Real.sqrt (24 * (d : ℝ) ^ 3 * h ^ 3)) +
      (K : ℝ) * h ^ 2 * ‖gradU x‖ ^ 2 +
      (K : ℝ) * h * ‖gradU x‖ * Real.sqrt (2 * (d : ℝ) * h) / 2 +
      (K : ℝ) ^ 2 * h * (h ^ 2 * ‖gradU x‖ ^ 2 + 2 * (d : ℝ) * h) / 2 := by
  let v : EuclideanSpace ℝ (Fin d) := -h • gradU x
  have hv_norm : ‖v‖ = h * ‖gradU x‖ := by simp [v, norm_smul, Real.norm_of_nonneg hh.le]
  rcases ulaGaussianNoise_moments (d := d) hh.le with ⟨hz1, hz2, -, h1_le, hz2_eq, -⟩
  rcases ulaGaussianNoise_norm_cube_le (d := d) hh.le with ⟨hz3, h3_le⟩
  rcases ulaNoise_shift_pow_le (C₁ := 1) (C₂ := 1) (M := ‖v‖ + Real.sqrt (2 * (d : ℝ) * h))
    1 v (by simpa using hz1) (fun z ↦ by simpa using norm_add_le v z)
    (by simp only [pow_one, one_mul]; linarith) with ⟨hΔ1, hi1⟩
  rcases ulaNoise_shift_pow_le (C₁ := 2) (C₂ := 2) (M := 2 * ‖v‖ ^ 2 + 4 * (d : ℝ) * h)
    2 v hz2 (fun z ↦ norm_add_sq_le_md v z) (by rw [hz2_eq]; linarith) with ⟨hΔ2, hi2⟩
  rcases ulaNoise_shift_pow_le (C₁ := 4) (C₂ := 4)
    (M := 4 * ‖v‖ ^ 3 + 4 * Real.sqrt (24 * (d : ℝ) ^ 3 * h ^ 3)) 3 v hz3 (fun z ↦ by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v z) 3
      nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg z), sq_nonneg (‖v‖ - ‖z‖),
        add_nonneg (norm_nonneg v) (norm_nonneg z)]) (by linarith) with ⟨hΔ3, hi3⟩
  simp only [pow_one] at hΔ1 hi1; rw [hv_norm] at hi1 hi2 hi3
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      |malaLogRatio U gradU h x (ulaStep gradU h x z)| ≤ (M₃ / 12) * ‖v + z‖ ^ 3 +
        (h / 2) * (K : ℝ) * ‖gradU x‖ * ‖v + z‖ + (h / 4) * (K : ℝ) ^ 2 * ‖v + z‖ ^ 2 :=
    fun z ↦ by
      let Δ := v + z
      rw [show ulaStep gradU h x z = x + Δ from by rw [ulaStep_def]; dsimp [Δ, v]; module]
      have htrap := mala_trapezoid_bound hgrad hlip.continuous hC2 x Δ
      have h4h : 4 * h ≠ 0 := by positivity
      have halg : (‖(x + Δ) - x + h • gradU x‖ ^ 2 - ‖x - (x + Δ) + h • gradU (x + Δ)‖ ^ 2) /
            (4 * h) = (1 / 2 : ℝ) * ⟪gradU x + gradU (x + Δ), Δ⟫_ℝ +
            (h / 4) * (‖gradU x‖ ^ 2 - ‖gradU (x + Δ)‖ ^ 2) := by
        rw [show (x + Δ) - x + h • gradU x = Δ + h • gradU x from by abel,
          show x - (x + Δ) + h • gradU (x + Δ) = -(Δ - h • gradU (x + Δ)) from by abel,
          norm_neg, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right,
          real_inner_smul_right, norm_smul, norm_smul, Real.norm_of_nonneg hh.le,
          mul_pow, mul_pow, real_inner_comm (gradU x) Δ, real_inner_comm (gradU (x + Δ)) Δ,
          inner_add_left]; field_simp [h4h]; ring
      have hgd : |‖gradU x‖ ^ 2 - ‖gradU (x + Δ)‖ ^ 2| ≤
          (K : ℝ) * ‖Δ‖ * (2 * ‖gradU x‖ + (K : ℝ) * ‖Δ‖) := by
        have hld : |‖gradU x‖ - ‖gradU (x + Δ)‖| ≤ (K : ℝ) * ‖Δ‖ :=
          (abs_norm_sub_norm_le _ _).trans (by
            simpa [dist_eq_norm, sub_add_cancel_left, norm_neg] using hlip.dist_le_mul x (x + Δ))
        have hsd : ‖gradU x‖ + ‖gradU (x + Δ)‖ ≤ 2 * ‖gradU x‖ + (K : ℝ) * ‖Δ‖ := by
          linarith [show ‖gradU (x + Δ)‖ - ‖gradU x‖ ≤ |‖gradU x‖ - ‖gradU (x + Δ)‖| from by
            rw [abs_sub_comm]; exact le_abs_self _]
        rw [show ‖gradU x‖ ^ 2 - ‖gradU (x + Δ)‖ ^ 2 =
            (‖gradU x‖ - ‖gradU (x + Δ)‖) * (‖gradU x‖ + ‖gradU (x + Δ)‖) from by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul hld hsd (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      dsimp [malaLogRatio]; rw [halg]
      have htri := abs_add_le (U x - U (x + Δ) + (1 / 2 : ℝ) * ⟪gradU x + gradU (x + Δ), Δ⟫_ℝ)
        ((h / 4) * (‖gradU x‖ ^ 2 - ‖gradU (x + Δ)‖ ^ 2))
      rw [abs_mul, abs_of_pos (by positivity : 0 < h / 4)] at htri
      have := mul_le_mul_of_nonneg_left hgd (by positivity : 0 ≤ h / 4)
      have hre : U x - U (x + Δ) + ((1 / 2 : ℝ) * ⟪gradU x + gradU (x + Δ), Δ⟫_ℝ +
            (h / 4) * (‖gradU x‖ ^ 2 - ‖gradU (x + Δ)‖ ^ 2)) =
          (U x - U (x + Δ) + (1 / 2 : ℝ) * ⟪gradU x + gradU (x + Δ), Δ⟫_ℝ) +
            (h / 4) * (‖gradU x‖ ^ 2 - ‖gradU (x + Δ)‖ ^ 2) := by ring
      rw [hre]; linarith
  have hLHS : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      |malaLogRatio U gradU h x (ulaStep gradU h x z)|) (ulaGaussianNoise d h) := by
    have hU_c : Continuous U := continuous_iff_continuousAt.mpr fun y ↦ (hgrad y).continuousAt
    have hsc : Continuous (ulaStep gradU h x) := continuous_const.add continuous_id
    have hc : Continuous (fun z ↦ |malaLogRatio U gradU h x (ulaStep gradU h x z)|) := by
      simpa [malaLogRatio_def] using ((continuous_const.sub (hU_c.comp hsc)).add
        (((((hsc.sub continuous_const).add continuous_const).norm.pow 2).sub
          (((continuous_const.sub hsc).add ((hlip.continuous.comp hsc).const_smul h)).norm.pow
            2)).div_const (4 * h))).abs
    exact integrable_nonneg_of_le_md hc.aestronglyMeasurable
      (((hΔ3.const_mul (M₃ / 12)).add (hΔ1.const_mul ((h / 2) * (K : ℝ) * ‖gradU x‖))).add
        (hΔ2.const_mul ((h / 4) * (K : ℝ) ^ 2))) (fun _ ↦ abs_nonneg _) hpt
  have hmono := integral_lin3_le_md hLHS hΔ3 hΔ1 hΔ2 hpt
  have ht1 := mul_le_mul_of_nonneg_left hi3 (by positivity : 0 ≤ M₃ / 12)
  have ht2 := mul_le_mul_of_nonneg_left hi1 (by positivity : 0 ≤ (h / 2) * (K : ℝ) * ‖gradU x‖)
  have ht3 := mul_le_mul_of_nonneg_left hi2 (by positivity : 0 ≤ (h / 4) * (K : ℝ) ^ 2)
  have hsq_g : (K : ℝ) * h ^ 2 * ‖gradU x‖ ^ 2 / 2 ≤ (K : ℝ) * h ^ 2 * ‖gradU x‖ ^ 2 := by
    nlinarith [show 0 ≤ (K : ℝ) * h ^ 2 * ‖gradU x‖ ^ 2 from by positivity]
  linarith

end MALADiscrepancy

end ProbabilityTheory
