module

public import PaperLib.Dynamics.PlanarCenter.Basic
public import PaperLib.Dynamics.PlanarCenter.HolomorphicReturnTime
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Dynamics.PlanarCenter.HolomorphicSeparatrix
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Analytic.Inverse

/-!
# Holomorphic Hadamard Factorization and Implicit Return Time in Straightened Coordinates

Complex polar integration for non-vanishing planar integral curves, holomorphic Hadamard
factorization $Z_{\mathbb{C}}(\tau, z, w) = z M_{\mathbb{C}}(\tau, z, w)$ along the invariant
manifold $\{z = 0\}$ of a straightened planar center flow, and real-analytic implicit function
extraction of the first-return time $T(q)$ near $T(0, 0) = 2\pi / \omega$.

## Main declarations

- `Dynamics.complex_polar_ode_integrates`: polar radius $\rho(t) > 0$ and integrated angular
  coordinate $\theta(t)$ for any non-vanishing planar integral curve.
- `Dynamics.exists_holomorphic_separatrix_factor`: Hadamard factorization of the complexified
  flow around $(2\pi / \omega, (0, 0))$ with $M_R(2\pi / \omega, (0, 0)) = 1$ and
  $\partial_t M_R(2\pi / \omega, (0, 0)) = -i\omega$.
- `Dynamics.exists_analyticAt_implicit_returnTime`: real-analytic implicit return time $T(q)$
  solving $\mathrm{Im}\,M_R(T(q), q) = 0$ near $(0, 0)$.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Dynamics

section ReturnTimeFactor

section ReturnTimeFromSeparatrix

lemma complex_polar_ode_integrates {X : ℝ × ℝ → ℝ × ℝ} {U₁ : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ} (hq : q ≠ (0, 0)) (hX_cont : ContinuousOn X U₁)
    (hγ_curve : IsPlanarIntegralCurveIn X U₁ q γ) (hγ_ne : ∀ t : ℝ, γ t ≠ (0, 0)) :
    let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (((γ t).1 ^ 2 + (γ t).2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))
    let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
      ((γ s).1 * (X (γ s)).2 - (γ s).2 * (X (γ s)).1) / ((γ s).1 ^ 2 + (γ s).2 ^ 2)
    ρ 0 = 1 ∧ (∀ t : ℝ, 0 < ρ t) ∧ Continuous ρ ∧
    (∀ t : ℝ, HasDerivAt ρ (deriv ρ t) t) ∧
    θ 0 = 0 ∧ Continuous θ ∧
    (∀ t : ℝ, HasDerivAt θ
      (((γ t).1 * (X (γ t)).2 - (γ t).2 * (X (γ t)).1) / ((γ t).1 ^ 2 + (γ t).2 ^ 2)) t) ∧
    ∀ t : ℝ, γ t = ρ t • rotPlanarVec q (θ t) := by
  intro ρ θ
  have hq2 : 0 < q.1 ^ 2 + q.2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : q.1 ^ 2 + q.2 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hq (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
  have hγ2_pos : ∀ t : ℝ, 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 := fun t ↦ by
    by_contra hle; push Not at hle
    have h0 : (γ t).1 ^ 2 + (γ t).2 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hγ_ne t (Prod.ext (by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2])
      (by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]))
  have hρ0 : ρ 0 = 1 := by
    dsimp [ρ]; rw [hγ_curve.1, div_self hq2.ne', Real.sqrt_one]
  have hρ_pos : ∀ t : ℝ, 0 < ρ t := fun t ↦
    Real.sqrt_pos.mpr (div_pos (hγ2_pos t) hq2)
  have hR_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ ((γ s).1 ^ 2 + (γ s).2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))
      (2 * ((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2) / (q.1 ^ 2 + q.2 ^ 2)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ (γ s).1) (X (γ t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_curve.2.2 t)
    have hd2 : HasDerivAt (fun s ↦ (γ s).2) (X (γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_curve.2.2 t)
    convert (((hd1.pow 2).add (hd2.pow 2)).div_const (q.1 ^ 2 + q.2 ^ 2)) using 1
    ring
  have hρ_hd : ∀ t : ℝ, HasDerivAt ρ
      ((2 * ((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2) / (q.1 ^ 2 + q.2 ^ 2)) /
        (2 * ρ t)) t := fun t ↦
    HasDerivAt.sqrt (hR_deriv t) (div_pos (hγ2_pos t) hq2).ne'
  have hρ_cont : Continuous ρ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hρ_hd t).continuousAt
  let ω_ang : ℝ → ℝ := fun s ↦
    ((γ s).1 * (X (γ s)).2 - (γ s).2 * (X (γ s)).1) / ((γ s).1 ^ 2 + (γ s).2 ^ 2)
  have hXγ_cont : Continuous (fun s ↦ X (γ s)) :=
    hX_cont.comp_continuous hγ_curve.continuous hγ_curve.2.1
  have hω_cont : Continuous ω_ang := by
    dsimp [ω_ang]
    refine Continuous.div ?_ ?_ (fun s ↦ (hγ2_pos s).ne')
    · exact (hγ_curve.continuous.fst.mul hXγ_cont.snd).sub
        (hγ_curve.continuous.snd.mul hXγ_cont.fst)
    · exact (hγ_curve.continuous.fst.pow 2).add (hγ_curve.continuous.snd.pow 2)
  have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
  have hθ_hd : ∀ t : ℝ, HasDerivAt θ (ω_ang t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable 0 t)
      (hω_cont.stronglyMeasurableAtFilter _ _) hω_cont.continuousAt
  have hθ_cont : Continuous θ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hθ_hd t).continuousAt
  let W : ℝ → ℂ := fun t ↦ ((γ t).1 : ℂ) + Complex.I * ((γ t).2 : ℂ)
  let Q_inv : ℝ → ℂ := fun t ↦
    W t * (((ρ t : ℂ))⁻¹ * Complex.exp (-Complex.I * (θ t : ℂ)))
  have hQ_deriv0 : ∀ t : ℝ, HasDerivAt Q_inv 0 t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ ((γ s).1 : ℂ)) ((X (γ t)).1 : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_curve.2.2 t))
    have hd2 : HasDerivAt (fun s ↦ ((γ s).2 : ℂ)) ((X (γ t)).2 : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_curve.2.2 t))
    have hdW : HasDerivAt W (((X (γ t)).1 : ℂ) + Complex.I * ((X (γ t)).2 : ℂ)) t :=
      hd1.add (hd2.const_mul Complex.I)
    have hdρ_c : HasDerivAt (fun s ↦ (ρ s : ℂ)) ((deriv ρ t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hρ_hd t).differentiableAt.hasDerivAt
    have hdρ_inv : HasDerivAt (fun s ↦ ((ρ s : ℂ))⁻¹)
        (-((deriv ρ t : ℝ) : ℂ) / ((ρ t : ℂ) ^ 2)) t :=
      HasDerivAt.inv hdρ_c (Complex.ofReal_ne_zero.mpr (hρ_pos t).ne')
    have hdθ_c : HasDerivAt (fun s ↦ -Complex.I * (θ s : ℂ))
        (-Complex.I * ((ω_ang t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hθ_hd t)).const_mul (-Complex.I)
    have hdexp : HasDerivAt (fun s ↦ Complex.exp (-Complex.I * (θ s : ℂ)))
        (Complex.exp (-Complex.I * (θ t : ℂ)) * (-Complex.I * ((ω_ang t : ℝ) : ℂ))) t :=
      hdθ_c.cexp
    refine (hdW.mul (hdρ_inv.mul hdexp)).congr_deriv ?_
    have hρ_sq : (ρ t : ℂ) ^ 2 =
        (((γ t).1 ^ 2 + (γ t).2 ^ 2 : ℝ) : ℂ) / ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (hγ2_pos t).le hq2.le),
        Complex.ofReal_div]
    have hρ_d_eq : ((deriv ρ t : ℝ) : ℂ) * (ρ t : ℂ) =
        (((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2 : ℝ) : ℂ) /
          ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
      rw [(hρ_hd t).deriv, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      congr 1; field_simp [(hρ_pos t).ne', hq2.ne']
    have hρ_ne : (ρ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ_pos t).ne'
    have hγ2_ne : (((γ t).1 ^ 2 + (γ t).2 ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hγ2_pos t).ne'
    have hq2_ne : ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq2.ne'
    have hrat : ((deriv ρ t : ℝ) : ℂ) / (ρ t : ℂ) =
        (((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2 : ℝ) : ℂ) /
          (((γ t).1 ^ 2 + (γ t).2 ^ 2 : ℝ) : ℂ) := by
      rw [div_eq_div_iff hρ_ne hγ2_ne]
      have hsq_mul : (ρ t : ℂ) ^ 2 * ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) =
          (((γ t).1 ^ 2 + (γ t).2 ^ 2 : ℝ) : ℂ) := by
        rw [hρ_sq, div_mul_cancel₀ _ hq2_ne]
      calc ((deriv ρ t : ℝ) : ℂ) * (((γ t).1 ^ 2 + (γ t).2 ^ 2 : ℝ) : ℂ)
          = ((deriv ρ t : ℝ) : ℂ) * ((ρ t : ℂ) ^ 2 * ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ)) := by
            rw [hsq_mul]
        _ = (((deriv ρ t : ℝ) : ℂ) * (ρ t : ℂ)) *
              ((ρ t : ℂ) * ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ)) := by ring
        _ = (((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2 : ℝ) : ℂ) * (ρ t : ℂ) := by
            rw [hρ_d_eq, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hq2_ne, mul_comm]
    have hcomb : (((X (γ t)).1 : ℂ) + Complex.I * ((X (γ t)).2 : ℂ)) -
        W t * (((deriv ρ t : ℝ) : ℂ) / (ρ t : ℂ) + Complex.I * ((ω_ang t : ℝ) : ℂ)) = 0 := by
      rw [hrat]
      dsimp [W, ω_ang]
      push_cast
      push_cast at hγ2_ne
      field_simp [hγ2_ne]
      linear_combination
        ((((X (γ t)).1 : ℂ) * ((γ t).2 : ℂ) ^ 2 -
          ((X (γ t)).2 : ℂ) * ((γ t).1 : ℂ) * ((γ t).2 : ℂ))) * Complex.I_sq
    calc (((X (γ t)).1 : ℂ) + Complex.I * ((X (γ t)).2 : ℂ)) *
            (((ρ t : ℂ))⁻¹ * Complex.exp (-Complex.I * (θ t : ℂ))) +
          W t * (-((deriv ρ t : ℝ) : ℂ) / (ρ t : ℂ) ^ 2 * Complex.exp (-Complex.I * (θ t : ℂ)) +
            ((ρ t : ℂ))⁻¹ * (Complex.exp (-Complex.I * (θ t : ℂ)) *
              (-Complex.I * ((ω_ang t : ℝ) : ℂ))))
        = (((X (γ t)).1 : ℂ) + Complex.I * ((X (γ t)).2 : ℂ) -
            W t * (((deriv ρ t : ℝ) : ℂ) / (ρ t : ℂ) + Complex.I * ((ω_ang t : ℝ) : ℂ))) *
            (((ρ t : ℂ))⁻¹ * Complex.exp (-Complex.I * (θ t : ℂ))) := by
          field_simp [hρ_ne]; ring
      _ = 0 := by rw [hcomb, zero_mul]
  refine ⟨hρ0, hρ_pos, hρ_cont, fun t ↦ (hρ_hd t).differentiableAt.hasDerivAt,
    hθ0, hθ_cont, hθ_hd, fun t ↦ ?_⟩
  have hQ_eq0 := is_const_of_deriv_eq_zero (fun s ↦ (hQ_deriv0 s).differentiableAt)
    (fun s ↦ (hQ_deriv0 s).deriv) t 0
  have hQ0 : Q_inv 0 = (q.1 : ℂ) + Complex.I * (q.2 : ℂ) := by
    simp [Q_inv, W, hρ0, hθ0, hγ_curve.1]
  rw [hQ0] at hQ_eq0
  have hW_eq : W t = ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) *
      ((ρ t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) := by
    have hmul := congrArg (fun z : ℂ ↦ z * ((ρ t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))) hQ_eq0
    dsimp [Q_inv] at hmul
    have hρ_ne : (ρ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ_pos t).ne'
    have hexp_cancel : Complex.exp (-Complex.I * (θ t : ℂ)) * Complex.exp (Complex.I * (θ t : ℂ)) =
        1 := by
      rw [← Complex.exp_add]; simp
    calc W t = W t * ((((ρ t : ℂ))⁻¹ * (ρ t : ℂ)) *
            (Complex.exp (-Complex.I * (θ t : ℂ)) * Complex.exp (Complex.I * (θ t : ℂ)))) := by
          rw [inv_mul_cancel₀ hρ_ne, hexp_cancel, mul_one, mul_one]
      _ = Q_inv t * ((ρ t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) := by
          dsimp [Q_inv]; ring
      _ = ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) *
            ((ρ t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) := hmul
  rw [show Complex.I * (θ t : ℂ) = (θ t : ℂ) * Complex.I by ring, Complex.exp_mul_I] at hW_eq
  have hre := congrArg Complex.re hW_eq
  have him := congrArg Complex.im hW_eq
  simp [W, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre him
  rw [rotPlanarVec_def]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linarith [show q.1 * (ρ t * Real.cos (θ t)) - q.2 * (ρ t * Real.sin (θ t)) =
      ρ t * (q.1 * Real.cos (θ t) - q.2 * Real.sin (θ t)) by ring]
  · simp only [Prod.smul_snd, smul_eq_mul]
    linarith [show q.1 * (ρ t * Real.sin (θ t)) + q.2 * (ρ t * Real.cos (θ t)) =
      ρ t * (q.1 * Real.sin (θ t) + q.2 * Real.cos (θ t)) by ring]

private lemma analyticAt_complex_eventuallyEq_zero_of_real {g : ℂ → ℂ} {x₀ : ℝ}
    (hg : AnalyticAt ℂ g (x₀ : ℂ)) (hreal : ∀ᶠ s : ℝ in 𝓝 x₀, g (s : ℂ) = 0) :
    ∀ᶠ z : ℂ in 𝓝 (x₀ : ℂ), g z = 0 := by
  refine hg.frequently_zero_iff_eventually_zero.mp ?_
  rw [Filter.Frequently, eventually_nhdsWithin_iff]
  intro hev
  obtain ⟨ε, hε, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp hreal
  obtain ⟨δ, hδ, hball_c⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set d : ℝ := min (ε / 2) (δ / 2)
  have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hδ)
  have hs_r : x₀ + d ∈ ball x₀ ε := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hs_c : ((x₀ + d : ℝ) : ℂ) ∈ ball (x₀ : ℂ) δ := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hd_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hs_ne : ((x₀ + d : ℝ) : ℂ) ≠ (x₀ : ℂ) :=
    Complex.ofReal_injective.ne (by linarith)
  exact hball_c _ hs_c hs_ne (hball_r _ hs_r)

private lemma holomorphic_separatrix_complex_extension {X : ℝ × ℝ → ℝ × ℝ} {G : ℂ × ℂ → ℂ}
    {ω r_sep T_max δ₁ : ℝ} {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hω : 0 < ω) (hT_max : 2 * Real.pi / ω < T_max) (hδ₁ : 0 < δ₁)
    (hG_an : AnalyticAt ℂ G (0, 0))
    (hX_sep : ∀ p ∈ ball ((0, 0) : ℝ × ℝ) r_sep,
      let z : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
      ((X p).1 : ℂ) + Complex.I * ((X p).2 : ℂ) =
        -Complex.I * (ω : ℂ) * z * (1 + G (z, star z)))
    (hΨ_an : AnalyticOnNhd ℝ Ψ (Ioo (-T_max) T_max ×ˢ ball (0, 0) δ₁))
    (hΨ_maps : ∀ t ∈ Ioo (-T_max) T_max, ∀ q ∈ ball (0, 0) δ₁, Ψ (t, q) ∈ ball (0, 0) r_sep)
    (hΨ0_q : ∀ q ∈ ball (0, 0) δ₁, Ψ (0, q) = q)
    (hΨt_0 : ∀ t ∈ Ioo (-T_max) T_max, Ψ (t, (0, 0)) = (0, 0))
    (hΨ_ode : ∀ q ∈ ball (0, 0) δ₁, ∀ t ∈ Ioo (-T_max) T_max,
      HasDerivAt (fun s ↦ Ψ (s, q)) (X (Ψ (t, q))) t) :
    ∃ F₁ F₂ : ℂ × ℂ × ℂ → ℂ,
      (∀ t ∈ Ioo (-T_max) T_max, AnalyticAt ℂ F₁ ((t : ℂ), 0, 0)) ∧
      (∀ t ∈ Ioo (-T_max) T_max, AnalyticAt ℂ F₂ ((t : ℂ), 0, 0)) ∧
      (∀ t ∈ Ioo (-T_max) T_max, F₁ ((t : ℂ), 0, 0) = 0 ∧ F₂ ((t : ℂ), 0, 0) = 0) ∧
      (∀ (t : ℝ) (q : ℝ × ℝ), (t, q) ∈ Ioo (-T_max) T_max ×ˢ ball (0, 0) δ₁ →
        F₁ ((t : ℂ), (q.1 : ℂ) + Complex.I * (q.2 : ℂ),
          (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) =
          ((Ψ (t, q)).1 : ℂ) + Complex.I * ((Ψ (t, q)).2 : ℂ)) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
        F₁ (0, p.1, p.2) = p.1 ∧ F₂ (0, p.1, p.2) = p.2) ∧
      (∀ t ∈ Icc 0 (2 * Real.pi / ω),
        (fun p : ℂ × ℂ × ℂ ↦ fderiv ℂ F₁ p (1, 0, 0) -
          (-Complex.I * (ω : ℂ) * F₁ p * (1 + G (F₁ p, F₂ p)))) =ᶠ[𝓝 ((t : ℂ), 0, 0)] 0) := by
  let toPi3 : ℝ × (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      else if i = 1 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      else (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let fromPi3 : (Fin 3 → ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
    (ContinuousLinearMap.proj (0 : Fin 3)).prod
      ((ContinuousLinearMap.proj (1 : Fin 3)).prod (ContinuousLinearMap.proj (2 : Fin 3)))
  let toPi2 : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  let U_real : Set (ℝ × (ℝ × ℝ)) := Ioo (-T_max) T_max ×ˢ ball (0, 0) δ₁
  have hU_open : IsOpen U_real := isOpen_Ioo.prod isOpen_ball
  let U_pi : Set (Fin 3 → ℝ) := fromPi3 ⁻¹' U_real
  have hU_pi : IsOpen U_pi := fromPi3.continuous.isOpen_preimage U_real hU_open
  let Ψ_pi : (Fin 3 → ℝ) → (Fin 2 → ℝ) := toPi2 ∘ Ψ ∘ fromPi3
  have hΨ_pi : AnalyticOnNhd ℝ Ψ_pi U_pi := fun x hx ↦
    (toPi2.analyticAt _).comp ((hΨ_an _ hx).comp (fromPi3.analyticAt x))
  obtain ⟨W_C, _, hW_real, _, Ψ_C, hΨC_an, hΨC_real, _⟩ :=
    hΨ_pi.exists_complexification_pi hU_pi
  have h2I_inv : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    calc 1 = -(Complex.I * Complex.I) := by simp
      _ = 2 * Complex.I * (-Complex.I / 2) := by ring
  let fromConj3 : ℂ × ℂ × ℂ →L[ℂ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
      else if i = 1 then
        ((1 / 2 : ℂ) • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)) +
          (1 / 2 : ℂ) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))
      else
        (((2 * Complex.I)⁻¹ : ℂ) •
            (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)) -
          ((2 * Complex.I)⁻¹ : ℂ) •
            (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))
  let F₁ : ℂ × ℂ × ℂ → ℂ := fun p ↦ Ψ_C (fromConj3 p) 0 + Complex.I * Ψ_C (fromConj3 p) 1
  let F₂ : ℂ × ℂ × ℂ → ℂ := fun p ↦ Ψ_C (fromConj3 p) 0 - Complex.I * Ψ_C (fromConj3 p) 1
  have hfrom_real : ∀ (t : ℝ) (q : ℝ × ℝ),
      fromConj3 ((t : ℂ), (q.1 : ℂ) + Complex.I * (q.2 : ℂ),
        (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) = fun i : Fin 3 ↦ (toPi3 (t, q) i : ℂ) := by
    intro t q; ext i; fin_cases i
    · simp [fromConj3, toPi3]
    · simp only [fromConj3, ContinuousLinearMap.pi_apply, toPi3]
      change ((1 / 2 : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) +
        (1 / 2 : ℂ) * ((q.1 : ℂ) - Complex.I * (q.2 : ℂ))) = (q.1 : ℂ)
      ring
    · have h1 : fromConj3 ((t : ℂ), (q.1 : ℂ) + Complex.I * (q.2 : ℂ),
          (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) ((fun i ↦ i) ⟨2, by decide⟩) =
          (-Complex.I / 2) * (((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) -
            ((q.1 : ℂ) - Complex.I * (q.2 : ℂ))) := by
        simp [fromConj3, h2I_inv]; ring
      rw [h1]
      have h2 : toPi3 (t, q) ((fun i ↦ i) ⟨2, by decide⟩) = q.2 := by simp [toPi3]
      rw [h2]
      calc (-Complex.I / 2) * (((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) -
              ((q.1 : ℂ) - Complex.I * (q.2 : ℂ)))
          = -(Complex.I * Complex.I) * (q.2 : ℂ) := by ring
        _ = (q.2 : ℂ) := by simp
  have hF_real_slice : ∀ (t : ℝ) (q : ℝ × ℝ), (t, q) ∈ U_real →
      fromConj3 ((t : ℂ), (q.1 : ℂ) + Complex.I * (q.2 : ℂ),
        (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) ∈ W_C ∧
      F₁ ((t : ℂ), (q.1 : ℂ) + Complex.I * (q.2 : ℂ),
        (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) =
        ((Ψ (t, q)).1 : ℂ) + Complex.I * ((Ψ (t, q)).2 : ℂ) ∧
      F₂ ((t : ℂ), (q.1 : ℂ) + Complex.I * (q.2 : ℂ),
        (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) =
        star (((Ψ (t, q)).1 : ℂ) + Complex.I * ((Ψ (t, q)).2 : ℂ)) := by
    intro t q htq
    have hmem_pi : toPi3 (t, q) ∈ U_pi := by
      change fromPi3 (toPi3 (t, q)) ∈ U_real
      have : fromPi3 (toPi3 (t, q)) = (t, q) := by ext <;> simp [fromPi3, toPi3]
      rwa [this]
    have hW := (hW_real (toPi3 (t, q))).mpr hmem_pi
    have hΨv := hΨC_real (toPi3 (t, q)) hmem_pi
    have h0 : Ψ_pi (toPi3 (t, q)) 0 = (Ψ (t, q)).1 := by
      have : fromPi3 (toPi3 (t, q)) = (t, q) := by ext <;> simp [fromPi3, toPi3]
      simp [Ψ_pi, toPi2, this]
    have h1 : Ψ_pi (toPi3 (t, q)) 1 = (Ψ (t, q)).2 := by
      have : fromPi3 (toPi3 (t, q)) = (t, q) := by ext <;> simp [fromPi3, toPi3]
      simp [Ψ_pi, toPi2, this]
    dsimp [F₁, F₂]
    rw [hfrom_real t q, hΨv]
    refine ⟨hW, ?_, ?_⟩
    · simp only [h0, h1]
    · simp [h0, h1, sub_eq_add_neg]
  have hF₁_an : ∀ t ∈ Ioo (-T_max) T_max, AnalyticAt ℂ F₁ ((t : ℂ), 0, 0) := fun t ht ↦ by
    have h0q : (t, ((0 : ℝ), (0 : ℝ))) ∈ U_real := ⟨ht, mem_ball_self hδ₁⟩
    have hW0 : fromConj3 ((t : ℂ), 0, 0) ∈ W_C := by
      simpa using (hF_real_slice t (0, 0) h0q).1
    have hcomp := (hΨC_an _ hW0).comp_of_eq (fromConj3.analyticAt ((t : ℂ), 0, 0)) rfl
    exact ((ContinuousLinearMap.proj (0 : Fin 2)).analyticAt _ |>.comp hcomp).add
      (analyticAt_const.mul ((ContinuousLinearMap.proj (1 : Fin 2)).analyticAt _ |>.comp hcomp))
  have hF₂_an : ∀ t ∈ Ioo (-T_max) T_max, AnalyticAt ℂ F₂ ((t : ℂ), 0, 0) := fun t ht ↦ by
    have h0q : (t, ((0 : ℝ), (0 : ℝ))) ∈ U_real := ⟨ht, mem_ball_self hδ₁⟩
    have hW0 : fromConj3 ((t : ℂ), 0, 0) ∈ W_C := by
      simpa using (hF_real_slice t (0, 0) h0q).1
    have hcomp := (hΨC_an _ hW0).comp_of_eq (fromConj3.analyticAt ((t : ℂ), 0, 0)) rfl
    exact ((ContinuousLinearMap.proj (0 : Fin 2)).analyticAt _ |>.comp hcomp).sub
      (analyticAt_const.mul ((ContinuousLinearMap.proj (1 : Fin 2)).analyticAt _ |>.comp hcomp))
  have hF_zero_axis : ∀ t ∈ Ioo (-T_max) T_max,
      F₁ ((t : ℂ), 0, 0) = 0 ∧ F₂ ((t : ℂ), 0, 0) = 0 := fun t ht ↦ by
    have h00 := hF_real_slice t (0, 0) ⟨ht, mem_ball_self hδ₁⟩
    rw [hΨt_0 t ht] at h00
    exact ⟨by simpa using h00.2.1, by simpa using h00.2.2⟩
  have hT_pos : 0 < T_max := (div_pos Real.two_pi_pos hω).trans hT_max
  have hF_init : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      F₁ (0, p.1, p.2) = p.1 ∧ F₂ (0, p.1, p.2) = p.2 := by
    let D_init : ℂ × ℂ → ℂ × ℂ := fun p ↦ (F₁ (0, p.1, p.2) - p.1, F₂ (0, p.1, p.2) - p.2)
    have hD_an : AnalyticAt ℂ D_init (0, 0) :=
      ((hF₁_an 0 ⟨by linarith, hT_pos⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl |>.sub analyticAt_fst).prod
        ((hF₂_an 0 ⟨by linarith, hT_pos⟩).comp_of_eq
          (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl |>.sub analyticAt_snd)
    have hD_slice : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
        D_init ((q.1 : ℂ) + Complex.I * (q.2 : ℂ), (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) = 0 := by
      filter_upwards [ball_mem_nhds (0, 0) hδ₁] with q hq
      have h0q := hF_real_slice 0 q ⟨⟨by linarith, hT_pos⟩, hq⟩
      rw [hΨ0_q q hq] at h0q
      dsimp [D_init]
      have h1_eq : F₁ (0, (q.1 : ℂ) + Complex.I * (q.2 : ℂ), (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) =
          (q.1 : ℂ) + Complex.I * (q.2 : ℂ) := by
        simpa using h0q.2.1
      have h2_eq : F₂ (0, (q.1 : ℂ) + Complex.I * (q.2 : ℂ), (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) =
          (q.1 : ℂ) - Complex.I * (q.2 : ℂ) := by
        simpa [sub_eq_add_neg] using h0q.2.2
      rw [h1_eq, h2_eq, sub_self, sub_self]
      ext <;> rfl
    filter_upwards [analyticAt_eq_zero_of_conjugate_slice2 hD_an hD_slice] with p hp
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hp), sub_eq_zero.mp (congrArg Prod.snd hp)⟩
  set t₀ : ℝ := 2 * Real.pi / ω
  have ht₀_pos : 0 < t₀ := div_pos Real.two_pi_pos hω
  let dF₁_dt : ℂ × ℂ × ℂ → ℂ := fun p ↦ fderiv ℂ F₁ p (1, 0, 0)
  let H_ode : ℂ × ℂ × ℂ → ℂ := fun p ↦
    dF₁_dt p - (-Complex.I * (ω : ℂ) * F₁ p * (1 + G (F₁ p, F₂ p)))
  have hH_slice0 : ∀ t ∈ Icc 0 t₀, H_ode =ᶠ[𝓝 ((t : ℂ), 0, 0)] 0 := fun t ht ↦ by
    have ht_Ioo : t ∈ Ioo (-T_max) T_max :=
      ⟨by linarith [ht.1, ht₀_pos, hT_max], ht.2.trans_lt hT_max⟩
    have hF1 := hF₁_an t ht_Ioo
    have hF2 := hF₂_an t ht_Ioo
    have h0_ax := hF_zero_axis t ht_Ioo
    have hG_comp : AnalyticAt ℂ (fun p ↦ G (F₁ p, F₂ p)) ((t : ℂ), 0, 0) :=
      hG_an.comp_of_eq (hF1.prod hF2) (Prod.ext h0_ax.1 h0_ax.2)
    have hH_an : AnalyticAt ℂ H_ode ((t : ℂ), 0, 0) :=
      (((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ), (0 : ℂ))).analyticAt _).comp
        hF1.fderiv).sub
        (((analyticAt_const.mul hF1).mul (analyticAt_const.add hG_comp)))
    refine analyticAt_eq_zero_of_conjugate_slice3 hH_an ?_
    obtain ⟨r_F, hr_F, hF1_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF1.eventually_analyticAt
    let toC3 : ℝ × ℝ × ℝ → ℂ × ℂ × ℂ := fun p ↦
      ((p.1 : ℂ), (p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ), (p.2.1 : ℂ) - Complex.I * (p.2.2 : ℂ))
    have htoC3_cont : Continuous toC3 :=
      Complex.continuous_ofReal.comp continuous_fst |>.prodMk
        (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_snd.comp continuous_snd)))).prodMk
          ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).sub
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_snd.comp continuous_snd)))))
    have htoC3_0 : toC3 (t, 0, 0) = ((t : ℂ), 0, 0) := by ext <;> simp [toC3]
    filter_upwards [htoC3_cont.continuousAt.tendsto.eventually
        (by rw [htoC3_0]; exact ball_mem_nhds _ hr_F),
      (continuous_fst.continuousAt (x := (t, (0 : ℝ), (0 : ℝ)))).tendsto.eventually
        (isOpen_Ioo.mem_nhds ht_Ioo),
      (continuous_snd.continuousAt (x := (t, (0 : ℝ), (0 : ℝ)))).tendsto.eventually
        (ball_mem_nhds (0, 0) hδ₁)] with p hp_ball hp_t hp_q
    have hs_slice := hF_real_slice p.1 p.2 ⟨hp_t, hp_q⟩
    have hd_real : HasDerivAt (fun s : ℝ ↦ F₁ (toC3 (s, p.2))) (dF₁_dt (toC3 p)) p.1 := by
      have h1 : HasFDerivAt (fun u : ℂ ↦ (u, (toC3 p).2.1, (toC3 p).2.2))
          ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] (ℂ × ℂ))) (p.1 : ℂ) :=
        (hasFDerivAt_id (p.1 : ℂ)).prodMk (hasFDerivAt_const _ (p.1 : ℂ))
      have h2 := ((hF1_ball (toC3 p) hp_ball).differentiableAt.hasFDerivAt.comp (p.1 : ℂ) h1
        ).hasDerivAt
      have harg : ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] (ℂ × ℂ))) 1 =
          ((1 : ℂ), (0 : ℂ), (0 : ℂ)) := by ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, harg] at h2
      simpa [Function.comp_def, toC3] using h2.comp_ofReal
    have hd_rhs : HasDerivAt (fun s : ℝ ↦ F₁ (toC3 (s, p.2)))
        (((X (Ψ (p.1, p.2))).1 : ℂ) + Complex.I * ((X (Ψ (p.1, p.2))).2 : ℂ)) p.1 := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ ((Ψ (s, p.2)).1 : ℂ)) ((X (Ψ (p.1, p.2))).1 : ℂ) p.1 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1
            (hΨ_ode p.2 hp_q p.1 hp_t))
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((Ψ (s, p.2)).2 : ℂ)) ((X (Ψ (p.1, p.2))).2 : ℂ) p.1 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1
            (hΨ_ode p.2 hp_q p.1 hp_t))
      refine (hd1.add (hd2.const_mul Complex.I)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hp_t] with s hs
      exact (hF_real_slice s p.2 ⟨hs, hp_q⟩).2.1
    have heq_d := hd_real.unique hd_rhs
    have hsep := hX_sep (Ψ (p.1, p.2)) (hΨ_maps p.1 hp_t p.2 hp_q)
    dsimp only at hsep
    change dF₁_dt (toC3 p) - (-Complex.I * (ω : ℂ) * F₁ (toC3 p) *
      (1 + G (F₁ (toC3 p), F₂ (toC3 p)))) = 0
    dsimp only [toC3]
    rw [heq_d, hsep, ← hs_slice.2.2, ← hs_slice.2.1, sub_self]
  exact ⟨F₁, F₂, hF₁_an, hF₂_an, hF_zero_axis,
    fun t q htq ↦ (hF_real_slice t q htq).2.1, hF_init, hH_slice0⟩

private lemma holomorphic_separatrix_axis_vanish {F₁ F₂ : ℂ × ℂ × ℂ → ℂ} {G : ℂ × ℂ → ℂ}
    {ω T_max : ℝ} (hω : 0 < ω) (hT_max : 2 * Real.pi / ω < T_max)
    (hG_an : AnalyticAt ℂ G (0, 0)) (hG0 : G (0, 0) = 0)
    (hF₁_an : ∀ t ∈ Ioo (-T_max) T_max, AnalyticAt ℂ F₁ ((t : ℂ), 0, 0))
    (hF₂_an : ∀ t ∈ Ioo (-T_max) T_max, AnalyticAt ℂ F₂ ((t : ℂ), 0, 0))
    (hF_zero_axis : ∀ t ∈ Ioo (-T_max) T_max, F₁ ((t : ℂ), 0, 0) = 0 ∧ F₂ ((t : ℂ), 0, 0) = 0)
    (hF_init : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      F₁ (0, p.1, p.2) = p.1 ∧ F₂ (0, p.1, p.2) = p.2)
    (hH_slice0 : ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      (fun p : ℂ × ℂ × ℂ ↦ fderiv ℂ F₁ p (1, 0, 0) -
        (-Complex.I * (ω : ℂ) * F₁ p * (1 + G (F₁ p, F₂ p)))) =ᶠ[𝓝 ((t : ℂ), 0, 0)] 0) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), F₁ (((2 * Real.pi / ω : ℝ) : ℂ) + p.1, 0, p.2) = 0 := by
  set t₀ : ℝ := 2 * Real.pi / ω
  have ht₀_pos : 0 < t₀ := div_pos Real.two_pi_pos hω
  have ht₀_Ioo : t₀ ∈ Ioo (-T_max) T_max := ⟨by linarith, hT_max⟩
  let dF₁_dt : ℂ × ℂ × ℂ → ℂ := fun p ↦ fderiv ℂ F₁ p (1, 0, 0)
  let H_ode : ℂ × ℂ × ℂ → ℂ := fun p ↦
    dF₁_dt p - (-Complex.I * (ω : ℂ) * F₁ p * (1 + G (F₁ p, F₂ p)))
  have hloc_box : ∀ t ∈ Icc 0 t₀, ∃ r > 0,
      ∀ p ∈ ball ((t : ℂ), (0 : ℂ), (0 : ℂ)) r,
        DifferentiableAt ℂ F₁ p ∧ H_ode p = 0 ∧
        ‖-Complex.I * (ω : ℂ) * (1 + G (F₁ p, F₂ p))‖ ≤ 2 * ω + 1 := by
    intro t ht
    have ht_Ioo : t ∈ Ioo (-T_max) T_max :=
      ⟨by linarith [ht.1, ht₀_pos, hT_max], ht.2.trans_lt hT_max⟩
    have hF1 := hF₁_an t ht_Ioo
    have hF2 := hF₂_an t ht_Ioo
    have h0_ax := hF_zero_axis t ht_Ioo
    have hG_comp : AnalyticAt ℂ (fun p ↦ G (F₁ p, F₂ p)) ((t : ℂ), 0, 0) :=
      hG_an.comp_of_eq (hF1.prod hF2) (Prod.ext h0_ax.1 h0_ax.2)
    have hG_bd : ∀ᶠ p in 𝓝 ((t : ℂ), (0 : ℂ), (0 : ℂ)),
        ‖-Complex.I * (ω : ℂ) * (1 + G (F₁ p, F₂ p))‖ < 2 * ω + 1 := by
      have hcont : ContinuousAt (fun p ↦ ‖-Complex.I * (ω : ℂ) * (1 + G (F₁ p, F₂ p))‖)
          ((t : ℂ), 0, 0) :=
        ((continuousAt_const.mul (continuousAt_const.add hG_comp.continuousAt)).norm)
      refine hcont.eventually (Iio_mem_nhds ?_)
      simp only [h0_ax.1, h0_ax.2, hG0, add_zero, mul_one, norm_mul, norm_neg, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg hω.le]
      linarith
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hF1.eventually_analyticAt.and ((hH_slice0 t ht).and hG_bd))
    exact ⟨r, hr, fun p hp ↦ ⟨(hball p hp).1.differentiableAt, (hball p hp).2.1,
      (hball p hp).2.2.le⟩⟩
  choose r_cov hr_cov hbox_cov using hloc_box
  obtain ⟨r_F1_t₀, hr_F1_t₀, hF1_t₀_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hF₁_an t₀ ht₀_Ioo).eventually_analyticAt
  obtain ⟨s_fin, hs_sub_Icc, hs_fin, hs_fin_cov⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).elim_finite_subcover_image
      (c := fun t ↦ ball t (if ht : t ∈ Icc 0 t₀ then r_cov t ht else 1))
      (fun _ _ ↦ isOpen_ball)
      (fun t ht ↦ mem_biUnion ht (by
        have hlt : 0 < if ht' : t ∈ Icc 0 t₀ then r_cov t ht' else 1 := by
          simp [ht, hr_cov t ht]
        exact mem_ball_self hlt))
  obtain ⟨r_init, hr_init, hball_init⟩ := Metric.eventually_nhds_iff_ball.mp hF_init
  have hcov_r : ∃ r_min > 0, r_min ≤ r_init ∧ r_min ≤ r_F1_t₀ ∧
      ∀ t ∈ Icc 0 t₀, ∀ w ∈ ball (0 : ℂ) r_min,
        DifferentiableAt ℂ F₁ ((t : ℂ), 0, w) ∧ H_ode ((t : ℂ), 0, w) = 0 ∧
        ‖-Complex.I * (ω : ℂ) * (1 + G (F₁ ((t : ℂ), 0, w), F₂ ((t : ℂ), 0, w)))‖ ≤ 2 * ω + 1 := by
    by_cases hs_empty : s_fin = ∅
    · refine ⟨min r_init r_F1_t₀, lt_min hr_init hr_F1_t₀, min_le_left _ _, min_le_right _ _,
        fun t ht _ _ ↦ ?_⟩
      have hmem := hs_fin_cov ht
      simp [hs_empty] at hmem
    · have hs_ne : hs_fin.toFinset.Nonempty := by
        rw [Set.Finite.toFinset_nonempty]
        exact Set.ne_empty_iff_nonempty.mp hs_empty
      let r_fn : ℝ → ℝ := fun u ↦ if hu : u ∈ Icc 0 t₀ then r_cov u hu else 1
      have hr_fn_pos : ∀ u ∈ hs_fin.toFinset, 0 < r_fn u := fun u hu ↦ by
        have hu_Icc : u ∈ Icc 0 t₀ := hs_sub_Icc (hs_fin.mem_toFinset.mp hu)
        dsimp [r_fn]
        split_ifs
        exact hr_cov u hu_Icc
      set r_min : ℝ := min (min r_init r_F1_t₀) (hs_fin.toFinset.inf' hs_ne r_fn)
      have hr_min_pos : 0 < r_min :=
        lt_min (lt_min hr_init hr_F1_t₀) ((Finset.lt_inf'_iff hs_ne).mpr hr_fn_pos)
      refine ⟨r_min, hr_min_pos, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), fun t ht w hw ↦ ?_⟩
      have hmem := hs_fin_cov ht
      rw [mem_iUnion₂] at hmem
      obtain ⟨u, hu_fin, hu_ball⟩ := hmem
      have hu_Icc : u ∈ Icc 0 t₀ := hs_sub_Icc hu_fin
      simp only [hu_Icc, ↓reduceDIte] at hu_ball
      have hu_mem : u ∈ hs_fin.toFinset := hs_fin.mem_toFinset.mpr hu_fin
      have hr_le : r_min ≤ r_cov u hu_Icc := by
        have h1 : r_min ≤ hs_fin.toFinset.inf' hs_ne r_fn := min_le_right _ _
        have h2 : hs_fin.toFinset.inf' hs_ne r_fn ≤ r_fn u := Finset.inf'_le r_fn hu_mem
        dsimp [r_fn] at h2
        split_ifs at h2
        exact h1.trans h2
      refine hbox_cov u hu_Icc ((t : ℂ), 0, w) (mem_ball.mpr ?_)
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      refine max_lt ?_ ((mem_ball_zero_iff.mp hw).trans_le hr_le)
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mem_ball.mp hu_ball
  obtain ⟨r_min, hr_min, hr_min_init, hr_min_F1, hbox_min⟩ := hcov_r
  have hF1_z0 : ∀ t ∈ Icc 0 t₀, ∀ w ∈ ball (0 : ℂ) r_min, F₁ ((t : ℂ), 0, w) = 0 := by
    intro t ht w hw
    let y : ℝ → ℂ := fun s ↦ F₁ ((s : ℂ), 0, w)
    have hy0 : y 0 = 0 := by
      have h0w : ((0 : ℂ), w) ∈ ball ((0 : ℂ), (0 : ℂ)) r_init := by
        rw [mem_ball, Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg w)]
        exact (mem_ball_zero_iff.mp hw).trans_le hr_min_init
      simpa [y] using (hball_init ((0 : ℂ), w) h0w).1
    have hy_hd : ∀ s ∈ Icc 0 t₀, HasDerivAt y (dF₁_dt ((s : ℂ), 0, w)) s := fun s hs ↦ by
      have hd : DifferentiableAt ℂ F₁ ((s : ℂ), 0, w) := (hbox_min s hs w hw).1
      have h1 : HasFDerivAt (fun u : ℂ ↦ (u, (0 : ℂ), w))
          ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] (ℂ × ℂ))) (s : ℂ) :=
        (hasFDerivAt_id (s : ℂ)).prodMk (hasFDerivAt_const ((0 : ℂ), w) (s : ℂ))
      have h2 := (hd.hasFDerivAt.comp (s : ℂ) h1).hasDerivAt
      have harg : ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] (ℂ × ℂ))) 1 =
          ((1 : ℂ), (0 : ℂ), (0 : ℂ)) := by ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, harg] at h2
      simpa [Function.comp_def, y, dF₁_dt] using h2.comp_ofReal
    have hy_bd : ∀ s ∈ Icc 0 t₀, ‖deriv y s‖ ≤ (2 * ω + 1) * ‖y s‖ := fun s hs ↦ by
      rw [(hy_hd s hs).deriv]
      have hode0 : dF₁_dt ((s : ℂ), 0, w) =
          -Complex.I * (ω : ℂ) * y s * (1 + G (y s, F₂ ((s : ℂ), 0, w))) :=
        sub_eq_zero.mp (hbox_min s hs w hw).2.1
      rw [hode0, show -Complex.I * (ω : ℂ) * y s * (1 + G (y s, F₂ ((s : ℂ), 0, w))) =
        (-Complex.I * (ω : ℂ) * (1 + G (y s, F₂ ((s : ℂ), 0, w)))) * y s by ring, norm_mul]
      exact mul_le_mul_of_nonneg_right (hbox_min s hs w hw).2.2 (norm_nonneg _)
    exact complex_ode_eq_zero_of_norm_deriv_le ht₀_pos.le (by positivity)
      (fun s hs ↦ (hy_hd s hs).differentiableAt) hy0 hy_bd t ht
  set r₁ : ℝ := min (r_min / 2) (t₀ / 2)
  have hr₁ : 0 < r₁ := lt_min (half_pos hr_min) (half_pos ht₀_pos)
  refine eventually_of_mem (ball_mem_nhds ((0 : ℂ), (0 : ℂ)) hr₁) fun p hp ↦ ?_
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right] at hp
  let g_w : ℂ → ℂ := fun τ ↦ F₁ ((t₀ : ℂ) + τ, 0, p.2)
  have hg_an : AnalyticOnNhd ℂ g_w (ball 0 r₁) := fun τ hτ ↦ by
    have hmem : ((t₀ : ℂ) + τ, (0 : ℂ), p.2) ∈ ball ((t₀ : ℂ), (0 : ℂ), (0 : ℂ)) r_F1_t₀ := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right,
        max_eq_right (norm_nonneg _), Complex.dist_eq, add_sub_cancel_left]
      refine max_lt ?_ (hp.2.trans_le ((min_le_left _ _).trans
        ((half_lt_self hr_min).le.trans hr_min_F1)))
      exact (mem_ball_zero_iff.mp hτ).trans_le ((min_le_left _ _).trans
        ((half_lt_self hr_min).le.trans hr_min_F1))
    exact (hF1_t₀_ball _ hmem).comp_of_eq
      ((analyticAt_const.add analyticAt_id).prod (analyticAt_const.prod analyticAt_const))
      (by simp)
  have hg_real : ∀ᶠ s : ℝ in 𝓝 (-r₁ / 2), g_w (s : ℂ) = 0 := by
    refine eventually_of_mem (Ioo_mem_nhds (a := -r₁) (b := 0) (by linarith) (by linarith))
      fun s hs ↦ ?_
    have hs_Icc : t₀ + s ∈ Icc 0 t₀ := ⟨by linarith [hs.1, min_le_right (r_min / 2) (t₀ / 2)],
      by linarith [hs.2]⟩
    have hw_ball : p.2 ∈ ball (0 : ℂ) r_min := mem_ball_zero_iff.mpr
      (hp.2.trans_le ((min_le_left _ _).trans (half_lt_self hr_min).le))
    simpa [g_w, Complex.ofReal_add] using hF1_z0 (t₀ + s) hs_Icc p.2 hw_ball
  have hmid_mem : ((-r₁ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r₁ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hg_ev0 := analyticAt_complex_eventuallyEq_zero_of_real (hg_an _ hmid_mem) hg_real
  exact hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) r₁).isPreconnected hmid_mem hg_ev0 (mem_ball_zero_iff.mpr hp.1)

private lemma holomorphic_separatrix_monodromy_deriv {F₁ F₂ : ℂ × ℂ × ℂ → ℂ} {G : ℂ × ℂ → ℂ}
    {ω T_max : ℝ} (hω : 0 < ω) (hT_max : 2 * Real.pi / ω < T_max)
    (hG_an : AnalyticAt ℂ G (0, 0)) (hG0 : G (0, 0) = 0)
    (hF₁_an : ∀ t ∈ Ioo (-T_max) T_max, AnalyticAt ℂ F₁ ((t : ℂ), 0, 0))
    (hF₂_an : ∀ t ∈ Ioo (-T_max) T_max, AnalyticAt ℂ F₂ ((t : ℂ), 0, 0))
    (hF_zero_axis : ∀ t ∈ Ioo (-T_max) T_max, F₁ ((t : ℂ), 0, 0) = 0 ∧ F₂ ((t : ℂ), 0, 0) = 0)
    (hF_init : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      F₁ (0, p.1, p.2) = p.1 ∧ F₂ (0, p.1, p.2) = p.2)
    (hH_slice0 : ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      (fun p : ℂ × ℂ × ℂ ↦ fderiv ℂ F₁ p (1, 0, 0) -
        (-Complex.I * (ω : ℂ) * F₁ p * (1 + G (F₁ p, F₂ p)))) =ᶠ[𝓝 ((t : ℂ), 0, 0)] 0) :
    let d : ℝ → ℂ := fun t ↦ fderiv ℂ F₁ ((t : ℂ), 0, 0) (0, 1, 0)
    d (2 * Real.pi / ω) = 1 ∧ HasDerivAt d (-Complex.I * (ω : ℂ)) (2 * Real.pi / ω) := by
  intro d
  set t₀ : ℝ := 2 * Real.pi / ω
  have ht₀_pos : 0 < t₀ := div_pos Real.two_pi_pos hω
  let dF₁_dt : ℂ × ℂ × ℂ → ℂ := fun p ↦ fderiv ℂ F₁ p (1, 0, 0)
  let H_ode : ℂ × ℂ × ℂ → ℂ := fun p ↦
    dF₁_dt p - (-Complex.I * (ω : ℂ) * F₁ p * (1 + G (F₁ p, F₂ p)))
  have hd_ode : ∀ t ∈ Icc 0 t₀, HasDerivAt d (-Complex.I * (ω : ℂ) * d t) t := by
    intro t ht
    have ht_Ioo : t ∈ Ioo (-T_max) T_max :=
      ⟨by linarith [ht.1, ht₀_pos, hT_max], ht.2.trans_lt hT_max⟩
    have hF1 := hF₁_an t ht_Ioo
    have hF2 := hF₂_an t ht_Ioo
    let f_t : ℂ × ℂ → ℂ := fun x ↦ F₁ ((t : ℂ) + x.2, x.1, 0)
    have hft_an : AnalyticAt ℂ f_t (0, 0) :=
      hF1.comp_of_eq ((analyticAt_const.add analyticAt_snd).prod
        (analyticAt_fst.prod analyticAt_const)) (by simp)
    have hft0 : ∀ᶠ τ : ℂ in 𝓝 0, f_t (0, τ) = 0 := by
      have hg_an : AnalyticAt ℂ (fun τ : ℂ ↦ F₁ ((t : ℂ) + τ, 0, 0)) 0 :=
        hF1.comp_of_eq ((analyticAt_const.add analyticAt_id).prod analyticAt_const) (by simp)
      refine analyticAt_complex_eventuallyEq_zero_of_real (x₀ := (0 : ℝ))
        (by simpa using hg_an) ?_
      have hadd0 : ContinuousAt (fun s : ℝ ↦ t + s) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have hmem_t0 : Ioo (-T_max) T_max ∈ 𝓝 (t + 0) := by
        rw [add_zero]
        exact Ioo_mem_nhds (a := -T_max) (b := T_max) ht_Ioo.1 ht_Ioo.2
      filter_upwards [hadd0.tendsto.eventually hmem_t0] with s hs
      have hax := (hF_zero_axis (t + s) hs).1
      simpa [Complex.ofReal_add] using hax
    obtain ⟨B_t, hBt_an, hBt_zero, hBt_eq⟩ := exists_analyticAt_factor_fst hft_an hft0
    have hBt_d : ∀ᶠ s : ℝ in 𝓝 0, B_t (0, (s : ℂ)) = d (t + s) := by
      have hadd0 : ContinuousAt (fun s : ℝ ↦ t + s) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have hmem_t0 : Ioo (-T_max) T_max ∈ 𝓝 (t + 0) := by
        rw [add_zero]
        exact Ioo_mem_nhds (a := -T_max) (b := T_max) ht_Ioo.1 ht_Ioo.2
      filter_upwards [(Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.eventually
          hBt_zero,
        hadd0.tendsto.eventually hmem_t0]
        with s hs_B hs_Ioo
      rw [hs_B]
      have hF1_ts := (hF₁_an (t + s) hs_Ioo).differentiableAt.hasFDerivAt
      have harg : HasFDerivAt (fun x : ℂ × ℂ ↦ ((t : ℂ) + x.2, x.1, (0 : ℂ)))
          ((0 : ℂ →L[ℂ] ℂ).coprod (ContinuousLinearMap.id ℂ ℂ) |>.prod
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ)))
          ((0 : ℂ), (s : ℂ)) :=
        ((hasFDerivAt_const (t : ℂ) ((0 : ℂ), (s : ℂ))).add
          (hasFDerivAt_snd (𝕜 := ℂ))).prodMk
          (hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℂ) ((0 : ℂ), (s : ℂ))))
      have hcomp := (by simpa [Complex.ofReal_add] using hF1_ts :
        HasFDerivAt F₁ (fderiv ℂ F₁ (((t + s : ℝ) : ℂ), 0, 0))
          ((t : ℂ) + (s : ℂ), 0, 0)).comp ((0 : ℂ), (s : ℂ)) harg
      have hv := DFunLike.congr_fun hcomp.fderiv (1, 0)
      simpa [Function.comp_def, f_t, d] using hv
    have hBt_τ : fderiv ℂ B_t (0, 0) (0, 1) = -Complex.I * (ω : ℂ) * d t := by
      have h0_ax := hF_zero_axis t ht_Ioo
      have hG_comp : AnalyticAt ℂ (fun z : ℂ ↦ G (z * B_t (z, 0), F₂ ((t : ℂ), z, 0))) 0 :=
        hG_an.comp_of_eq
          ((analyticAt_id.mul (hBt_an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)).prod
            (hF2.comp_of_eq (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl))
          (by simp [h0_ax.2])
      have hlim_rhs : Tendsto (fun z : ℂ ↦ -Complex.I * (ω : ℂ) * B_t (z, 0) *
          (1 + G (z * B_t (z, 0), F₂ ((t : ℂ), z, 0)))) (𝓝[≠] 0)
          (𝓝 (-Complex.I * (ω : ℂ) * B_t (0, 0) * (1 + G (0 * B_t (0, 0), F₂ ((t : ℂ), 0, 0))))) :=
        ((tendsto_const_nhds.mul
          ((hBt_an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).continuousAt.tendsto)).mul
          (tendsto_const_nhds.add hG_comp.continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
      have hev_eq : (fun z : ℂ ↦ fderiv ℂ B_t (z, 0) (0, 1)) =ᶠ[𝓝[≠] 0]
          fun z : ℂ ↦ -Complex.I * (ω : ℂ) * B_t (z, 0) *
            (1 + G (z * B_t (z, 0), F₂ ((t : ℂ), z, 0))) := by
        have hslice_cont : ContinuousAt (fun z : ℂ ↦ ((t : ℂ), z, (0 : ℂ))) 0 :=
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
        have hF1_ev : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ F₁ ((t : ℂ), z, 0) :=
          hslice_cont.tendsto.eventually hF1.eventually_analyticAt
        have hpair_cont : ContinuousAt (fun z : ℂ ↦ (z, (0 : ℂ))) 0 :=
          (continuous_id.prodMk continuous_const).continuousAt
        have hBt_ev : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ B_t (z, 0) :=
          hpair_cont.tendsto.eventually hBt_an.eventually_analyticAt
        have hH_ev : ∀ᶠ z : ℂ in 𝓝 0, H_ode ((t : ℂ), z, 0) = 0 :=
          hslice_cont.tendsto.eventually (hH_slice0 t ht)
        have hprod_ev : ∀ᶠ z : ℂ in 𝓝 0,
            ∀ᶠ τ : ℂ in 𝓝 0, F₁ ((t : ℂ) + τ, z, 0) = z * B_t (z, τ) := by
          obtain ⟨r_p, hr_p, hp_ball⟩ := Metric.eventually_nhds_iff_ball.mp hBt_eq
          refine eventually_of_mem (ball_mem_nhds (0 : ℂ) (half_pos hr_p)) fun z hz ↦ ?_
          refine eventually_of_mem (ball_mem_nhds (0 : ℂ) (half_pos hr_p)) fun τ hτ ↦ ?_
          have hmem_p : (z, τ) ∈ ball ((0 : ℂ), (0 : ℂ)) r_p := by
            rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
            exact max_lt (lt_trans (mem_ball_zero_iff.mp hz) (half_lt_self hr_p))
              (lt_trans (mem_ball_zero_iff.mp hτ) (half_lt_self hr_p))
          have heq_f := (hp_ball (z, τ) hmem_p).symm
          dsimp [f_t] at heq_f
          exact heq_f.symm
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds hF1_ev,
          eventually_nhdsWithin_of_eventually_nhds hBt_ev,
          eventually_nhdsWithin_of_eventually_nhds hH_ev,
          eventually_nhdsWithin_of_eventually_nhds hprod_ev,
          self_mem_nhdsWithin] with z hz_F1 hz_Bt hz_H hz_prod hzne
        have hd_lhs : HasDerivAt (fun τ : ℂ ↦ F₁ ((t : ℂ) + τ, z, 0))
            (z * fderiv ℂ B_t (z, 0) (0, 1)) 0 := by
          have h1 : HasFDerivAt (fun τ : ℂ ↦ (z, τ))
              ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) 0 :=
            (hasFDerivAt_const z 0).prodMk (hasFDerivAt_id 0)
          have h2 := ((hz_Bt.differentiableAt.hasFDerivAt.comp (0 : ℂ) h1).hasDerivAt.const_mul z)
          have harg : ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) 1 =
              ((0 : ℂ), (1 : ℂ)) := by
            ext <;> simp
          simp only [ContinuousLinearMap.comp_apply, harg] at h2
          exact h2.congr_of_eventuallyEq hz_prod
        have hd_rhs : HasDerivAt (fun τ : ℂ ↦ F₁ ((t : ℂ) + τ, z, 0))
            (dF₁_dt ((t : ℂ), z, 0)) 0 := by
          have h1 : HasFDerivAt (fun τ : ℂ ↦ ((t : ℂ) + τ, z, (0 : ℂ)))
              ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] (ℂ × ℂ))) 0 :=
            ((hasFDerivAt_id (0 : ℂ)).const_add (t : ℂ)).prodMk
              (hasFDerivAt_const (z, (0 : ℂ)) 0)
          have h2 := (by simpa using hz_F1.differentiableAt.hasFDerivAt :
            HasFDerivAt F₁ (fderiv ℂ F₁ ((t : ℂ), z, 0)) ((t : ℂ) + 0, z, 0)).comp (0 : ℂ) h1
          have harg : ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] (ℂ × ℂ))) 1 =
              ((1 : ℂ), (0 : ℂ), (0 : ℂ)) := by ext <;> simp
          have h3 := h2.hasDerivAt
          simp only [ContinuousLinearMap.comp_apply, harg] at h3
          exact h3
        have hz0 : F₁ ((t : ℂ), z, 0) = z * B_t (z, 0) := by
          have h0 := hz_prod.self_of_nhds
          rwa [add_zero] at h0
        have hmul_eq : z * fderiv ℂ B_t (z, 0) (0, 1) =
            z * (-Complex.I * (ω : ℂ) * B_t (z, 0) *
              (1 + G (z * B_t (z, 0), F₂ ((t : ℂ), z, 0)))) := by
          rw [hd_lhs.unique hd_rhs, sub_eq_zero.mp hz_H, hz0]; ring
        exact mul_left_cancel₀ hzne hmul_eq
      have hlim_lhs : Tendsto (fun z : ℂ ↦ fderiv ℂ B_t (z, 0) (0, 1)) (𝓝[≠] 0)
          (𝓝 (fderiv ℂ B_t (0, 0) (0, 1))) :=
        (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
          (hBt_an.fderiv.comp_of_eq
            (analyticAt_id.prod analyticAt_const) rfl)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have heq0 := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev_eq.symm)
      rw [heq0, hBt_zero.self_of_nhds, zero_mul, h0_ax.2, hG0, add_zero, mul_one]
      have hBt0_d : fderiv ℂ f_t (0, 0) (1, 0) = d t := by
        have h1 : HasDerivAt (fun z : ℂ ↦ f_t (z, 0)) (fderiv ℂ f_t (0, 0) (1, 0)) 0 := by
          have hft00 : HasFDerivAt f_t (fderiv ℂ f_t ((0 : ℂ), (0 : ℂ))) ((0 : ℂ), (0 : ℂ)) :=
            hft_an.differentiableAt.hasFDerivAt
          have harg : HasFDerivAt (fun z : ℂ ↦ (z, (0 : ℂ)))
              ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) (0 : ℂ) :=
            (hasFDerivAt_id (0 : ℂ)).prodMk (hasFDerivAt_const (0 : ℂ) (0 : ℂ))
          have h2 := (HasFDerivAt.comp (0 : ℂ)
            (f := fun z : ℂ ↦ (z, (0 : ℂ))) (g := f_t) hft00 harg).hasDerivAt
          have hv : ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) 1 = ((1 : ℂ), (0 : ℂ)) := by
            ext <;> simp
          simp only [ContinuousLinearMap.comp_apply, hv] at h2
          exact h2
        have h1' : HasDerivAt (fun z : ℂ ↦ F₁ ((t : ℂ), z, 0)) (fderiv ℂ f_t (0, 0) (1, 0)) 0 := by
          simpa [f_t] using h1
        have h2 : HasDerivAt (fun z : ℂ ↦ F₁ ((t : ℂ), z, 0)) (d t) 0 := by
          have harg : HasFDerivAt (fun z : ℂ ↦ ((t : ℂ), z, (0 : ℂ)))
              ((0 : ℂ →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ))) 0 :=
            (hasFDerivAt_const (t : ℂ) (0 : ℂ)).prodMk
              ((hasFDerivAt_id (0 : ℂ)).prodMk (hasFDerivAt_const (0 : ℂ) (0 : ℂ)))
          have h3 := (hF1.differentiableAt.hasFDerivAt.comp (0 : ℂ) harg).hasDerivAt
          have hv : ((0 : ℂ →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ))) 1 =
              ((0 : ℂ), (1 : ℂ), (0 : ℂ)) := by ext <;> simp
          simp only [ContinuousLinearMap.comp_apply, hv] at h3
          exact h3
        exact h1'.unique h2
      rw [hBt0_d]
    have hd_s : HasDerivAt (fun s : ℝ ↦ B_t (0, (s : ℂ))) (-Complex.I * (ω : ℂ) * d t) 0 := by
      have h1 : HasFDerivAt (fun τ : ℂ ↦ ((0 : ℂ), τ))
          ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) 0 :=
        (hasFDerivAt_const (0 : ℂ) 0).prodMk (hasFDerivAt_id 0)
      have h2 := (hBt_an.differentiableAt.hasFDerivAt.comp (0 : ℂ) h1).hasDerivAt
      have harg : ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) 1 = ((0 : ℂ), (1 : ℂ)) := by
        ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, harg, hBt_τ] at h2
      simpa [Function.comp_def] using h2.comp_ofReal
    have hd_shift : HasDerivAt (fun s : ℝ ↦ d (t + s)) (-Complex.I * (ω : ℂ) * d t) 0 :=
      hd_s.congr_of_eventuallyEq (Filter.EventuallyEq.symm hBt_d)
    let sub_t : ℝ → ℝ := fun x ↦ x - t
    have hd_sub0 : HasDerivAt (fun s : ℝ ↦ d (t + s)) (-Complex.I * (ω : ℂ) * d t) (sub_t t) := by
      dsimp [sub_t]
      rwa [sub_self]
    have hsub0 : HasDerivAt sub_t 1 t := (hasDerivAt_id' t).sub_const t
    have hcomp := HasDerivAt.scomp t hd_sub0 hsub0
    simpa [Function.comp_def, sub_t] using hcomp
  have hd0 : d 0 = 1 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ F₁ (0, z, 0)) (d 0) 0 := by
      have harg : HasFDerivAt (fun z : ℂ ↦ ((0 : ℂ), z, (0 : ℂ)))
          ((0 : ℂ →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ))) 0 :=
        (hasFDerivAt_const (0 : ℂ) 0).prodMk
          ((hasFDerivAt_id 0).prodMk (hasFDerivAt_const (0 : ℂ) 0))
      have h2 := ((hF₁_an 0 ⟨by linarith, by linarith⟩).differentiableAt.hasFDerivAt.comp
        (0 : ℂ) harg).hasDerivAt
      have hv : ((0 : ℂ →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ))) 1 =
          ((0 : ℂ), (1 : ℂ), (0 : ℂ)) := by ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, hv] at h2
      exact h2
    have h2 : HasDerivAt (fun z : ℂ ↦ F₁ (0, z, 0)) 1 0 := by
      refine (hasDerivAt_id' (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [((hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
        ).continuousAt.tendsto.eventually hF_init] with z hz
      exact hz.1
    exact h1.unique h2
  have hd_formula : ∀ t ∈ Icc 0 t₀, d t = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
    let E_d : ℝ → ℂ := fun t ↦ d t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    have hEd_0 : ∀ t ∈ Icc 0 t₀, HasDerivAt E_d 0 t := fun t ht ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ))) t := by
        have h1 : HasDerivAt (fun s : ℂ ↦ Complex.exp (Complex.I * (ω : ℂ) * s))
            (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ))) (t : ℂ) := by
          simpa using ((hasDerivAt_id' (t : ℂ)).const_mul (Complex.I * (ω : ℂ))).cexp
        simpa [Function.comp_def] using h1.comp_ofReal
      refine ((hd_ode t ht).mul hexp).congr_deriv ?_
      ring
    intro t ht
    have hnorm := (convex_Icc 0 t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hEd_0 s hs).hasDerivWithinAt)
      (fun s _ ↦ by norm_num : ∀ s ∈ Icc 0 t₀, ‖(0 : ℂ)‖ ≤ (0 : ℝ)) ht ⟨le_rfl, ht₀_pos.le⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    dsimp [E_d] at hnorm
    simp only [mul_zero, Complex.exp_zero, mul_one, hd0] at hnorm
    have hexp_inv : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add,
        show Complex.I * (ω : ℂ) * (t : ℂ) + -Complex.I * (ω : ℂ) * (t : ℂ) = 0 by ring,
        Complex.exp_zero]
    calc d t = d t * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) := by rw [hexp_inv, mul_one]
      _ = (d t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) *
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by ring
      _ = 1 * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by rw [← hnorm]
      _ = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := one_mul _
  have hd_t₀ : d t₀ = 1 := by
    rw [hd_formula t₀ ⟨ht₀_pos.le, le_rfl⟩]
    have harg : -Complex.I * (ω : ℂ) * (t₀ : ℂ) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [t₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hω.ne']
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  exact ⟨hd_t₀, by simpa [hd_t₀] using hd_ode t₀ ⟨ht₀_pos.le, le_rfl⟩⟩

lemma exists_holomorphic_separatrix_factor {X : ℝ × ℝ → ℝ × ℝ} {G : ℂ × ℂ → ℂ}
    {ω r_sep T_max δ₁ : ℝ} {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hω : 0 < ω) (hr_sep : 0 < r_sep) (hT_max : 2 * Real.pi / ω < T_max) (hδ₁ : 0 < δ₁)
    (hG_an : AnalyticAt ℂ G (0, 0)) (hG0 : G (0, 0) = 0)
    (hX_sep : ∀ p ∈ ball ((0, 0) : ℝ × ℝ) r_sep,
      let z : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
      ((X p).1 : ℂ) + Complex.I * ((X p).2 : ℂ) =
        -Complex.I * (ω : ℂ) * z * (1 + G (z, star z)))
    (hΨ_an : AnalyticOnNhd ℝ Ψ (Ioo (-T_max) T_max ×ˢ ball (0, 0) δ₁))
    (hΨ_maps : ∀ t ∈ Ioo (-T_max) T_max, ∀ q ∈ ball (0, 0) δ₁, Ψ (t, q) ∈ ball (0, 0) r_sep)
    (hΨ0_q : ∀ q ∈ ball (0, 0) δ₁, Ψ (0, q) = q)
    (hΨt_0 : ∀ t ∈ Ioo (-T_max) T_max, Ψ (t, (0, 0)) = (0, 0))
    (hΨ_ode : ∀ q ∈ ball (0, 0) δ₁, ∀ t ∈ Ioo (-T_max) T_max,
      HasDerivAt (fun s ↦ Ψ (s, q)) (X (Ψ (t, q))) t) :
    ∃ M_R : ℝ × (ℝ × ℝ) → ℂ,
      AnalyticAt ℝ M_R (2 * Real.pi / ω, (0, 0)) ∧
      M_R (2 * Real.pi / ω, (0, 0)) = 1 ∧
      HasDerivAt (fun t : ℝ ↦ M_R (t, (0, 0))) (-Complex.I * (ω : ℂ)) (2 * Real.pi / ω) ∧
      ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (2 * Real.pi / ω, (0, 0)),
        ((Ψ p).1 : ℂ) + Complex.I * ((Ψ p).2 : ℂ) =
          ((p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ)) * M_R p := by
  have _ := hr_sep
  obtain ⟨F₁, F₂, hF₁_an, hF₂_an, hF_zero_axis, hF_real_slice, hF_init, hH_slice0⟩ :=
    holomorphic_separatrix_complex_extension hω hT_max hδ₁ hG_an hX_sep
      hΨ_an hΨ_maps hΨ0_q hΨt_0 hΨ_ode
  set t₀ : ℝ := 2 * Real.pi / ω
  have ht₀_pos : 0 < t₀ := div_pos Real.two_pi_pos hω
  have ht₀_Ioo : t₀ ∈ Ioo (-T_max) T_max := ⟨by linarith, hT_max⟩
  have hF1_shift0 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      F₁ ((t₀ : ℂ) + p.1, 0, p.2) = 0 :=
    holomorphic_separatrix_axis_vanish hω hT_max hG_an hG0 hF₁_an hF₂_an
      hF_zero_axis hF_init hH_slice0
  let f_shift : ℂ × (ℂ × ℂ) → ℂ := fun x ↦ F₁ ((t₀ : ℂ) + x.2.1, x.1, x.2.2)
  have hf_shift_an : AnalyticAt ℂ f_shift (0, (0, 0)) :=
    (hF₁_an t₀ ht₀_Ioo).comp_of_eq
      ((analyticAt_const.add (analyticAt_fst.comp analyticAt_snd)).prod
        (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd))) (by simp)
  obtain ⟨Q_shift, hQ_an, _, hQ_eq⟩ := exists_analyticAt_factor_fst hf_shift_an hF1_shift0
  let d : ℝ → ℂ := fun t ↦ fderiv ℂ F₁ ((t : ℂ), 0, 0) (0, 1, 0)
  obtain ⟨hd_t₀, hd_t₀_deriv⟩ :=
    holomorphic_separatrix_monodromy_deriv hω hT_max hG_an hG0 hF₁_an hF₂_an
      hF_zero_axis hF_init hH_slice0
  let toZw : ℝ × (ℝ × ℝ) → ℂ × (ℂ × ℂ) := fun p ↦
    ((p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ),
      ((p.1 - t₀ : ℝ) : ℂ), (p.2.1 : ℂ) - Complex.I * (p.2.2 : ℂ))
  have htoZw_an : ∀ p : ℝ × (ℝ × ℝ), AnalyticAt ℝ toZw p := fun p ↦ by
    have h1 : AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) ↦ (x.2.1 : ℂ) + Complex.I * (x.2.2 : ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _ |>.comp (analyticAt_fst.comp analyticAt_snd)).add
        (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _ |>.comp
          (analyticAt_snd.comp analyticAt_snd)))
    have h2 : AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) ↦ ((x.1 - t₀ : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.analyticAt _ |>.comp (analyticAt_fst.sub analyticAt_const)
    have h3 : AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) ↦ (x.2.1 : ℂ) - Complex.I * (x.2.2 : ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _ |>.comp (analyticAt_fst.comp analyticAt_snd)).sub
        (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _ |>.comp
          (analyticAt_snd.comp analyticAt_snd)))
    exact h1.prod (h2.prod h3)
  have htoZw_0 : toZw (t₀, (0, 0)) = (0, (0, 0)) := by ext <;> simp [toZw]
  let M_R : ℝ × (ℝ × ℝ) → ℂ := fun p ↦ Q_shift (toZw p)
  have hMR_an : AnalyticAt ℝ M_R (t₀, (0, 0)) :=
    (hQ_an.restrictScalars (𝕜 := ℝ)).comp_of_eq (htoZw_an (t₀, (0, 0))) htoZw_0
  have hQ_slice_d : ∀ t ∈ Ioo (-T_max) T_max,
      AnalyticAt ℂ Q_shift (0, (((t - t₀ : ℝ) : ℂ), 0)) →
      (∀ᶠ z : ℂ in 𝓝 0, F₁ ((t : ℂ), z, 0) = z * Q_shift (z, (((t - t₀ : ℝ) : ℂ), 0))) →
      Q_shift (0, (((t - t₀ : ℝ) : ℂ), 0)) = d t := by
    intro t ht_Ioo hQt hF1_z
    have h1 : HasDerivAt (fun z : ℂ ↦ F₁ ((t : ℂ), z, 0)) (d t) 0 := by
      have harg : HasFDerivAt (fun z : ℂ ↦ ((t : ℂ), z, (0 : ℂ)))
          ((0 : ℂ →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ))) 0 :=
        (hasFDerivAt_const (t : ℂ) 0).prodMk
          ((hasFDerivAt_id 0).prodMk (hasFDerivAt_const (0 : ℂ) 0))
      have h2 := ((hF₁_an t ht_Ioo).differentiableAt.hasFDerivAt.comp (0 : ℂ) harg).hasDerivAt
      have hv : ((0 : ℂ →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ))) 1 =
          ((0 : ℂ), (1 : ℂ), (0 : ℂ)) := by ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, hv] at h2
      exact h2
    have h2 : HasDerivAt (fun z : ℂ ↦ F₁ ((t : ℂ), z, 0))
        (Q_shift (0, (((t - t₀ : ℝ) : ℂ), 0))) 0 := by
      have hcurve : AnalyticAt ℂ (fun z : ℂ ↦ Q_shift (z, (((t - t₀ : ℝ) : ℂ), 0))) 0 :=
        hQt.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hmul : HasDerivAt (fun z : ℂ ↦ z * Q_shift (z, (((t - t₀ : ℝ) : ℂ), 0)))
          (1 * Q_shift (0, (((t - t₀ : ℝ) : ℂ), 0)) +
            0 * deriv (fun z : ℂ ↦ Q_shift (z, (((t - t₀ : ℝ) : ℂ), 0))) 0) 0 :=
        (hasDerivAt_id' (0 : ℂ)).mul hcurve.differentiableAt.hasDerivAt
      rw [one_mul, zero_mul, add_zero] at hmul
      exact hmul.congr_of_eventuallyEq (hF1_z.mono fun _ h ↦ h)
    exact h2.unique h1
  have hev_d : (fun t : ℝ ↦ M_R (t, (0, 0))) =ᶠ[𝓝 t₀] d := by
    obtain ⟨r_q, hr_q, hq_ball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hQ_an.eventually_analyticAt.and hQ_eq)
    have ht_tend : Tendsto (fun t : ℝ ↦ (((t - t₀ : ℝ) : ℂ), (0 : ℂ))) (𝓝 t₀) (𝓝 (0, 0)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (((t - t₀ : ℝ) : ℂ), (0 : ℂ))) t₀ :=
        ((Complex.ofRealCLM.continuous.comp (continuous_id.sub continuous_const)
          ).prodMk continuous_const).continuousAt
      simpa using hc.tendsto
    have hsub_t₀ : ContinuousAt (fun t : ℝ ↦ t₀ + (t - t₀)) t₀ :=
      (continuous_const.add (continuous_id.sub continuous_const)).continuousAt
    have hmem_t0 : Ioo (-T_max) T_max ∈ 𝓝 (t₀ + (t₀ - t₀)) := by
      rw [sub_self, add_zero]
      exact Ioo_mem_nhds (a := -T_max) (b := T_max) ht₀_Ioo.1 ht₀_Ioo.2
    filter_upwards [ht_tend.eventually
        (ball_mem_nhds (x := ((0 : ℂ), (0 : ℂ))) (half_pos hr_q)),
      hsub_t₀.tendsto.eventually hmem_t0]
      with t ht_ball ht_Ioo
    have hts : t₀ + (t - t₀) = t := by ring
    rw [hts] at ht_Ioo
    have hto : toZw (t, (0, 0)) = (0, (((t - t₀ : ℝ) : ℂ), 0)) := by ext <;> simp [toZw]
    change Q_shift (toZw (t, (0, 0))) = d t
    rw [hto]
    have hQt : AnalyticAt ℂ Q_shift (0, (((t - t₀ : ℝ) : ℂ), 0)) := by
      refine (hq_ball (0, (((t - t₀ : ℝ) : ℂ), 0)) (mem_ball.mpr ?_)).1
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (mem_ball.mp ht_ball).trans (half_lt_self hr_q)
    have hF1_z : ∀ᶠ z : ℂ in 𝓝 0,
        F₁ ((t : ℂ), z, 0) = z * Q_shift (z, (((t - t₀ : ℝ) : ℂ), 0)) := by
      refine eventually_of_mem (ball_mem_nhds (0 : ℂ) (half_pos hr_q)) fun z hz ↦ ?_
      have hmem : (z, (((t - t₀ : ℝ) : ℂ), 0)) ∈ ball ((0 : ℂ), ((0 : ℂ), (0 : ℂ))) r_q := by
        rw [mem_ball, Prod.dist_eq, dist_zero_right]
        exact max_lt ((mem_ball_zero_iff.mp hz).trans (half_lt_self hr_q))
          ((mem_ball.mp ht_ball).trans (half_lt_self hr_q))
      have heq_z := (hq_ball _ hmem).2
      dsimp [f_shift] at heq_z
      have hadd : (t₀ : ℂ) + ((t - t₀ : ℝ) : ℂ) = (t : ℂ) := by
        rw [← Complex.ofReal_add, add_sub_cancel]
      rwa [hadd] at heq_z
    exact hQ_slice_d t ht_Ioo hQt hF1_z
  have hMR0 : M_R (t₀, (0, 0)) = 1 := by
    have h0 : M_R (t₀, (0, 0)) = d t₀ := hev_d.self_of_nhds
    exact h0.trans hd_t₀
  have hMR_deriv : HasDerivAt (fun t : ℝ ↦ M_R (t, (0, 0))) (-Complex.I * (ω : ℂ)) t₀ :=
    hd_t₀_deriv.congr_of_eventuallyEq hev_d
  refine ⟨M_R, hMR_an, hMR0, hMR_deriv, ?_⟩
  filter_upwards [(htoZw_an (t₀, (0, 0))).continuousAt.tendsto.eventually
      (by rw [htoZw_0]; exact hQ_eq),
    (continuous_fst.continuousAt (x := (t₀, ((0 : ℝ), (0 : ℝ))))).tendsto.eventually
      ((isOpen_Ioo (a := -T_max) (b := T_max)).mem_nhds ht₀_Ioo),
    (continuous_snd.continuousAt (x := (t₀, ((0 : ℝ), (0 : ℝ))))).tendsto.eventually
      (ball_mem_nhds (0, 0) hδ₁)] with p hp_Q hp_t hp_q
  have hslice := hF_real_slice p.1 p.2 ⟨hp_t, hp_q⟩
  have hshift_eq : f_shift (toZw p) =
      F₁ ((p.1 : ℂ), (p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ),
        (p.2.1 : ℂ) - Complex.I * (p.2.2 : ℂ)) := by
    dsimp [f_shift, toZw]
    have hadd : (t₀ : ℂ) + ((p.1 - t₀ : ℝ) : ℂ) = (p.1 : ℂ) := by
      rw [← Complex.ofReal_add, add_sub_cancel]
    rw [hadd]
  calc ((Ψ p).1 : ℂ) + Complex.I * ((Ψ p).2 : ℂ)
      = F₁ ((p.1 : ℂ), (p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ),
          (p.2.1 : ℂ) - Complex.I * (p.2.2 : ℂ)) := hslice.symm
    _ = f_shift (toZw p) := hshift_eq.symm
    _ = (toZw p).1 * Q_shift (toZw p) := hp_Q
    _ = ((p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ)) * M_R p := rfl

lemma exists_analyticAt_implicit_returnTime {Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {M_R : ℝ × (ℝ × ℝ) → ℂ} {ω : ℝ} (hω : 0 < ω)
    (hMR_an : AnalyticAt ℝ M_R (2 * Real.pi / ω, (0, 0)))
    (hMR0 : M_R (2 * Real.pi / ω, (0, 0)) = 1)
    (hMR_deriv : HasDerivAt (fun t : ℝ ↦ M_R (t, (0, 0))) (-Complex.I * (ω : ℂ)) (2 * Real.pi / ω))
    (hΨ_eq : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (2 * Real.pi / ω, (0, 0)),
      ((Ψ p).1 : ℂ) + Complex.I * ((Ψ p).2 : ℂ) =
        ((p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ)) * M_R p) :
    ∃ (r_T : ℝ) (T : ℝ × ℝ → ℝ),
      0 < r_T ∧ AnalyticOnNhd ℝ T (ball (0, 0) r_T) ∧ T (0, 0) = 2 * Real.pi / ω ∧
      ∀ q ∈ ball (0, 0) r_T,
        T q ∈ Ioo (Real.pi / ω) (3 * Real.pi / ω) ∧
          ∃ ρ_q : ℝ, 0 < ρ_q ∧ Ψ (T q, q) = ρ_q • q := by
  set t₀ : ℝ := 2 * Real.pi / ω
  let S : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ (M_R p).im
  have hS_an : AnalyticAt ℝ S (t₀, (0, 0)) := (Complex.imCLM.analyticAt _).comp hMR_an
  have hS0 : S (t₀, (0, 0)) = 0 := by simp [S, hMR0]
  have hS_dt : HasDerivAt (fun t : ℝ ↦ S (t, (0, 0))) (-ω) t₀ :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hMR_deriv).congr_deriv (by simp)
  let Ξ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p ↦ (S p, p.2)
  have hΞ_an : AnalyticAt ℝ Ξ (t₀, (0, 0)) := hS_an.prod analyticAt_snd
  have hΞ0 : Ξ (t₀, (0, 0)) = (0, (0, 0)) := Prod.ext hS0 rfl
  let A_Ξ := fderiv ℝ S (t₀, (0, 0))
  have hA_t : A_Ξ (1, (0, 0)) = -ω := by
    have h1 : HasDerivAt (fun t : ℝ ↦ S (t, (0, 0))) (A_Ξ (1, (0, 0))) t₀ := by
      have harg : HasFDerivAt (fun t : ℝ ↦ (t, ((0 : ℝ), (0 : ℝ))))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] (ℝ × ℝ))) t₀ :=
        (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) t₀)
      have h2 := (hS_an.differentiableAt.hasFDerivAt.comp t₀ harg).hasDerivAt
      have hv : ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] (ℝ × ℝ))) 1 =
          ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := by ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, hv] at h2
      exact h2
    exact h1.unique hS_dt
  let L_q : (ℝ × ℝ) →L[ℝ] ℝ := A_Ξ.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  let L_equiv : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
    { toFun := fun v ↦ (-ω * v.1 + L_q v.2, v.2)
      map_add' := fun u v ↦ by ext <;> simp [map_add]; ring
      map_smul' := fun c v ↦ by ext <;> simp [map_smul]; ring
      invFun := fun w ↦ ((-ω)⁻¹ * (w.1 - L_q w.2), w.2)
      left_inv := fun v ↦ by
        ext
        · dsimp only; field_simp [hω.ne']; ring
        · rfl
        · rfl
      right_inv := fun w ↦ by
        ext
        · dsimp only; field_simp [hω.ne']; ring
        · rfl
        · rfl
      continuous_toFun :=
        ((continuous_const.mul continuous_fst).add (L_q.continuous.comp continuous_snd)).prodMk
          continuous_snd
      continuous_invFun :=
        (continuous_const.mul (continuous_fst.sub (L_q.continuous.comp continuous_snd))).prodMk
          continuous_snd }
  have hΞ_hd : HasFDerivAt Ξ (L_equiv : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ))) (t₀, (0, 0)) := by
    refine (hS_an.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ rfl
    have hv : v = v.1 • (1, (0, 0)) + ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) v.2 := by
      ext <;> simp
    change A_Ξ v = -ω * v.1 + L_q v.2
    conv_lhs => rw [hv, map_add, map_smul, smul_eq_mul, hA_t]
    dsimp [L_q]; ring
  obtain ⟨Φ_Ξ, hΦ_coe, h0_src, _, _, hΦ_an_symm⟩ :=
    hΞ_an.exists_openPartialHomeomorph (L := L_equiv) hΞ_hd.fderiv univ_mem
  have hΦ0 : Φ_Ξ (t₀, (0, 0)) = (0, (0, 0)) := by rw [hΦ_coe, hΞ0]
  have h0_tgt : ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ Φ_Ξ.target :=
    hΦ0 ▸ Φ_Ξ.map_source h0_src
  have hΦsymm0 : Φ_Ξ.symm (0, (0, 0)) = (t₀, (0, 0)) :=
    (congrArg Φ_Ξ.symm hΦ0.symm).trans (Φ_Ξ.left_inv h0_src)
  let T : ℝ × ℝ → ℝ := fun q ↦ (Φ_Ξ.symm (0, q)).1
  have hT_an0 : AnalyticAt ℝ T (0, 0) :=
    analyticAt_fst.comp ((hΦ_an_symm (0, (0, 0)) h0_tgt).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl)
  have hT0 : T (0, 0) = t₀ := congrArg Prod.fst hΦsymm0
  let liftT : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q ↦ (T q, q)
  have hliftT_0 : liftT (0, 0) = (t₀, (0, 0)) := Prod.ext hT0 rfl
  have hliftT_tend : Tendsto liftT (𝓝 (0, 0)) (𝓝 (t₀, (0, 0))) := by
    rw [← hliftT_0]; exact (hT_an0.continuousAt.prodMk continuousAt_id).tendsto
  have hS_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), S (T q, q) = 0 := by
    have h0_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), ((0 : ℝ), q) ∈ Φ_Ξ.target :=
      (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
        (Φ_Ξ.open_target.mem_nhds h0_tgt)
    filter_upwards [h0_ev] with q hq
    have hrinv : Ξ (Φ_Ξ.symm (0, q)) = (0, q) := by simpa [hΦ_coe] using Φ_Ξ.right_inv hq
    have hq2 : (Φ_Ξ.symm (0, q)).2 = q := congrArg Prod.snd hrinv
    have hpair : Φ_Ξ.symm (0, q) = (T q, q) := Prod.ext rfl hq2
    rw [← hpair]
    exact congrArg Prod.fst hrinv
  have hre_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), 0 < (M_R (T q, q)).re := by
    have hcont : ContinuousAt (fun p : ℝ × (ℝ × ℝ) ↦ (M_R p).re) (t₀, (0, 0)) :=
      Complex.continuous_re.continuousAt.comp hMR_an.continuousAt
    refine (hcont.tendsto.comp hliftT_tend).eventually (Ioi_mem_nhds ?_)
    simp [hMR0]
  have hT_Ioo_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), T q ∈ Ioo (Real.pi / ω) (3 * Real.pi / ω) := by
    have ht₀_mem : t₀ ∈ Ioo (Real.pi / ω) (3 * Real.pi / ω) :=
      ⟨div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω,
       div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω⟩
    exact hT_an0.continuousAt.tendsto.eventually
      (by rw [hT0]; exact isOpen_Ioo.mem_nhds ht₀_mem)
  have hΨ_ev_q : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      ((Ψ (T q, q)).1 : ℂ) + Complex.I * ((Ψ (T q, q)).2 : ℂ) =
        ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) * M_R (T q, q) :=
    hliftT_tend.eventually hΨ_eq
  obtain ⟨r_T, hr_T, hball_T⟩ := Metric.eventually_nhds_iff_ball.mp
    (hT_an0.eventually_analyticAt.and (hS_ev.and (hre_ev.and (hT_Ioo_ev.and hΨ_ev_q))))
  refine ⟨r_T, T, hr_T, fun q hq ↦ (hball_T q hq).1, hT0, fun q hq ↦ ?_⟩
  obtain ⟨_, hSq, hreq, hTq, hΨq⟩ := hball_T q hq
  refine ⟨hTq, (M_R (T q, q)).re, hreq, ?_⟩
  have hMR_real : M_R (T q, q) = ((M_R (T q, q)).re : ℂ) :=
    Complex.ext rfl (by simpa [S] using hSq)
  rw [hMR_real] at hΨq
  ext
  · simpa [mul_comm, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
      congrArg Complex.re hΨq
  · simpa [mul_comm, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using
      congrArg Complex.im hΨq

end ReturnTimeFromSeparatrix

end ReturnTimeFactor

end Dynamics
