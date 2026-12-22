module

public import PaperLib.Dynamics.PlanarCenter.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Complexification.Neighborhood

/-!
# Totally Real Conjugate Slices and Polar First-Return Trap

Totally real conjugate-slice identity theorems on $\mathbb{C}^2$ and $\mathbb{C}^3$, Gronwall
uniqueness for linear-bounded complex ODEs, and the polar angular-radial trap proving that a
planar center orbit completing one full clockwise turn to a positive ray multiple returns to
its starting point at minimal period.

## Main declarations

- `Dynamics.analyticAt_eq_zero_of_conjugate_slice2`,
  `Dynamics.analyticAt_eq_zero_of_conjugate_slice3`: identity theorems on real conjugate slices
  $(z, \bar{z})$ and $(t, z, \bar{z})$.
- `Dynamics.complex_ode_eq_zero_of_norm_deriv_le`: zero-uniqueness for complex trajectories with
  $\|y'(t)\| \le K \|y(t)\|$ and $y(0) = 0$.
- `Dynamics.rotPlanarVec`, `Dynamics.rotPlanarVec_zero`, `Dynamics.rotPlanarVec_neg_two_pi`,
  `Dynamics.rotPlanarVec_add`, `Dynamics.rotPlanarVec_sq_sum`, `Dynamics.rotPlanarVec_eq_smul_iff`,
  `Dynamics.polar_first_return_eq_one`: polar radius/angle trap forcing $T_{\min} = t_*$ and
  $\rho(t_*) = 1$ at the first return $\theta(t_*) = -2\pi$.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Dynamics

/-! ### 1. Totally Real Slice Identity and Linear-Bounded Complex ODE Uniqueness -/

section ComplexSliceAndODE

private noncomputable def toConjugate2 : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ :=
  ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ) +
      Complex.I • ContinuousLinearMap.proj (1 : Fin 2)).prod
    (ContinuousLinearMap.proj (0 : Fin 2) -
      Complex.I • ContinuousLinearMap.proj (1 : Fin 2))

private noncomputable def fromConjugate2 : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    if i = 0 then ((1 / 2 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (1 / 2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)
    else (((2 * Complex.I)⁻¹ : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ -
        ((2 * Complex.I)⁻¹ : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)

private lemma toConjugate2_fromConjugate2 (p : ℂ × ℂ) :
    toConjugate2 (fromConjugate2 p) = p := by
  ext <;> simp only [toConjugate2, fromConjugate2, ContinuousLinearMap.prod_apply,
    add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, ↓reduceIte, one_ne_zero,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  · calc (1 / 2 * p.1 + 1 / 2 * p.2) + Complex.I * ((2 * Complex.I)⁻¹ * p.1 -
          (2 * Complex.I)⁻¹ * p.2)
        = (1 / 2 + Complex.I * (2 * Complex.I)⁻¹) * p.1 +
          (1 / 2 - Complex.I * (2 * Complex.I)⁻¹) * p.2 := by ring
      _ = p.1 := by
          have hI : Complex.I * (2 * Complex.I)⁻¹ = 1 / 2 := by
            field_simp [Complex.I_ne_zero]
          rw [hI]; ring
  · calc (1 / 2 * p.1 + 1 / 2 * p.2) - Complex.I * ((2 * Complex.I)⁻¹ * p.1 -
          (2 * Complex.I)⁻¹ * p.2)
        = (1 / 2 - Complex.I * (2 * Complex.I)⁻¹) * p.1 +
          (1 / 2 + Complex.I * (2 * Complex.I)⁻¹) * p.2 := by ring
      _ = p.2 := by
          have hI : Complex.I * (2 * Complex.I)⁻¹ = 1 / 2 := by
            field_simp [Complex.I_ne_zero]
          rw [hI]; ring

lemma analyticAt_eq_zero_of_conjugate_slice2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {H : ℂ × ℂ → E} (hH : AnalyticAt ℂ H (0, 0))
    (hslice : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      H ((q.1 : ℂ) + Complex.I * (q.2 : ℂ), (q.1 : ℂ) - Complex.I * (q.2 : ℂ)) = 0) :
    H =ᶠ[𝓝 ((0 : ℂ), (0 : ℂ))] 0 := by
  let F : (Fin 2 → ℂ) → E := H ∘ toConjugate2
  have hF : AnalyticAt ℂ F 0 :=
    hH.comp_of_eq (toConjugate2.analyticAt 0) (by ext <;> simp [toConjugate2])
  have hF_real : ∀ᶠ x : Fin 2 → ℝ in 𝓝 0, F (fun i ↦ (x i : ℂ)) = 0 := by
    let toR : (Fin 2 → ℝ) → ℝ × ℝ := fun x ↦ (x 0, x 1)
    have hcont : Continuous toR := (continuous_apply 0).prodMk (continuous_apply 1)
    filter_upwards [hcont.continuousAt.tendsto.eventually hslice] with x hx
    simpa [F, toConjugate2, toR] using hx
  have hF0 := hF.eventuallyEq_of_eventually_real (analyticAt_const (v := (0 : E))) hF_real
  have hfrom0 : fromConjugate2 ((0 : ℂ), (0 : ℂ)) = fun _ ↦ (0 : ℂ) := by
    ext i; fin_cases i <;> simp [fromConjugate2]
  have hF0' : ∀ᶠ y in 𝓝 (fromConjugate2 ((0 : ℂ), (0 : ℂ))), F y = 0 := by
    rwa [hfrom0]
  filter_upwards
    [(fromConjugate2.continuous.continuousAt (x := ((0 : ℂ), (0 : ℂ)))).tendsto.eventually hF0']
    with p hp
  simpa [F, toConjugate2_fromConjugate2] using hp

private noncomputable def toConjugate3 : (Fin 3 → ℂ) →L[ℂ] ℂ × ℂ × ℂ :=
  (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).prod
    (((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ) +
        Complex.I • ContinuousLinearMap.proj (2 : Fin 3)).prod
      ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ) -
        Complex.I • ContinuousLinearMap.proj (2 : Fin 3)))

private noncomputable def fromConjugate3 : (ℂ × ℂ × ℂ) →L[ℂ] (Fin 3 → ℂ) :=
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

private lemma toConjugate3_fromConjugate3 (p : ℂ × ℂ × ℂ) :
    toConjugate3 (fromConjugate3 p) = p := by
  rcases p with ⟨τ, z, w⟩
  have h2 := toConjugate2_fromConjugate2 (z, w)
  have h1 := congrArg Prod.fst h2
  have h2' := congrArg Prod.snd h2
  ext
  · simp [toConjugate3, fromConjugate3]
  · simpa [toConjugate3, fromConjugate3, toConjugate2, fromConjugate2] using h1
  · simpa [toConjugate3, fromConjugate3, toConjugate2, fromConjugate2] using h2'

lemma analyticAt_eq_zero_of_conjugate_slice3 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {H : ℂ × ℂ × ℂ → E} {t₀ : ℝ}
    (hH : AnalyticAt ℂ H ((t₀ : ℂ), 0, 0))
    (hslice : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0),
      H ((p.1 : ℂ), (p.2.1 : ℂ) + Complex.I * (p.2.2 : ℂ),
        (p.2.1 : ℂ) - Complex.I * (p.2.2 : ℂ)) = 0) :
    H =ᶠ[𝓝 ((t₀ : ℂ), (0 : ℂ), (0 : ℂ))] 0 := by
  let c₀ : Fin 3 → ℂ := ![((t₀ : ℝ) : ℂ), 0, 0]
  let x₀ : Fin 3 → ℝ := ![t₀, 0, 0]
  let F : (Fin 3 → ℂ) → E := H ∘ toConjugate3
  have hc₀_eq : toConjugate3 c₀ = ((t₀ : ℂ), (0 : ℂ), (0 : ℂ)) := by
    ext <;> simp [toConjugate3, c₀]
  have hF_c₀ : AnalyticAt ℂ F c₀ := hH.comp_of_eq (toConjugate3.analyticAt c₀) hc₀_eq
  have hx₀_c₀ : (fun i : Fin 3 ↦ (x₀ i : ℂ)) = c₀ := by
    ext i; fin_cases i <;> simp [x₀, c₀]
  have hF : AnalyticAt ℂ F (fun i ↦ (x₀ i : ℂ)) := hx₀_c₀ ▸ hF_c₀
  have hF_real : ∀ᶠ x : Fin 3 → ℝ in 𝓝 x₀, F (fun i ↦ (x i : ℂ)) = 0 := by
    let toR : (Fin 3 → ℝ) → ℝ × ℝ × ℝ := fun x ↦ (x 0, x 1, x 2)
    have hcont : Continuous toR :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
    filter_upwards [hcont.continuousAt.tendsto.eventually
      (by simpa [toR, x₀] using hslice)] with x hx
    simpa [F, toConjugate3, toR] using hx
  have hF0 := hF.eventuallyEq_of_eventually_real (analyticAt_const (v := (0 : E))) hF_real
  have hfrom0 : fromConjugate3 ((t₀ : ℂ), (0 : ℂ), (0 : ℂ)) = fun i ↦ (x₀ i : ℂ) := by
    ext i; fin_cases i <;> simp [fromConjugate3, x₀]
  filter_upwards
    [(fromConjugate3.continuous.continuousAt (x := ((t₀ : ℂ), (0 : ℂ), (0 : ℂ)))).tendsto.eventually
      (by rwa [hfrom0])] with p hp
  simpa [F, toConjugate3_fromConjugate3] using hp

lemma complex_ode_eq_zero_of_norm_deriv_le {y : ℝ → ℂ} {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hy_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ y t)
    (hy0 : y 0 = 0) (hbd : ∀ t ∈ Icc 0 T, ‖deriv y t‖ ≤ K * ‖y t‖) :
    ∀ t ∈ Icc 0 T, y t = 0 := by
  have _ := hK
  let N : ℝ → ℝ := fun t ↦ (y t).re ^ 2 + (y t).im ^ 2
  have hN_eq : ∀ t, N t = ‖y t‖ ^ 2 := fun t ↦ by
    dsimp [N]; rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hN_deriv : ∀ t ∈ Icc 0 T, HasDerivAt N
      (2 * ((y t).re * (deriv y t).re + (y t).im * (deriv y t).im)) t := fun t ht ↦ by
    have hd := (hy_diff t ht).hasDerivAt
    have hre : HasDerivAt (fun s ↦ (y s).re) (deriv y t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    have him : HasDerivAt (fun s ↦ (y s).im) (deriv y t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
    exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-2 * K * t) * N t
  have hφ_anti : AntitoneOn φ (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
        (hN_deriv t ht).continuousAt).continuousWithinAt)
      (fun t ht ↦ (((hasDerivAt_id' t).const_mul (-2 * K)).exp.mul
        (hN_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * K * s))
            (-2 * K * Real.exp (-2 * K * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-2 * K)).exp
        have hφ_d : HasDerivAt φ (-2 * K * Real.exp (-2 * K * t) * N t +
            Real.exp (-2 * K * t) *
              (2 * ((y t).re * (deriv y t).re + (y t).im * (deriv y t).im))) t :=
          hexp.mul (hN_deriv t ht')
        rw [hφ_d.deriv]
        have hcs : (y t).re * (deriv y t).re + (y t).im * (deriv y t).im ≤
            ‖y t‖ * ‖deriv y t‖ := by
          have hsq : ((y t).re * (deriv y t).re + (y t).im * (deriv y t).im) ^ 2 ≤
              (‖y t‖ * ‖deriv y t‖) ^ 2 := by
            rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply, Complex.normSq_apply]
            nlinarith [sq_nonneg ((y t).re * (deriv y t).im - (y t).im * (deriv y t).re)]
          nlinarith [norm_nonneg (y t), norm_nonneg (deriv y t),
            mul_nonneg (norm_nonneg (y t)) (norm_nonneg (deriv y t))]
        have hle1 : (y t).re * (deriv y t).re + (y t).im * (deriv y t).im ≤ K * N t := by
          rw [hN_eq]; nlinarith [hbd t ht', norm_nonneg (y t)]
        have hexp_pos : 0 < Real.exp (-2 * K * t) := Real.exp_pos _
        nlinarith
  intro t ht
  have hle0 : φ t ≤ φ 0 := hφ_anti ⟨le_rfl, hT⟩ ht ht.1
  have hφ0 : φ 0 = 0 := by simp [φ, N, hy0]
  have hφ_nn : 0 ≤ φ t := mul_nonneg (Real.exp_pos _).le (by rw [hN_eq]; positivity)
  have hNt0 : N t = 0 := by
    have h0 : φ t = 0 := le_antisymm (hle0.trans_eq hφ0) hφ_nn
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
  rw [hN_eq, sq_eq_zero_iff, norm_eq_zero] at hNt0
  exact hNt0

end ComplexSliceAndODE

/-! ### 2. Polar Angular-Radial Trap for Periodic Center Orbits -/

section PolarOrbitTrap

/-- Counterclockwise planar rotation of `q : ℝ × ℝ` by angle `α : ℝ`. -/
noncomputable def rotPlanarVec (q : ℝ × ℝ) (α : ℝ) : ℝ × ℝ :=
  (q.1 * Real.cos α - q.2 * Real.sin α, q.1 * Real.sin α + q.2 * Real.cos α)

theorem rotPlanarVec_def (q : ℝ × ℝ) (α : ℝ) :
    rotPlanarVec q α =
      (q.1 * Real.cos α - q.2 * Real.sin α, q.1 * Real.sin α + q.2 * Real.cos α) := rfl

lemma rotPlanarVec_zero (q : ℝ × ℝ) : rotPlanarVec q 0 = q := by
  ext <;> simp [rotPlanarVec]

lemma rotPlanarVec_neg_two_pi (q : ℝ × ℝ) : rotPlanarVec q (-2 * Real.pi) = q := by
  ext <;> simp [rotPlanarVec, Real.cos_neg, Real.sin_neg]

lemma rotPlanarVec_add (q : ℝ × ℝ) (α β : ℝ) :
    rotPlanarVec q (α + β) = rotPlanarVec (rotPlanarVec q α) β := by
  ext <;> simp [rotPlanarVec, Real.cos_add, Real.sin_add] <;> ring

lemma rotPlanarVec_sq_sum (q : ℝ × ℝ) (α : ℝ) :
    (rotPlanarVec q α).1 ^ 2 + (rotPlanarVec q α).2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  dsimp [rotPlanarVec]; linear_combination (q.1 ^ 2 + q.2 ^ 2) * Real.cos_sq_add_sin_sq α

lemma rotPlanarVec_eq_smul_iff {q : ℝ × ℝ} (hq : q ≠ (0, 0)) {α : ℝ} {c : ℝ}
    (hc : 0 < c) : rotPlanarVec q α = c • q ↔ c = 1 ∧ ∃ k : ℤ, α = k * (2 * Real.pi) := by
  have hq2 : 0 < q.1 ^ 2 + q.2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : q.1 ^ 2 + q.2 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hq (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
  constructor
  · intro h
    have hsq := congrArg (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) h
    rw [rotPlanarVec_sq_sum] at hsq
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hsq
    have hc2 : c ^ 2 = 1 := by nlinarith
    have hc1 : c = 1 := by nlinarith
    subst hc1
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [rotPlanarVec, one_smul] at h1 h2
    have hcos_eq : (q.1 ^ 2 + q.2 ^ 2) * Real.cos α = q.1 ^ 2 + q.2 ^ 2 := by
      linear_combination q.1 * h1 + q.2 * h2
    have hcos : Real.cos α = 1 := by nlinarith
    rw [Real.cos_eq_one_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    exact ⟨rfl, k, hk.symm⟩
  · rintro ⟨hc1, k, hα⟩
    subst hc1 hα
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi k
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    ext <;> simp [rotPlanarVec, hcos, hsin]

private noncomputable def polarAngleRadius (γ : ℝ → ℝ × ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (((γ t).1 ^ 2 + (γ t).2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))

private noncomputable def polarAngVel (X : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ((γ t).1 * (X (γ t)).2 - (γ t).2 * (X (γ t)).1) / ((γ t).1 ^ 2 + (γ t).2 ^ 2)

private noncomputable def polarAngleIntegral (X : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, polarAngVel X γ s

private noncomputable def polarModTwoPi (α : ℝ) : ℝ :=
  α - 2 * Real.pi * ↑⌈α / (2 * Real.pi)⌉

private lemma polarModTwoPi_mem_Icc (α : ℝ) : polarModTwoPi α ∈ Icc (-2 * Real.pi) 0 := by
  have hceil_le : (⌈α / (2 * Real.pi)⌉ : ℝ) < α / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  have hle_ceil : α / (2 * Real.pi) ≤ (⌈α / (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
  dsimp [polarModTwoPi]
  constructor
  · have h1 : (⌈α / (2 * Real.pi)⌉ : ℝ) - 1 ≤ α / (2 * Real.pi) := by linarith
    have h2 : ((⌈α / (2 * Real.pi)⌉ : ℝ) - 1) * (2 * Real.pi) ≤ α :=
      (le_div_iff₀ Real.two_pi_pos).mp h1
    linarith
  · have h2 : α ≤ (⌈α / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ Real.two_pi_pos).mp hle_ceil
    linarith

private lemma polarModTwoPi_int_mul (m : ℤ) : polarModTwoPi ((m : ℝ) * (2 * Real.pi)) = 0 := by
  dsimp [polarModTwoPi]
  have hdiv : (m : ℝ) * (2 * Real.pi) / (2 * Real.pi) = (m : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hdiv, Int.ceil_intCast]; ring

private lemma polar_angle_eq_integral {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ} {t_star T_hi : ℝ} {ρ θ : ℝ → ℝ}
    (hq : q ≠ (0, 0)) (hX : ContDiffOn ℝ 1 X U)
    (hγ_curve : IsPlanarIntegralCurveIn X U q γ)
    (hγ_ne0 : ∀ t : ℝ, γ t ≠ (0, 0))
    (ht_star : t_star ∈ Ioo 0 T_hi)
    (hρ_cont : ContinuousOn ρ (Icc 0 T_hi))
    (hρ_deriv : ∀ t ∈ Icc 0 T_hi, HasDerivAt ρ (deriv ρ t) t)
    (hρ_pos : ∀ t ∈ Icc 0 T_hi, 0 < ρ t)
    (hθ_cont : ContinuousOn θ (Icc 0 T_hi))
    (hθ_deriv : ∀ t ∈ Icc 0 T_hi, HasDerivAt θ (deriv θ t) t)
    (hθ0 : θ 0 = 0)
    (hpolar : ∀ t ∈ Icc 0 T_hi, γ t = ρ t • rotPlanarVec q (θ t)) :
    (∀ t, 0 < polarAngleRadius γ q t) ∧
    Continuous (polarAngleRadius γ q) ∧
    Continuous (polarAngVel X γ) ∧
    (∀ t, HasDerivAt (polarAngleIntegral X γ) (polarAngVel X γ t) t) ∧
    Continuous (polarAngleIntegral X γ) ∧
    polarAngleIntegral X γ 0 = 0 ∧
    (∀ t, γ t = polarAngleRadius γ q t • rotPlanarVec q (polarAngleIntegral X γ t)) ∧
    (∀ t ∈ Icc 0 T_hi, polarAngleIntegral X γ t = θ t) := by
  have _ := hρ_cont
  have hq2_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : q.1 ^ 2 + q.2 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hq (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
  have hγ2_pos : ∀ t : ℝ, 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 := fun t ↦ by
    by_contra hle; push Not at hle
    have h0 : (γ t).1 ^ 2 + (γ t).2 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hγ_ne0 t (Prod.ext (by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2])
      (by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]))
  have hr_rat_pos : ∀ t, 0 < polarAngleRadius γ q t := fun t ↦
    Real.sqrt_pos.mpr (div_pos (hγ2_pos t) hq2_pos)
  have hr_rat_cont : Continuous (polarAngleRadius γ q) :=
    ((((hγ_curve.continuous.fst.pow 2).add (hγ_curve.continuous.snd.pow 2)).div_const _).sqrt)
  have hangVel_cont : Continuous (polarAngVel X γ) := by
    have hXc : Continuous (fun t ↦ X (γ t)) :=
      hX.continuousOn.comp_continuous hγ_curve.continuous hγ_curve.2.1
    exact (((hγ_curve.continuous.fst.mul hXc.snd).sub
      (hγ_curve.continuous.snd.mul hXc.fst))).div
      ((hγ_curve.continuous.fst.pow 2).add (hγ_curve.continuous.snd.pow 2))
      (fun t ↦ (hγ2_pos t).ne')
  have hΘ_deriv : ∀ t, HasDerivAt (polarAngleIntegral X γ) (polarAngVel X γ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hangVel_cont.intervalIntegrable 0 t)
      (hangVel_cont.stronglyMeasurableAtFilter _ _) hangVel_cont.continuousAt
  have hΘ_cont : Continuous (polarAngleIntegral X γ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hΘ_deriv t).continuousAt
  have hΘ0 : polarAngleIntegral X γ 0 = 0 := by simp [polarAngleIntegral]
  have hγ_polar_all : ∀ t : ℝ, γ t = polarAngleRadius γ q t •
      rotPlanarVec q (polarAngleIntegral X γ t) := by
    intro t
    let Dq : ℝ → ℝ := fun s ↦
      (γ s).1 * (rotPlanarVec q (polarAngleIntegral X γ s)).2 -
        (γ s).2 * (rotPlanarVec q (polarAngleIntegral X γ s)).1
    let Cq : ℝ → ℝ := fun s ↦
      (γ s).1 * (rotPlanarVec q (polarAngleIntegral X γ s)).1 +
        (γ s).2 * (rotPlanarVec q (polarAngleIntegral X γ s)).2
    let Qq : ℝ → ℝ := fun s ↦ Dq s ^ 2 / ((γ s).1 ^ 2 + (γ s).2 ^ 2)
    have hrot_d : ∀ s, HasDerivAt (fun u ↦ rotPlanarVec q (polarAngleIntegral X γ u))
        (-(rotPlanarVec q (polarAngleIntegral X γ s)).2 * polarAngVel X γ s,
          (rotPlanarVec q (polarAngleIntegral X γ s)).1 * polarAngVel X γ s) s :=
      fun s ↦ by
        have hd := hΘ_deriv s
        have hc := (Real.hasDerivAt_cos (polarAngleIntegral X γ s)).comp s hd
        have hs := (Real.hasDerivAt_sin (polarAngleIntegral X γ s)).comp s hd
        convert ((hc.const_mul q.1).sub (hs.const_mul q.2)).prodMk
          ((hs.const_mul q.1).add (hc.const_mul q.2)) using 1
        · funext u; rfl
        · ext <;> simp [rotPlanarVec] <;> ring
    have hQq_d : ∀ s, HasDerivAt Qq 0 s := fun s ↦ by
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_curve.2.2 s)
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_curve.2.2 s)
      have hr1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hrot_d s)
      have hr2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hrot_d s)
      have hD : HasDerivAt Dq
          ((X (γ s)).1 * (rotPlanarVec q (polarAngleIntegral X γ s)).2 +
            (γ s).1 * ((rotPlanarVec q (polarAngleIntegral X γ s)).1 * polarAngVel X γ s) -
            ((X (γ s)).2 * (rotPlanarVec q (polarAngleIntegral X γ s)).1 +
              (γ s).2 * (-(rotPlanarVec q (polarAngleIntegral X γ s)).2 * polarAngVel X γ s)))
          s := (h1.mul hr2).sub (h2.mul hr1)
      have hN : HasDerivAt (fun u ↦ (γ u).1 ^ 2 + (γ u).2 ^ 2)
          (2 * ((γ s).1 * (X (γ s)).1 + (γ s).2 * (X (γ s)).2)) s :=
        ((h1.pow 2).add (h2.pow 2)).congr_deriv (by simp; ring)
      have hdiv := (hD.pow 2).div hN (hγ2_pos s).ne'
      have hne_s : (γ s).1 ^ 2 + (γ s).2 ^ 2 ≠ 0 := (hγ2_pos s).ne'
      have hzero : (↑2 * Dq s ^ (2 - 1) *
            ((X (γ s)).1 * (rotPlanarVec q (polarAngleIntegral X γ s)).2 +
              (γ s).1 * ((rotPlanarVec q (polarAngleIntegral X γ s)).1 * polarAngVel X γ s) -
              ((X (γ s)).2 * (rotPlanarVec q (polarAngleIntegral X γ s)).1 +
                (γ s).2 * (-(rotPlanarVec q (polarAngleIntegral X γ s)).2 * polarAngVel X γ s))) *
            ((γ s).1 ^ 2 + (γ s).2 ^ 2) -
          Dq s ^ 2 * (2 * ((γ s).1 * (X (γ s)).1 + (γ s).2 * (X (γ s)).2))) /
          ((γ s).1 ^ 2 + (γ s).2 ^ 2) ^ 2 = 0 := by
        dsimp [polarAngVel, Dq]; field_simp [hne_s]; ring
      exact hdiv.congr_deriv hzero
    have hQq_const := is_const_of_deriv_eq_zero (fun s ↦ (hQq_d s).differentiableAt)
      (fun s ↦ (hQq_d s).deriv) t 0
    have hQq0 : Qq 0 = 0 := by
      dsimp [Qq, Dq]; rw [hΘ0, rotPlanarVec_zero, hγ_curve.1]
      have hnum : q.1 * q.2 - q.2 * q.1 = 0 := by ring
      rw [hnum, zero_pow two_ne_zero, zero_div]
    rw [hQq0, div_eq_zero_iff] at hQq_const
    have hDt : Dq t = 0 := sq_eq_zero_iff.mp (hQq_const.resolve_right (hγ2_pos t).ne')
    have hCD_sq : Cq t ^ 2 + Dq t ^ 2 =
        ((γ t).1 ^ 2 + (γ t).2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by
      have hrot_sq := rotPlanarVec_sq_sum q (polarAngleIntegral X γ t)
      dsimp [Cq, Dq]; nlinarith
    rw [hDt] at hCD_sq
    have hCq_cont : Continuous Cq :=
      ((hγ_curve.continuous.fst.mul ((Real.continuous_cos.comp hΘ_cont).const_mul q.1 |>.sub
        ((Real.continuous_sin.comp hΘ_cont).const_mul q.2))).add
      (hγ_curve.continuous.snd.mul ((Real.continuous_sin.comp hΘ_cont).const_mul q.1 |>.add
        ((Real.continuous_cos.comp hΘ_cont).const_mul q.2))))
    have hCq0 : 0 < Cq 0 := by
      simpa [Cq, hΘ0, rotPlanarVec_zero, hγ_curve.1, sq] using hq2_pos
    have hCq_ne : ∀ s, Cq s ≠ 0 := fun s hs0 ↦ by
      have hQq_s := is_const_of_deriv_eq_zero (fun u ↦ (hQq_d u).differentiableAt)
        (fun u ↦ (hQq_d u).deriv) s 0
      rw [hQq0, div_eq_zero_iff] at hQq_s
      have hDs : Dq s = 0 := sq_eq_zero_iff.mp (hQq_s.resolve_right (hγ2_pos s).ne')
      have hCD_s : Cq s ^ 2 + Dq s ^ 2 =
          ((γ s).1 ^ 2 + (γ s).2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by
        have hrot_sq := rotPlanarVec_sq_sum q (polarAngleIntegral X γ s)
        dsimp [Cq, Dq]; nlinarith
      rw [hs0, hDs] at hCD_s
      nlinarith [mul_pos (hγ2_pos s) hq2_pos]
    have hCq_pos : 0 < Cq t := by
      by_contra hle; push Not at hle
      rcases le_total 0 t with ht0 | ht0
      · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc' ht0 hCq_cont.continuousOn ⟨hle, hCq0.le⟩
        exact hCq_ne s hs0
      · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc ht0 hCq_cont.continuousOn ⟨hle, hCq0.le⟩
        exact hCq_ne s hs0
    have hCq_eq : Cq t = polarAngleRadius γ q t * (q.1 ^ 2 + q.2 ^ 2) := by
      have h1 : (polarAngleRadius γ q t * (q.1 ^ 2 + q.2 ^ 2)) ^ 2 =
          ((γ t).1 ^ 2 + (γ t).2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by
        dsimp [polarAngleRadius]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (hγ2_pos t).le hq2_pos.le)]
        field_simp [hq2_pos.ne']
      have h2 : Cq t ^ 2 = (polarAngleRadius γ q t * (q.1 ^ 2 + q.2 ^ 2)) ^ 2 := by linarith
      nlinarith [mul_pos (hr_rat_pos t) hq2_pos, hCq_pos]
    have hrot_sq := rotPlanarVec_sq_sum q (polarAngleIntegral X γ t)
    dsimp [Cq, Dq] at hCq_eq hDt
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      apply mul_left_cancel₀ hq2_pos.ne'
      have hlin : (γ t).1 * ((rotPlanarVec q (polarAngleIntegral X γ t)).1 ^ 2 +
            (rotPlanarVec q (polarAngleIntegral X γ t)).2 ^ 2) =
          polarAngleRadius γ q t * (q.1 ^ 2 + q.2 ^ 2) *
            (rotPlanarVec q (polarAngleIntegral X γ t)).1 := by
        linear_combination (rotPlanarVec q (polarAngleIntegral X γ t)).1 * hCq_eq +
          (rotPlanarVec q (polarAngleIntegral X γ t)).2 * hDt
      rw [hrot_sq] at hlin; linarith
    · simp only [Prod.smul_snd, smul_eq_mul]
      apply mul_left_cancel₀ hq2_pos.ne'
      have hlin : (γ t).2 * ((rotPlanarVec q (polarAngleIntegral X γ t)).1 ^ 2 +
            (rotPlanarVec q (polarAngleIntegral X γ t)).2 ^ 2) =
          polarAngleRadius γ q t * (q.1 ^ 2 + q.2 ^ 2) *
            (rotPlanarVec q (polarAngleIntegral X γ t)).2 := by
        linear_combination (rotPlanarVec q (polarAngleIntegral X γ t)).2 * hCq_eq -
          (rotPlanarVec q (polarAngleIntegral X γ t)).1 * hDt
      rw [hrot_sq] at hlin; linarith
  have hΘ_eq_θ : ∀ t ∈ Icc 0 T_hi, polarAngleIntegral X γ t = θ t := by
    intro t ht
    have hderiv0 : ∀ s ∈ interior (Icc 0 T_hi),
        HasDerivAt (fun u ↦ polarAngleIntegral X γ u - θ u) 0 s := fun s hs ↦ by
      have hs' := interior_subset hs
      have h1 : HasDerivAt (fun u ↦ polarAngleIntegral X γ u - θ u)
          (polarAngVel X γ s - deriv θ s) s :=
        (hΘ_deriv s).sub (hθ_deriv s hs')
      have hang_eq : polarAngVel X γ s = deriv θ s := by
        have hγs := hpolar s hs'
        have hXs : X (γ s) = deriv γ s := (hγ_curve.2.2 s).deriv.symm
        have hρ_pos_s : 0 < ρ s := hρ_pos s hs'
        have hpol_d : HasDerivAt (fun u ↦ ρ u • rotPlanarVec q (θ u))
            (deriv ρ s • rotPlanarVec q (θ s) +
              ρ s • (-(rotPlanarVec q (θ s)).2 * deriv θ s,
                (rotPlanarVec q (θ s)).1 * deriv θ s)) s := by
          have hdρ := hρ_deriv s hs'
          have hdθ := hθ_deriv s hs'
          have hc := (Real.hasDerivAt_cos (θ s)).comp s hdθ
          have hs_d := (Real.hasDerivAt_sin (θ s)).comp s hdθ
          have hrot_u : HasDerivAt (fun u ↦ rotPlanarVec q (θ u))
              (-(rotPlanarVec q (θ s)).2 * deriv θ s,
                (rotPlanarVec q (θ s)).1 * deriv θ s) s := by
            convert ((hc.const_mul q.1).sub (hs_d.const_mul q.2)).prodMk
              ((hs_d.const_mul q.1).add (hc.const_mul q.2)) using 1
            · funext u; rfl
            · ext <;> simp [rotPlanarVec] <;> ring
          exact (hdρ.smul hrot_u).congr_deriv (add_comm _ _)
        have hderiv_eq : deriv γ s =
            deriv ρ s • rotPlanarVec q (θ s) +
              ρ s • (-(rotPlanarVec q (θ s)).2 * deriv θ s,
                (rotPlanarVec q (θ s)).1 * deriv θ s) := by
          have hev : γ =ᶠ[𝓝 s] fun u ↦ ρ u • rotPlanarVec q (θ u) := by
            rw [interior_Icc] at hs
            filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu using hpolar u hu
          rw [hev.deriv_eq, hpol_d.deriv]
        have hrot_sq := rotPlanarVec_sq_sum q (θ s)
        dsimp [polarAngVel]; rw [hXs, hderiv_eq, hγs]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have hden : (ρ s * (rotPlanarVec q (θ s)).1) ^ 2 +
            (ρ s * (rotPlanarVec q (θ s)).2) ^ 2 = (ρ s) ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
          linear_combination (ρ s) ^ 2 * hrot_sq
        rw [hden]
        have hnum : (ρ s * (rotPlanarVec q (θ s)).1) *
              (deriv ρ s * (rotPlanarVec q (θ s)).2 +
                ρ s * ((rotPlanarVec q (θ s)).1 * deriv θ s)) -
            (ρ s * (rotPlanarVec q (θ s)).2) *
              (deriv ρ s * (rotPlanarVec q (θ s)).1 +
                ρ s * (-(rotPlanarVec q (θ s)).2 * deriv θ s)) =
            (ρ s) ^ 2 * (q.1 ^ 2 + q.2 ^ 2) * deriv θ s := by
          linear_combination (ρ s) ^ 2 * deriv θ s * hrot_sq
        rw [hnum]; field_simp [hρ_pos_s.ne', hq2_pos.ne']
      rwa [hang_eq, sub_self] at h1
    have hanti : AntitoneOn (fun u ↦ polarAngleIntegral X γ u - θ u) (Icc 0 T_hi) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T_hi) (hΘ_cont.continuousOn.sub hθ_cont)
        (fun s hs ↦ (hderiv0 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hderiv0 s hs).deriv])
    have hmono : MonotoneOn (fun u ↦ polarAngleIntegral X γ u - θ u) (Icc 0 T_hi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T_hi) (hΘ_cont.continuousOn.sub hθ_cont)
        (fun s hs ↦ (hderiv0 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hderiv0 s hs).deriv])
    have h0_mem : (0 : ℝ) ∈ Icc 0 T_hi := ⟨le_rfl, (ht_star.1.trans ht_star.2).le⟩
    have hle1 : polarAngleIntegral X γ t - θ t ≤ 0 := by
      simpa [hΘ0, hθ0] using hanti h0_mem ht ht.1
    have hle2 : 0 ≤ polarAngleIntegral X γ t - θ t := by
      simpa [hΘ0, hθ0] using hmono h0_mem ht ht.1
    linarith
  exact ⟨hr_rat_pos, hr_rat_cont, hangVel_cont, hΘ_deriv, hΘ_cont, hΘ0,
    hγ_polar_all, hΘ_eq_θ⟩

private lemma polar_first_return_ray_crossing_imp_false {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {T_min t_star T_hi t_end t₁ : ℝ} {ρ θ : ℝ → ℝ}
    {R : Icc (-2 * Real.pi) 0 → ℝ} (hq : q ≠ (0, 0)) (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hγ_curve : IsPlanarIntegralCurveIn X U q γ)
    (hT_min_le : ∀ T > 0, Function.Periodic γ T → T_min ≤ T)
    (ht_star : t_star ∈ Ioo 0 T_hi) (hρ_pos : ∀ t ∈ Icc 0 T_hi, 0 < ρ t)
    (hθ_star : θ t_star = -2 * Real.pi)
    (hray_neg : ∀ c : ℝ, 0 < c → c ≤ max 1 (ρ t_star) →
      (c • q).1 * (X (c • q)).2 - (c • q).2 * (X (c • q)).1 < 0)
    (hpolar : ∀ t ∈ Icc 0 T_hi, γ t = ρ t • rotPlanarVec q (θ t))
    (hq2_pos : 0 < q.1 ^ 2 + q.2 ^ 2)
    (hr_rat_pos : ∀ t, 0 < polarAngleRadius γ q t)
    (hr_rat_cont : Continuous (polarAngleRadius γ q))
    (hΘ_deriv : ∀ t, HasDerivAt (polarAngleIntegral X γ) (polarAngVel X γ t) t)
    (hΘ_cont : Continuous (polarAngleIntegral X γ))
    (hγ_polar_all : ∀ t, γ t = polarAngleRadius γ q t •
      rotPlanarVec q (polarAngleIntegral X γ t))
    (hΘ_eq_θ : ∀ t ∈ Icc 0 T_hi, polarAngleIntegral X γ t = θ t)
    (hR_cont : Continuous R)
    (hR0 : R ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩ = 1)
    (hR2pi : R ⟨-2 * Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩ = ρ t_star)
    (hne : ρ t_star ≠ 1)
    (ht_end : t_end ∈ Ioo t_star T_min)
    (hg_end : (if ρ t_star < 1 then (1 : ℝ) else -1) *
      (R ⟨polarModTwoPi (polarAngleIntegral X γ t_end),
        polarModTwoPi_mem_Icc _⟩ - polarAngleRadius γ q t_end) < 0)
    (ht₁_ge : t_star ≤ t₁) (ht₁_le : t₁ ≤ t_end)
    (hg_before : ∀ s ∈ Ico t_star t₁,
      0 < (if ρ t_star < 1 then (1 : ℝ) else -1) *
        (R ⟨polarModTwoPi (polarAngleIntegral X γ s),
          polarModTwoPi_mem_Icc _⟩ - polarAngleRadius γ q s))
    (h_ext : ∀ u : ℝ, t₁ < u → u ≤ t_end →
      ¬ ∀ s ∈ Icc t_star u, 0 < (if ρ t_star < 1 then (1 : ℝ) else -1) *
        (R ⟨polarModTwoPi (polarAngleIntegral X γ s),
          polarModTwoPi_mem_Icc _⟩ - polarAngleRadius γ q s))
    (m : ℤ) (hΘ_m : polarAngleIntegral X γ t₁ = m * (2 * Real.pi)) : False := by
  have _ := hq; have _ := hΘ_eq_θ
  let σ : ℝ := if ρ t_star < 1 then 1 else -1
  let g : ℝ → ℝ := fun t ↦ σ * (R ⟨polarModTwoPi (polarAngleIntegral X γ t),
    polarModTwoPi_mem_Icc _⟩ - polarAngleRadius γ q t)
  have hσ_pos : 0 < σ * (1 - ρ t_star) := by
    dsimp [σ]; split_ifs with hlt
    · linarith
    · have hgt : 1 < ρ t_star := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      linarith
  have ht_star_Icc : t_star ∈ Icc 0 T_hi := ⟨ht_star.1.le, ht_star.2.le⟩
  have hγ_star : γ t_star = ρ t_star • q := by
    rw [hpolar t_star ht_star_Icc, hθ_star, rotPlanarVec_neg_two_pi]
  have hα_t₁ : polarModTwoPi (polarAngleIntegral X γ t₁) = 0 := by
    rw [hΘ_m]; exact polarModTwoPi_int_mul m
  have hγ_t₁_ray : γ t₁ = polarAngleRadius γ q t₁ • q := by
    rw [hγ_polar_all t₁, hΘ_m]
    have hrot_m : rotPlanarVec q ((m : ℝ) * (2 * Real.pi)) = q := by
      have hcos : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi m
      have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_int_mul_pi]
      ext <;> simp [rotPlanarVec, hcos, hsin]
    rw [hrot_m]
  have hr_ne_one : polarAngleRadius γ q t₁ ≠ 1 := fun h1 ↦ by
    have hγ1 : γ t₁ = q := by rw [hγ_t₁_ray, h1, one_smul]
    have hper1 : Function.Periodic γ t₁ := fun s ↦ by
      have hshift := hγ_curve.shift t₁; rw [hγ1] at hshift
      exact congrFun (hshift.eq_of_contDiffOn hU hX hγ_curve) s
    have ht₁_pos : 0 < t₁ := ht_star.1.trans_le ht₁_ge
    linarith [hT_min_le t₁ ht₁_pos hper1, ht_end.2]
  have hr_ne_star : polarAngleRadius γ q t₁ ≠ ρ t_star := fun h2 ↦ by
    have hγ2 : γ t₁ = γ t_star := by rw [hγ_t₁_ray, h2, hγ_star]
    have ht₁_gt_star : t_star < t₁ := lt_of_le_of_ne ht₁_ge fun h_eq ↦ by
      have hr_star : polarAngleRadius γ q t_star = ρ t_star := by
        dsimp [polarAngleRadius]; rw [hγ_star]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have hdiv : ((ρ t_star * q.1) ^ 2 + (ρ t_star * q.2) ^ 2) / (q.1 ^ 2 + q.2 ^ 2) =
            ρ t_star ^ 2 := by field_simp [hq2_pos.ne']
        rw [hdiv, Real.sqrt_sq (hρ_pos t_star ht_star_Icc).le]
      have hg_t₁ : 0 < g t₁ := by
        dsimp [g]; simp_rw [hα_t₁]; rw [hR0, ← h_eq, hr_star]; exact hσ_pos
      have hang_t₁ : polarAngVel X γ t₁ < 0 := by
        rw [← h_eq]; dsimp [polarAngVel]; rw [hγ_star]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have hnum := hray_neg (ρ t_star) (hρ_pos t_star ht_star_Icc) (le_max_right _ _)
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hnum
        exact div_neg_of_neg_of_pos hnum (by
          have : 0 < (ρ t_star) ^ 2 * (q.1 ^ 2 + q.2 ^ 2) :=
            mul_pos (sq_pos_of_pos (hρ_pos t_star ht_star_Icc)) hq2_pos
          nlinarith)
      have hR_lim0 :=
        (hR_cont.continuousAt (x := ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩)).tendsto
      rw [hR0] at hR_lim0
      have hslope := (hasDerivAt_iff_tendsto_slope.mp (hΘ_deriv t₁)).eventually
        (Iio_mem_nhds (by linarith [hang_t₁] :
          polarAngVel X γ t₁ < polarAngVel X γ t₁ / 2))
      have hΘ_dn := (hΘ_cont.continuousAt (x := t₁)).tendsto.eventually
        (Ioi_mem_nhds (by rw [hΘ_m]; push_cast; linarith [Real.pi_pos] :
          ((m - 1 : ℤ) : ℝ) * (2 * Real.pi) < polarAngleIntegral X γ t₁))
      have hα_right : Tendsto (fun u ↦ (⟨polarModTwoPi (polarAngleIntegral X γ u),
          polarModTwoPi_mem_Icc _⟩ : Icc (-2 * Real.pi) 0))
          (𝓝[Ioi t₁] t₁) (𝓝 ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩) := by
        rw [tendsto_subtype_rng]
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hslope
        rw [Metric.eventually_nhds_iff_ball] at hΘ_dn
        obtain ⟨δ_s, hδ_s, hgt_s⟩ := hslope
        obtain ⟨δ_d, hδ_d, hΘ_d⟩ := hΘ_dn
        have hev_eq : (fun u ↦ polarModTwoPi (polarAngleIntegral X γ u)) =ᶠ[𝓝[Ioi t₁] t₁]
            fun u ↦ polarAngleIntegral X γ u - (m : ℝ) * (2 * Real.pi) := by
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
          refine ⟨min δ_s δ_d, lt_min hδ_s hδ_d, fun u hu hu_gt ↦ ?_⟩
          have hsl := hgt_s u (ball_subset_ball (min_le_left _ _) hu) hu_gt.ne'
          rw [slope_def_field] at hsl
          have hpos_u : 0 < u - t₁ := sub_pos.mpr hu_gt
          have hmul : polarAngleIntegral X γ u - polarAngleIntegral X γ t₁ <
              polarAngVel X γ t₁ / 2 * (u - t₁) := (div_lt_iff₀ hpos_u).mp hsl
          have hneg_m : polarAngVel X γ t₁ / 2 * (u - t₁) < 0 :=
            mul_neg_of_neg_of_pos (by linarith) hpos_u
          have hΘ_lt : polarAngleIntegral X γ u < (m : ℝ) * (2 * Real.pi) := by linarith [hΘ_m]
          have hΘ_gt := hΘ_d u (ball_subset_ball (min_le_right _ _) hu)
          have hceil_eq : ⌈polarAngleIntegral X γ u / (2 * Real.pi)⌉ = m := by
            rw [Int.ceil_eq_iff]
            constructor
            · rw [lt_div_iff₀ Real.two_pi_pos]; push_cast at hΘ_gt; linarith
            · rw [div_le_iff₀ Real.two_pi_pos]; linarith
          dsimp [polarModTwoPi]; rw [hceil_eq]; ring
        have hlim0 : Tendsto (fun u ↦ polarAngleIntegral X γ u - (m : ℝ) * (2 * Real.pi))
            (𝓝[Ioi t₁] t₁) (𝓝 0) := by
          have h1 : Tendsto (polarAngleIntegral X γ) (𝓝[Ioi t₁] t₁)
              (𝓝 (polarAngleIntegral X γ t₁)) :=
            (hΘ_cont.continuousAt (x := t₁)).tendsto.mono_left nhdsWithin_le_nhds
          convert h1.sub tendsto_const_nhds using 1; rw [hΘ_m, sub_self]
        exact hlim0.congr' hev_eq.symm
      have hg_right : Tendsto g (𝓝[Ioi t₁] t₁) (𝓝 (σ * (1 - polarAngleRadius γ q t₁))) :=
        tendsto_const_nhds.mul ((hR_lim0.comp hα_right).sub
          (hr_rat_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
      have hpos_r : 0 < σ * (1 - polarAngleRadius γ q t₁) := by
        simpa [g, hα_t₁, hR0] using hg_t₁
      have hev_r := hg_right.eventually (Ioi_mem_nhds hpos_r)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev_r
      obtain ⟨δ_r, hδ_r, hgr⟩ := hev_r
      set u₀ := min t_end (t₁ + δ_r / 2)
      have hu₀_gt : t₁ < u₀ := lt_min (h_eq ▸ ht_end.1) (by linarith)
      refine h_ext u₀ hu₀_gt (min_le_left _ _) fun s hs ↦ ?_
      rcases lt_or_ge s t₁ with hlt_s | hge_s
      · exact hg_before s ⟨hs.1, hlt_s⟩
      · by_cases hst₁ : s = t₁
        · rwa [hst₁]
        · have hs_gt : t₁ < s := lt_of_le_of_ne hge_s (Ne.symm hst₁)
          exact hgr s (mem_ball.mpr (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
            have := hs.2.trans (min_le_right t_end (t₁ + δ_r / 2)); linarith)) hs_gt
    have hper2 : Function.Periodic γ (t₁ - t_star) := fun s ↦ by
      have hshift := hγ_curve.shift t₁
      have hshift2 := hγ_curve.shift t_star
      have heq_f : (fun u ↦ γ (u + t₁)) = (fun u ↦ γ (u + t_star)) := by
        rw [hγ2] at hshift; exact hshift.eq_of_contDiffOn hU hX hshift2
      have hval := congrFun heq_f (s - t_star)
      change γ (s - t_star + t₁) = γ (s - t_star + t_star) at hval
      rwa [sub_add_cancel, show s - t_star + t₁ = s + (t₁ - t_star) by ring] at hval
    linarith [hT_min_le (t₁ - t_star) (sub_pos.mpr ht₁_gt_star) hper2, ht_end.2, ht₁_le, ht_star.1]
  have ht₁_gt : t_star < t₁ := lt_of_le_of_ne ht₁_ge fun h_eq ↦ by
    have h1 : polarAngleRadius γ q t₁ • q = ρ t_star • q := by
      rw [← hγ_t₁_ray, ← h_eq, hγ_star]
    have hsq := congrArg (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) h1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hsq
    have hsq2 : polarAngleRadius γ q t₁ ^ 2 = ρ t_star ^ 2 := by nlinarith
    exact hr_ne_star (by nlinarith [hr_rat_pos t₁, hρ_pos t_star ht_star_Icc])
  have h1_and_star : 0 < σ * (1 - polarAngleRadius γ q t₁) ∧
      0 < σ * (ρ t_star - polarAngleRadius γ q t₁) := by
    have hle1 : 0 ≤ σ * (1 - polarAngleRadius γ q t₁) := by
      by_contra hlt1; push Not at hlt1
      have hlt2 : σ * (ρ t_star - polarAngleRadius γ q t₁) < 0 := by linarith [hσ_pos]
      have hR_lim0 :=
        (hR_cont.continuousAt (x := ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩)).tendsto
      rw [hR0] at hR_lim0
      have hR_lim2 :=
        (hR_cont.continuousAt
          (x := ⟨-2 * Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩)).tendsto
      rw [hR2pi] at hR_lim2
      rw [Metric.tendsto_nhds] at hR_lim0 hR_lim2
      set ε_g := min (-σ * (1 - polarAngleRadius γ q t₁))
        (-σ * (ρ t_star - polarAngleRadius γ q t₁)) / 4
      have hε_g : 0 < ε_g := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
      obtain ⟨δ₀, hδ₀, hB0⟩ := Metric.eventually_nhds_iff_ball.mp (hR_lim0 ε_g hε_g)
      obtain ⟨δ₂, hδ₂, hB2⟩ := Metric.eventually_nhds_iff_ball.mp (hR_lim2 ε_g hε_g)
      have hΘ_near := Metric.tendsto_nhds.mp (hΘ_cont.continuousAt (x := t₁)).tendsto
        (min (min δ₀ δ₂) Real.pi) (lt_min (lt_min hδ₀ hδ₂) Real.pi_pos)
      rw [Metric.eventually_nhds_iff_ball] at hΘ_near
      obtain ⟨δ_t, hδ_t, hBt⟩ := hΘ_near
      have hr_near := Metric.tendsto_nhds.mp (hr_rat_cont.continuousAt (x := t₁)).tendsto
        ε_g hε_g
      rw [Metric.eventually_nhds_iff_ball] at hr_near
      obtain ⟨δ_r, hδ_r, hBr⟩ := hr_near
      set s := max t_star (t₁ - min (min δ_t δ_r) (t₁ - t_star) / 2)
      have hs_lt : s < t₁ := max_lt ht₁_gt (by
        have : 0 < min (min δ_t δ_r) (t₁ - t_star) :=
          lt_min (lt_min hδ_t hδ_r) (sub_pos.mpr ht₁_gt)
        linarith)
      have hs_mem : s ∈ Ico t_star t₁ := ⟨le_max_left _ _, hs_lt⟩
      have hs_ball_t : s ∈ ball t₁ δ_t := mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have hle := le_max_right t_star (t₁ - min (min δ_t δ_r) (t₁ - t_star) / 2)
        have : min (min δ_t δ_r) (t₁ - t_star) ≤ δ_t :=
          (min_le_left _ _).trans (min_le_left _ _)
        have : 0 < min (min δ_t δ_r) (t₁ - t_star) :=
          lt_min (lt_min hδ_t hδ_r) (sub_pos.mpr ht₁_gt)
        linarith)
      have hs_ball_r : s ∈ ball t₁ δ_r := mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have hle := le_max_right t_star (t₁ - min (min δ_t δ_r) (t₁ - t_star) / 2)
        have : min (min δ_t δ_r) (t₁ - t_star) ≤ δ_r :=
          (min_le_left _ _).trans (min_le_right _ _)
        have : 0 < min (min δ_t δ_r) (t₁ - t_star) :=
          lt_min (lt_min hδ_t hδ_r) (sub_pos.mpr ht₁_gt)
        linarith)
      have hΘs_dist := hBt s hs_ball_t
      rw [Real.dist_eq, hΘ_m] at hΘs_dist
      have hα_case : polarModTwoPi (polarAngleIntegral X γ s) =
            polarAngleIntegral X γ s - (m : ℝ) * (2 * Real.pi) ∨
          polarModTwoPi (polarAngleIntegral X γ s) =
            polarAngleIntegral X γ s - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        by_cases hle_m : polarAngleIntegral X γ s ≤ (m : ℝ) * (2 * Real.pi)
        · left
          have hceil : ⌈polarAngleIntegral X γ s / (2 * Real.pi)⌉ = m := by
            rw [Int.ceil_eq_iff]
            constructor
            · rw [lt_div_iff₀ Real.two_pi_pos]
              have := abs_lt.mp hΘs_dist
              linarith [Real.pi_pos, (min_le_right (min δ₀ δ₂) Real.pi)]
            · rw [div_le_iff₀ Real.two_pi_pos]; exact hle_m
          dsimp [polarModTwoPi]; rw [hceil]; ring
        · right; push Not at hle_m
          have hceil : ⌈polarAngleIntegral X γ s / (2 * Real.pi)⌉ = m + 1 := by
            rw [Int.ceil_eq_iff]; push_cast
            constructor
            · rw [lt_div_iff₀ Real.two_pi_pos]; linarith
            · rw [div_le_iff₀ Real.two_pi_pos]
              have := abs_lt.mp hΘs_dist
              linarith [Real.pi_pos, (min_le_right (min δ₀ δ₂) Real.pi)]
          dsimp [polarModTwoPi]; rw [hceil]; push_cast; ring
      have hR_close : g s < 0 := by
        have hr_d := abs_lt.mp (by simpa [Real.dist_eq] using hBr s hs_ball_r)
        dsimp [g]
        rcases hα_case with hα0 | hα2
        · have hb0 := hB0 ⟨polarModTwoPi (polarAngleIntegral X γ s),
              polarModTwoPi_mem_Icc _⟩ (mem_ball.mpr (by
            rw [Subtype.dist_eq, Real.dist_eq, sub_zero]
            change |polarModTwoPi (polarAngleIntegral X γ s)| < δ₀
            rw [hα0]
            exact (abs_lt.mpr (abs_lt.mp hΘs_dist)).trans_le
              ((min_le_left _ _).trans (min_le_left _ _))))
          rw [Real.dist_eq] at hb0
          have hRb := abs_lt.mp hb0
          have hε_le : ε_g ≤ -σ * (1 - polarAngleRadius γ q t₁) / 4 :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          dsimp [σ] at hlt1 hε_le ⊢
          split_ifs at hlt1 hε_le ⊢ <;> linarith
        · have hb2 := hB2 ⟨polarModTwoPi (polarAngleIntegral X γ s),
              polarModTwoPi_mem_Icc _⟩ (mem_ball.mpr (by
            rw [Subtype.dist_eq, Real.dist_eq]
            change |polarModTwoPi (polarAngleIntegral X γ s) - -2 * Real.pi| < δ₂
            rw [hα2]
            have hdiff_eq : polarAngleIntegral X γ s - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) -
                -2 * Real.pi = polarAngleIntegral X γ s - (m : ℝ) * (2 * Real.pi) := by
              push_cast; ring
            rw [hdiff_eq]
            exact (abs_lt.mpr (abs_lt.mp hΘs_dist)).trans_le
              ((min_le_left _ _).trans (min_le_right _ _))))
          rw [Real.dist_eq] at hb2
          have hRb := abs_lt.mp hb2
          have hε_le : ε_g ≤ -σ * (ρ t_star - polarAngleRadius γ q t₁) / 4 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          dsimp [σ] at hlt2 hε_le ⊢
          split_ifs at hlt2 hε_le ⊢ <;> linarith
      exact (not_lt.mpr hR_close.le) (hg_before s hs_mem)
    have hgt1 : 0 < σ * (1 - polarAngleRadius γ q t₁) := by
      refine lt_of_le_of_ne hle1 fun h0 ↦ hr_ne_one ?_
      dsimp [σ] at h0; split_ifs at h0 <;> linarith
    refine ⟨hgt1, ?_⟩
    by_contra hle2; push Not at hle2
    have hlt2 : σ * (ρ t_star - polarAngleRadius γ q t₁) < 0 :=
      lt_of_le_of_ne hle2 fun h0 ↦ hr_ne_star <| by
        dsimp [σ] at h0; split_ifs at h0 <;> linarith
    have hr_in_ray : polarAngleRadius γ q t₁ ≤ max 1 (ρ t_star) := by
      dsimp [σ] at hgt1 hlt2; split_ifs at hgt1 hlt2
      · exact le_trans (by linarith) (le_max_left 1 (ρ t_star))
      · exact le_trans (by linarith) (le_max_right 1 (ρ t_star))
    have hang_t₁ : polarAngVel X γ t₁ < 0 := by
      dsimp [polarAngVel]; rw [hγ_t₁_ray]
      have hnum := hray_neg (polarAngleRadius γ q t₁) (hr_rat_pos t₁) hr_in_ray
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hnum ⊢
      exact div_neg_of_neg_of_pos hnum (by
        have : 0 < (polarAngleRadius γ q t₁) ^ 2 * (q.1 ^ 2 + q.2 ^ 2) :=
          mul_pos (sq_pos_of_pos (hr_rat_pos t₁)) hq2_pos
        nlinarith)
    have hR_lim2 :=
      (hR_cont.continuousAt (x := ⟨-2 * Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩)).tendsto
    rw [hR2pi] at hR_lim2
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hΘ_deriv t₁)).eventually
      (Iio_mem_nhds (by linarith [hang_t₁] :
        polarAngVel X γ t₁ < polarAngVel X γ t₁ / 2))
    have hΘ_up := (hΘ_cont.continuousAt (x := t₁)).tendsto.eventually
      (Iio_mem_nhds (by rw [hΘ_m]; push_cast; linarith [Real.pi_pos] :
        polarAngleIntegral X γ t₁ < ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)))
    have hα_left : Tendsto (fun s ↦ (⟨polarModTwoPi (polarAngleIntegral X γ s),
        polarModTwoPi_mem_Icc _⟩ : Icc (-2 * Real.pi) 0))
        (𝓝[Iio t₁] t₁) (𝓝 ⟨-2 * Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩) := by
      rw [tendsto_subtype_rng]
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hslope
      rw [Metric.eventually_nhds_iff_ball] at hΘ_up
      obtain ⟨δ_s, hδ_s, hgt_s⟩ := hslope
      obtain ⟨δ_u, hδ_u, hΘ_u⟩ := hΘ_up
      have hev_eq : (fun s ↦ polarModTwoPi (polarAngleIntegral X γ s)) =ᶠ[𝓝[Iio t₁] t₁]
          fun s ↦ polarAngleIntegral X γ s - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
        refine ⟨min δ_s δ_u, lt_min hδ_s hδ_u, fun s hs hs_lt ↦ ?_⟩
        have hsl := hgt_s s (ball_subset_ball (min_le_left _ _) hs) hs_lt.ne
        rw [slope_def_field] at hsl
        have hneg : s - t₁ < 0 := sub_neg.mpr hs_lt
        have hmul : polarAngVel X γ t₁ / 2 * (s - t₁) <
            polarAngleIntegral X γ s - polarAngleIntegral X γ t₁ := (div_lt_iff_of_neg hneg).mp hsl
        have hpos_m : 0 < polarAngVel X γ t₁ / 2 * (s - t₁) :=
          mul_pos_of_neg_of_neg (by linarith) hneg
        have hΘ_gt : (m : ℝ) * (2 * Real.pi) < polarAngleIntegral X γ s := by linarith [hΘ_m]
        have hΘ_lt := hΘ_u s (ball_subset_ball (min_le_right _ _) hs)
        have hceil_eq : ⌈polarAngleIntegral X γ s / (2 * Real.pi)⌉ = m + 1 := by
          rw [Int.ceil_eq_iff]; push_cast
          constructor
          · rw [lt_div_iff₀ Real.two_pi_pos]; linarith
          · rw [div_le_iff₀ Real.two_pi_pos]; push_cast at hΘ_lt; linarith
        dsimp [polarModTwoPi]; rw [hceil_eq]; push_cast; ring
      have hlim0 : Tendsto (fun s ↦ polarAngleIntegral X γ s -
          ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) (𝓝[Iio t₁] t₁) (𝓝 (-2 * Real.pi)) := by
        have h1 : Tendsto (polarAngleIntegral X γ) (𝓝[Iio t₁] t₁)
            (𝓝 (polarAngleIntegral X γ t₁)) :=
          (hΘ_cont.continuousAt (x := t₁)).tendsto.mono_left nhdsWithin_le_nhds
        convert h1.sub tendsto_const_nhds using 2
        rw [hΘ_m]; push_cast; ring
      exact hlim0.congr' hev_eq.symm
    have hg_left : Tendsto g (𝓝[Iio t₁] t₁) (𝓝 (σ * (ρ t_star - polarAngleRadius γ q t₁))) :=
      tendsto_const_nhds.mul ((hR_lim2.comp hα_left).sub
        (hr_rat_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have hev_l := hg_left.eventually (Iio_mem_nhds hlt2)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev_l
    obtain ⟨δ_l, hδ_l, hgl⟩ := hev_l
    set s₀ := max t_star (t₁ - min δ_l (t₁ - t_star) / 2)
    have hs₀_lt : s₀ < t₁ := max_lt ht₁_gt (by
      have : 0 < min δ_l (t₁ - t_star) := lt_min hδ_l (sub_pos.mpr ht₁_gt)
      linarith)
    have hs₀_ball : s₀ ∈ ball t₁ δ_l := mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt)]
      have hle := le_max_right t_star (t₁ - min δ_l (t₁ - t_star) / 2)
      have : 0 < min δ_l (t₁ - t_star) := lt_min hδ_l (sub_pos.mpr ht₁_gt)
      linarith [min_le_left δ_l (t₁ - t_star)])
    exact (not_lt.mpr (hgl s₀ hs₀_ball hs₀_lt).le) (hg_before s₀ ⟨le_max_left _ _, hs₀_lt⟩)
  have hR_lim0 :=
    (hR_cont.continuousAt (x := ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩)).tendsto
  rw [hR0] at hR_lim0
  have hR_lim2 :=
    (hR_cont.continuousAt (x := ⟨-2 * Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩)).tendsto
  rw [hR2pi] at hR_lim2
  rw [Metric.tendsto_nhds] at hR_lim0 hR_lim2
  set ε_g := min (σ * (1 - polarAngleRadius γ q t₁))
    (σ * (ρ t_star - polarAngleRadius γ q t₁)) / 4
  have hε_g : 0 < ε_g := div_pos (lt_min h1_and_star.1 h1_and_star.2) (by norm_num)
  obtain ⟨δ₀, hδ₀, hB0⟩ := Metric.eventually_nhds_iff_ball.mp (hR_lim0 ε_g hε_g)
  obtain ⟨δ₂, hδ₂, hB2⟩ := Metric.eventually_nhds_iff_ball.mp (hR_lim2 ε_g hε_g)
  have hΘ_near := Metric.tendsto_nhds.mp (hΘ_cont.continuousAt (x := t₁)).tendsto
    (min (min δ₀ δ₂) Real.pi) (lt_min (lt_min hδ₀ hδ₂) Real.pi_pos)
  rw [Metric.eventually_nhds_iff_ball] at hΘ_near
  obtain ⟨δ_t, hδ_t, hBt⟩ := hΘ_near
  have hr_near := Metric.tendsto_nhds.mp (hr_rat_cont.continuousAt (x := t₁)).tendsto ε_g hε_g
  rw [Metric.eventually_nhds_iff_ball] at hr_near
  obtain ⟨δ_r, hδ_r, hBr⟩ := hr_near
  set δ_all := min δ_t δ_r
  have hδ_all : 0 < δ_all := lt_min hδ_t hδ_r
  have hg_nhd : ∀ u ∈ ball t₁ δ_all, 0 < g u := fun u hu ↦ by
    have hΘu_dist := hBt u (ball_subset_ball (min_le_left _ _) hu)
    rw [Real.dist_eq, hΘ_m] at hΘu_dist
    have hr_d :=
      abs_lt.mp (by simpa [Real.dist_eq] using hBr u (ball_subset_ball (min_le_right _ _) hu))
    have hα_case : polarModTwoPi (polarAngleIntegral X γ u) =
          polarAngleIntegral X γ u - (m : ℝ) * (2 * Real.pi) ∨
        polarModTwoPi (polarAngleIntegral X γ u) =
          polarAngleIntegral X γ u - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      by_cases hle_m : polarAngleIntegral X γ u ≤ (m : ℝ) * (2 * Real.pi)
      · left
        have hceil : ⌈polarAngleIntegral X γ u / (2 * Real.pi)⌉ = m := by
          rw [Int.ceil_eq_iff]
          constructor
          · rw [lt_div_iff₀ Real.two_pi_pos]
            have := abs_lt.mp hΘu_dist
            linarith [Real.pi_pos, (min_le_right (min δ₀ δ₂) Real.pi)]
          · rw [div_le_iff₀ Real.two_pi_pos]; exact hle_m
        dsimp [polarModTwoPi]; rw [hceil]; ring
      · right; push Not at hle_m
        have hceil : ⌈polarAngleIntegral X γ u / (2 * Real.pi)⌉ = m + 1 := by
          rw [Int.ceil_eq_iff]; push_cast
          constructor
          · rw [lt_div_iff₀ Real.two_pi_pos]; linarith
          · rw [div_le_iff₀ Real.two_pi_pos]
            have := abs_lt.mp hΘu_dist
            linarith [Real.pi_pos, (min_le_right (min δ₀ δ₂) Real.pi)]
        dsimp [polarModTwoPi]; rw [hceil]; push_cast; ring
    dsimp [g]
    rcases hα_case with hα0 | hα2
    · have hb0 := hB0 ⟨polarModTwoPi (polarAngleIntegral X γ u),
          polarModTwoPi_mem_Icc _⟩ (mem_ball.mpr (by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero]
        change |polarModTwoPi (polarAngleIntegral X γ u)| < δ₀
        rw [hα0]
        exact (abs_lt.mpr (abs_lt.mp hΘu_dist)).trans_le
          ((min_le_left _ _).trans (min_le_left _ _))))
      rw [Real.dist_eq] at hb0
      have hRb := abs_lt.mp hb0
      have hε_le : ε_g ≤ σ * (1 - polarAngleRadius γ q t₁) / 4 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      dsimp [σ] at hε_le ⊢; split_ifs at hε_le ⊢ <;> linarith
    · have hb2 := hB2 ⟨polarModTwoPi (polarAngleIntegral X γ u),
          polarModTwoPi_mem_Icc _⟩ (mem_ball.mpr (by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |polarModTwoPi (polarAngleIntegral X γ u) - -2 * Real.pi| < δ₂
        rw [hα2]
        have hdiff_eq : polarAngleIntegral X γ u - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) -
            -2 * Real.pi = polarAngleIntegral X γ u - (m : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [hdiff_eq]
        exact (abs_lt.mpr (abs_lt.mp hΘu_dist)).trans_le
          ((min_le_left _ _).trans (min_le_right _ _))))
      rw [Real.dist_eq] at hb2
      have hRb := abs_lt.mp hb2
      have hε_le : ε_g ≤ σ * (ρ t_star - polarAngleRadius γ q t₁) / 4 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      dsimp [σ] at hε_le ⊢; split_ifs at hε_le ⊢ <;> linarith
  have ht₁_lt_end : t₁ < t_end := lt_of_le_of_ne ht₁_le fun h_eq ↦
    (not_lt.mpr hg_end.le) (hg_nhd t₁ (mem_ball_self hδ_all) |> fun h ↦ h_eq ▸ h)
  set u₁ := min t_end (t₁ + δ_all / 2)
  have hu₁_gt : t₁ < u₁ := lt_min ht₁_lt_end (by linarith)
  refine h_ext u₁ hu₁_gt (min_le_left _ _) fun s hs ↦ ?_
  rcases lt_or_ge s t₁ with hlt_s | hge_s
  · exact hg_before s ⟨hs.1, hlt_s⟩
  · exact hg_nhd s (mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_s)]
      have := hs.2.trans (min_le_right t_end (t₁ + δ_all / 2)); linarith))

private lemma polar_first_return_self_intersection_imp_false {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {T_min t_star T_hi : ℝ} {ρ θ : ℝ → ℝ}
    (hq : q ≠ (0, 0)) (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hγ_curve : IsPlanarIntegralCurveIn X U q γ)
    (hγ_ne0 : ∀ t : ℝ, γ t ≠ (0, 0))
    (hT_min_per : Function.Periodic γ T_min)
    (hT_min_le : ∀ T > 0, Function.Periodic γ T → T_min ≤ T)
    (ht_star : t_star ∈ Ioo 0 T_hi) (ht_le_Tmin : t_star ≤ T_min)
    (hρ_cont : ContinuousOn ρ (Icc 0 T_hi))
    (hρ_deriv : ∀ t ∈ Icc 0 T_hi, HasDerivAt ρ (deriv ρ t) t) (hρ0 : ρ 0 = 1)
    (hρ_pos : ∀ t ∈ Icc 0 T_hi, 0 < ρ t)
    (hθ_cont : ContinuousOn θ (Icc 0 T_hi))
    (hθ_deriv : ∀ t ∈ Icc 0 T_hi, HasDerivAt θ (deriv θ t) t)
    (hθ0 : θ 0 = 0) (hθ_neg : ∀ t ∈ Icc 0 T_hi, deriv θ t < 0)
    (hθ_star : θ t_star = -2 * Real.pi)
    (hray_neg : ∀ c : ℝ, 0 < c → c ≤ max 1 (ρ t_star) →
      (c • q).1 * (X (c • q)).2 - (c • q).2 * (X (c • q)).1 < 0)
    (hpolar : ∀ t ∈ Icc 0 T_hi, γ t = ρ t • rotPlanarVec q (θ t))
    (hθ_anti : StrictAntiOn θ (Icc 0 T_hi))
    (hne : ρ t_star ≠ 1) : False := by
  have ht_star_Icc : t_star ∈ Icc 0 T_hi := ⟨ht_star.1.le, ht_star.2.le⟩
  have hγ_star : γ t_star = ρ t_star • q := by
    rw [hpolar t_star ht_star_Icc, hθ_star, rotPlanarVec_neg_two_pi]
  have hq2_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : q.1 ^ 2 + q.2 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hq (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
  obtain ⟨hr_rat_pos, hr_rat_cont, _, hΘ_deriv, hΘ_cont, hΘ0, hγ_polar_all, hΘ_eq_θ⟩ :=
    polar_angle_eq_integral hq hX hγ_curve hγ_ne0 ht_star
      hρ_cont hρ_deriv hρ_pos hθ_cont hθ_deriv hθ0 hpolar
  have hτ_exists : ∀ α ∈ Icc (-2 * Real.pi) 0, ∃! t ∈ Icc 0 t_star, θ t = α := by
    intro α hα
    obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc' ht_star.1.le
      (hθ_cont.mono (Icc_subset_Icc_right ht_star.2.le)) (by rwa [hθ0, hθ_star])
    refine ⟨t, ⟨ht, hθt⟩, fun s ⟨hs, hθs⟩ ↦ ?_⟩
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact absurd (hθt.trans hθs.symm)
        (hθ_anti ⟨hs.1, hs.2.trans ht_star.2.le⟩ ⟨ht.1, ht.2.trans ht_star.2.le⟩ hst).ne
    · rfl
    · exact absurd (hθs.trans hθt.symm)
        (hθ_anti ⟨ht.1, ht.2.trans ht_star.2.le⟩ ⟨hs.1, hs.2.trans ht_star.2.le⟩ hts).ne
  choose τ hτ_mem hτ_eq using fun α (hα : α ∈ Icc (-2 * Real.pi) 0) ↦ (hτ_exists α hα).exists
  have hτ_uniq : ∀ α (hα : α ∈ Icc (-2 * Real.pi) 0) t (ht : t ∈ Icc 0 t_star),
      θ t = α → t = τ α hα :=
    fun α hα t ht hθt ↦ (hτ_exists α hα).unique ⟨ht, hθt⟩ ⟨hτ_mem α hα, hτ_eq α hα⟩
  have hτ0 : τ 0 ⟨by linarith [Real.pi_pos], le_rfl⟩ = 0 :=
    (hτ_uniq 0 _ 0 ⟨le_rfl, ht_star.1.le⟩ hθ0).symm
  have hτ2pi : τ (-2 * Real.pi) ⟨le_rfl, by linarith [Real.pi_pos]⟩ = t_star :=
    (hτ_uniq (-2 * Real.pi) _ t_star ⟨ht_star.1.le, le_rfl⟩ hθ_star).symm
  have hτ_cont : Continuous (fun a : Icc (-2 * Real.pi) 0 ↦ τ a.val a.property) := by
    let f_bij : Icc 0 t_star → Icc (-2 * Real.pi) 0 := fun s ↦
      ⟨θ s.val, ⟨by
          rcases eq_or_lt_of_le s.property.2 with heq | hlt
          · exact le_of_eq (hθ_star.symm.trans (congrArg θ heq.symm))
          · calc -2 * Real.pi = θ t_star := hθ_star.symm
              _ ≤ θ s.val :=
                (hθ_anti ⟨s.property.1, s.property.2.trans ht_star.2.le⟩ ht_star_Icc hlt).le,
        by
          rcases eq_or_lt_of_le s.property.1 with heq | hlt
          · exact le_of_eq ((congrArg θ heq.symm).trans hθ0)
          · calc θ s.val ≤ θ 0 := (hθ_anti ⟨le_rfl, (ht_star.1.trans ht_star.2).le⟩
                ⟨s.property.1, s.property.2.trans ht_star.2.le⟩ hlt).le
              _ = 0 := hθ0⟩⟩
    have hf_cont : Continuous f_bij :=
      continuous_induced_rng.mpr
        (hθ_cont.comp_continuous continuous_subtypeVal fun s ↦
          ⟨s.property.1, s.property.2.trans ht_star.2.le⟩)
    have hf_inj : Function.Injective f_bij := fun s₁ s₂ h ↦ Subtype.ext <| by
      have hval : θ s₁.val = θ s₂.val := congrArg Subtype.val h
      rcases lt_trichotomy s₁.val s₂.val with h12 | h12 | h21
      · exact False.elim ((hθ_anti ⟨s₁.property.1, s₁.property.2.trans ht_star.2.le⟩
          ⟨s₂.property.1, s₂.property.2.trans ht_star.2.le⟩ h12).ne hval.symm)
      · exact h12
      · exact False.elim ((hθ_anti ⟨s₂.property.1, s₂.property.2.trans ht_star.2.le⟩
          ⟨s₁.property.1, s₁.property.2.trans ht_star.2.le⟩ h21).ne hval)
    have hf_surj : Function.Surjective f_bij := fun a ↦
      ⟨⟨τ a.val a.property, hτ_mem a.val a.property⟩, Subtype.ext (hτ_eq a.val a.property)⟩
    let e_homeo : Icc 0 t_star ≃ₜ Icc (-2 * Real.pi) 0 :=
      hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_bij ⟨hf_inj, hf_surj⟩)
    have hsymm_eq :
        (fun a : Icc (-2 * Real.pi) 0 ↦ τ a.val a.property) = fun a ↦ (e_homeo.symm a).val := by
      ext a
      have happ : θ (e_homeo.symm a).val = a.val :=
        congrArg Subtype.val (e_homeo.apply_symm_apply a)
      exact (hτ_uniq a.val a.property (e_homeo.symm a).val (e_homeo.symm a).property happ).symm
    rw [hsymm_eq]
    exact continuous_subtypeVal.comp e_homeo.symm.continuous
  let R : Icc (-2 * Real.pi) 0 → ℝ := fun a ↦ ρ (τ a.val a.property)
  have hR_cont : Continuous R :=
    (hρ_cont.comp_continuous hτ_cont fun a ↦
      ⟨(hτ_mem a.val a.property).1, (hτ_mem a.val a.property).2.trans ht_star.2.le⟩)
  have hR0 : R ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩ = 1 := by dsimp [R]; rw [hτ0, hρ0]
  have hR2pi : R ⟨-2 * Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩ = ρ t_star := by
    dsimp [R]; rw [hτ2pi]
  have ht_lt_Tmin : t_star < T_min := lt_of_le_of_ne ht_le_Tmin fun h_eq ↦ by
    have hγT : γ T_min = q := by rw [← hγ_curve.1]; simpa using hT_min_per 0
    rw [← h_eq, hγ_star] at hγT
    have h1 := congrArg (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) hγT
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
    have hsq : ρ t_star ^ 2 = 1 := by nlinarith
    have hpos_star := hρ_pos t_star ht_star_Icc
    exact hne (by nlinarith)
  let σ : ℝ := if ρ t_star < 1 then 1 else -1
  have hσ_pos : 0 < σ * (1 - ρ t_star) := by
    dsimp [σ]; split_ifs with hlt
    · linarith
    · have hgt : 1 < ρ t_star := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      linarith
  let g : ℝ → ℝ := fun t ↦ σ * (R ⟨polarModTwoPi (polarAngleIntegral X γ t),
    polarModTwoPi_mem_Icc _⟩ - polarAngleRadius γ q t)
  have hg_star : 0 < g t_star := by
    have hΘ_star : polarAngleIntegral X γ t_star = (-1 : ℤ) * (2 * Real.pi) := by
      rw [(hΘ_eq_θ t_star ht_star_Icc).trans hθ_star]; push_cast; ring
    have hα_star : polarModTwoPi (polarAngleIntegral X γ t_star) = 0 := by
      rw [hΘ_star]; exact polarModTwoPi_int_mul (-1)
    have hr_star : polarAngleRadius γ q t_star = ρ t_star := by
      have h1 := congrArg (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) hγ_star
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
      dsimp [polarAngleRadius]
      have hdiv : ((γ t_star).1 ^ 2 + (γ t_star).2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) =
          (ρ t_star) ^ 2 := by
        rw [h1]; field_simp [hq2_pos.ne']
      rw [hdiv, Real.sqrt_sq (hρ_pos t_star ht_star_Icc).le]
    dsimp [g]; simp_rw [hα_star]; rw [hR0, hr_star]; exact hσ_pos
  have hΘ_Tmin : ∃ k : ℤ, polarAngleIntegral X γ T_min = k * (2 * Real.pi) := by
    have hγT : γ T_min = q := by rw [← hγ_curve.1]; simpa using hT_min_per 0
    rw [hγ_polar_all T_min] at hγT
    have hrot_eq : rotPlanarVec q (polarAngleIntegral X γ T_min) =
        (polarAngleRadius γ q T_min)⁻¹ • q := by
      rw [← inv_smul_smul₀ (hr_rat_pos T_min).ne'
        (rotPlanarVec q (polarAngleIntegral X γ T_min)), hγT]
    obtain ⟨_, k, hk⟩ := (rotPlanarVec_eq_smul_iff hq (inv_pos.mpr (hr_rat_pos T_min))).mp hrot_eq
    exact ⟨k, hk⟩
  obtain ⟨k_min, hk_min⟩ := hΘ_Tmin
  have hang_Tmin : polarAngVel X γ T_min < 0 := by
    have hper_ang : polarAngVel X γ T_min = polarAngVel X γ 0 := by
      dsimp [polarAngVel]; have hγT : γ T_min = γ 0 := by simpa using hT_min_per 0
      rw [hγT]
    rw [hper_ang]
    have h0_mem : (0 : ℝ) ∈ Icc 0 T_hi := ⟨le_rfl, (ht_star.1.trans ht_star.2).le⟩
    have h0_eq : polarAngVel X γ 0 = deriv θ 0 := by
      have hw1 := (hΘ_deriv 0).hasDerivWithinAt (s := Icc 0 T_hi)
      have hw2 := (hθ_deriv 0 h0_mem).hasDerivWithinAt (s := Icc 0 T_hi)
      have heq_w : Set.EqOn (polarAngleIntegral X γ) θ (Icc 0 T_hi) := fun s hs ↦ hΘ_eq_θ s hs
      have hud : UniqueDiffWithinAt ℝ (Icc 0 T_hi) 0 :=
        uniqueDiffOn_Icc (ht_star.1.trans ht_star.2) 0 h0_mem
      exact hud.eq_deriv _ (hw1.congr heq_w.symm (hΘ_eq_θ 0 h0_mem).symm) hw2
    rw [h0_eq]; exact hθ_neg 0 h0_mem
  have hr_Tmin : polarAngleRadius γ q T_min = 1 := by
    have hγT : γ T_min = q := by rw [← hγ_curve.1]; simpa using hT_min_per 0
    dsimp [polarAngleRadius]; rw [hγT, div_self hq2_pos.ne', Real.sqrt_one]
  have hexists_tend : ∃ t_end ∈ Ioo t_star T_min, g t_end < 0 := by
    have hR_lim :=
      (hR_cont.continuousAt (x := ⟨-2 * Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩)).tendsto
    rw [hR2pi] at hR_lim
    have hcont_end : ∀ᶠ u in 𝓝[Ioo t_star T_min] T_min,
        polarAngleIntegral X γ u ∈
            Ioo ((k_min : ℝ) * (2 * Real.pi)) (((k_min + 1 : ℤ) : ℝ) * (2 * Real.pi)) ∧
          g u < 0 := by
      have hslope := (hasDerivAt_iff_tendsto_slope.mp (hΘ_deriv T_min)).eventually
        (Iio_mem_nhds (by linarith [hang_Tmin] :
          polarAngVel X γ T_min < polarAngVel X γ T_min / 2))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hslope
      obtain ⟨δ_s, hδ_s, hgt_s⟩ := hslope
      have hΘ_up := (hΘ_cont.continuousAt (x := T_min)).tendsto.eventually
        (Iio_mem_nhds (by rw [hk_min]; push_cast; linarith [Real.pi_pos] :
          polarAngleIntegral X γ T_min < ((k_min + 1 : ℤ) : ℝ) * (2 * Real.pi)))
      rw [Metric.eventually_nhds_iff_ball] at hΘ_up
      have hα_tend : Tendsto (fun u ↦ (⟨polarModTwoPi (polarAngleIntegral X γ u),
          polarModTwoPi_mem_Icc _⟩ : Icc (-2 * Real.pi) 0))
          (𝓝[Ioo t_star T_min] T_min)
          (𝓝 ⟨-2 * Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩) := by
        rw [tendsto_subtype_rng]
        have hev_eq : (fun u ↦ polarModTwoPi (polarAngleIntegral X γ u))
            =ᶠ[𝓝[Ioo t_star T_min] T_min]
            fun u ↦ polarAngleIntegral X γ u - ((k_min + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
          obtain ⟨δ_u, hδ_u, hΘ_u⟩ := hΘ_up
          refine ⟨min δ_s δ_u, lt_min hδ_s hδ_u, fun u hu hu_mem ↦ ?_⟩
          have hlt_T : u < T_min := hu_mem.2
          have hsl := hgt_s u (ball_subset_ball (min_le_left _ _) hu) hlt_T.ne
          have hΘ_gt : (k_min : ℝ) * (2 * Real.pi) < polarAngleIntegral X γ u := by
            rw [slope_def_field] at hsl
            have hneg : u - T_min < 0 := sub_neg.mpr hlt_T
            have hmul : polarAngVel X γ T_min / 2 * (u - T_min) <
                polarAngleIntegral X γ u - polarAngleIntegral X γ T_min :=
              (div_lt_iff_of_neg hneg).mp hsl
            have hpos_m : 0 < polarAngVel X γ T_min / 2 * (u - T_min) :=
              mul_pos_of_neg_of_neg (by linarith) hneg
            linarith [hk_min]
          have hΘ_lt := hΘ_u u (ball_subset_ball (min_le_right _ _) hu)
          have hceil_eq : ⌈polarAngleIntegral X γ u / (2 * Real.pi)⌉ = k_min + 1 := by
            rw [Int.ceil_eq_iff]; push_cast
            constructor
            · rw [lt_div_iff₀ Real.two_pi_pos]; linarith
            · rw [div_le_iff₀ Real.two_pi_pos]; push_cast at hΘ_lt; linarith
          dsimp [polarModTwoPi]; rw [hceil_eq]; push_cast; ring
        have hlim0 : Tendsto (fun u ↦ polarAngleIntegral X γ u -
            ((k_min + 1 : ℤ) : ℝ) * (2 * Real.pi))
            (𝓝[Ioo t_star T_min] T_min) (𝓝 (-2 * Real.pi)) := by
          have h1 : Tendsto (polarAngleIntegral X γ) (𝓝[Ioo t_star T_min] T_min)
              (𝓝 (polarAngleIntegral X γ T_min)) :=
            (hΘ_cont.continuousAt (x := T_min)).tendsto.mono_left nhdsWithin_le_nhds
          convert h1.sub tendsto_const_nhds using 2
          rw [hk_min]; push_cast; ring
        exact hlim0.congr' hev_eq.symm
      have hg_tend : Tendsto g (𝓝[Ioo t_star T_min] T_min) (𝓝 (σ * (ρ t_star - 1))) :=
        tendsto_const_nhds.mul ((hR_lim.comp hα_tend).sub
          (hr_Tmin ▸ (hr_rat_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)))
      have hlt_0 :=
        hg_tend.eventually (Iio_mem_nhds (by linarith [hσ_pos] : σ * (ρ t_star - 1) < 0))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hlt_0 ⊢
      obtain ⟨δ_1, hδ_1, h1⟩ := hΘ_up
      obtain ⟨δ_2, hδ_2, h2⟩ := hlt_0
      refine ⟨min δ_s (min δ_1 δ_2), lt_min hδ_s (lt_min hδ_1 hδ_2), fun u hu hu_mem ↦ ?_⟩
      have hlt_T : u < T_min := hu_mem.2
      have hsl := hgt_s u (ball_subset_ball (min_le_left _ _) hu) hlt_T.ne
      rw [slope_def_field] at hsl
      have hneg : u - T_min < 0 := sub_neg.mpr hlt_T
      have hmul : polarAngVel X γ T_min / 2 * (u - T_min) <
          polarAngleIntegral X γ u - polarAngleIntegral X γ T_min := (div_lt_iff_of_neg hneg).mp hsl
      have hpos_m : 0 < polarAngVel X γ T_min / 2 * (u - T_min) :=
        mul_pos_of_neg_of_neg (by linarith) hneg
      exact ⟨⟨by linarith [hk_min],
          h1 u (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu)⟩,
        h2 u (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu) hu_mem⟩
    have hne_bot : (𝓝[Ioo t_star T_min] T_min).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo ht_lt_Tmin.ne ▸ right_mem_Icc.mpr ht_lt_Tmin.le)
    obtain ⟨t_end, ⟨ht_end_mem, hg_end⟩, ht_end_ioo⟩ := (hcont_end.and self_mem_nhdsWithin).exists
    exact ⟨t_end, ht_end_ioo, hg_end⟩
  obtain ⟨t_end, ht_end, hg_end⟩ := hexists_tend
  let S_pos : Set ℝ := {t ∈ Icc t_star t_end | ∀ s ∈ Icc t_star t, 0 < g s}
  have hS_ne : S_pos.Nonempty := ⟨t_star, ⟨le_rfl, ht_end.1.le⟩, fun s hs ↦ by
    have hseq : s = t_star := le_antisymm hs.2 hs.1
    rwa [hseq]⟩
  have hS_bdd : BddAbove S_pos := ⟨t_end, fun _ h ↦ h.1.2⟩
  set t₁ : ℝ := sSup S_pos
  have ht₁_ge : t_star ≤ t₁ := le_csSup hS_bdd ⟨⟨le_rfl, ht_end.1.le⟩, fun s hs ↦ by
    have hseq : s = t_star := le_antisymm hs.2 hs.1
    rwa [hseq]⟩
  have ht₁_le : t₁ ≤ t_end := csSup_le hS_ne fun _ h ↦ h.1.2
  have hg_before : ∀ s ∈ Ico t_star t₁, 0 < g s := fun s hs ↦ by
    obtain ⟨u, huS, hsu⟩ := exists_lt_of_lt_csSup hS_ne hs.2
    exact huS.2 s ⟨hs.1, hsu.le⟩
  have h_ext : ∀ u : ℝ, t₁ < u → u ≤ t_end → ¬ ∀ s ∈ Icc t_star u, 0 < g s :=
    fun u hu_gt hu_le hall ↦
      (not_lt.mpr (le_csSup hS_bdd ⟨⟨ht₁_ge.trans hu_gt.le, hu_le⟩, hall⟩)) hu_gt
  have hΘ_t₁_not_mult : ∀ m : ℤ, polarAngleIntegral X γ t₁ ≠ m * (2 * Real.pi) :=
    fun m hΘ_m ↦ polar_first_return_ray_crossing_imp_false hq hU hX hγ_curve hT_min_le ht_star
      hρ_pos hθ_star hray_neg hpolar hq2_pos hr_rat_pos hr_rat_cont hΘ_deriv hΘ_cont
      hγ_polar_all hΘ_eq_θ hR_cont hR0 hR2pi hne ht_end hg_end ht₁_ge ht₁_le hg_before h_ext m hΘ_m
  have hα_t₁_Ioo : polarModTwoPi (polarAngleIntegral X γ t₁) ∈ Ioo (-2 * Real.pi) 0 := by
    refine ⟨lt_of_le_of_ne (polarModTwoPi_mem_Icc _).1 fun h_eq ↦ ?_,
      lt_of_le_of_ne (polarModTwoPi_mem_Icc _).2 fun h_eq ↦ ?_⟩
    · apply hΘ_t₁_not_mult (⌈polarAngleIntegral X γ t₁ / (2 * Real.pi)⌉ - 1)
      dsimp [polarModTwoPi] at h_eq; push_cast; linarith
    · apply hΘ_t₁_not_mult ⌈polarAngleIntegral X γ t₁ / (2 * Real.pi)⌉
      dsimp [polarModTwoPi] at h_eq; linarith
  have hg_cont_t₁ : ContinuousAt g t₁ := by
    have hceil_const : ∀ᶠ u in 𝓝 t₁,
        ⌈polarAngleIntegral X γ u / (2 * Real.pi)⌉ =
          ⌈polarAngleIntegral X γ t₁ / (2 * Real.pi)⌉ := by
      have hΘ_c := (hΘ_cont.continuousAt (x := t₁)).tendsto.eventually
        (isOpen_Ioo.mem_nhds (show polarAngleIntegral X γ t₁ ∈ Ioo
          (((⌈polarAngleIntegral X γ t₁ / (2 * Real.pi)⌉ - 1 : ℤ) : ℝ) * (2 * Real.pi))
          ((⌈polarAngleIntegral X γ t₁ / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi)) by
            have h1 := hα_t₁_Ioo.1; have h2 := hα_t₁_Ioo.2
            dsimp [polarModTwoPi] at h1 h2; push_cast; constructor <;> linarith))
      filter_upwards [hΘ_c] with u hu
      rw [Int.ceil_eq_iff]
      constructor
      · rw [lt_div_iff₀ Real.two_pi_pos]; push_cast at hu; exact hu.1
      · rw [div_le_iff₀ Real.two_pi_pos]; exact hu.2.le
    have hα_cont : ContinuousAt (fun u ↦ (⟨polarModTwoPi (polarAngleIntegral X γ u),
        polarModTwoPi_mem_Icc _⟩ : Icc (-2 * Real.pi) 0)) t₁ :=
      (((hΘ_cont.continuousAt).sub continuousAt_const).congr (by
        filter_upwards [hceil_const] with u hu
        dsimp [polarModTwoPi]; rw [hu])).codRestrict _
    exact continuousAt_const.mul
      ((hR_cont.continuousAt.comp hα_cont).sub hr_rat_cont.continuousAt)
  have hgt₁_le : g t₁ ≤ 0 := by
    by_contra hgt; push Not at hgt
    obtain ⟨δ_g, hδ_g, hgg⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hg_cont_t₁.eventually (Ioi_mem_nhds hgt))
    have ht₁_lt_end : t₁ < t_end := lt_of_le_of_ne ht₁_le fun h_eq ↦
      (not_lt.mpr hg_end.le) (h_eq ▸ hgt)
    set u₁ := min t_end (t₁ + δ_g / 2)
    have hu₁_gt : t₁ < u₁ := lt_min ht₁_lt_end (by linarith)
    refine h_ext u₁ hu₁_gt (min_le_left _ _) fun s hs ↦ ?_
    rcases lt_or_ge s t₁ with hlt_s | hge_s
    · exact hg_before s ⟨hs.1, hlt_s⟩
    · exact hgg s (mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_s)]
        have := hs.2.trans (min_le_right t_end (t₁ + δ_g / 2)); linarith))
  have hgt₁_ge : 0 ≤ g t₁ := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ_g, hδ_g, hgg⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hg_cont_t₁.eventually (Iio_mem_nhds hlt))
    have ht₁_gt_star : t_star < t₁ := lt_of_le_of_ne ht₁_ge fun h_eq ↦
      (not_lt.mpr hlt.le) (h_eq ▸ hg_star)
    set s₀ := max t_star (t₁ - min δ_g (t₁ - t_star) / 2)
    have hs₀_lt : s₀ < t₁ := max_lt ht₁_gt_star (by
      have : 0 < min δ_g (t₁ - t_star) := lt_min hδ_g (sub_pos.mpr ht₁_gt_star)
      linarith)
    have hs₀_ball : s₀ ∈ ball t₁ δ_g := mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt)]
      have hle := le_max_right t_star (t₁ - min δ_g (t₁ - t_star) / 2)
      have : 0 < min δ_g (t₁ - t_star) := lt_min hδ_g (sub_pos.mpr ht₁_gt_star)
      linarith [min_le_left δ_g (t₁ - t_star)])
    exact (not_lt.mpr (hgg s₀ hs₀_ball).le) (hg_before s₀ ⟨le_max_left _ _, hs₀_lt⟩)
  have hgt₁_eq : g t₁ = 0 := le_antisymm hgt₁_le hgt₁_ge
  have hr_eq_R : polarAngleRadius γ q t₁ =
      R ⟨polarModTwoPi (polarAngleIntegral X γ t₁), polarModTwoPi_mem_Icc _⟩ := by
    dsimp [g, σ] at hgt₁_eq; split_ifs at hgt₁_eq <;> linarith
  set s₁ := τ (polarModTwoPi (polarAngleIntegral X γ t₁)) (polarModTwoPi_mem_Icc _)
  have hs₁_mem : s₁ ∈ Icc 0 t_star := hτ_mem _ _
  have hs₁_Icc : s₁ ∈ Icc 0 T_hi := ⟨hs₁_mem.1, hs₁_mem.2.trans ht_star.2.le⟩
  have hγ_self : γ t₁ = γ s₁ := by
    have hΘ_t₁_eq : polarAngleIntegral X γ t₁ =
        polarModTwoPi (polarAngleIntegral X γ t₁) +
          (⌈polarAngleIntegral X γ t₁ / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi) := by
      dsimp [polarModTwoPi]; ring
    have hrot_shift : rotPlanarVec q (polarAngleIntegral X γ t₁) =
        rotPlanarVec q (polarModTwoPi (polarAngleIntegral X γ t₁)) := by
      conv_lhs => rw [hΘ_t₁_eq, rotPlanarVec_add]
      set n : ℤ := ⌈polarAngleIntegral X γ t₁ / (2 * Real.pi)⌉
      have hcos : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi n
      have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_int_mul_pi]
      ext <;> simp [rotPlanarVec, hcos, hsin]
    rw [hγ_polar_all t₁, hrot_shift, hr_eq_R, hpolar s₁ hs₁_Icc]
    dsimp [R, s₁]; rw [hτ_eq]
  have hper_self : Function.Periodic γ (t₁ - s₁) := fun u ↦ by
    have hshift1 := hγ_curve.shift t₁
    have hshift2 := hγ_curve.shift s₁
    have heq_f : (fun v ↦ γ (v + t₁)) = (fun v ↦ γ (v + s₁)) := by
      rw [hγ_self] at hshift1; exact hshift1.eq_of_contDiffOn hU hX hshift2
    have hval := congrFun heq_f (u - s₁)
    change γ (u - s₁ + t₁) = γ (u - s₁ + s₁) at hval
    rw [sub_add_cancel, show u - s₁ + t₁ = u + (t₁ - s₁) by ring] at hval
    exact hval
  have ht₁_gt_s₁ : s₁ < t₁ := hs₁_mem.2.trans_lt (lt_of_le_of_ne ht₁_ge fun h_eq ↦ by
    rw [← h_eq] at hα_t₁_Ioo
    have hΘ_star : polarAngleIntegral X γ t_star = (-1 : ℤ) * (2 * Real.pi) := by
      rw [(hΘ_eq_θ t_star ht_star_Icc).trans hθ_star]; push_cast; ring
    have : polarModTwoPi (polarAngleIntegral X γ t_star) = 0 := by
      rw [hΘ_star]; exact polarModTwoPi_int_mul (-1)
    linarith [hα_t₁_Ioo.2])
  have hge_Tmin := hT_min_le (t₁ - s₁) (sub_pos.mpr ht₁_gt_s₁) hper_self
  have hlt_Tmin := ht₁_le.trans_lt ht_end.2
  linarith [hs₁_mem.1]

/-- If a planar curve `γ` starts at `q ≠ (0, 0)` and stays inside a punctured disc where its
polar radius `ρ(t) > 0` and angle `θ(t)` satisfy `γ(t) = ρ(t) • rotPlanarVec q (θ(t))` with
`θ(0) = 0`, `θ'(t) < 0`, and `θ(t_*) = -2π`, and `γ` is periodic of minimal period `T_min > 0`,
then `T_min = t_*` and `ρ(t_*) = 1`. -/
lemma polar_first_return_eq_one {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ} {T_min t_star T_hi : ℝ} {ρ θ : ℝ → ℝ}
    (hq : q ≠ (0, 0)) (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hγ_curve : IsPlanarIntegralCurveIn X U q γ)
    (hγ_ne0 : ∀ t : ℝ, γ t ≠ (0, 0))
    (hT_min_pos : 0 < T_min) (hT_min_per : Function.Periodic γ T_min)
    (hT_min_le : ∀ T > 0, Function.Periodic γ T → T_min ≤ T)
    (ht_star : t_star ∈ Ioo 0 T_hi)
    (hρ_cont : ContinuousOn ρ (Icc 0 T_hi))
    (hρ_deriv : ∀ t ∈ Icc 0 T_hi, HasDerivAt ρ (deriv ρ t) t) (hρ0 : ρ 0 = 1)
    (hρ_pos : ∀ t ∈ Icc 0 T_hi, 0 < ρ t)
    (hθ_cont : ContinuousOn θ (Icc 0 T_hi))
    (hθ_deriv : ∀ t ∈ Icc 0 T_hi, HasDerivAt θ (deriv θ t) t)
    (hθ0 : θ 0 = 0) (hθ_neg : ∀ t ∈ Icc 0 T_hi, deriv θ t < 0)
    (hθ_star : θ t_star = -2 * Real.pi)
    (hray_neg : ∀ c : ℝ, 0 < c → c ≤ max 1 (ρ t_star) →
      (c • q).1 * (X (c • q)).2 - (c • q).2 * (X (c • q)).1 < 0)
    (hpolar : ∀ t ∈ Icc 0 T_hi, γ t = ρ t • rotPlanarVec q (θ t)) :
    T_min = t_star ∧ ρ t_star = 1 := by
  have hθ_anti : StrictAntiOn θ (Icc 0 T_hi) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 T_hi) hθ_cont fun t ht ↦ by
      have ht' := interior_subset ht
      rw [(hθ_deriv t ht').deriv]; exact hθ_neg t ht'
  have ht_le_Tmin : t_star ≤ T_min := by
    by_contra hlt; push Not at hlt
    have hT_mem : T_min ∈ Icc 0 T_hi := ⟨hT_min_pos.le, hlt.le.trans ht_star.2.le⟩
    have hγT : γ T_min = q := by rw [← hγ_curve.1]; simpa using hT_min_per 0
    rw [hpolar T_min hT_mem] at hγT
    have hrot_eq : rotPlanarVec q (θ T_min) = (ρ T_min)⁻¹ • q := by
      rw [← inv_smul_smul₀ (hρ_pos T_min hT_mem).ne' (rotPlanarVec q (θ T_min)), hγT]
    obtain ⟨_, k, hk⟩ :=
      (rotPlanarVec_eq_smul_iff hq (inv_pos.mpr (hρ_pos T_min hT_mem))).mp hrot_eq
    have hθ_gt : -2 * Real.pi < θ T_min :=
      hθ_star ▸ hθ_anti hT_mem ⟨ht_star.1.le, ht_star.2.le⟩ hlt
    have hθ_lt : θ T_min < 0 :=
      hθ0 ▸ hθ_anti ⟨le_rfl, (ht_star.1.trans ht_star.2).le⟩ hT_mem hT_min_pos
    rw [hk] at hθ_gt hθ_lt
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk_lt : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hk_int_gt : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_int_lt : k < 0 := by exact_mod_cast hk_lt
    omega
  have hρ_star_one : ρ t_star = 1 := by
    by_contra hne
    exact polar_first_return_self_intersection_imp_false hq hU hX hγ_curve hγ_ne0
      hT_min_per hT_min_le ht_star ht_le_Tmin hρ_cont hρ_deriv hρ0 hρ_pos
      hθ_cont hθ_deriv hθ0 hθ_neg hθ_star hray_neg hpolar hθ_anti hne
  have hγ_star_eq : γ t_star = q := by
    rw [hpolar t_star ⟨ht_star.1.le, ht_star.2.le⟩, hθ_star, rotPlanarVec_neg_two_pi,
      hρ_star_one, one_smul]
  have hper_tstar : Function.Periodic γ t_star := fun t ↦ by
    have h1 := hγ_curve.shift t_star
    rw [hγ_star_eq] at h1
    exact congrFun (h1.eq_of_contDiffOn hU hX hγ_curve) t
  exact ⟨le_antisymm (hT_min_le t_star ht_star.1 hper_tstar) ht_le_Tmin, hρ_star_one⟩

end PolarOrbitTrap

end Dynamics
