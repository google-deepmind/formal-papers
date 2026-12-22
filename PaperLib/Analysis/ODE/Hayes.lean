module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hayes' Characteristic Root-Location Theorem for Scalar Delay Equations

Characteristic root-location theory for $u'(t) = \alpha u(t) + \beta u(t - \tau)$ ($\alpha, \beta
\in \mathbb{R}$, $\tau > 0$), proving Hayes' 1950 Hurwitz criterion via the real-analytic geometry
of the principal Hopf curve without contour integrals or Pontryagin's theorem.

## Main declarations

* Quasipolynomials: `ODE.hayesCharFun`, `ODE.hayesUnitCharFun`, `ODE.hayesCharFun_one`,
  `ODE.hayesCharFun_eq_inv_mul_hayesUnitCharFun`, `ODE.hayesCharFun_eq_zero_iff_hayesUnitCharFun`,
  `ODE.hayesUnitCharFun_conj`, `ODE.hayesCharFun_conj`, `ODE.hayesUnitCharFun_eq_zero_iff_re_im`,
  `ODE.re_sub_eq_of_hayesUnitCharFun_eq_zero`, `ODE.im_eq_of_hayesUnitCharFun_eq_zero`,
  `ODE.sq_re_sub_add_sq_im_of_hayesUnitCharFun_eq_zero`, `ODE.hasDerivAt_hayesUnitCharFun`,
  `ODE.deriv_hayesUnitCharFun`, `ODE.hayesUnitCharFun_zero_eq_zero_iff`,
  `ODE.hayesUnitCharFun_double_zero_iff`, `ODE.iteratedDeriv_two_hayesUnitCharFun_dz`.
* Hopf curves & Taylor: `ODE.hayesHopfCurve`, `ODE.hayesHopfCurve_zero`, `ODE.hayesHopfCurve_neg`,
  `ODE.hayesHopfCurve_of_ne_zero`, `ODE.hayesHopfCurve_pi_div_two`,
  `ODE.continuousOn_hayesHopfCurve`, `ODE.continuousOn_hayesHopfCurve_Ico`,
  `ODE.tendsto_hayesHopfCurve_fst_pi`, `ODE.tendsto_hayesHopfCurve_snd_pi`,
  `ODE.tendsto_hayesHopfCurve_slope_pi`, `ODE.hayesUnitCharFun_mul_I_eq_zero_iff`,
  `ODE.sq_snd_sub_sq_fst_hayesHopfCurve`, `ODE.hayesHopfBranch`, `ODE.hayesPrincipalHopfCurve`,
  `ODE.injOn_hayesHopfCurve_Ico`, `ODE.injOn_hayesHopfCurve_branch`,
  `ODE.disjoint_hayesHopfBranch`, `ODE.exists_hayesHopfCurve_taylor_four`.
* Principal inverse: `ODE.strictAntiOn_mul_cos_div_sin`, `ODE.bijOn_mul_cos_div_sin`,
  `ODE.exists_hayesTheta`, `ODE.hayesTheta`, `ODE.hayesLowerBound`, `ODE.hayesTheta_mem_Ioo`,
  `ODE.hayesTheta_unique`, `ODE.hayesHopfCurve_hayesTheta`, `ODE.hayesTheta_zero`,
  `ODE.hayesLowerBound_zero`, `ODE.hayesLowerBound_lt_neg_one`, `ODE.hayesLowerBound_lt_neg_abs`,
  `ODE.hayesLowerBound_lt_neg_self`, `ODE.sq_hayesLowerBound`, `ODE.strictAntiOn_hayesTheta`,
  `ODE.strictMonoOn_hayesLowerBound`, `ODE.continuousOn_hayesTheta`,
  `ODE.continuousOn_hayesLowerBound`.
* Hayes' theorem & witnesses: `ODE.forall_re_neg_of_hayesUnitCharFun_eq_zero_iff`,
  `ODE.forall_re_neg_of_hayesCharFun_eq_zero_iff`, `ODE.disjoint_hayesHopfBranch_stabilityClosure`,
  `ODE.re_neg_of_hayesCharFun_eq_zero_of_abs_add_neg`,
  `ODE.re_neg_of_hayesUnitCharFun_zero_neg_one`, `ODE.re_neg_of_hayesUnitCharFun_half_neg_one`,
  `ODE.hayesUnitCharFun_zero_neg_pi_div_two_root`, `ODE.hayesUnitCharFun_one_neg_one_root`.

## References

* Antony R. Humphries, Bernd Krauskopf, Stefan Ruschel, Jan Sieber, *Nonlinear effects of
  instantaneous and delayed state dependence in a delayed feedback loop*, arXiv:2110.01850
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ODE

/-! ### 1. Characteristic Quasipolynomials and Root Calculus -/

section CharacteristicCalculus

/-- Characteristic quasipolynomial $\Delta_{\alpha,\beta,\tau}(z) = z - \alpha - \beta e^{-\tau z}$
associated with $u'(t) = \alpha u(t) + \beta u(t - \tau)$. -/
noncomputable def hayesCharFun (α β τ : ℝ) (z : ℂ) : ℂ := z - α - β * Complex.exp (-(τ : ℂ) * z)

theorem hayesCharFun_def (α β τ : ℝ) :
    hayesCharFun α β τ = fun z ↦ z - α - β * Complex.exp (-(τ : ℂ) * z) := rfl

@[simp, grind =] theorem hayesCharFun_apply (α β τ : ℝ) (z : ℂ) :
    hayesCharFun α β τ z = z - α - β * Complex.exp (-(τ : ℂ) * z) := rfl

/-- Unit-delay quasipolynomial $\Delta_{\alpha,\beta}(z) = z - \alpha - \beta e^{-z}$. -/
noncomputable def hayesUnitCharFun (α β : ℝ) (z : ℂ) : ℂ := z - α - β * Complex.exp (-z)

theorem hayesUnitCharFun_def (α β : ℝ) :
    hayesUnitCharFun α β = fun z ↦ z - α - β * Complex.exp (-z) := rfl

@[simp, grind =] theorem hayesUnitCharFun_apply (α β : ℝ) (z : ℂ) :
    hayesUnitCharFun α β z = z - α - β * Complex.exp (-z) := rfl

/-- At unit delay $\tau = 1$, `hayesCharFun` reduces to `hayesUnitCharFun`. -/
@[simp, grind =] theorem hayesCharFun_one (α β : ℝ) :
    hayesCharFun α β 1 = hayesUnitCharFun α β := by ext z; simp

/-- Nonzero-delay rescaling $\Delta_{\alpha,\beta,\tau}(z) =
\tau^{-1} \Delta_{\tau\alpha,\tau\beta}(\tau z)$. -/
theorem hayesCharFun_eq_inv_mul_hayesUnitCharFun {α β τ : ℝ} (hτ : τ ≠ 0) (z : ℂ) :
    hayesCharFun α β τ z = (τ : ℂ)⁻¹ * hayesUnitCharFun (τ * α) (τ * β) (τ * z) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  simp only [hayesCharFun_apply, hayesUnitCharFun_apply, Complex.ofReal_mul,
    show -(τ : ℂ) * z = -((τ : ℂ) * z) by ring]; field_simp [hτc]

/-- Positive-delay root equivalence between `hayesCharFun` and `hayesUnitCharFun`. -/
theorem hayesCharFun_eq_zero_iff_hayesUnitCharFun {α β τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    hayesCharFun α β τ z = 0 ↔ hayesUnitCharFun (τ * α) (τ * β) (τ * z) = 0 := by
  rw [hayesCharFun_eq_inv_mul_hayesUnitCharFun hτ.ne' z]
  exact mul_eq_zero_iff_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne'))

/-- Complex conjugation symmetry of `hayesUnitCharFun` for real $\alpha, \beta$. -/
theorem hayesUnitCharFun_conj (α β : ℝ) (z : ℂ) :
    hayesUnitCharFun α β (starRingEnd ℂ z) = starRingEnd ℂ (hayesUnitCharFun α β z) := by
  simp [hayesUnitCharFun_apply, ← Complex.exp_conj]

/-- Complex conjugation symmetry of `hayesCharFun` for real $\alpha, \beta, \tau$. -/
theorem hayesCharFun_conj (α β τ : ℝ) (z : ℂ) :
    hayesCharFun α β τ (starRingEnd ℂ z) = starRingEnd ℂ (hayesCharFun α β τ z) := by
  simp [hayesCharFun_apply, ← Complex.exp_conj]

/-- Real and imaginary part characterization of roots of `hayesUnitCharFun α β z = 0`. -/
theorem hayesUnitCharFun_eq_zero_iff_re_im (α β : ℝ) (z : ℂ) :
    hayesUnitCharFun α β z = 0 ↔ z.re - α = β * Real.exp (-z.re) * Real.cos z.im ∧
      z.im = -β * Real.exp (-z.re) * Real.sin z.im := by
  rw [hayesUnitCharFun_apply, sub_eq_zero, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_re, Complex.neg_re, Complex.neg_im, Real.cos_neg, Complex.sub_im,
    Complex.mul_im, add_zero, Complex.exp_im, Real.sin_neg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Real-part equation for any root $z$ of `hayesUnitCharFun α β z = 0`. -/
theorem re_sub_eq_of_hayesUnitCharFun_eq_zero {α β : ℝ} {z : ℂ}
    (hz : hayesUnitCharFun α β z = 0) : z.re - α = β * Real.exp (-z.re) * Real.cos z.im :=
  ((hayesUnitCharFun_eq_zero_iff_re_im α β z).mp hz).1

/-- Imaginary-part equation for any root $z$ of `hayesUnitCharFun α β z = 0`. -/
theorem im_eq_of_hayesUnitCharFun_eq_zero {α β : ℝ} {z : ℂ}
    (hz : hayesUnitCharFun α β z = 0) : z.im = -β * Real.exp (-z.re) * Real.sin z.im :=
  ((hayesUnitCharFun_eq_zero_iff_re_im α β z).mp hz).2

/-- Modulus-squared identity $(z.\mathrm{re} - \alpha)^2 + z.\mathrm{im}^2 =
\beta^2 e^{-2 z.\mathrm{re}}$ for any root $z$ of `hayesUnitCharFun α β z = 0`. -/
theorem sq_re_sub_add_sq_im_of_hayesUnitCharFun_eq_zero {α β : ℝ} {z : ℂ}
    (hz : hayesUnitCharFun α β z = 0) :
    (z.re - α) ^ 2 + z.im ^ 2 = β ^ 2 * Real.exp (-2 * z.re) := by
  have h1 := congrArg (· ^ 2) (re_sub_eq_of_hayesUnitCharFun_eq_zero hz)
  have h2 := congrArg (· ^ 2) (im_eq_of_hayesUnitCharFun_eq_zero hz)
  have hexp : Real.exp (-z.re) ^ 2 = Real.exp (-2 * z.re) := by rw [sq, ← Real.exp_add]; ring_nf
  calc (z.re - α) ^ 2 + z.im ^ 2
      = β ^ 2 * Real.exp (-z.re) ^ 2 * (Real.cos z.im ^ 2 + Real.sin z.im ^ 2) := by
        rw [h1, h2]; ring
    _ = β ^ 2 * Real.exp (-2 * z.re) := by rw [Real.cos_sq_add_sin_sq, mul_one, hexp]

/-- Complex derivative of `hayesUnitCharFun α β` at $z$ equals $1 + \beta e^{-z}$. -/
theorem hasDerivAt_hayesUnitCharFun (α β : ℝ) (z : ℂ) :
    HasDerivAt (hayesUnitCharFun α β) (1 + β * Complex.exp (-z)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w - (α : ℂ)) 1 z := (hasDerivAt_id z).sub_const (α : ℂ)
  have h2 := ((Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg).const_mul (β : ℂ)
  convert h1.sub h2 using 1
  · ext w; rfl
  · ring

@[simp, grind =] theorem deriv_hayesUnitCharFun (α β : ℝ) (z : ℂ) :
    deriv (hayesUnitCharFun α β) z = 1 + β * Complex.exp (-z) :=
  (hasDerivAt_hayesUnitCharFun α β z).deriv

/-- `z = 0` is a root of `hayesUnitCharFun α β` if and only if $\beta = -\alpha$. -/
theorem hayesUnitCharFun_zero_eq_zero_iff (α β : ℝ) : hayesUnitCharFun α β 0 = 0 ↔ β = -α := by
  rw [hayesUnitCharFun_eq_zero_iff_re_im]
  simp only [Complex.zero_re, zero_sub, neg_zero, Real.exp_zero, mul_one, Complex.zero_im,
    Real.cos_zero, Real.sin_zero, mul_zero, and_true]; exact ⟨Eq.symm, Eq.symm⟩

/-- `z = 0` is a double root of `hayesUnitCharFun α β` iff $(\alpha, \beta) = (1, -1)$. -/
theorem hayesUnitCharFun_double_zero_iff (α β : ℝ) :
    hayesUnitCharFun α β 0 = 0 ∧ deriv (hayesUnitCharFun α β) 0 = 0 ↔ α = 1 ∧ β = -1 := by
  rw [hayesUnitCharFun_zero_eq_zero_iff, deriv_hayesUnitCharFun]
  simp only [neg_zero, Complex.exp_zero, mul_one]
  have hderiv : (1 : ℂ) + (β : ℂ) = 0 ↔ β = -1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hderiv]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- At $(\alpha, \beta) = (1, -1)$, the second derivative at $0$ is $1$ (multiplicity $2$). -/
theorem iteratedDeriv_two_hayesUnitCharFun_dz :
    deriv (deriv (hayesUnitCharFun 1 (-1))) 0 = 1 := by
  have hfun : deriv (hayesUnitCharFun 1 (-1)) = fun z : ℂ ↦ 1 - Complex.exp (-z) := by
    ext z; rw [deriv_hayesUnitCharFun]; push_cast; ring
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-z)) (0 - Complex.exp (-0) * -1) 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      ((Complex.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id (0 : ℂ)).neg)
  rw [hfun, hd.deriv]; simp
end CharacteristicCalculus
/-! ### 2. Hopf Root Curves, Branch Disjointness, and Quartic Taylor Expansion -/
section HopfCurves

/-- Parametrized Hayes–Hopf curve $H(\theta) = (\theta \cos\theta / \sin\theta,
-\theta / \sin\theta)$ with removable singularity resolved to $(1, -1)$ at $\theta = 0$. -/
noncomputable def hayesHopfCurve (θ : ℝ) : ℝ × ℝ :=
  if θ = 0 then (1, -1) else (θ * Real.cos θ / Real.sin θ, -θ / Real.sin θ)

theorem hayesHopfCurve_def (θ : ℝ) : hayesHopfCurve θ =
    if θ = 0 then (1, -1) else (θ * Real.cos θ / Real.sin θ, -θ / Real.sin θ) := rfl

@[simp, grind =] theorem hayesHopfCurve_zero : hayesHopfCurve 0 = (1, -1) := by
  simp [hayesHopfCurve]

/-- Off $\theta = 0$, $H(\theta) = (\theta \cos\theta / \sin\theta, -\theta / \sin\theta)$. -/
theorem hayesHopfCurve_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    hayesHopfCurve θ = (θ * Real.cos θ / Real.sin θ, -θ / Real.sin θ) := by
  simp [hayesHopfCurve, hθ]

/-- Even symmetry $H(-\theta) = H(\theta)$ of `hayesHopfCurve`. -/
@[simp, grind =] theorem hayesHopfCurve_neg (θ : ℝ) : hayesHopfCurve (-θ) = hayesHopfCurve θ := by
  by_cases hθ : θ = 0
  · simp [hθ]
  · rw [hayesHopfCurve_of_ne_zero (neg_ne_zero.mpr hθ), hayesHopfCurve_of_ne_zero hθ,
      Real.cos_neg, Real.sin_neg]; ext <;> simp [div_neg, neg_div]

/-- At $\theta = \pi / 2$, `hayesHopfCurve` evaluates to $(0, -\pi / 2)$. -/
theorem hayesHopfCurve_pi_div_two : hayesHopfCurve (Real.pi / 2) = (0, -Real.pi / 2) := by
  rw [hayesHopfCurve_of_ne_zero (half_pos Real.pi_pos).ne', Real.cos_pi_div_two,
    Real.sin_pi_div_two]; ext <;> ring

private lemma tendsto_div_sin_nhdsNE_zero :
    Tendsto (fun θ : ℝ ↦ θ / Real.sin θ) (𝓝[≠] 0) (𝓝 1) := by
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hslope : Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.sin_zero, div_eq_inv_mul, mul_comm] using
      hasDerivAt_iff_tendsto_slope_zero.mp hsin
  simpa [inv_div, inv_one] using hslope.inv₀ one_ne_zero

private lemma continuousAt_hayesHopfCurve_zero : ContinuousAt hayesHopfCurve 0 := by
  rw [continuousAt_iff_punctured_nhds, hayesHopfCurve_zero]
  have hcos : Tendsto Real.cos (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfst : Tendsto (fun θ : ℝ ↦ (hayesHopfCurve θ).1) (𝓝[≠] 0) (𝓝 1) := by
    have hmul : Tendsto (fun θ : ℝ ↦ (θ / Real.sin θ) * Real.cos θ) (𝓝[≠] 0) (𝓝 1) := by
      simpa using tendsto_div_sin_nhdsNE_zero.mul hcos
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ; rw [hayesHopfCurve_of_ne_zero hθ]; ring
  have hsnd : Tendsto (fun θ : ℝ ↦ (hayesHopfCurve θ).2) (𝓝[≠] 0) (𝓝 (-1)) := by
    refine tendsto_div_sin_nhdsNE_zero.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ; rw [hayesHopfCurve_of_ne_zero hθ, neg_div]
  exact Tendsto.prodMk_nhds hfst hsnd

private lemma sin_ne_zero_of_mem_Ioo_neg_pi_pi {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) (hne : θ ≠ 0) : Real.sin θ ≠ 0 := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [hθ.1])
    rw [Real.sin_neg] at hpos; linarith
  · exact absurd rfl hne
  · exact (Real.sin_pos_of_pos_of_lt_pi hgt hθ.2).ne'

/-- `hayesHopfCurve` is continuous across $\theta = 0$ on $(-\pi, \pi)$. -/
theorem continuousOn_hayesHopfCurve : ContinuousOn hayesHopfCurve (Set.Ioo (-Real.pi) Real.pi) := by
  intro θ hθ; by_cases h0 : θ = 0
  · subst h0; exact continuousAt_hayesHopfCurve_zero.continuousWithinAt
  · have hsin := sin_ne_zero_of_mem_Ioo_neg_pi_pi hθ h0
    have hcont : ContinuousAt (fun t : ℝ ↦ (t * Real.cos t / Real.sin t, -t / Real.sin t)) θ :=
      ContinuousAt.prodMk ((continuousAt_id.mul Real.continuous_cos.continuousAt).div
        Real.continuous_sin.continuousAt hsin)
        (continuousAt_id.neg.div Real.continuous_sin.continuousAt hsin)
    have heq : hayesHopfCurve =ᶠ[𝓝 θ]
        fun t : ℝ ↦ (t * Real.cos t / Real.sin t, -t / Real.sin t) := by
      filter_upwards [eventually_ne_nhds h0] with t ht using hayesHopfCurve_of_ne_zero ht
    exact (hcont.congr heq.symm).continuousWithinAt

/-- `hayesHopfCurve` is continuous on the half-open principal interval $[0, \pi)$. -/
theorem continuousOn_hayesHopfCurve_Ico : ContinuousOn hayesHopfCurve (Set.Ico 0 Real.pi) :=
  continuousOn_hayesHopfCurve.mono fun _ hθ ↦ ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩

private lemma tendsto_inv_sin_nhdsLT_pi :
    Tendsto (fun θ : ℝ ↦ (Real.sin θ)⁻¹) (𝓝[<] Real.pi) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa [Real.sin_pi] using (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

/-- As $\theta \to \pi^-$, the first coordinate $(H(\theta))_1$ diverges to $-\infty$. -/
theorem tendsto_hayesHopfCurve_fst_pi :
    Tendsto (fun θ ↦ (hayesHopfCurve θ).1) (𝓝[<] Real.pi) atBot := by
  rw [← tendsto_neg_atTop_iff]
  have hc : ContinuousAt (fun θ : ℝ ↦ -(θ * Real.cos θ)) Real.pi :=
    (continuousAt_id.mul Real.continuous_cos.continuousAt).neg
  have hnum : Tendsto (fun θ : ℝ ↦ -(θ * Real.cos θ)) (𝓝[<] Real.pi) (𝓝 Real.pi) := by
    simpa [Real.cos_pi] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (Tendsto.pos_mul_atTop Real.pi_pos hnum tendsto_inv_sin_nhdsLT_pi).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
  rw [hayesHopfCurve_of_ne_zero hθ.1.ne']; ring

/-- As $\theta \to \pi^-$, the second coordinate $(H(\theta))_2$ diverges to $-\infty$. -/
theorem tendsto_hayesHopfCurve_snd_pi :
    Tendsto (fun θ ↦ (hayesHopfCurve θ).2) (𝓝[<] Real.pi) atBot := by
  rw [← tendsto_neg_atTop_iff]
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[<] Real.pi) (𝓝 Real.pi) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  refine (Tendsto.pos_mul_atTop Real.pi_pos hid tendsto_inv_sin_nhdsLT_pi).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
  rw [hayesHopfCurve_of_ne_zero hθ.1.ne']; ring

/-- As $\theta \to \pi^-$, the asymptotic slope ratio $(H(\theta))_2 / (H(\theta))_1 \to 1$. -/
theorem tendsto_hayesHopfCurve_slope_pi :
    Tendsto (fun θ ↦ (hayesHopfCurve θ).2 / (hayesHopfCurve θ).1) (𝓝[<] Real.pi) (𝓝 1) := by
  have hc0 : ContinuousAt (fun θ : ℝ ↦ (-1 : ℝ) / Real.cos θ) Real.pi :=
    continuousAt_const.div Real.continuous_cos.continuousAt (by simp [Real.cos_pi])
  have hc : Tendsto (fun θ : ℝ ↦ (-1 : ℝ) / Real.cos θ) (𝓝[<] Real.pi) (𝓝 1) := by
    simpa [Real.cos_pi] using hc0.tendsto.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)] with θ hθ
  have hpos : 0 < θ := by linarith [Real.pi_pos, hθ.1]
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hθ.2).ne'
  have hcos : Real.cos θ ≠ 0 :=
    (Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [Real.pi_pos, hθ.2])).ne
  rw [hayesHopfCurve_of_ne_zero hpos.ne']; field_simp [hpos.ne', hsin, hcos]

/-- Classification of purely imaginary roots $z = i \theta$ ($\theta > 0$). -/
theorem hayesUnitCharFun_mul_I_eq_zero_iff {α β θ : ℝ} (hθ : 0 < θ) :
    hayesUnitCharFun α β (Complex.I * θ) = 0 ↔
      Real.sin θ ≠ 0 ∧ α = θ * Real.cos θ / Real.sin θ ∧ β = -θ / Real.sin θ := by
  rw [hayesUnitCharFun_eq_zero_iff_re_im]
  have hre_z : (Complex.I * (θ : ℂ)).re = 0 := by simp
  have him_z : (Complex.I * (θ : ℂ)).im = θ := by simp
  rw [hre_z, him_z, neg_zero, Real.exp_zero, mul_one, zero_sub]; constructor
  · rintro ⟨h1, h2⟩
    have hsin : Real.sin θ ≠ 0 := fun hs ↦ by rw [hs, mul_zero] at h2; linarith
    have hβ : β = -θ / Real.sin θ := by field_simp [hsin]; linarith
    have hα' : α = -β * Real.cos θ := by linarith
    exact ⟨hsin, by rw [hα', hβ]; ring, hβ⟩
  · rintro ⟨hsin, rfl, rfl⟩; exact ⟨by field_simp [hsin], by field_simp [hsin]⟩

/-- Hyperbolic invariant $(H(\theta))_2^2 - (H(\theta))_1^2 = \theta^2$ away from nonzero
multiples of $\pi$. -/
theorem sq_snd_sub_sq_fst_hayesHopfCurve {θ : ℝ} (hθ : θ = 0 ∨ Real.sin θ ≠ 0) :
    (hayesHopfCurve θ).2 ^ 2 - (hayesHopfCurve θ).1 ^ 2 = θ ^ 2 := by
  by_cases h0 : θ = 0
  · simp [h0]
  · rcases hθ with rfl | hsin
    · exact absurd rfl h0
    · rw [hayesHopfCurve_of_ne_zero h0]
      have hcs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      calc (-θ / Real.sin θ) ^ 2 - (θ * Real.cos θ / Real.sin θ) ^ 2
          = θ ^ 2 * (1 - Real.cos θ ^ 2) / Real.sin θ ^ 2 := by ring
        _ = θ ^ 2 * Real.sin θ ^ 2 / Real.sin θ ^ 2 := by rw [hcs]
        _ = θ ^ 2 := by field_simp [hsin]

/-- The $n$-th open Hopf branch $\mathcal{H}_n = H((n\pi, (n + 1)\pi)) \subset \mathbb{R}^2$. -/
noncomputable def hayesHopfBranch (n : ℕ) : Set (ℝ × ℝ) :=
  hayesHopfCurve '' Set.Ioo (n * Real.pi) ((n + 1) * Real.pi)

theorem hayesHopfBranch_def (n : ℕ) :
    hayesHopfBranch n = hayesHopfCurve '' Set.Ioo (n * Real.pi) ((n + 1) * Real.pi) := rfl

@[simp, grind =] theorem mem_hayesHopfBranch_iff {n : ℕ} {p : ℝ × ℝ} :
    p ∈ hayesHopfBranch n ↔
      ∃ θ ∈ Set.Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1) * Real.pi), hayesHopfCurve θ = p := Iff.rfl

/-- Principal Hopf curve $\mathbf{H} = H([0, \pi)) \subset \mathbb{R}^2$, including $(1, -1)$. -/
noncomputable def hayesPrincipalHopfCurve : Set (ℝ × ℝ) := hayesHopfCurve '' Set.Ico 0 Real.pi

theorem hayesPrincipalHopfCurve_def :
    hayesPrincipalHopfCurve = hayesHopfCurve '' Set.Ico 0 Real.pi := rfl

@[simp, grind =] theorem mem_hayesPrincipalHopfCurve_iff {p : ℝ × ℝ} :
    p ∈ hayesPrincipalHopfCurve ↔ ∃ θ ∈ Set.Ico 0 Real.pi, hayesHopfCurve θ = p := Iff.rfl

private lemma sin_ne_zero_of_mem_branch {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1) * Real.pi)) : Real.sin θ ≠ 0 := by
  have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1] : 0 < θ - n * Real.pi)
    (by linarith [hθ.2] : θ - n * Real.pi < Real.pi)
  have hper : Real.sin θ = (-1 : ℝ) ^ n * Real.sin (θ - n * Real.pi) := by
    conv_lhs => rw [show θ = (θ - n * Real.pi) + n * Real.pi by ring]
    exact Real.sin_add_nat_mul_pi (θ - n * Real.pi) n
  rw [hper]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hpos.ne'

private lemma eq_of_hayesHopfCurve_eq_nonneg {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂)
    (hs1 : θ₁ = 0 ∨ Real.sin θ₁ ≠ 0) (hs2 : θ₂ = 0 ∨ Real.sin θ₂ ≠ 0)
    (heq : hayesHopfCurve θ₁ = hayesHopfCurve θ₂) : θ₁ = θ₂ :=
  (sq_eq_sq₀ h1 h2).mp (by
    rw [← sq_snd_sub_sq_fst_hayesHopfCurve hs1, ← sq_snd_sub_sq_fst_hayesHopfCurve hs2, heq])

/-- `hayesHopfCurve` is injective on the principal half-open interval $[0, \pi)$. -/
theorem injOn_hayesHopfCurve_Ico : Set.InjOn hayesHopfCurve (Set.Ico 0 Real.pi) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hs : ∀ t ∈ Set.Ico 0 Real.pi, t = 0 ∨ Real.sin t ≠ 0 := fun t ht ↦
    (eq_or_lt_of_le ht.1).imp Eq.symm fun hp ↦ (Real.sin_pos_of_pos_of_lt_pi hp ht.2).ne'
  exact eq_of_hayesHopfCurve_eq_nonneg h₁.1 h₂.1 (hs θ₁ h₁) (hs θ₂ h₂) heq

/-- `hayesHopfCurve` is injective on every open branch interval $(n\pi, (n + 1)\pi)$. -/
theorem injOn_hayesHopfCurve_branch (n : ℕ) :
    Set.InjOn hayesHopfCurve (Set.Ioo ((n : ℝ) * Real.pi) (((n : ℝ) + 1) * Real.pi)) :=
  fun _ h₁ _ h₂ heq ↦ eq_of_hayesHopfCurve_eq_nonneg
    (le_trans (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le) h₁.1.le)
    (le_trans (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le) h₂.1.le)
    (Or.inr (sin_ne_zero_of_mem_branch h₁)) (Or.inr (sin_ne_zero_of_mem_branch h₂)) heq

/-- Distinct open Hopf branches $\mathcal{H}_n$ and $\mathcal{H}_m$ ($n \ne m$) are disjoint. -/
theorem disjoint_hayesHopfBranch {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (hayesHopfBranch n) (hayesHopfBranch m) := by
  rw [Set.disjoint_iff]; rintro p ⟨⟨θ₁, h₁, rfl⟩, ⟨θ₂, h₂, heq⟩⟩
  have hθ : θ₁ = θ₂ := eq_of_hayesHopfCurve_eq_nonneg
    (le_trans (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le) h₁.1.le)
    (le_trans (mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le) h₂.1.le)
    (Or.inr (sin_ne_zero_of_mem_branch h₁)) (Or.inr (sin_ne_zero_of_mem_branch h₂)) heq.symm
  subst hθ; rcases lt_trichotomy n m with hlt | rfl | hgt
  · have hle : ((n : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [Real.pi_pos, h₁.2, h₂.1]
  · exact hnm rfl
  · have hle : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith [Real.pi_pos, h₂.2, h₁.1]

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ by
      rw [(hd y).deriv]; exact hf' y (interior_subset hy)
  exact le_trans hf0 (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx)

private lemma sin_taylor_bounds_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    θ - θ ^ 3 / 6 ≤ Real.sin θ ∧ Real.sin θ ≤ θ - θ ^ 3 / 6 + θ ^ 5 / 120 ∧
      θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 ≤ Real.sin θ ∧
      Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 ∧
      1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 ≤ Real.cos θ := by
  have hg1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x := fun x hx ↦ nonneg_of_hasDerivAt_nonneg_Ici (by simp)
    (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ sub_nonneg.mpr (Real.cos_le_one t)) hx
  have hg2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_Ici (by simp) (fun t ↦ (Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)))
      (fun t ht ↦ by linarith [hg1 t ht]) hx
  have hg3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_Ici (by simp) (fun t ↦ (Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)))
      (fun t ht ↦ by have h := hg2 t ht; ring_nf at h ⊢; linarith) hx
  have hg4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_Ici (by simp) (fun t ↦ (((hasDerivAt_const t 1).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        (Real.hasDerivAt_cos t)) (fun t ht ↦ by have h := hg3 t ht; ring_nf at h ⊢; linarith) hx
  have hg5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_Ici (by simp) (fun t ↦ (((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
        (Real.hasDerivAt_sin t)) (fun t ht ↦ by have h := hg4 t ht; ring_nf at h ⊢; linarith) hx
  have hg6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_Ici (by simp) (fun t ↦ (Real.hasDerivAt_cos t).sub
      ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)))
      (fun t ht ↦ by have h := hg5 t ht; ring_nf at h ⊢; linarith) hx
  have hg7 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_Ici (by simp) (fun t ↦ (Real.hasDerivAt_sin t).sub
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)))
      (fun t ht ↦ by have h := hg6 t ht; ring_nf at h ⊢; linarith) hx
  exact ⟨by linarith [hg3 θ hθ], by linarith [hg5 θ hθ], by linarith [hg7 θ hθ],
    by linarith [hg4 θ hθ], by linarith [hg6 θ hθ]⟩

private lemma hayesHopfCurve_taylor_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    |(hayesHopfCurve θ).1 - (1 - θ ^ 2 / 3 - θ ^ 4 / 45)| ≤ θ ^ 6 ∧
      |(hayesHopfCurve θ).2 - (-1 - θ ^ 2 / 6 - 7 * θ ^ 4 / 360)| ≤ θ ^ 6 := by
  rcases sin_taylor_bounds_nonneg hθ.1.le with ⟨hs_low, hs_up5, hs_low7, hc_up4, hc_low6⟩
  have hθ2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨sq_nonneg θ, by nlinarith [hθ.1, hθ.2]⟩
  have hθ4 : 0 ≤ θ ^ 4 ∧ θ ^ 4 ≤ 1 := ⟨pow_nonneg hθ.1.le 4, by nlinarith [hθ2.1, hθ2.2]⟩
  have hsin_half : θ / 2 ≤ Real.sin θ := by nlinarith [hθ.1, hθ2.2, hs_low]
  have hsin_pos : 0 < Real.sin θ := by linarith [hθ.1]
  let Rs := Real.sin θ - (θ - θ ^ 3 / 6 + θ ^ 5 / 120)
  let Rc := Real.cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24)
  have hRs : |Rs| ≤ θ ^ 7 / 5040 := abs_le.mpr ⟨by dsimp [Rs]; linarith, by dsimp [Rs]; linarith⟩
  have hRc : |Rc| ≤ θ ^ 6 / 720 := abs_le.mpr ⟨by dsimp [Rc]; linarith, by dsimp [Rc]; linarith⟩
  have hp7 : 0 ≤ θ ^ 7 := pow_nonneg hθ.1.le 7; have hp9 : 0 ≤ θ ^ 9 := pow_nonneg hθ.1.le 9
  have hpow9 : θ ^ 9 ≤ θ ^ 7 := by nlinarith [hθ2.2]
  have hmul_sin := mul_le_mul_of_nonneg_left hsin_half (pow_nonneg hθ.1.le 6)
  rw [hayesHopfCurve_of_ne_zero hθ.1.ne']; constructor
  · have hdiv : θ * Real.cos θ / Real.sin θ - (1 - θ ^ 2 / 3 - θ ^ 4 / 45) =
        (-θ ^ 7 / 1080 + θ ^ 9 / 5400 + θ * Rc - (1 - θ ^ 2 / 3 - θ ^ 4 / 45) * Rs) /
          Real.sin θ := by field_simp [hsin_pos.ne']; dsimp [Rs, Rc]; ring
    rw [hdiv, abs_div, abs_of_pos hsin_pos, div_le_iff₀ hsin_pos]
    have h1 : |-θ ^ 7 / 1080 + θ ^ 9 / 5400| ≤ θ ^ 7 / 540 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |θ * Rc| ≤ θ ^ 7 / 720 := by rw [abs_mul, abs_of_pos hθ.1]; nlinarith [hRc, hθ.1]
    have h3 : |(1 - θ ^ 2 / 3 - θ ^ 4 / 45) * Rs| ≤ 2 * (θ ^ 7 / 5040) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hRs (abs_nonneg _)
        (by norm_num)
    nlinarith [abs_sub (-θ ^ 7 / 1080 + θ ^ 9 / 5400 + θ * Rc) ((1 - θ ^ 2 / 3 - θ ^ 4 / 45) * Rs),
      abs_add_le (-θ ^ 7 / 1080 + θ ^ 9 / 5400) (θ * Rc)]
  · have hdiv : -θ / Real.sin θ - (-1 - θ ^ 2 / 6 - 7 * θ ^ 4 / 360) =
        (-θ ^ 7 / 540 + 7 * θ ^ 9 / 43200 + (1 + θ ^ 2 / 6 + 7 * θ ^ 4 / 360) * Rs) /
          Real.sin θ := by field_simp [hsin_pos.ne']; dsimp [Rs]; ring
    rw [hdiv, abs_div, abs_of_pos hsin_pos, div_le_iff₀ hsin_pos]
    have h1 : |-θ ^ 7 / 540 + 7 * θ ^ 9 / 43200| ≤ θ ^ 7 / 270 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |(1 + θ ^ 2 / 6 + 7 * θ ^ 4 / 360) * Rs| ≤ 2 * (θ ^ 7 / 5040) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hRs (abs_nonneg _)
        (by norm_num)
    nlinarith [abs_add_le (-θ ^ 7 / 540 + 7 * θ ^ 9 / 43200)
      ((1 + θ ^ 2 / 6 + 7 * θ ^ 4 / 360) * Rs)]

/-- Fourth-order Taylor expansion of `hayesHopfCurve` on $(-1, 1)$ with $O(|\theta|^6)$ error. -/
theorem exists_hayesHopfCurve_taylor_four :
    ∃ C > 0, ∀ θ ∈ Set.Ioo (-1) 1,
      |(hayesHopfCurve θ).1 - (1 - θ ^ 2 / 3 - θ ^ 4 / 45)| ≤ C * |θ| ^ 6 ∧
        |(hayesHopfCurve θ).2 - (-1 - θ ^ 2 / 6 - 7 * θ ^ 4 / 360)| ≤ C * |θ| ^ 6 := by
  refine ⟨1, zero_lt_one, fun θ hθ ↦ ?_⟩
  have habs6 : |θ| ^ 6 = θ ^ 6 := by rw [show |θ| ^ 6 = (|θ| ^ 2) ^ 3 by ring, sq_abs]; ring
  rw [one_mul, habs6]; rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · have hb := hayesHopfCurve_taylor_pos (θ := -θ) ⟨by linarith, by linarith [hθ.1]⟩
    rw [hayesHopfCurve_neg, neg_sq, show (-θ) ^ 4 = θ ^ 4 by ring,
      show (-θ) ^ 6 = θ ^ 6 by ring] at hb; exact hb
  · simp
  · exact hayesHopfCurve_taylor_pos ⟨hgt, hθ.2⟩
end HopfCurves
/-! ### 3. Principal Frequency Inverse and Lower Stability Boundary -/
section PrincipalInverse

private lemma strictAntiOn_hayesHopfCurve_fst_Ico :
    StrictAntiOn (fun θ ↦ (hayesHopfCurve θ).1) (Set.Ico 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 Real.pi) continuousOn_hayesHopfCurve_Ico.fst ?_
  rw [interior_Ico]; intro θ hθ
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hd_fun : HasDerivAt (fun t : ℝ ↦ t * Real.cos t / Real.sin t)
      (((1 * Real.cos θ + θ * -Real.sin θ) * Real.sin θ - θ * Real.cos θ * Real.cos θ) /
        Real.sin θ ^ 2) θ :=
    ((hasDerivAt_id θ).mul (Real.hasDerivAt_cos θ)).div (Real.hasDerivAt_sin θ) hsin
  have heq : (fun t ↦ (hayesHopfCurve t).1) =ᶠ[𝓝 θ] fun t ↦ t * Real.cos t / Real.sin t := by
    filter_upwards [eventually_ne_nhds hθ.1.ne'] with t ht; rw [hayesHopfCurve_of_ne_zero ht]
  rw [(hd_fun.congr_of_eventuallyEq heq).deriv]
  have hsimp : ((1 * Real.cos θ + θ * -Real.sin θ) * Real.sin θ - θ * Real.cos θ * Real.cos θ) /
      Real.sin θ ^ 2 = (Real.sin (2 * θ) / 2 - θ) / Real.sin θ ^ 2 := by
    rw [show (1 * Real.cos θ + θ * -Real.sin θ) * Real.sin θ - θ * Real.cos θ * Real.cos θ =
      Real.sin θ * Real.cos θ - θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring,
      Real.sin_sq_add_cos_sq,
      show Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 by rw [Real.sin_two_mul]; ring]; ring
  rw [hsimp]; apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hsin)
  by_cases h1 : θ < 1
  · have hup := (sin_taylor_bounds_nonneg (by linarith [hθ.1] : 0 ≤ 2 * θ)).2.1
    have hp3 : 0 < (2 * θ) ^ 3 := pow_pos (by linarith [hθ.1]) 3
    nlinarith [(by nlinarith [hθ.1, h1] : (2 * θ) ^ 2 < 20)]
  · linarith [Real.sin_le_one (2 * θ)]

private lemma strictAntiOn_hayesHopfCurve_snd_Ico :
    StrictAntiOn (fun θ ↦ (hayesHopfCurve θ).2) (Set.Ico 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 Real.pi) continuousOn_hayesHopfCurve_Ico.snd ?_
  rw [interior_Ico]; intro θ hθ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd_fun : HasDerivAt (fun t : ℝ ↦ -t / Real.sin t)
      ((-1 * Real.sin θ - -θ * Real.cos θ) / Real.sin θ ^ 2) θ :=
    (hasDerivAt_id θ).neg.div (Real.hasDerivAt_sin θ) hsin_pos.ne'
  have heq : (fun t ↦ (hayesHopfCurve t).2) =ᶠ[𝓝 θ] fun t ↦ -t / Real.sin t := by
    filter_upwards [eventually_ne_nhds hθ.1.ne'] with t ht; rw [hayesHopfCurve_of_ne_zero ht]
  rw [(hd_fun.congr_of_eventuallyEq heq).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hsin_pos)
  have hq : StrictAntiOn (fun t : ℝ ↦ t * Real.cos t - Real.sin t) (Set.Ico 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 Real.pi)
      ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin).continuousOn ?_
    rw [interior_Ico]; intro t ht
    have hdt : HasDerivAt (fun s : ℝ ↦ s * Real.cos s - Real.sin s)
        ((1 * Real.cos t + t * -Real.sin t) - Real.cos t) t :=
      ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)
    rw [hdt.deriv]; nlinarith [ht.1, Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2]
  linarith [show θ * Real.cos θ - Real.sin θ < 0 by
    simpa using hq ⟨le_rfl, Real.pi_pos⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1]

/-- $\theta \mapsto \theta \cos\theta / \sin\theta$ is strictly decreasing on $(0, \pi)$. -/
theorem strictAntiOn_mul_cos_div_sin :
    StrictAntiOn (fun θ ↦ θ * Real.cos θ / Real.sin θ) (Set.Ioo 0 Real.pi) := by
  intro θ₁ h₁ θ₂ h₂ hlt; dsimp only
  have heq₁ : θ₁ * Real.cos θ₁ / Real.sin θ₁ = (hayesHopfCurve θ₁).1 := by
    rw [hayesHopfCurve_of_ne_zero h₁.1.ne']
  have heq₂ : θ₂ * Real.cos θ₂ / Real.sin θ₂ = (hayesHopfCurve θ₂).1 := by
    rw [hayesHopfCurve_of_ne_zero h₂.1.ne']
  rw [heq₁, heq₂]; exact strictAntiOn_hayesHopfCurve_fst_Ico ⟨h₁.1.le, h₁.2⟩ ⟨h₂.1.le, h₂.2⟩ hlt

/-- $\theta \mapsto \theta \cos\theta / \sin\theta$ restricts to a bijection $(0, \pi) \to
(-\infty, 1)$. -/
theorem bijOn_mul_cos_div_sin :
    Set.BijOn (fun θ ↦ θ * Real.cos θ / Real.sin θ) (Set.Ioo 0 Real.pi) (Set.Iio 1) := by
  refine ⟨fun θ hθ ↦ ?_, strictAntiOn_mul_cos_div_sin.injOn, fun α hα ↦ ?_⟩
  · change θ * Real.cos θ / Real.sin θ < 1
    simpa [hayesHopfCurve_of_ne_zero hθ.1.ne'] using
      strictAntiOn_hayesHopfCurve_fst_Ico ⟨le_rfl, Real.pi_pos⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1
  · change α < 1 at hα
    have hcont0 := continuousOn_hayesHopfCurve_Ico.fst 0 ⟨le_rfl, Real.pi_pos⟩
    have hev0 := eventually_nhdsWithin_iff.mp (hcont0.eventually (Ioi_mem_nhds (by simpa using hα)))
    rcases Metric.eventually_nhds_iff.mp hev0 with ⟨δ, hδ, hball⟩
    set θ₁ := min (δ / 2) (Real.pi / 2)
    have hθ₁_pos : 0 < θ₁ := lt_min (half_pos hδ) (half_pos Real.pi_pos)
    have hθ₁_lt : θ₁ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hθ₁_gt : α < (hayesHopfCurve θ₁).1 := by
      apply hball (y := θ₁) _ ⟨hθ₁_pos.le, hθ₁_lt⟩
      rw [Real.dist_0_eq_abs, abs_of_pos hθ₁_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    rcases ((tendsto_hayesHopfCurve_fst_pi.eventually_lt_atBot α).and
      (Ioo_mem_nhdsLT hθ₁_lt)).exists with ⟨θ₂, hθ₂_lt_α, hθ₁₂, hθ₂_pi⟩
    have hIcc : Set.Icc θ₁ θ₂ ⊆ Set.Ico 0 Real.pi :=
      fun t ht ↦ ⟨le_trans hθ₁_pos.le ht.1, lt_of_le_of_lt ht.2 hθ₂_pi⟩
    rcases intermediate_value_Icc' hθ₁₂.le (continuousOn_hayesHopfCurve_Ico.fst.mono hIcc)
      ⟨hθ₂_lt_α.le, hθ₁_gt.le⟩ with ⟨θ, hθ_mem, hθ_eq⟩
    have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_of_lt_of_le hθ₁_pos hθ_mem.1, lt_of_le_of_lt hθ_mem.2 hθ₂_pi⟩
    refine ⟨θ, hθ_Ioo, ?_⟩; dsimp only at hθ_eq ⊢
    rwa [hayesHopfCurve_of_ne_zero hθ_Ioo.1.ne'] at hθ_eq

/-- For every $\alpha < 1$, there exists $\theta \in (0, \pi)$ with $(H(\theta))_1 = \alpha$. -/
theorem exists_hayesTheta {α : ℝ} (hα : α < 1) :
    ∃ θ ∈ Set.Ioo 0 Real.pi, (hayesHopfCurve θ).1 = α := by
  rcases bijOn_mul_cos_div_sin.surjOn hα with ⟨θ, hθ, heq⟩
  exact ⟨θ, hθ, by rw [hayesHopfCurve_of_ne_zero hθ.1.ne']; exact heq⟩

/-- Principal frequency $\vartheta(\alpha) \in (0, \pi)$ solving $(H(\theta))_1 = \alpha$ for
$\alpha < 1$, extended by $0$ for $\alpha \ge 1$. -/
noncomputable def hayesTheta (α : ℝ) : ℝ := if hα : α < 1 then (exists_hayesTheta hα).choose else 0

theorem hayesTheta_def (α : ℝ) :
    hayesTheta α = if hα : α < 1 then (exists_hayesTheta hα).choose else 0 := rfl

/-- Lower stability boundary $b(\alpha) = (H(\vartheta(\alpha)))_2$ of the Hayes wedge. -/
noncomputable def hayesLowerBound (α : ℝ) : ℝ := (hayesHopfCurve (hayesTheta α)).2

theorem hayesLowerBound_def (α : ℝ) : hayesLowerBound α = (hayesHopfCurve (hayesTheta α)).2 := rfl

/-- For $\alpha \ge 1$, `hayesTheta α = 0`. -/
theorem hayesTheta_of_one_le {α : ℝ} (hα : 1 ≤ α) : hayesTheta α = 0 := by
  simp [hayesTheta, not_lt.mpr hα]

@[simp, grind =] theorem hayesTheta_one : hayesTheta 1 = 0 := hayesTheta_of_one_le le_rfl

/-- For $\alpha \ge 1$, `hayesLowerBound α = -1`. -/
theorem hayesLowerBound_of_one_le {α : ℝ} (hα : 1 ≤ α) : hayesLowerBound α = -1 := by
  rw [hayesLowerBound_def, hayesTheta_of_one_le hα, hayesHopfCurve_zero]

@[simp, grind =] theorem hayesLowerBound_one : hayesLowerBound 1 = -1 :=
  hayesLowerBound_of_one_le le_rfl

/-- For $\alpha < 1$, `hayesTheta α` lies strictly between $0$ and $\pi$. -/
theorem hayesTheta_mem_Ioo {α : ℝ} (hα : α < 1) : hayesTheta α ∈ Set.Ioo 0 Real.pi := by
  simp only [hayesTheta, hα, ↓reduceDIte]; exact (exists_hayesTheta hα).choose_spec.1

/-- For $\alpha \le 1$, `hayesTheta α` lies in $[0, \pi)$. -/
theorem hayesTheta_mem_Ico {α : ℝ} (hα : α ≤ 1) : hayesTheta α ∈ Set.Ico 0 Real.pi :=
  (eq_or_lt_of_le hα).elim (fun h ↦ by simp [h, Real.pi_pos]) fun hlt ↦
    ⟨(hayesTheta_mem_Ioo hlt).1.le, (hayesTheta_mem_Ioo hlt).2⟩

/-- For $\alpha < 1$, `hayesHopfCurve (hayesTheta α)` recovers $(\alpha, b(\alpha))$. -/
theorem hayesHopfCurve_hayesTheta {α : ℝ} (hα : α < 1) :
    hayesHopfCurve (hayesTheta α) = (α, hayesLowerBound α) :=
  Prod.ext (by simp only [hayesTheta, hα, ↓reduceDIte]; exact (exists_hayesTheta hα).choose_spec.2)
    rfl

/-- For $\alpha \le 1$, `(hayesHopfCurve (hayesTheta α)).1 = α`. -/
theorem fst_hayesHopfCurve_hayesTheta_of_le_one {α : ℝ} (hα : α ≤ 1) :
    (hayesHopfCurve (hayesTheta α)).1 = α :=
  (eq_or_lt_of_le hα).elim (fun h ↦ by simp [h]) fun hlt ↦
    congrArg Prod.fst (hayesHopfCurve_hayesTheta hlt)

/-- Uniqueness of `hayesTheta α` on $(0, \pi)$ for $(H(\theta))_1 = \alpha$. -/
theorem hayesTheta_unique {α θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (heq : (hayesHopfCurve θ).1 = α) : θ = hayesTheta α := by
  have hα : α < 1 := by
    rw [← heq, hayesHopfCurve_of_ne_zero hθ.1.ne']; exact bijOn_mul_cos_div_sin.mapsTo hθ
  have hmem := hayesTheta_mem_Ioo hα
  exact strictAntiOn_hayesHopfCurve_fst_Ico.injOn ⟨hθ.1.le, hθ.2⟩ ⟨hmem.1.le, hmem.2⟩
    (heq.trans (congrArg Prod.fst (hayesHopfCurve_hayesTheta hα)).symm)

@[simp, grind =] theorem hayesTheta_zero : hayesTheta 0 = Real.pi / 2 :=
  (hayesTheta_unique ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩
    (by rw [hayesHopfCurve_pi_div_two])).symm

@[simp, grind =] theorem hayesLowerBound_zero : hayesLowerBound 0 = -Real.pi / 2 := by
  rw [hayesLowerBound_def, hayesTheta_zero, hayesHopfCurve_pi_div_two]

/-- For every $\alpha < 1$, $b(\alpha) < -1$. -/
theorem hayesLowerBound_lt_neg_one {α : ℝ} (hα : α < 1) : hayesLowerBound α < -1 := by
  have hθ := hayesTheta_mem_Ioo hα
  simpa [hayesLowerBound_def] using
    strictAntiOn_hayesHopfCurve_snd_Ico ⟨le_rfl, Real.pi_pos⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1

private lemma two_lt_pi_aux : 2 < Real.pi := by
  have h := hayesLowerBound_lt_neg_one zero_lt_one; rw [hayesLowerBound_zero] at h; linarith

/-- For every $\alpha < 1$, $b(\alpha)^2 = \alpha^2 + \vartheta(\alpha)^2$. -/
theorem sq_hayesLowerBound {α : ℝ} (hα : α < 1) :
    hayesLowerBound α ^ 2 = α ^ 2 + hayesTheta α ^ 2 := by
  have hθ := hayesTheta_mem_Ioo hα
  have hinv := sq_snd_sub_sq_fst_hayesHopfCurve
    (Or.inr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
  rw [hayesHopfCurve_hayesTheta hα] at hinv; linarith

/-- For every $\alpha < 1$, $b(\alpha) < -|\alpha|$. -/
theorem hayesLowerBound_lt_neg_abs {α : ℝ} (hα : α < 1) : hayesLowerBound α < -|α| := by
  have hθ := hayesTheta_mem_Ioo hα
  have hb_neg : hayesLowerBound α < 0 := lt_trans (hayesLowerBound_lt_neg_one hα) (by norm_num)
  have hsq : |α| ^ 2 < (-hayesLowerBound α) ^ 2 := by
    rw [sq_abs, neg_sq, sq_hayesLowerBound hα]; linarith [sq_pos_of_pos hθ.1]
  nlinarith [abs_nonneg α, sq_nonneg (|α| + hayesLowerBound α)]

/-- For every $\alpha < 1$, $b(\alpha) < -\alpha$. -/
theorem hayesLowerBound_lt_neg_self {α : ℝ} (hα : α < 1) : hayesLowerBound α < -α :=
  lt_of_lt_of_le (hayesLowerBound_lt_neg_abs hα) (neg_le_neg (le_abs_self α))

private lemma hayesTheta_lt_iff {α θ : ℝ} (hα : α ≤ 1) (hθ : θ ∈ Set.Ico 0 Real.pi) :
    hayesTheta α < θ ↔ (hayesHopfCurve θ).1 < α := by
  nth_rw 2 [← fst_hayesHopfCurve_hayesTheta_of_le_one hα]
  exact ⟨fun h ↦ strictAntiOn_hayesHopfCurve_fst_Ico (hayesTheta_mem_Ico hα) hθ h, fun h ↦ by
    by_contra hge; rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
    · exact (ne_of_lt h) (congrArg (fun t ↦ (hayesHopfCurve t).1) heq)
    · exact not_lt_of_gt h (strictAntiOn_hayesHopfCurve_fst_Ico hθ (hayesTheta_mem_Ico hα) hgt)⟩

private lemma lt_hayesTheta_iff {α θ : ℝ} (hα : α ≤ 1) (hθ : θ ∈ Set.Ico 0 Real.pi) :
    θ < hayesTheta α ↔ α < (hayesHopfCurve θ).1 := by
  nth_rw 2 [← fst_hayesHopfCurve_hayesTheta_of_le_one hα]
  exact ⟨fun h ↦ strictAntiOn_hayesHopfCurve_fst_Ico hθ (hayesTheta_mem_Ico hα) h, fun h ↦ by
    by_contra hge; rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
    · exact (ne_of_lt h) (congrArg (fun t ↦ (hayesHopfCurve t).1) heq)
    · exact not_lt_of_gt h (strictAntiOn_hayesHopfCurve_fst_Ico (hayesTheta_mem_Ico hα) hθ hgt)⟩

/-- The principal frequency $\vartheta(\alpha)$ is strictly decreasing on $(-\infty, 1)$. -/
theorem strictAntiOn_hayesTheta : StrictAntiOn hayesTheta (Set.Iio 1) :=
  fun _ h₁ _ h₂ hlt ↦ (hayesTheta_lt_iff h₂.le (hayesTheta_mem_Ico h₁.le)).mpr
    (by rwa [fst_hayesHopfCurve_hayesTheta_of_le_one h₁.le])

/-- The lower stability boundary $b(\alpha)$ is strictly increasing on $(-\infty, 1)$. -/
theorem strictMonoOn_hayesLowerBound : StrictMonoOn hayesLowerBound (Set.Iio 1) :=
  fun _ h₁ _ h₂ hlt ↦ strictAntiOn_hayesHopfCurve_snd_Ico (hayesTheta_mem_Ico h₂.le)
    (hayesTheta_mem_Ico h₁.le) (strictAntiOn_hayesTheta h₁ h₂ hlt)

/-- `hayesTheta` is continuous on $(-\infty, 1]$. -/
theorem continuousOn_hayesTheta : ContinuousOn hayesTheta (Set.Iic 1) := by
  intro α₀ hα₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases eq_or_lt_of_le (hα₀ : α₀ ≤ 1) with rfl | hlt
  · set θ_r := min (ε / 2) (Real.pi / 2)
    have hθ_r : θ_r ∈ Set.Ioo 0 Real.pi := ⟨lt_min (half_pos hε) (half_pos Real.pi_pos),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])⟩
    have hg_r : (hayesHopfCurve θ_r).1 < 1 := by
      simpa using strictAntiOn_hayesHopfCurve_fst_Ico ⟨le_rfl, Real.pi_pos⟩ ⟨hθ_r.1.le, hθ_r.2⟩
        hθ_r.1
    refine ⟨1 - (hayesHopfCurve θ_r).1, sub_pos.mpr hg_r, fun α hα hd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hd
    have hθ_lt := (hayesTheta_lt_iff hα ⟨hθ_r.1.le, hθ_r.2⟩).mpr (by linarith [hd.1])
    rw [hayesTheta_one, Real.dist_0_eq_abs, abs_of_nonneg (hayesTheta_mem_Ico hα).1]
    linarith [min_le_left (ε / 2) (Real.pi / 2)]
  · set θ₀ := hayesTheta α₀; have hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi := hayesTheta_mem_Ioo hlt
    set θ_l := max (θ₀ / 2) (θ₀ - ε / 2); set θ_r := min ((θ₀ + Real.pi) / 2) (θ₀ + ε / 2)
    have hθ_l : θ_l ∈ Set.Ioo 0 θ₀ := ⟨lt_of_lt_of_le (half_pos hθ₀.1) (le_max_left _ _),
      max_lt (half_lt_self hθ₀.1) (by linarith)⟩
    have hθ_r : θ_r ∈ Set.Ioo θ₀ Real.pi := ⟨lt_min (by linarith [hθ₀.2]) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hθ₀.2])⟩
    have hθ_l_Ico : θ_l ∈ Set.Ico 0 Real.pi := ⟨hθ_l.1.le, lt_trans hθ_l.2 hθ₀.2⟩
    have hθ_r_Ico : θ_r ∈ Set.Ico 0 Real.pi := ⟨(lt_trans hθ₀.1 hθ_r.1).le, hθ_r.2⟩
    have hg_l : α₀ < (hayesHopfCurve θ_l).1 := (lt_hayesTheta_iff hlt.le hθ_l_Ico).mp hθ_l.2
    have hg_r : (hayesHopfCurve θ_r).1 < α₀ := (hayesTheta_lt_iff hlt.le hθ_r_Ico).mp hθ_r.1
    set δ := min ((hayesHopfCurve θ_l).1 - α₀) (α₀ - (hayesHopfCurve θ_r).1)
    refine ⟨δ, lt_min (sub_pos.mpr hg_l) (sub_pos.mpr hg_r), fun α hα hd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hd
    have hm1 : δ ≤ (hayesHopfCurve θ_l).1 - α₀ := min_le_left _ _
    have hm2 : δ ≤ α₀ - (hayesHopfCurve θ_r).1 := min_le_right _ _
    have hgt : θ_l < hayesTheta α := (lt_hayesTheta_iff hα hθ_l_Ico).mpr (by linarith [hd.2])
    have hlt' : hayesTheta α < θ_r := (hayesTheta_lt_iff hα hθ_r_Ico).mpr (by linarith [hd.1])
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (θ₀ / 2) (θ₀ - ε / 2)],
      by linarith [min_le_right ((θ₀ + Real.pi) / 2) (θ₀ + ε / 2)]⟩

/-- `hayesLowerBound` is continuous on $(-\infty, 1]$. -/
theorem continuousOn_hayesLowerBound : ContinuousOn hayesLowerBound (Set.Iic 1) :=
  continuousOn_hayesHopfCurve_Ico.snd.comp continuousOn_hayesTheta fun _ hα ↦ hayesTheta_mem_Ico hα
end PrincipalInverse
/-! ### 4. Hayes' Root-Location Theorem, Higher-Branch Separation, and Delay-Independent Cone -/
section HayesTheorem
private noncomputable def hayesAuxPsi (α ω : ℝ) : ℝ :=
  -(hayesHopfCurve ω).2 * Real.exp (α - (hayesHopfCurve ω).1)

private lemma continuousOn_hayesAuxPsi (α : ℝ) : ContinuousOn (hayesAuxPsi α) (Set.Ico 0 Real.pi) :=
  continuousOn_hayesHopfCurve_Ico.snd.neg.mul (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.sub continuousOn_hayesHopfCurve_Ico.fst))

private lemma strictMonoOn_hayesAuxPsi (α : ℝ) : StrictMonoOn (hayesAuxPsi α) (Set.Ico 0 Real.pi) :=
  fun ω₁ h₁ ω₂ h₂ hlt ↦ by
    have hu_pos : 0 < -(hayesHopfCurve ω₁).2 := by
      rcases eq_or_lt_of_le h₁.1 with rfl | hpos
      · simp
      · have hs := strictAntiOn_hayesHopfCurve_snd_Ico ⟨le_rfl, Real.pi_pos⟩ h₁ hpos
        simp only [hayesHopfCurve_zero] at hs; linarith
    exact mul_lt_mul'' (neg_lt_neg (strictAntiOn_hayesHopfCurve_snd_Ico h₁ h₂ hlt))
      (Real.exp_lt_exp.mpr (sub_lt_sub_left (strictAntiOn_hayesHopfCurve_fst_Ico h₁ h₂ hlt) α))
      hu_pos.le (Real.exp_pos _).le

private lemma tendsto_hayesAuxPsi_pi (α : ℝ) : Tendsto (hayesAuxPsi α) (𝓝[<] Real.pi) atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [tendsto_atBot.mp tendsto_hayesHopfCurve_fst_pi α,
    tendsto_atTop.mp (tendsto_neg_atBot_atTop.comp tendsto_hayesHopfCurve_snd_pi) (max B 1)]
    with ω hω1 hω2
  have hexp : 1 ≤ Real.exp (α - (hayesHopfCurve ω).1) := Real.one_le_exp (by linarith)
  have hu : max B 1 ≤ -(hayesHopfCurve ω).2 := hω2
  have hnn : 0 ≤ -(hayesHopfCurve ω).2 := le_trans (le_trans zero_le_one (le_max_right B 1)) hu
  have hmul := mul_le_mul hu hexp zero_le_one hnn
  simpa [hayesAuxPsi] using le_trans (le_max_left B 1) (by simpa using hmul)

private lemma hayesUnitCharFun_root_iff_hayesAuxPsi {α β σ ω : ℝ} (hω : ω ∈ Set.Ioo 0 Real.pi) :
    hayesUnitCharFun α β ((σ : ℂ) + Complex.I * (ω : ℂ)) = 0 ↔
      σ = α - (hayesHopfCurve ω).1 ∧ -β = hayesAuxPsi α ω := by
  rw [hayesUnitCharFun_eq_zero_iff_re_im]
  have hre : ((σ : ℂ) + Complex.I * (ω : ℂ)).re = σ := by simp
  have him : ((σ : ℂ) + Complex.I * (ω : ℂ)).im = ω := by simp
  rw [hre, him, hayesAuxPsi, hayesHopfCurve_of_ne_zero hω.1.ne']; dsimp only
  have hsin : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
  constructor
  · rintro ⟨h1, h2⟩
    have hβ_exp : β * Real.exp (-σ) = -ω / Real.sin ω := by field_simp [hsin.ne']; linarith
    have hσ : σ = α - ω * Real.cos ω / Real.sin ω := by rw [hβ_exp] at h1; linear_combination h1
    have hm : (-β) * Real.exp (-σ) = ω / Real.sin ω := by linear_combination -hβ_exp
    have hβ : -β = (ω / Real.sin ω) * Real.exp σ := by
      rw [← hm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact ⟨hσ, by rw [hβ, hσ]; ring⟩
  · rintro ⟨hσ, hβ⟩
    have hm : -β = (ω / Real.sin ω) * Real.exp σ := by rw [hβ, ← hσ]; ring
    have hβ_exp : β * Real.exp (-σ) = -ω / Real.sin ω := by
      rw [show β * Real.exp (-σ) = -((-β) * Real.exp (-σ)) by ring, hm, mul_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, neg_div]
    refine ⟨by rw [hβ_exp, hσ]; ring, ?_⟩
    rw [show -β * Real.exp (-σ) * Real.sin ω = -(β * Real.exp (-σ)) * Real.sin ω by ring, hβ_exp]
    field_simp [hsin.ne']

private lemma hayes_sufficiency_nonneg_im {α β : ℝ} (hα : α < 1)
    (hβ_low : hayesLowerBound α < β) (hβ_up : β < -α) {z : ℂ}
    (hz : hayesUnitCharFun α β z = 0) (hre_nn : 0 ≤ z.re) (him_nn : 0 ≤ z.im) : False := by
  set σ := z.re; set ω := z.im; rcases eq_or_lt_of_le him_nn with hω0 | hω_pos
  · have hre := re_sub_eq_of_hayesUnitCharFun_eq_zero hz
    change σ - α = β * Real.exp (-σ) * Real.cos ω at hre
    rw [← hω0, Real.cos_zero, mul_one] at hre; rcases le_or_gt 0 β with hβ0 | hβ_neg
    · nlinarith [Real.exp_le_one_iff.mpr (by linarith : -σ ≤ 0)]
    · rcases le_or_gt (-1) β with hβ1 | hβ1
      · have hexp_ge : 1 - σ ≤ Real.exp (-σ) := by simpa [add_comm] using Real.add_one_le_exp (-σ)
        nlinarith [mul_le_mul_of_nonneg_left hexp_ge (by linarith : 0 ≤ -β),
          mul_nonneg (by linarith : 0 ≤ 1 + β) hre_nn]
      · have hexp_ge := Real.add_one_le_exp (Real.log (-β) + -σ)
        rw [Real.exp_add, Real.exp_log (by linarith)] at hexp_ge
        linarith [Real.log_pos (by linarith : 1 < -β)]
  · have hmod := sq_re_sub_add_sq_im_of_hayesUnitCharFun_eq_zero hz
    change (σ - α) ^ 2 + ω ^ 2 = β ^ 2 * Real.exp (-2 * σ) at hmod
    have hmod_le : (σ - α) ^ 2 + ω ^ 2 ≤ β ^ 2 := by
      nlinarith [sq_nonneg β, Real.exp_pos (-2 * σ),
        Real.exp_le_one_iff.mpr (by linarith : -2 * σ ≤ 0)]
    have hβ_neg : β < 0 := by by_contra hβ0; push Not at hβ0; nlinarith [sq_pos_of_pos hω_pos]
    have him_eq := im_eq_of_hayesUnitCharFun_eq_zero hz
    change ω = -β * Real.exp (-σ) * Real.sin ω at him_eq
    have hsin_pos : 0 < Real.sin ω := by
      by_contra hle; push Not at hle
      have hnn : 0 ≤ -β * Real.exp (-σ) := mul_nonneg (by linarith : 0 ≤ -β) (Real.exp_pos _).le
      linarith [mul_nonpos_of_nonneg_of_nonpos hnn hle]
    have hβ_sq_lt : β ^ 2 < α ^ 2 + Real.pi ^ 2 := by
      have habs := hayesLowerBound_lt_neg_abs hα
      have hβ_abs : |β| < -hayesLowerBound α := abs_lt.mpr ⟨by linarith, by linarith [neg_le_abs α]⟩
      have hθ := hayesTheta_mem_Ioo hα
      have hb_sq : β ^ 2 < hayesLowerBound α ^ 2 := by
        simpa [sq_abs] using (by nlinarith [abs_nonneg β] : |β| ^ 2 < (-hayesLowerBound α) ^ 2)
      nlinarith [sq_hayesLowerBound hα, hθ.1, hθ.2, Real.pi_pos]
    have hω_lt_pi : ω < Real.pi := by
      by_contra hge_pi; push Not at hge_pi; rcases le_or_gt ω (2 * Real.pi) with hle_2pi | hgt_2pi
      · have hsnn := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith : 0 ≤ ω - Real.pi) (by linarith)
        rw [Real.sin_sub_pi] at hsnn; linarith
      · rcases le_or_gt α 0 with hα0 | hα_pos
        · nlinarith [Real.pi_pos, neg_sq α]
        · nlinarith [two_lt_pi_aux, sq_nonneg (σ - α)]
    have hz_split : z = (σ : ℂ) + Complex.I * (ω : ℂ) := by apply Complex.ext <;> simp [σ, ω]
    rw [hz_split] at hz
    rcases (hayesUnitCharFun_root_iff_hayesAuxPsi ⟨hω_pos, hω_lt_pi⟩).mp hz with ⟨hσ_eq, hβ_eq⟩
    have hθ := hayesTheta_mem_Ioo hα
    have hω_ge : hayesTheta α ≤ ω := le_of_not_gt fun hlt_θ ↦ by
      linarith [(lt_hayesTheta_iff hα.le ⟨hω_pos.le, hω_lt_pi⟩).mp hlt_θ]
    have hpsi_ge : -hayesLowerBound α ≤ hayesAuxPsi α ω := by
      simpa [hayesAuxPsi, hayesHopfCurve_hayesTheta hα] using
        (strictMonoOn_hayesAuxPsi α).monotoneOn ⟨hθ.1.le, hθ.2⟩ ⟨hω_pos.le, hω_lt_pi⟩ hω_ge
    linarith

private lemma exists_real_root_ge_of_nonpos {α β σ₀ : ℝ}
    (h0 : σ₀ - α - β * Real.exp (-σ₀) ≤ 0) (hσ₀ : 0 ≤ σ₀) :
    ∃ z : ℂ, hayesUnitCharFun α β z = 0 ∧ 0 ≤ z.re := by
  set M := σ₀ + |α| + |β| + 1
  have hM_ge : σ₀ ≤ M := by linarith [abs_nonneg α, abs_nonneg β]
  have hexp_M : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hβ_M : β * Real.exp (-M) ≤ |β| := le_trans
    (mul_le_mul_of_nonneg_right (le_abs_self β) (Real.exp_pos _).le)
    (by simpa using mul_le_mul_of_nonneg_left hexp_M (abs_nonneg β))
  have hcont : Continuous (fun σ : ℝ ↦ σ - α - β * Real.exp (-σ)) :=
    (continuous_id.sub continuous_const).sub
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  rcases intermediate_value_Icc hM_ge hcont.continuousOn ⟨h0, by linarith [le_abs_self α]⟩ with
    ⟨σ, hσ_mem, hσ_eq⟩
  dsimp only at hσ_eq; refine ⟨(σ : ℂ), ?_, by simp [le_trans hσ₀ hσ_mem.1]⟩
  rw [hayesUnitCharFun_apply]; simpa [Complex.ofReal_exp] using congrArg Complex.ofReal hσ_eq

private lemma exists_complex_root_of_hayesAuxPsi_lt {α β ω₁ : ℝ}
    (hω₁ : ω₁ ∈ Set.Ico 0 Real.pi) (hlt : hayesAuxPsi α ω₁ < -β)
    (hα_ge : (hayesHopfCurve ω₁).1 ≤ α) :
    ∃ z : ℂ, hayesUnitCharFun α β z = 0 ∧ 0 ≤ z.re := by
  rcases ((tendsto_atTop.mp (tendsto_hayesAuxPsi_pi α) (-β + 1)).and
    (Ioo_mem_nhdsLT hω₁.2)).exists with ⟨ω₂, hω₂_gt, hω₁₂, hω₂_pi⟩
  have hIcc : Set.Icc ω₁ ω₂ ⊆ Set.Ico 0 Real.pi :=
    fun t ht ↦ ⟨le_trans hω₁.1 ht.1, lt_of_le_of_lt ht.2 hω₂_pi⟩
  rcases intermediate_value_Icc hω₁₂.le ((continuousOn_hayesAuxPsi α).mono hIcc)
    ⟨hlt.le, by linarith⟩ with ⟨ω, hω_mem, hω_eq⟩
  have hω_gt : ω₁ < ω := lt_of_le_of_ne hω_mem.1 fun heq ↦ by rw [heq] at hlt; linarith
  have hω_Ioo : ω ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_lt hω₁.1 hω_gt, lt_of_le_of_lt hω_mem.2 hω₂_pi⟩
  have hf_lt := strictAntiOn_hayesHopfCurve_fst_Ico hω₁ ⟨hω_Ioo.1.le, hω_Ioo.2⟩ hω_gt
  dsimp only at hf_lt
  refine ⟨((α - (hayesHopfCurve ω).1 : ℝ) : ℂ) + Complex.I * (ω : ℂ),
    (hayesUnitCharFun_root_iff_hayesAuxPsi hω_Ioo).mpr ⟨rfl, hω_eq.symm⟩, ?_⟩
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]; linarith

/-- **Hayes' Characteristic Root-Location Theorem (1950)**, normalized unit-delay form:
every complex root of $\Delta_{\alpha,\beta}(z) = z - \alpha - \beta e^{-z} = 0$ has strictly
negative real part if and only if $\alpha < 1$ and $b(\alpha) < \beta < -\alpha$. -/
theorem forall_re_neg_of_hayesUnitCharFun_eq_zero_iff (α β : ℝ) :
    (∀ z : ℂ, hayesUnitCharFun α β z = 0 → z.re < 0) ↔
      α < 1 ∧ hayesLowerBound α < β ∧ β < -α := by
  constructor
  · intro hall; by_contra hnot
    have hexists : ∃ z : ℂ, hayesUnitCharFun α β z = 0 ∧ 0 ≤ z.re := by
      rcases lt_or_ge β (-α) with hβ_up | hβ_ge
      · rcases lt_or_ge α 1 with hα | hα_ge
        · have hβ_le : β ≤ hayesLowerBound α := le_of_not_gt fun hgt ↦ hnot ⟨hα, hgt, hβ_up⟩
          rcases eq_or_lt_of_le hβ_le with rfl | hβ_lt
          · have hθ := hayesTheta_mem_Ioo hα; have hcurve := hayesHopfCurve_hayesTheta hα
            rw [hayesHopfCurve_of_ne_zero hθ.1.ne', Prod.mk.injEq] at hcurve
            exact ⟨Complex.I * (hayesTheta α : ℂ), (hayesUnitCharFun_mul_I_eq_zero_iff hθ.1).mpr
              ⟨(Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne', hcurve.1.symm, hcurve.2.symm⟩, by simp⟩
          · have hθ := hayesTheta_mem_Ioo hα
            exact exists_complex_root_of_hayesAuxPsi_lt ⟨hθ.1.le, hθ.2⟩
              (by simp [hayesAuxPsi, hayesHopfCurve_hayesTheta hα]; linarith)
              (fst_hayesHopfCurve_hayesTheta_of_le_one hα.le).le
        · have hpos_negβ : 0 < -β := by linarith
          rcases le_or_gt (1 + Real.log (-β)) α with hlog_le | hlog_gt
          · set σ₀ := Real.log (-β); have hβ_ne : β ≠ 0 := by linarith
            have h0 : σ₀ - α - β * Real.exp (-σ₀) ≤ 0 := by
              rw [Real.exp_neg, Real.exp_log hpos_negβ]
              have hmul : β * (-β)⁻¹ = -1 := by field_simp [hβ_ne]
              linarith
            exact exists_real_root_ge_of_nonpos h0 (Real.log_pos (by linarith)).le
          · have hpsi0 : hayesAuxPsi α 0 < -β := by
              simp only [hayesAuxPsi, hayesHopfCurve_zero, neg_neg, one_mul]
              rw [← Real.exp_log hpos_negβ]; exact Real.exp_lt_exp.mpr (by linarith)
            exact exists_complex_root_of_hayesAuxPsi_lt ⟨le_rfl, Real.pi_pos⟩ hpsi0
              (by simpa using hα_ge)
      · exact exists_real_root_ge_of_nonpos (by simpa using (by linarith : 0 - α - β ≤ 0)) le_rfl
    rcases hexists with ⟨z, hz, hre⟩; linarith [hall z hz]
  · rintro ⟨hα, hβ_low, hβ_up⟩ z hz; by_contra hge; push Not at hge
    rcases le_or_gt 0 z.im with him | him
    · exact hayes_sufficiency_nonneg_im hα hβ_low hβ_up hz hge him
    · have hz_conj : hayesUnitCharFun α β (starRingEnd ℂ z) = 0 := by
        rw [hayesUnitCharFun_conj, hz, map_zero]
      exact hayes_sufficiency_nonneg_im hα hβ_low hβ_up hz_conj (by simpa using hge)
        (by simp; linarith)

/-- **Hayes' Characteristic Root-Location Theorem** for arbitrary positive delay $\tau > 0$:
every root of $\Delta_{\alpha,\beta,\tau}(z) = z - \alpha - \beta e^{-\tau z} = 0$ satisfies
$\mathrm{Re}(z) < 0$ iff $\tau \alpha < 1$ and $b(\tau \alpha) / \tau < \beta < -\alpha$. -/
theorem forall_re_neg_of_hayesCharFun_eq_zero_iff {α β τ : ℝ} (hτ : 0 < τ) :
    (∀ z : ℂ, hayesCharFun α β τ z = 0 → z.re < 0) ↔
      τ * α < 1 ∧ hayesLowerBound (τ * α) / τ < β ∧ β < -α := by
  have hequiv : (∀ z : ℂ, hayesCharFun α β τ z = 0 → z.re < 0) ↔
      (∀ w : ℂ, hayesUnitCharFun (τ * α) (τ * β) w = 0 → w.re < 0) := by
    constructor
    · intro hall w hw; have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      set z := (τ : ℂ)⁻¹ * w; have htz : (τ : ℂ) * z = w := mul_inv_cancel_left₀ hτc w
      have hz : hayesCharFun α β τ z = 0 := by
        rwa [hayesCharFun_eq_zero_iff_hayesUnitCharFun hτ, htz]
      have hre : w.re = τ * z.re := by rw [← htz]; simp
      rw [hre]; exact mul_neg_of_pos_of_neg hτ (hall z hz)
    · intro hall z hz
      have hw := hall ((τ : ℂ) * z) ((hayesCharFun_eq_zero_iff_hayesUnitCharFun hτ z).mp hz)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hw
      nlinarith
  rw [hequiv, forall_re_neg_of_hayesUnitCharFun_eq_zero_iff, div_lt_iff₀ hτ]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by nlinarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by nlinarith⟩⟩

/-- Every higher open Hopf branch $\mathcal{H}_n$ ($n \ge 1$) is disjoint from the closed Hayes
stability wedge $\{(\alpha, \beta) \in \mathbb{R}^2 : \alpha \le 1,\; b(\alpha) \le \beta \le
-\alpha\}$. -/
theorem disjoint_hayesHopfBranch_stabilityClosure {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (hayesHopfBranch n)
      {p : ℝ × ℝ | p.1 ≤ 1 ∧ hayesLowerBound p.1 ≤ p.2 ∧ p.2 ≤ -p.1} := by
  rw [Set.disjoint_iff]; rintro ⟨α, β⟩ ⟨⟨θ, hθ, hcurve⟩, ⟨hα_le, hβ_low, hβ_up⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_gt_pi : Real.pi < θ := lt_of_le_of_lt (by nlinarith [Real.pi_pos]) hθ.1
  have hinv := sq_snd_sub_sq_fst_hayesHopfCurve (Or.inr (sin_ne_zero_of_mem_branch hθ))
  rw [hcurve] at hinv; change β ^ 2 - α ^ 2 = θ ^ 2 at hinv
  rcases eq_or_lt_of_le hα_le with rfl | hα_lt
  · rw [hayesLowerBound_one] at hβ_low; have hβ_eq : β = -1 := by linarith
    rw [hβ_eq] at hinv; nlinarith [Real.pi_pos]
  · have habs := hayesLowerBound_lt_neg_abs hα_lt
    have hβ_abs : |β| ≤ -hayesLowerBound α := abs_le.mpr ⟨by linarith, by linarith [neg_le_abs α]⟩
    have hβ_sq : β ^ 2 ≤ hayesLowerBound α ^ 2 := by
      simpa [sq_abs] using (by nlinarith [abs_nonneg β] : |β| ^ 2 ≤ (-hayesLowerBound α) ^ 2)
    have hθ_α := hayesTheta_mem_Ioo hα_lt
    nlinarith [sq_hayesLowerBound hα_lt, hθ_α.1, hθ_α.2, Real.pi_pos]

/-- **Delay-independent stability cone**: whenever $|\beta| + \alpha < 0$, every characteristic root
of $\Delta_{\alpha,\beta,\tau}(z) = 0$ satisfies $\mathrm{Re}(z) < 0$ for every delay $\tau > 0$. -/
theorem re_neg_of_hayesCharFun_eq_zero_of_abs_add_neg {α β τ : ℝ} (hcone : |β| + α < 0)
    (hτ : 0 < τ) {z : ℂ} (hz : hayesCharFun α β τ z = 0) : z.re < 0 := by
  have hτα_neg : τ * α < 0 := mul_neg_of_pos_of_neg hτ (by linarith [abs_nonneg β])
  refine (forall_re_neg_of_hayesCharFun_eq_zero_iff hτ).mpr ⟨by linarith, ?_,
    by linarith [le_abs_self β]⟩ z hz
  rw [div_lt_iff₀ hτ]; have hb := hayesLowerBound_lt_neg_abs (by linarith : τ * α < 1)
  rw [abs_of_neg hτα_neg, neg_neg] at hb; nlinarith [neg_abs_le β]

/-! ### 5. Interior Witnesses and Boundary Sharpness Counterexamples -/

/-- Interior delay-dependent witness $(\alpha, \beta) = (0, -1)$: every root of $z + e^{-z} = 0$
lies strictly in the open left half-plane. -/
theorem re_neg_of_hayesUnitCharFun_zero_neg_one {z : ℂ} (hz : hayesUnitCharFun 0 (-1) z = 0) :
    z.re < 0 := by
  refine (forall_re_neg_of_hayesUnitCharFun_eq_zero_iff 0 (-1)).mpr ⟨by norm_num, ?_, by norm_num⟩
    z hz
  rw [hayesLowerBound_zero]; linarith [two_lt_pi_aux]

/-- Interior feedback-stabilization witness $(\alpha, \beta) = (1/2, -1)$: every root of
$z - 1/2 + e^{-z} = 0$ lies strictly in the open left half-plane. -/
theorem re_neg_of_hayesUnitCharFun_half_neg_one {z : ℂ}
    (hz : hayesUnitCharFun (1 / 2) (-1) z = 0) : z.re < 0 :=
  (forall_re_neg_of_hayesUnitCharFun_eq_zero_iff (1 / 2) (-1)).mpr
    ⟨by norm_num, hayesLowerBound_lt_neg_one (by norm_num), by norm_num⟩ z hz

/-- Lower Hopf-boundary sharpness witness $(\alpha, \beta) = (0, -\pi/2)$: $z = i\pi/2$ is a purely
imaginary root with $\mathrm{Re}(z) = 0$. -/
theorem hayesUnitCharFun_zero_neg_pi_div_two_root :
    hayesUnitCharFun 0 (-Real.pi / 2) (Complex.I * (Real.pi / 2 : ℝ)) = 0 ∧
      ¬ ∀ z : ℂ, hayesUnitCharFun 0 (-Real.pi / 2) z = 0 → z.re < 0 := by
  have hz : hayesUnitCharFun 0 (-Real.pi / 2) (Complex.I * (Real.pi / 2 : ℝ)) = 0 := by
    refine (hayesUnitCharFun_mul_I_eq_zero_iff (half_pos Real.pi_pos)).mpr ?_
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; exact ⟨one_ne_zero, by ring, by ring⟩
  exact ⟨hz, fun hall ↦ by have hlt := hall _ hz; simp at hlt⟩

/-- Bogdanov–Takens cusp boundary witness $(\alpha, \beta) = (1, -1)$: $z = 0$ is a root with
$\mathrm{Re}(0) = 0$. -/
theorem hayesUnitCharFun_one_neg_one_root :
    hayesUnitCharFun 1 (-1) 0 = 0 ∧
      ¬ ∀ z : ℂ, hayesUnitCharFun 1 (-1) z = 0 → z.re < 0 := by
  have hz := (hayesUnitCharFun_zero_eq_zero_iff 1 (-1)).mpr (by norm_num)
  exact ⟨hz, fun hall ↦ by have hlt := hall 0 hz; simp at hlt⟩
end HayesTheorem
end ODE
