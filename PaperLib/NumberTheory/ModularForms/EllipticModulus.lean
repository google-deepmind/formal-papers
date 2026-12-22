module

public import PaperLib.NumberTheory.ModularForms.CongruenceSturm
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.JacobiIdentity
public import PaperLib.NumberTheory.QSeries.ThetaProduct
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.NumberTheory.ModularForms.Derivative

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation

/-!
# Complex Elliptic Modulus, Real Jacobi $\lambda$-Parametrization, and Ramanujan's Formulas

This module develops the complex elliptic modulus domain $\Omega_{\mathrm{ell}} \subset \mathbb{C}$,
its real Jacobi $\lambda$-parametrization on $(0, \infty)$, Legendre's differential relation for
the period ratio, and Ramanujan's elliptic-function formulas for $E_2$, $E_4$, $E_6$, and the Hahn
level-$2$ forms along the elliptic period map $\tau(x) = i \mathcal{P}(x) / (2\pi)$:

1. **Cusp-function analyticity and theta bridge**: unit-disc analyticity and normalized-derivative
   chain rules for `UpperHalfPlane.cuspFunction 1` (covering `EisensteinSeries.E2`, `E₄`, `E₆`,
   `hahnE2Form`, `hahnQForm`, `hahnRForm`), together with the identification of
   `QSeries.thetaPhi` on the open unit disc with $\tau \mapsto \theta(2\tau)$.
2. **Real Jacobi $\lambda$-parametrization**: for $t > 0$,
   $\lambda(t) = 1 - (\vartheta_4(t) / \vartheta_3(t))^4 = (\vartheta_2(t) / \vartheta_3(t))^4$
   satisfies $K(\sqrt{\lambda(t)}) = \frac{\pi}{2}\vartheta_3(t)^2$,
   ${}_2F_1(1/2, 1/2; 1; \lambda(t)) = \vartheta_3(t)^2$,
   ${}_2F_1(1/2, 1/2; 1; 1 - \lambda(t)) = t\,\vartheta_3(t)^2$, strict antitone bijectivity
   $(0, \infty) \to (0, 1)$, and exact evaluation of the complex period ratio and nome at
   $\lambda(t)$.
3. **Complex elliptic domain and identity principle**: on the connected open component
   `ModularForm.ellipticDomain` containing $1/2$ (and all of $(0, 1)$), the elliptic scale
   ${}_2F_1(1/2, 1/2; 1; x)$, period ratio $\mathcal{P}(x)$, and nome $q(x) = e^{-\mathcal{P}(x)}$
   are analytic with $0 < \mathrm{Re}\,\mathcal{P}(x)$ and $\|q(x)\| < 1$, giving the upper
   half-plane lift `ModularForm.ellipticTau` with `qParam 1 (ellipticTau hx) = ellipticNome x`.
4. **Legendre's differential relation and Ramanujan's Eisenstein formulas**: differentiating
   $\mathcal{P}$ on $(0, 1)$ via `TauCeti.Real.legendre_relation` and extending analytically yields
   $\mathcal{P}'(x) = -(x (1 - x) S(x)^2)^{-1}$, $q'(x) = q(x) / (x (1 - x) S(x)^2)$,
   $\varphi(q(x))^2 = S(x)$, $\varphi(-q(x))^4 = (1 - x) S(x)^2$, and closed forms for
   $E_4(\tau(x))$, $E_6(\tau(x))$, $E_4(2\tau(x))$, $E_6(2\tau(x))$, and $E_2(\tau(x))$.

## Main declarations

- `UpperHalfPlane.analyticOnNhd_cuspFunction_ball_one`,
  `UpperHalfPlane.deriv_cuspFunction_qParam`,
  `UpperHalfPlane.cuspFunction_normalizedDerivOfComplex`,
  `ModularFormClass.analyticOnNhd_cuspFunction_ball_one`,
  `ModularForm.analyticOnNhd_cuspFunction_E₂`, `ModularForm.analyticOnNhd_cuspFunction_E₄`,
  `ModularForm.analyticOnNhd_cuspFunction_E₆`,
  `ModularForm.analyticOnNhd_cuspFunction_hahnE2Form`,
  `ModularForm.analyticOnNhd_cuspFunction_hahnQForm`,
  `ModularForm.analyticOnNhd_cuspFunction_hahnRForm`,
  `ModularForm.jacobiTheta_two_mul_eq_thetaPhi`,
  `ModularForm.jacobiTheta_two_mul_add_one_eq_thetaPhi_neg`, `QSeries.analyticOnNhd_thetaPhi`:
  unit-disc analyticity and normalized-derivative transport for cusp functions, Jacobi theta,
  and `QSeries.thetaPhi`.
- `ModularForm.ellipticScale`, `ModularForm.ellipticScale_def`,
  `ModularForm.ellipticPeriodRatio`, `ModularForm.ellipticPeriodRatio_def`,
  `ModularForm.ellipticNome`, `ModularForm.ellipticNome_def`, `ModularForm.ellipticNome_ne_zero`,
  `ModularForm.ellipticDomain`, `ModularForm.ellipticDomain_def`,
  `ModularForm.isOpen_ellipticDomain`, `ModularForm.isConnected_ellipticDomain`,
  `ModularForm.one_half_mem_ellipticDomain`, `ModularForm.mem_ellipticDomain_norm_lt_one`,
  `ModularForm.mem_ellipticDomain_one_sub_norm_lt_one`,
  `ModularForm.ellipticScale_ne_zero_of_mem`, `ModularForm.norm_ellipticNome_lt_one_of_mem`,
  `ModularForm.re_ellipticPeriodRatio_pos`, `ModularForm.ellipticNome_ne_zero_of_mem`,
  `ModularForm.ne_zero_of_mem_ellipticDomain`, `ModularForm.one_sub_ne_zero_of_mem_ellipticDomain`,
  `ModularForm.ofReal_mem_ellipticDomain`, `ModularForm.analyticOnNhd_ellipticScale`,
  `ModularForm.analyticOnNhd_ellipticPeriodRatio`, `ModularForm.analyticOnNhd_ellipticNome`,
  `ModularForm.eqOn_ellipticDomain_of_eqOn_Ioo`, `ModularForm.ellipticTau`,
  `ModularForm.coe_ellipticTau`, `ModularForm.qParam_one_I_mul_ellipticPeriodRatio_div`,
  `ModularForm.qParam_one_ellipticTau`.
- `Real.jacobiTheta₃_eq_thetaPhi`, `Real.jacobiTheta₄_eq_thetaPhi_neg`, `Real.ellipticLambda`,
  `Real.ellipticLambda_def`, `Real.ellipticLambda_eq_theta₂_div_jacobiTheta₃`,
  `Real.ellipticLambda_mem_Ioo`, `Real.ellipticLambda_inv`,
  `Real.legendreK_sqrt_ellipticLambda`, `Real.ordinaryHypergeometric_ellipticLambda`,
  `Real.ordinaryHypergeometric_one_sub_ellipticLambda`, `Real.tendsto_ellipticLambda_atTop`,
  `Real.tendsto_ellipticLambda_nhdsGT_zero`, `Real.continuousOn_ellipticLambda`,
  `Real.strictAntiOn_ellipticLambda`, `Real.exists_ellipticLambda_eq`, `Real.ellipticLambda_injOn`,
  `ModularForm.ellipticScale_ofReal_ellipticLambda`,
  `ModularForm.ellipticPeriodRatio_ofReal_ellipticLambda`,
  `ModularForm.ellipticNome_ofReal_ellipticLambda`, `ModularForm.ellipticTau_ofReal_ellipticLambda`.
- `ModularForm.deriv_ellipticPeriodRatio`, `ModularForm.deriv_ellipticNome`,
  `ModularForm.ellipticNome_mul_deriv_eq`, `ModularForm.thetaPhi_ellipticNome_sq`,
  `ModularForm.thetaPhi_neg_ellipticNome_pow_four`, `ModularForm.hahnE2Form_ellipticTau`,
  `ModularForm.hahnQForm_ellipticTau`, `ModularForm.hahnRForm_ellipticTau`,
  `ModularForm.E₄_ellipticTau`, `ModularForm.E₆_ellipticTau`,
  `ModularForm.E₄_two_mul_ellipticTau`, `ModularForm.E₆_two_mul_ellipticTau`,
  `ModularForm.E₂_ellipticTau`.

## Formalization notes

None.

## References

* Masato Kobayashi, *Applications of Ramanujan's work on Eisenstein series*, arXiv:2304.13978
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped Manifold MatrixGroups ModularForm Real NNReal UpperHalfPlane

/-! ### 1. Cusp-Function Analyticity, Normalized-Derivative Transport, and `QSeries.thetaPhi` -/

namespace UpperHalfPlane

/-- For any `1`-periodic holomorphic function `f : ℍ → ℂ` bounded at `i∞`, its cusp function
`cuspFunction 1 f` is complex analytic on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_cuspFunction_ball_one {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    AnalyticOnNhd ℂ (cuspFunction 1 f) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd).analyticOnNhd
    Metric.isOpen_ball

/-- Chain rule for `cuspFunction 1`: for any `1`-periodic function `f : ℍ → ℂ` holomorphic at
`τ : ℍ`, `qParam 1 τ * deriv (cuspFunction 1 f) (qParam 1 τ) = D f τ`. -/
theorem deriv_cuspFunction_qParam {f : ℍ → ℂ} {τ : ℍ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1)
    (hfhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f τ) :
    Function.Periodic.qParam 1 (τ : ℂ) *
        deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 (τ : ℂ)) =
      Derivative.normalizedDerivOfComplex f τ := by
  have hfC : DifferentiableAt ℂ (f ∘ ofComplex) (τ : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp hfhol
  have hc_diff : DifferentiableAt ℂ (cuspFunction 1 f) (Function.Periodic.qParam 1 (τ : ℂ)) :=
    Function.Periodic.differentiableAt_cuspFunction one_ne_zero hfper hfC
  have hq_deriv :
      HasDerivAt (Function.Periodic.qParam 1)
        (Function.Periodic.qParam 1 (τ : ℂ) * (2 * Real.pi * Complex.I)) (τ : ℂ) := by
    simpa only [Complex.ofReal_one, div_one] using TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
  have hcomp :
      HasDerivAt (fun w : ℂ ↦ cuspFunction 1 f (Function.Periodic.qParam 1 w))
        (deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 (τ : ℂ)) *
          (Function.Periodic.qParam 1 (τ : ℂ) * (2 * Real.pi * Complex.I)))
        (τ : ℂ) :=
    hc_diff.hasDerivAt.comp (τ : ℂ) hq_deriv
  have heq : (fun w : ℂ ↦ cuspFunction 1 f (Function.Periodic.qParam 1 w)) = f ∘ ofComplex := by
    funext w
    exact Function.Periodic.eq_cuspFunction one_ne_zero hfper w
  rw [heq] at hcomp
  rw [Derivative.normalizedDerivOfComplex, hcomp.deriv]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- On the open unit disc `Metric.ball (0 : ℂ) 1`, the cusp function of `D f` satisfies
`cuspFunction 1 (D f) q = q * deriv (cuspFunction 1 f) q`. -/
theorem cuspFunction_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    cuspFunction 1 (Derivative.normalizedDerivOfComplex f) q = q * deriv (cuspFunction 1 f) q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hzero : IsZeroAtImInfty (Derivative.normalizedDerivOfComplex f) :=
      Derivative.isZeroAtImInfty_normalizedDerivOfComplex hfhol hfbdd
    rw [UpperHalfPlane.IsZeroAtImInfty.cuspFunction_apply_zero hzero one_pos, zero_mul]
  · have hq_norm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    have him : 0 < (Function.Periodic.invQParam 1 q).im :=
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq_norm hq0
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, ofComplex_apply_of_im_pos him,
      ← deriv_cuspFunction_qParam hfper (hfhol τ), hqτ]

end UpperHalfPlane

namespace ModularFormClass

/-- For any modular form `f` with strict period `1`, `cuspFunction 1 f` is analytic on
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_cuspFunction_ball_one {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : F) [ModularFormClass F Γ k]
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) :
    AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction 1 f) (Metric.ball (0 : ℂ) 1) :=
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  UpperHalfPlane.analyticOnNhd_cuspFunction_ball_one
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ) (holo f) (bdd_at_infty f)

end ModularFormClass

namespace ModularForm

/-- The cusp function `cuspFunction 1 EisensteinSeries.E2` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_cuspFunction_E₂ :
    AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
      (Metric.ball (0 : ℂ) 1) :=
  UpperHalfPlane.analyticOnNhd_cuspFunction_ball_one EisensteinSeries.E2_periodic
    E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2

/-- The cusp function `cuspFunction 1 E₄` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_cuspFunction_E₄ :
    AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction 1 E₄) (Metric.ball (0 : ℂ) 1) :=
  ModularFormClass.analyticOnNhd_cuspFunction_ball_one E₄ one_mem_strictPeriods_SL

/-- The cusp function `cuspFunction 1 E₆` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_cuspFunction_E₆ :
    AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction 1 E₆) (Metric.ball (0 : ℂ) 1) :=
  ModularFormClass.analyticOnNhd_cuspFunction_ball_one E₆ one_mem_strictPeriods_SL

/-- The cusp function `cuspFunction 1 hahnE2Form` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_cuspFunction_hahnE2Form :
    AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction 1 hahnE2Form) (Metric.ball (0 : ℂ) 1) :=
  ModularFormClass.analyticOnNhd_cuspFunction_ball_one hahnE2Form
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)

/-- The cusp function `cuspFunction 1 hahnQForm` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_cuspFunction_hahnQForm :
    AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction 1 hahnQForm) (Metric.ball (0 : ℂ) 1) :=
  ModularFormClass.analyticOnNhd_cuspFunction_ball_one hahnQForm
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)

/-- The cusp function `cuspFunction 1 hahnRForm` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_cuspFunction_hahnRForm :
    AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction 1 hahnRForm) (Metric.ball (0 : ℂ) 1) :=
  ModularFormClass.analyticOnNhd_cuspFunction_ball_one hahnRForm
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)

private lemma natAbs_sq_cast_complex (k : ℤ) : ((k.natAbs ^ 2 : ℕ) : ℂ) = (k : ℂ) ^ 2 := by
  have hkZ : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  simpa only [Int.cast_natCast, Int.cast_pow] using congrArg (Int.cast : ℤ → ℂ) hkZ

/-- Bridge between Jacobi's $\theta(\tau) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 \tau}$ and
Ramanujan's $\varphi(q)$: for every $\tau \in \mathbb{H}$,
$\theta(2\tau) = \varphi(e^{2\pi i \tau})$. -/
theorem jacobiTheta_two_mul_eq_thetaPhi (τ : ℍ) :
    jacobiTheta (2 * (τ : ℂ)) = QSeries.thetaPhi (Function.Periodic.qParam 1 (τ : ℂ)) := by
  rw [jacobiTheta,
    ← (QSeries.hasSum_thetaPhi (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← exp_natCast_mul]
  congr 1; rw [natAbs_sq_cast_complex]; ring

/-- Alternating-sign bridge between Jacobi's $\theta$ and Ramanujan's $\varphi$: for every
$\tau \in \mathbb{H}$, $\theta(2\tau + 1) = \varphi(-e^{2\pi i \tau})$. -/
theorem jacobiTheta_two_mul_add_one_eq_thetaPhi_neg (τ : ℍ) :
    jacobiTheta (2 * (τ : ℂ) + 1) =
      QSeries.thetaPhi (-Function.Periodic.qParam 1 (τ : ℂ)) := by
  have hq : ‖-Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by
    rw [norm_neg]; exact Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  rw [jacobiTheta, ← (QSeries.hasSum_thetaPhi hq).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hneg : -Function.Periodic.qParam 1 (τ : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) + Real.pi * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Function.Periodic.qParam, Complex.ofReal_one,
      div_one]
    ring
  rw [hneg, ← exp_natCast_mul]
  congr 1; rw [natAbs_sq_cast_complex]; ring

end ModularForm

namespace QSeries

/-- Ramanujan's theta function `QSeries.thetaPhi` is complex analytic on the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_thetaPhi :
    AnalyticOnNhd ℂ (thetaPhi : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := by
  let f : ℍ → ℂ := fun τ ↦ jacobiTheta (2 * (τ : ℂ))
  have hf_per : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      dsimp only [f]
      simpa only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, mul_add, mul_one,
        add_comm] using jacobiTheta_two_add (2 * (τ : ℂ))
  have hf_hol : MDiff f := fun τ ↦ by
    rw [UpperHalfPlane.mdifferentiableAt_iff]
    have h2 : 0 < (2 * (τ : ℂ)).im := by
      simpa only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
        UpperHalfPlane.coe_im] using mul_pos two_pos τ.im_pos
    refine ((differentiableAt_jacobiTheta h2).comp (τ : ℂ)
      (differentiableAt_id.const_mul 2)).congr_of_eventuallyEq ?_
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [f, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hf_lim : Tendsto f UpperHalfPlane.atImInfty (𝓝 1) := by
    have hcomp : Tendsto (fun τ : ℍ ↦ 2 * (τ : ℂ)) UpperHalfPlane.atImInfty
        (comap Complex.im atTop) := by
      rw [tendsto_comap_iff]
      have him : Complex.im ∘ (fun τ : ℍ ↦ 2 * (τ : ℂ)) = fun τ : ℍ ↦ 2 * τ.im := by
        ext τ
        simp
      rw [him]
      have him_top : Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty atTop := tendsto_comap
      exact him_top.const_mul_atTop two_pos
    have hsub : (fun τ : ℂ ↦ jacobiTheta τ - 1) =O[comap Complex.im atTop]
        fun τ ↦ Real.exp (-Real.pi * τ.im) := isBigO_at_im_infty_jacobiTheta_sub_one
    have hexp : Tendsto (fun τ : ℂ ↦ Real.exp (-Real.pi * τ.im))
        (comap Complex.im atTop) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_comap.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
    have hlim0 : Tendsto jacobiTheta (comap Complex.im atTop) (𝓝 1) := by
      simpa using (hsub.trans_tendsto hexp).add_const 1
    exact hlim0.comp hcomp
  have hf_bdd : UpperHalfPlane.IsBoundedAtImInfty f := hf_lim.isBigO_one ℝ
  have hc_an : AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction 1 f) (Metric.ball (0 : ℂ) 1) :=
    UpperHalfPlane.analyticOnNhd_cuspFunction_ball_one hf_per hf_hol hf_bdd
  have hc0 : UpperHalfPlane.cuspFunction 1 f 0 = 1 := by
    rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
      (hc_an 0 (Metric.mem_ball_self zero_lt_one)) hf_per]
    exact hf_lim.limUnder_eq
  intro q hq
  refine (hc_an q hq).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hq] with z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hc0, thetaPhi_zero]
  · have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have him : 0 < (Function.Periodic.invQParam 1 z).im :=
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hz_norm hz0
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 z, him⟩
    have hzτ : Function.Periodic.qParam 1 (τ : ℂ) = z :=
      Function.Periodic.qParam_right_inv one_ne_zero hz0
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hz0,
      UpperHalfPlane.ofComplex_apply_of_im_pos him]
    change f τ = thetaPhi z
    rw [← hzτ]
    exact ModularForm.jacobiTheta_two_mul_eq_thetaPhi τ

end QSeries

/-! ### 2. Complex Elliptic Scale, Period Ratio, and Nome -/

namespace ModularForm

/-- The complex elliptic hypergeometric scale function $S(x) = {}_2F_1(1/2, 1/2; 1; x)$. -/
def ellipticScale (x : ℂ) : ℂ := ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) 1 x

/-- Definitional unfolding of `ModularForm.ellipticScale`. -/
lemma ellipticScale_def (x : ℂ) :
    ellipticScale x = ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) 1 x := rfl

/-- The complex elliptic period ratio
$\mathcal{P}(x) = \pi\,{}_2F_1(1/2, 1/2; 1; 1 - x) / {}_2F_1(1/2, 1/2; 1; x)$. -/
def ellipticPeriodRatio (x : ℂ) : ℂ := Real.pi * ellipticScale (1 - x) / ellipticScale x

/-- Definitional unfolding of `ModularForm.ellipticPeriodRatio`. -/
lemma ellipticPeriodRatio_def (x : ℂ) :
    ellipticPeriodRatio x = Real.pi * ellipticScale (1 - x) / ellipticScale x := rfl

/-- The complex elliptic nome $q(x) = \exp(-\mathcal{P}(x))$. -/
def ellipticNome (x : ℂ) : ℂ := Complex.exp (-ellipticPeriodRatio x)

/-- Definitional unfolding of `ModularForm.ellipticNome`. -/
lemma ellipticNome_def (x : ℂ) :
    ellipticNome x = Complex.exp (-ellipticPeriodRatio x) := rfl

/-- The complex elliptic nome `ModularForm.ellipticNome` never vanishes. -/
theorem ellipticNome_ne_zero (x : ℂ) : ellipticNome x ≠ 0 := by
  rw [ellipticNome_def]
  exact Complex.exp_ne_zero _

/-- Analyticity of `ModularForm.ellipticScale` on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_ellipticScale_ball :
    AnalyticOnNhd ℂ ellipticScale (Metric.ball (0 : ℂ) 1) :=
  TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1

private lemma ofReal_ascPochhammer_eval (r : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, ih]

private lemma ellipticScale_ofReal {t : ℝ} (ht : |t| < 1) :
    ellipticScale (t : ℂ) = ((ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 t : ℝ) : ℂ) := by
  rw [ellipticScale_def]
  have htR : ‖t‖ < 1 := by simpa only [Real.norm_eq_abs] using ht
  have htC : ‖(t : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht
  have hsumR := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 htR
  have hsumC := hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) 1 htC
  have hsum_cast := Complex.ofRealCLM.hasSum hsumR
  simp only [Complex.ofRealCLM_apply] at hsum_cast
  refine hsumC.unique ?_
  refine hsum_cast.congr_fun fun n ↦ ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ordinaryHypergeometricCoefficient,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  have h1 : ((1 : ℝ) : ℂ) = (1 : ℂ) := rfl
  rw [ofReal_ascPochhammer_eval, ofReal_ascPochhammer_eval, h12, h1]

end ModularForm

/-! ### 3. Real Jacobi $\lambda$-Parametrization on $(0, \infty)$ -/

namespace Real

private lemma natAbs_sq_cast_real (k : ℤ) : ((k.natAbs ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
  have hkZ : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  simpa only [Int.cast_natCast, Int.cast_pow] using congrArg (Int.cast : ℤ → ℝ) hkZ

private lemma neg_one_pow_natAbs_sq (k : ℤ) :
    (-1 : ℝ) ^ (k.natAbs ^ 2) = (-1 : ℝ) ^ k := by
  have hpar (n : ℕ) : (-1 : ℝ) ^ (n ^ 2) = (-1 : ℝ) ^ n := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m) ^ 2 = 2 * (2 * m ^ 2) by ring, show m + m = 2 * m by ring]; simp [pow_mul]
    · rw [show (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 by ring]; simp [pow_add, pow_mul]
  rw [hpar k.natAbs]
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast,
      ← inv_pow, inv_neg, inv_one]

/-- Bridge between `Real.jacobiTheta₃` and `QSeries.thetaPhi` for $t > 0$:
$\vartheta_3(t) = \varphi(e^{-\pi t})$. -/
theorem jacobiTheta₃_eq_thetaPhi {t : ℝ} (ht : 0 < t) :
    jacobiTheta₃ t = QSeries.thetaPhi (Real.exp (-Real.pi * t)) := by
  have hq : ‖Real.exp (-Real.pi * t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  refine (hasSum_jacobiTheta₃ ht).unique ((QSeries.hasSum_thetaPhi hq).congr_fun fun k ↦ ?_)
  rw [← exp_natCast_mul]; congr 1; rw [natAbs_sq_cast_real]; ring

/-- Bridge between `Real.jacobiTheta₄` and `QSeries.thetaPhi` at negative nome for $t > 0$:
$\vartheta_4(t) = \varphi(-e^{-\pi t})$. -/
theorem jacobiTheta₄_eq_thetaPhi_neg {t : ℝ} (ht : 0 < t) :
    jacobiTheta₄ t = QSeries.thetaPhi (-Real.exp (-Real.pi * t)) := by
  have hq : ‖-Real.exp (-Real.pi * t)‖ < 1 := by
    rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  refine (hasSum_jacobiTheta₄ ht).unique ((QSeries.hasSum_thetaPhi hq).congr_fun fun k ↦ ?_)
  rw [neg_eq_neg_one_mul (Real.exp (-Real.pi * t)), mul_pow, ← exp_natCast_mul,
    neg_one_pow_natAbs_sq]
  congr 2; rw [natAbs_sq_cast_real]; ring

/-- Jacobi's real elliptic modular $\lambda$-function
$\lambda(t) = 1 - (\vartheta_4(t) / \vartheta_3(t))^4$ on $(0, \infty)$. -/
def ellipticLambda (t : ℝ) : ℝ := 1 - (jacobiTheta₄ t / jacobiTheta₃ t) ^ 4

/-- Definitional unfolding of `Real.ellipticLambda`. -/
lemma ellipticLambda_def (t : ℝ) :
    ellipticLambda t = 1 - (jacobiTheta₄ t / jacobiTheta₃ t) ^ 4 := rfl

/-- Ratio form $\lambda(t) = (\vartheta_2(t) / \vartheta_3(t))^4$ for $t > 0$ via Jacobi's
quartic identity. -/
theorem ellipticLambda_eq_theta₂_div_jacobiTheta₃ {t : ℝ} (ht : 0 < t) :
    ellipticLambda t = (theta₂ t / jacobiTheta₃ t) ^ 4 := by
  have h3_ne : jacobiTheta₃ t ≠ 0 := (jacobiTheta₃_pos ht).ne'
  rw [ellipticLambda_def]
  field_simp [h3_ne]
  linear_combination -theta₂_pow_four_add_jacobiTheta₄_pow_four ht

/-- For every $t > 0$, $\lambda(t) \in (0, 1)$. -/
theorem ellipticLambda_mem_Ioo {t : ℝ} (ht : 0 < t) : ellipticLambda t ∈ Set.Ioo 0 1 := by
  have h3 : 0 < jacobiTheta₃ t := jacobiTheta₃_pos ht
  have h4 : 0 < jacobiTheta₄ t := jacobiTheta₄_pos ht
  have hlt : jacobiTheta₄ t < jacobiTheta₃ t := jacobiTheta₄_lt_jacobiTheta₃ ht
  have hr_pos : 0 < jacobiTheta₄ t / jacobiTheta₃ t := div_pos h4 h3
  have hr_lt : jacobiTheta₄ t / jacobiTheta₃ t < 1 := (div_lt_one h3).mpr hlt
  have hpow_pos : 0 < (jacobiTheta₄ t / jacobiTheta₃ t) ^ 4 := pow_pos hr_pos 4
  have hpow_lt : (jacobiTheta₄ t / jacobiTheta₃ t) ^ 4 < 1 :=
    pow_lt_one₀ hr_pos.le hr_lt (by decide)
  rw [ellipticLambda_def]
  exact ⟨sub_pos.mpr hpow_lt, sub_lt_self 1 hpow_pos⟩

/-- Modular inversion of $\lambda$: for every $t > 0$, $\lambda(1 / t) = 1 - \lambda(t)$. -/
theorem ellipticLambda_inv {t : ℝ} (ht : 0 < t) :
    ellipticLambda (1 / t) = 1 - ellipticLambda t := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  rw [ellipticLambda_def, ellipticLambda_eq_theta₂_div_jacobiTheta₃ ht,
    jacobiTheta₄_one_div ht, jacobiTheta₃_inv ht]
  congr 2
  field_simp [hsqrt_ne]

/-- Gauss's AGM evaluation of the complete elliptic integral of the first kind at modulus
$k = \sqrt{\lambda(t)}$: for every $t > 0$,
$K(\sqrt{\lambda(t)}) = \frac{\pi}{2}\vartheta_3(t)^2$. -/
theorem legendreK_sqrt_ellipticLambda {t : ℝ} (ht : 0 < t) :
    TauCeti.Real.legendreK (Real.sqrt (ellipticLambda t)) =
      Real.pi / 2 * jacobiTheta₃ t ^ 2 := by
  have hlam := ellipticLambda_mem_Ioo ht
  have hk2 : Real.sqrt (ellipticLambda t) ^ 2 < 1 := by
    rw [Real.sq_sqrt hlam.1.le]
    exact hlam.2
  have h3_pos : 0 < jacobiTheta₃ t := jacobiTheta₃_pos ht
  have h4_pos : 0 < jacobiTheta₄ t := jacobiTheta₄_pos ht
  have hcomp :
      Real.sqrt (1 - Real.sqrt (ellipticLambda t) ^ 2) =
        jacobiTheta₄ t ^ 2 / jacobiTheta₃ t ^ 2 := by
    rw [Real.sq_sqrt hlam.1.le, ellipticLambda_def, sub_sub_cancel,
      show (jacobiTheta₄ t / jacobiTheta₃ t) ^ 4 = (jacobiTheta₄ t ^ 2 / jacobiTheta₃ t ^ 2) ^ 2 by
        ring,
      Real.sqrt_sq (by positivity)]
  rw [TauCeti.Real.legendreK_eq_pi_div_two_mul_agm hk2, hcomp]
  set a : ℝ≥0 := (jacobiTheta₃ t ^ 2).toNNReal
  set b : ℝ≥0 := (jacobiTheta₄ t ^ 2).toNNReal
  have ha_coe : (a : ℝ) = jacobiTheta₃ t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hb_coe : (b : ℝ) = jacobiTheta₄ t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have ha_pos : 0 < a := NNReal.coe_pos.mp (by rw [ha_coe]; positivity)
  have hba : (jacobiTheta₄ t ^ 2 / jacobiTheta₃ t ^ 2).toNNReal = b / a := by
    ext
    rw [Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (sq_nonneg _)), NNReal.coe_div, ha_coe,
      hb_coe]
  have hagm : NNReal.agm a b = 1 := agm_jacobiTheta₃_sq_jacobiTheta₄_sq ht
  have hmul_nn : a * NNReal.agm 1 (b / a) = 1 := by
    calc
      a * NNReal.agm 1 (b / a)
        = NNReal.agm (a * 1) (a * (b / a)) := NNReal.agm_mul_distrib.symm
      _ = NNReal.agm a b := by rw [mul_one, mul_div_cancel₀ _ ha_pos.ne']
      _ = 1 := hagm
  have hmul_real : (a : ℝ) * (NNReal.agm 1 (b / a) : ℝ) = 1 := by
    have h := congr_arg (fun z : ℝ≥0 ↦ (z : ℝ)) hmul_nn
    simpa only [NNReal.coe_mul, NNReal.coe_one] using h
  rw [hba]
  have hM_ne : (NNReal.agm 1 (b / a) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul_real
    norm_num at hmul_real
  field_simp [hM_ne]
  rw [← ha_coe]
  linarith [hmul_real]

/-- Hypergeometric evaluation at $\lambda(t)$: for every $t > 0$,
${}_2F_1(1/2, 1/2; 1; \lambda(t)) = \vartheta_3(t)^2$. -/
theorem ordinaryHypergeometric_ellipticLambda {t : ℝ} (ht : 0 < t) :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (ellipticLambda t) = jacobiTheta₃ t ^ 2 := by
  have hlam := ellipticLambda_mem_Ioo ht
  have hk2 : Real.sqrt (ellipticLambda t) ^ 2 < 1 := by
    rw [Real.sq_sqrt hlam.1.le]
    exact hlam.2
  have hK := legendreK_sqrt_ellipticLambda ht
  rw [TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk2, Real.sq_sqrt hlam.1.le] at hK
  exact mul_left_cancel₀ (by positivity : Real.pi / 2 ≠ 0) hK

/-- Hypergeometric evaluation at $1 - \lambda(t)$: for every $t > 0$,
${}_2F_1(1/2, 1/2; 1; 1 - \lambda(t)) = t\,\vartheta_3(t)^2$. -/
theorem ordinaryHypergeometric_one_sub_ellipticLambda {t : ℝ} (ht : 0 < t) :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (1 - ellipticLambda t) =
      t * jacobiTheta₃ t ^ 2 := by
  rw [← ellipticLambda_inv ht, ordinaryHypergeometric_ellipticLambda (one_div_pos.mpr ht),
    jacobiTheta₃_inv ht, mul_pow, Real.sq_sqrt ht.le]

private lemma tendsto_jacobiTheta₄_atTop : Tendsto jacobiTheta₄ atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 2 * jacobiTheta₃ (4 * x) - jacobiTheta₃ x) atTop (𝓝 1) := by
    have h4 : Tendsto (fun x : ℝ ↦ jacobiTheta₃ (4 * x)) atTop (𝓝 1) :=
      tendsto_jacobiTheta₃_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    simpa only [mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using
      (h4.const_mul 2).sub tendsto_jacobiTheta₃_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  linarith [jacobiTheta₃_add_jacobiTheta₄ hx]

/-- Limit $\lim_{t \to +\infty} \lambda(t) = 0$. -/
theorem tendsto_ellipticLambda_atTop : Tendsto ellipticLambda atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ jacobiTheta₄ t / jacobiTheta₃ t) atTop (𝓝 1) := by
    have h := tendsto_jacobiTheta₄_atTop.div tendsto_jacobiTheta₃_atTop one_ne_zero
    rw [div_one] at h
    exact h
  have hlim :
      Tendsto (fun t : ℝ ↦ (1 : ℝ) - (jacobiTheta₄ t / jacobiTheta₃ t) ^ 4) atTop (𝓝 0) := by
    simpa only [one_pow, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv.pow 4)
  exact hlim.congr fun t ↦ (ellipticLambda_def t).symm

/-- Right-hand limit $\lim_{t \to 0^+} \lambda(t) = 1$. -/
theorem tendsto_ellipticLambda_nhdsGT_zero : Tendsto ellipticLambda (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hinv : Tendsto (fun t : ℝ ↦ (1 : ℝ) - ellipticLambda (1 / t)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_apply, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ellipticLambda_atTop.comp h1)
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [ellipticLambda_inv ht]
  ring

/-- Continuity of `Real.ellipticLambda` on $(0, \infty)$. -/
theorem continuousOn_ellipticLambda : ContinuousOn ellipticLambda (Set.Ioi 0) := by
  have h3 : ContinuousOn jacobiTheta₃ (Set.Ioi 0) := contDiffOn_jacobiTheta₃.continuousOn
  have h4 : ContinuousOn jacobiTheta₄ (Set.Ioi 0) := by
    have h4x :
        ContinuousOn (fun x : ℝ ↦ 2 * jacobiTheta₃ (4 * x) - jacobiTheta₃ x) (Set.Ioi 0) := by
      refine (ContinuousOn.const_mul ?_ 2).sub h3
      exact h3.comp (continuous_const.mul continuous_id).continuousOn
        fun x hx ↦ mul_pos (by norm_num) hx
    refine h4x.congr fun x hx ↦ ?_
    linarith [jacobiTheta₃_add_jacobiTheta₄ hx]
  have hdiv : ContinuousOn (fun t : ℝ ↦ jacobiTheta₄ t / jacobiTheta₃ t) (Set.Ioi 0) :=
    h4.div h3 fun t ht ↦ (jacobiTheta₃_pos ht).ne'
  refine ((continuousOn_const (c := (1 : ℝ))).sub (hdiv.pow 4)).congr fun t _ ↦ ?_
  exact (ellipticLambda_def t).symm

private lemma strictAntiOn_jacobiTheta₃ : StrictAntiOn jacobiTheta₃ (Set.Ioi 0) := by
  have hpsi : StrictAntiOn riemannPsi (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) contDiffOn_riemannPsi.continuousOn
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    exact deriv_riemannPsi_neg hx
  intro a ha b hb hab
  rw [jacobiTheta₃_eq_one_add_two_mul_riemannPsi ha, jacobiTheta₃_eq_one_add_two_mul_riemannPsi hb]
  linarith [hpsi ha hb hab]

/-- Strict antitonicity of `Real.ellipticLambda` on $(0, \infty)$. -/
theorem strictAntiOn_ellipticLambda : StrictAntiOn ellipticLambda (Set.Ioi 0) := by
  intro a ha b hb hab
  have halam := ellipticLambda_mem_Ioo ha
  have hblam := ellipticLambda_mem_Ioo hb
  have h3lt : jacobiTheta₃ b < jacobiTheta₃ a := strictAntiOn_jacobiTheta₃ ha hb hab
  have hKlt :
      TauCeti.Real.legendreK (Real.sqrt (ellipticLambda b)) <
        TauCeti.Real.legendreK (Real.sqrt (ellipticLambda a)) := by
    rw [legendreK_sqrt_ellipticLambda hb, legendreK_sqrt_ellipticLambda ha]
    have hsq : jacobiTheta₃ b ^ 2 < jacobiTheta₃ a ^ 2 := by
      nlinarith [jacobiTheta₃_pos hb, jacobiTheta₃_pos ha]
    nlinarith [Real.pi_pos]
  have ha_mem : Real.sqrt (ellipticLambda a) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt halam.1.le halam.2⟩
  have hb_mem : Real.sqrt (ellipticLambda b) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hblam.1.le hblam.2⟩
  have hsqrt_lt : Real.sqrt (ellipticLambda b) < Real.sqrt (ellipticLambda a) := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hKlt
      exact lt_irrefl _ hKlt
    · exact (lt_asymm hKlt) (TauCeti.Real.strictMonoOn_legendreK ha_mem hb_mem hlt)
  by_contra hle
  push Not at hle
  exact (Real.sqrt_le_sqrt hle).not_gt hsqrt_lt

/-- Injectivity of `Real.ellipticLambda` on $(0, \infty)$. -/
theorem ellipticLambda_injOn : Set.InjOn ellipticLambda (Set.Ioi 0) :=
  strictAntiOn_ellipticLambda.injOn

/-- Surjectivity of `Real.ellipticLambda : (0, ∞) → (0, 1)` via the intermediate value theorem. -/
theorem exists_ellipticLambda_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t > 0, ellipticLambda t = x := by
  have ha_ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), x < ellipticLambda a :=
    tendsto_ellipticLambda_nhdsGT_zero.eventually (Ioi_mem_nhds hx.2)
  obtain ⟨a, hax, ha0⟩ := (ha_ev.and self_mem_nhdsWithin).exists
  have hb_ev : ∀ᶠ b in atTop, ellipticLambda b < x ∧ a < b :=
    (tendsto_ellipticLambda_atTop.eventually (Iio_mem_nhds hx.1)).and (eventually_gt_atTop a)
  obtain ⟨b, hbx, hab⟩ := hb_ev.exists
  have hcont : ContinuousOn ellipticLambda (Set.Icc a b) :=
    continuousOn_ellipticLambda.mono fun y hy ↦ lt_of_lt_of_le ha0 hy.1
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hbx.le, hax.le⟩
  exact ⟨t, lt_of_lt_of_le ha0 ht_mem.1, ht_eq⟩

end Real

namespace ModularForm

/-- Bridge evaluation of `ModularForm.ellipticScale` at `(Real.ellipticLambda t : ℂ)` for $t > 0$:
`ellipticScale (Real.ellipticLambda t : ℂ) = (Real.jacobiTheta₃ t ^ 2 : ℂ)`. -/
theorem ellipticScale_ofReal_ellipticLambda {t : ℝ} (ht : 0 < t) :
    ellipticScale (Real.ellipticLambda t : ℂ) = (Real.jacobiTheta₃ t ^ 2 : ℂ) := by
  have hlam := Real.ellipticLambda_mem_Ioo ht
  rw [ellipticScale_ofReal (abs_lt.mpr ⟨by linarith [hlam.1], hlam.2⟩),
    Real.ordinaryHypergeometric_ellipticLambda ht]
  push_cast
  rfl

private theorem ellipticScale_one_sub_ofReal_ellipticLambda {t : ℝ} (ht : 0 < t) :
    ellipticScale (1 - (Real.ellipticLambda t : ℂ)) = (t * Real.jacobiTheta₃ t ^ 2 : ℂ) := by
  have hlam := Real.ellipticLambda_mem_Ioo ht
  have h1sub : (1 : ℂ) - (Real.ellipticLambda t : ℂ) = ((1 - Real.ellipticLambda t : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h1sub, ellipticScale_ofReal (abs_lt.mpr ⟨by linarith [hlam.2], by linarith [hlam.1]⟩),
    Real.ordinaryHypergeometric_one_sub_ellipticLambda ht]
  push_cast
  rfl

/-- Bridge evaluation of `ModularForm.ellipticPeriodRatio` at `(Real.ellipticLambda t : ℂ)` for
$t > 0$: `ellipticPeriodRatio (Real.ellipticLambda t : ℂ) = (Real.pi * t : ℂ)`. -/
theorem ellipticPeriodRatio_ofReal_ellipticLambda {t : ℝ} (ht : 0 < t) :
    ellipticPeriodRatio (Real.ellipticLambda t : ℂ) = (Real.pi * t : ℂ) := by
  have h3 : (Real.jacobiTheta₃ t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.jacobiTheta₃_pos ht).ne'
  rw [ellipticPeriodRatio_def, ellipticScale_one_sub_ofReal_ellipticLambda ht,
    ellipticScale_ofReal_ellipticLambda ht]
  field_simp [h3]

/-- Bridge evaluation of `ModularForm.ellipticNome` at `(Real.ellipticLambda t : ℂ)` for $t > 0$:
`ellipticNome (Real.ellipticLambda t : ℂ) = (Real.exp (-Real.pi * t) : ℂ)`. -/
theorem ellipticNome_ofReal_ellipticLambda {t : ℝ} (ht : 0 < t) :
    ellipticNome (Real.ellipticLambda t : ℂ) = (Real.exp (-Real.pi * t) : ℂ) := by
  rw [ellipticNome_def, ellipticPeriodRatio_ofReal_ellipticLambda ht, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-! ### 4. Complex Elliptic Domain, Analyticity, Identity Principle, and `ellipticTau` -/

/-- The connected complex elliptic modulus domain containing `1 / 2` inside the region where
`‖x‖ < 1`, `‖1 - x‖ < 1`, `ellipticScale x ≠ 0`, and `‖ellipticNome x‖ < 1`. -/
def ellipticDomain : Set ℂ :=
  connectedComponentIn
    {x : ℂ | ‖x‖ < 1 ∧ ‖1 - x‖ < 1 ∧ ellipticScale x ≠ 0 ∧ ‖ellipticNome x‖ < 1}
    (1 / 2 : ℂ)

/-- Definitional unfolding of `ModularForm.ellipticDomain`. -/
lemma ellipticDomain_def :
    ellipticDomain =
      connectedComponentIn
        {x : ℂ | ‖x‖ < 1 ∧ ‖1 - x‖ < 1 ∧ ellipticScale x ≠ 0 ∧ ‖ellipticNome x‖ < 1}
        (1 / 2 : ℂ) := rfl

private lemma isOpen_ellipticBaseSet :
    IsOpen {x : ℂ | ‖x‖ < 1 ∧ ‖1 - x‖ < 1 ∧ ellipticScale x ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx0 : x ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hx.1
  have hx1 : 1 - x ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hx.2.1
  have hc : ContinuousAt ellipticScale x :=
    (analyticOnNhd_ellipticScale_ball x hx0).continuousAt
  have h1open : IsOpen ((fun w : ℂ ↦ 1 - w) ⁻¹' Metric.ball (0 : ℂ) 1) :=
    Metric.isOpen_ball.preimage (continuous_const.sub continuous_id)
  filter_upwards [Metric.isOpen_ball.mem_nhds hx0, h1open.mem_nhds hx1,
    hc.eventually_ne hx.2.2] with y hy0 hy1 hyne
  exact ⟨mem_ball_zero_iff.mp hy0, mem_ball_zero_iff.mp hy1, hyne⟩

private lemma analyticOnNhd_ellipticPeriodRatio_base :
    AnalyticOnNhd ℂ ellipticPeriodRatio
      {x : ℂ | ‖x‖ < 1 ∧ ‖1 - x‖ < 1 ∧ ellipticScale x ≠ 0} := by
  intro x hx
  have hs : AnalyticAt ℂ ellipticScale x :=
    analyticOnNhd_ellipticScale_ball x (mem_ball_zero_iff.mpr hx.1)
  have hs1 : AnalyticAt ℂ (fun w ↦ ellipticScale (1 - w)) x :=
    (analyticOnNhd_ellipticScale_ball (1 - x) (mem_ball_zero_iff.mpr hx.2.1)).comp
      (analyticAt_const.sub analyticAt_id)
  exact ((analyticAt_const.mul hs1).div hs hx.2.2).congr
    (Eventually.of_forall fun w ↦ (ellipticPeriodRatio_def w).symm)

private lemma analyticOnNhd_ellipticNome_base :
    AnalyticOnNhd ℂ ellipticNome {x : ℂ | ‖x‖ < 1 ∧ ‖1 - x‖ < 1 ∧ ellipticScale x ≠ 0} := by
  intro x hx
  have hp : AnalyticAt ℂ ellipticPeriodRatio x := analyticOnNhd_ellipticPeriodRatio_base x hx
  exact hp.neg.cexp.congr (Eventually.of_forall fun w ↦ (ellipticNome_def w).symm)

private lemma isOpen_ellipticAmbientSet :
    IsOpen {x : ℂ | ‖x‖ < 1 ∧ ‖1 - x‖ < 1 ∧ ellipticScale x ≠ 0 ∧ ‖ellipticNome x‖ < 1} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx_base : x ∈ {w : ℂ | ‖w‖ < 1 ∧ ‖1 - w‖ < 1 ∧ ellipticScale w ≠ 0} :=
    ⟨hx.1, hx.2.1, hx.2.2.1⟩
  have hcont : ContinuousAt (fun w ↦ ‖ellipticNome w‖) x :=
    (analyticOnNhd_ellipticNome_base x hx_base).continuousAt.norm
  filter_upwards [isOpen_ellipticBaseSet.mem_nhds hx_base,
    hcont.eventually (Iio_mem_nhds hx.2.2.2)] with y hy_base hy_norm
  exact ⟨hy_base.1, hy_base.2.1, hy_base.2.2, hy_norm⟩

private lemma ofReal_mem_ellipticAmbientSet {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ {x : ℂ | ‖x‖ < 1 ∧ ‖1 - x‖ < 1 ∧ ellipticScale x ≠ 0 ∧ ‖ellipticNome x‖ < 1} := by
  obtain ⟨s, hs, rfl⟩ := Real.exists_ellipticLambda_eq ht
  have hlam := Real.ellipticLambda_mem_Ioo hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam.1] using hlam.2
  · rw [show (1 : ℂ) - (Real.ellipticLambda s : ℂ) = ((1 - Real.ellipticLambda s : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlam.2)]
    linarith [hlam.1]
  · rw [ellipticScale_ofReal_ellipticLambda hs]
    exact_mod_cast pow_ne_zero 2 (Real.jacobiTheta₃_pos hs).ne'
  · rw [ellipticNome_ofReal_ellipticLambda hs, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]

/-- `ModularForm.ellipticDomain` is an open subset of `ℂ`. -/
theorem isOpen_ellipticDomain : IsOpen ellipticDomain := by
  rw [ellipticDomain_def]
  exact isOpen_ellipticAmbientSet.connectedComponentIn

/-- `1 / 2` lies in `ModularForm.ellipticDomain`. -/
theorem one_half_mem_ellipticDomain : (1 / 2 : ℂ) ∈ ellipticDomain := by
  rw [ellipticDomain_def]
  have hhalf := ofReal_mem_ellipticAmbientSet (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    mem_connectedComponentIn hhalf

/-- `ModularForm.ellipticDomain` is connected. -/
theorem isConnected_ellipticDomain : IsConnected ellipticDomain := by
  rw [ellipticDomain_def]
  exact isConnected_connectedComponentIn_iff.mpr <| by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      ofReal_mem_ellipticAmbientSet (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩

/-- Every real number `t ∈ (0, 1)` lies in `ModularForm.ellipticDomain`. -/
theorem ofReal_mem_ellipticDomain {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ ellipticDomain := by
  have hsub : ((↑) : ℝ → ℂ) '' Set.Ioo (0 : ℝ) 1 ⊆ ellipticDomain := by
    rw [ellipticDomain_def]
    refine ((isPreconnected_Ioo (a := (0 : ℝ)) (b := (1 : ℝ))).image Complex.ofReal
      Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn ?_ ?_
    · exact ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, by push_cast; rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ofReal_mem_ellipticAmbientSet hu
  exact hsub ⟨t, ht, rfl⟩

/-- Every `x ∈ ellipticDomain` satisfies `‖x‖ < 1`. -/
theorem mem_ellipticDomain_norm_lt_one {x : ℂ} (hx : x ∈ ellipticDomain) : ‖x‖ < 1 := by
  rw [ellipticDomain_def] at hx
  exact (connectedComponentIn_subset _ (1 / 2 : ℂ) hx).1

/-- Every `x ∈ ellipticDomain` satisfies `‖1 - x‖ < 1`. -/
theorem mem_ellipticDomain_one_sub_norm_lt_one {x : ℂ} (hx : x ∈ ellipticDomain) :
    ‖1 - x‖ < 1 := by
  rw [ellipticDomain_def] at hx
  exact (connectedComponentIn_subset _ (1 / 2 : ℂ) hx).2.1

/-- Every `x ∈ ellipticDomain` satisfies `ellipticScale x ≠ 0`. -/
theorem ellipticScale_ne_zero_of_mem {x : ℂ} (hx : x ∈ ellipticDomain) :
    ellipticScale x ≠ 0 := by
  rw [ellipticDomain_def] at hx
  exact (connectedComponentIn_subset _ (1 / 2 : ℂ) hx).2.2.1

/-- Every `x ∈ ellipticDomain` satisfies `‖ellipticNome x‖ < 1`. -/
theorem norm_ellipticNome_lt_one_of_mem {x : ℂ} (hx : x ∈ ellipticDomain) :
    ‖ellipticNome x‖ < 1 := by
  rw [ellipticDomain_def] at hx
  exact (connectedComponentIn_subset _ (1 / 2 : ℂ) hx).2.2.2

/-- Every `x ∈ ellipticDomain` is nonzero. -/
theorem ne_zero_of_mem_ellipticDomain {x : ℂ} (hx : x ∈ ellipticDomain) : x ≠ 0 := by
  intro h0
  have h1 := mem_ellipticDomain_one_sub_norm_lt_one hx
  rw [h0, sub_zero, norm_one] at h1
  exact lt_irrefl 1 h1

/-- Every `x ∈ ellipticDomain` satisfies `1 - x ≠ 0`. -/
theorem one_sub_ne_zero_of_mem_ellipticDomain {x : ℂ} (hx : x ∈ ellipticDomain) : 1 - x ≠ 0 := by
  intro h0
  have hx1 : x = 1 := (sub_eq_zero.mp h0).symm
  have hnorm := mem_ellipticDomain_norm_lt_one hx
  rw [hx1, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- `ModularForm.ellipticScale` is analytic on `ModularForm.ellipticDomain`. -/
theorem analyticOnNhd_ellipticScale : AnalyticOnNhd ℂ ellipticScale ellipticDomain :=
  fun x hx ↦ analyticOnNhd_ellipticScale_ball x
    (mem_ball_zero_iff.mpr (mem_ellipticDomain_norm_lt_one hx))

/-- `ModularForm.ellipticPeriodRatio` is analytic on `ModularForm.ellipticDomain`. -/
theorem analyticOnNhd_ellipticPeriodRatio :
    AnalyticOnNhd ℂ ellipticPeriodRatio ellipticDomain :=
  fun x hx ↦ analyticOnNhd_ellipticPeriodRatio_base x
    ⟨mem_ellipticDomain_norm_lt_one hx, mem_ellipticDomain_one_sub_norm_lt_one hx,
      ellipticScale_ne_zero_of_mem hx⟩

/-- `ModularForm.ellipticNome` is analytic on `ModularForm.ellipticDomain`. -/
theorem analyticOnNhd_ellipticNome : AnalyticOnNhd ℂ ellipticNome ellipticDomain :=
  fun x hx ↦ analyticOnNhd_ellipticNome_base x
    ⟨mem_ellipticDomain_norm_lt_one hx, mem_ellipticDomain_one_sub_norm_lt_one hx,
      ellipticScale_ne_zero_of_mem hx⟩

/-- Identity principle on `ModularForm.ellipticDomain`: two functions analytic on
`ellipticDomain` that agree on the real interval `(0, 1)` coincide on all of `ellipticDomain`. -/
theorem eqOn_ellipticDomain_of_eqOn_Ioo {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f ellipticDomain) (hg : AnalyticOnNhd ℂ g ellipticDomain)
    (hfg : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → f (t : ℂ) = g (t : ℂ)) :
    Set.EqOn f g ellipticDomain := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), (f - g) z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨r, hr0, hrV⟩ := Metric.mem_nhds_iff.mp hV
    set δ : ℝ := min (r / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
    have hδ_le1 : δ ≤ r / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    have ht_mem : 1 / 2 + δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hne : ((1 / 2 + δ : ℝ) : ℂ) ≠ (1 / 2 : ℂ) := by
      intro heq
      have hre := congrArg Complex.re heq
      norm_num at hre
      linarith
    have hball : ((1 / 2 + δ : ℝ) : ℂ) ∈ Metric.ball (1 / 2 : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      linarith
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVU ⟨hrV hball, hne⟩, ?_⟩
    rw [Pi.sub_apply, hfg _ ht_mem, sub_self]
  have hzero := (hf.sub hg).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isConnected_ellipticDomain.isPreconnected one_half_mem_ellipticDomain hfreq
  intro x hx
  exact sub_eq_zero.mp (hzero hx)

/-- For every `x ∈ ellipticDomain`, `0 < (ellipticPeriodRatio x).re`. -/
theorem re_ellipticPeriodRatio_pos {x : ℂ} (hx : x ∈ ellipticDomain) :
    0 < (ellipticPeriodRatio x).re := by
  have hnorm : ‖ellipticNome x‖ < 1 := norm_ellipticNome_lt_one_of_mem hx
  rw [ellipticNome_def, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff,
    neg_lt_zero] at hnorm
  exact hnorm

/-- The upper half-plane period point $\tau(x) = i\,\mathcal{P}(x) / (2\pi)$ for
`x ∈ ellipticDomain`. -/
def ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) : ℍ :=
  ⟨Complex.I * ellipticPeriodRatio x / (2 * Real.pi), by
    have him : (Complex.I * ellipticPeriodRatio x / (2 * Real.pi)).im =
        (ellipticPeriodRatio x).re / (2 * Real.pi) := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_im, Complex.I_mul_im]
    rw [him]
    exact div_pos (re_ellipticPeriodRatio_pos hx) Real.two_pi_pos⟩

/-- Coercion of `ModularForm.ellipticTau` to `ℂ`. -/
@[simp, grind =]
theorem coe_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    (ellipticTau hx : ℂ) = Complex.I * ellipticPeriodRatio x / (2 * Real.pi) := rfl

/-- Evaluation of `Function.Periodic.qParam 1` at
`Complex.I * ellipticPeriodRatio x / (2 * Real.pi)`. -/
@[simp, grind =]
theorem qParam_one_I_mul_ellipticPeriodRatio_div (x : ℂ) :
    Function.Periodic.qParam 1 (Complex.I * ellipticPeriodRatio x / (2 * Real.pi)) =
      ellipticNome x := by
  rw [Function.Periodic.qParam, ellipticNome_def, Complex.ofReal_one, div_one]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ellipticPeriodRatio x / (2 * (Real.pi : ℂ)))
      = (Complex.I * Complex.I) * ellipticPeriodRatio x := by
          field_simp [hpi]
    _ = -ellipticPeriodRatio x := by rw [Complex.I_mul_I, neg_one_mul]

/-- The level-one $q$-parameter at `ModularForm.ellipticTau hx` equals
`ModularForm.ellipticNome x`. -/
theorem qParam_one_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    Function.Periodic.qParam 1 (ellipticTau hx) = ellipticNome x := by
  rw [coe_ellipticTau, qParam_one_I_mul_ellipticPeriodRatio_div]

/-- Every `x ∈ ellipticDomain` satisfies `ellipticNome x ≠ 0`. -/
theorem ellipticNome_ne_zero_of_mem {x : ℂ} (hx : x ∈ ellipticDomain) :
    ellipticNome x ≠ 0 := by
  rw [← qParam_one_ellipticTau hx]
  exact Function.Periodic.qParam_ne_zero (ellipticTau hx)

/-- Bridge evaluation of `ModularForm.ellipticTau` at `(Real.ellipticLambda t : ℂ)` for $t > 0$:
$\tau(\lambda(t)) = i t / 2$. -/
theorem ellipticTau_ofReal_ellipticLambda {t : ℝ} (ht : 0 < t) :
    ellipticTau (ofReal_mem_ellipticDomain (Real.ellipticLambda_mem_Ioo ht)) =
      ⟨Complex.I * ((t / 2 : ℝ) : ℂ), by
        simpa only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
          Complex.ofReal_re, one_mul, zero_add] using half_pos ht⟩ := by
  apply UpperHalfPlane.ext
  rw [coe_ellipticTau, ellipticPeriodRatio_ofReal_ellipticLambda ht]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-! ### 5. Legendre's Differential Relation and Ramanujan's Elliptic Formulas -/

private lemma legendreK_sqrt_hasDerivAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun u : ℝ ↦ TauCeti.Real.legendreK (Real.sqrt u))
      ((TauCeti.Real.legendreEc (Real.sqrt t) - (1 - t) * TauCeti.Real.legendreK (Real.sqrt t)) /
        (2 * t * (1 - t))) t := by
  have hk2 : Real.sqrt t ^ 2 < 1 := by rw [Real.sq_sqrt ht0.le]; exact ht1
  have hK := TauCeti.Real.hasDerivAt_legendreK hk2
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht0.ne'
  refine (hK.comp t hsq).congr_deriv ?_
  have hsq_eq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hsq_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht0
  rw [hsq_eq]
  field_simp [hsq_ne, ht0.ne', (sub_pos.mpr ht1).ne']
  rw [hsq_eq]
  ring

private lemma legendreK_sqrt_one_sub_hasDerivAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun u : ℝ ↦ TauCeti.Real.legendreK (Real.sqrt (1 - u)))
      (-((TauCeti.Real.legendreEc (Real.sqrt (1 - t)) -
          t * TauCeti.Real.legendreK (Real.sqrt (1 - t))) / (2 * t * (1 - t)))) t := by
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht1
  have h1t1 : 1 - t < 1 := sub_lt_self 1 ht0
  have hK := legendreK_sqrt_hasDerivAt h1t0 h1t1
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
  refine (hK.comp t hsub).congr_deriv ?_
  rw [show 1 - (1 - t) = t by ring]
  ring

private lemma ellipticPeriodRatio_deriv_ofReal {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv ellipticPeriodRatio (t : ℂ) =
      -((t : ℂ) * (1 - (t : ℂ)) * ellipticScale (t : ℂ) ^ 2)⁻¹ := by
  have ht_mem : (t : ℂ) ∈ ellipticDomain := ofReal_mem_ellipticDomain ht
  have hdiffC : DifferentiableAt ℂ ellipticPeriodRatio (t : ℂ) :=
    (analyticOnNhd_ellipticPeriodRatio (t : ℂ) ht_mem).differentiableAt
  have hcomp_C :
      HasDerivAt (fun u : ℝ ↦ ellipticPeriodRatio (u : ℂ))
        (deriv ellipticPeriodRatio (t : ℂ)) t :=
    hdiffC.hasDerivAt.comp_ofReal
  let f : ℝ → ℝ := fun u ↦
    Real.pi * TauCeti.Real.legendreK (Real.sqrt (1 - u)) / TauCeti.Real.legendreK (Real.sqrt u)
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hk2 : Real.sqrt t ^ 2 < 1 := by rw [Real.sq_sqrt ht0.le]; exact ht1
  have hK_pos : 0 < TauCeti.Real.legendreK (Real.sqrt t) := TauCeti.Real.legendreK_pos hk2
  have hK_deriv : HasDerivAt f
      (-(t * (1 - t) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 t ^ 2)⁻¹) t := by
    have hnum := (legendreK_sqrt_one_sub_hasDerivAt ht0 ht1).const_mul Real.pi
    have hden := legendreK_sqrt_hasDerivAt ht0 ht1
    have hquot := hnum.div hden hK_pos.ne'
    refine hquot.congr_deriv ?_
    have h1mt_lt : Real.sqrt t < 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ht0.le ht1
    have hrel := TauCeti.Real.legendre_relation (Real.sqrt_pos.mpr ht0) h1mt_lt
    rw [show 1 - Real.sqrt t ^ 2 = 1 - t by rw [Real.sq_sqrt ht0.le]] at hrel
    have hS : ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 t =
        2 / Real.pi * TauCeti.Real.legendreK (Real.sqrt t) := by
      have hK_hg := TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk2
      rw [Real.sq_sqrt ht0.le] at hK_hg
      rw [hK_hg]
      field_simp [Real.pi_ne_zero]
    have h1mt_ne : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
    have hstep1 :
        (Real.pi * -((TauCeti.Real.legendreEc (Real.sqrt (1 - t)) -
              t * TauCeti.Real.legendreK (Real.sqrt (1 - t))) / (2 * t * (1 - t))) *
            TauCeti.Real.legendreK (Real.sqrt t) -
          Real.pi * TauCeti.Real.legendreK (Real.sqrt (1 - t)) *
            ((TauCeti.Real.legendreEc (Real.sqrt t) -
              (1 - t) * TauCeti.Real.legendreK (Real.sqrt t)) / (2 * t * (1 - t)))) /
          TauCeti.Real.legendreK (Real.sqrt t) ^ 2 =
        -(Real.pi * (TauCeti.Real.legendreEc (Real.sqrt t) *
              TauCeti.Real.legendreK (Real.sqrt (1 - t)) +
            TauCeti.Real.legendreEc (Real.sqrt (1 - t)) * TauCeti.Real.legendreK (Real.sqrt t) -
            TauCeti.Real.legendreK (Real.sqrt t) * TauCeti.Real.legendreK (Real.sqrt (1 - t)))) /
          (2 * t * (1 - t) * TauCeti.Real.legendreK (Real.sqrt t) ^ 2) := by
      field_simp [hK_pos.ne', ht0.ne', h1mt_ne]
      ring
    rw [hstep1, hrel, hS]
    field_simp [hK_pos.ne', Real.pi_ne_zero, ht0.ne', h1mt_ne]
  have hcomp_R :
      HasDerivAt (fun u : ℝ ↦ (f u : ℂ))
        ((-(t * (1 - t) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 t ^ 2)⁻¹ : ℝ) : ℂ) t :=
    hK_deriv.ofReal_comp
  have hev : (fun u : ℝ ↦ ellipticPeriodRatio (u : ℂ)) =ᶠ[𝓝 t] fun u : ℝ ↦ (f u : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hK_eq (w : ℝ) (hw : w ^ 2 < 1) :
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (w ^ 2) =
          2 / Real.pi * TauCeti.Real.legendreK w := by
      rw [TauCeti.Real.legendreK_eq_ordinaryHypergeometric hw]; field_simp [Real.pi_ne_zero]
    have hu_sq : Real.sqrt u ^ 2 < 1 := by rw [Real.sq_sqrt hu.1.le]; exact hu.2
    have h1u_sq : Real.sqrt (1 - u) ^ 2 < 1 := by
      rw [Real.sq_sqrt (sub_pos.mpr hu.2).le]; exact sub_lt_self 1 hu.1
    have hSu := hK_eq (Real.sqrt u) hu_sq
    have hS1u := hK_eq (Real.sqrt (1 - u)) h1u_sq
    rw [Real.sq_sqrt hu.1.le] at hSu
    rw [Real.sq_sqrt (sub_pos.mpr hu.2).le] at hS1u
    have hscale_u := ellipticScale_ofReal (t := u) (abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩)
    have hscale_1u : ellipticScale (1 - (u : ℂ)) =
        ((ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (1 - u) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl]
      exact ellipticScale_ofReal (abs_lt.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    rw [ellipticPeriodRatio_def, hscale_1u, hscale_u, hS1u, hSu]
    have hKu_ne : (TauCeti.Real.legendreK (Real.sqrt u) : ℂ) ≠ 0 := by
      exact_mod_cast (TauCeti.Real.legendreK_pos hu_sq).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [f]; push_cast; field_simp [hKu_ne, hpi_ne]
  have huniq := hcomp_C.unique (hcomp_R.congr_of_eventuallyEq hev)
  rw [huniq, ellipticScale_ofReal (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)]; push_cast; rfl

/-- **Legendre's differential relation on `ellipticDomain`**: for every `x ∈ ellipticDomain`,
`deriv ellipticPeriodRatio x = -(x * (1 - x) * ellipticScale x ^ 2)⁻¹`. -/
theorem deriv_ellipticPeriodRatio {x : ℂ} (hx : x ∈ ellipticDomain) :
    deriv ellipticPeriodRatio x = -(x * (1 - x) * ellipticScale x ^ 2)⁻¹ := by
  have hlhs_an : AnalyticOnNhd ℂ (deriv ellipticPeriodRatio) ellipticDomain :=
    analyticOnNhd_ellipticPeriodRatio.deriv
  have hrhs_an :
      AnalyticOnNhd ℂ (fun w : ℂ ↦ -(w * (1 - w) * ellipticScale w ^ 2)⁻¹) ellipticDomain := by
    intro w hw
    have hden_ne : w * (1 - w) * ellipticScale w ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_zero_of_mem_ellipticDomain hw)
        (one_sub_ne_zero_of_mem_ellipticDomain hw))
        (pow_ne_zero 2 (ellipticScale_ne_zero_of_mem hw))
    exact (((analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul
      ((analyticOnNhd_ellipticScale w hw).pow 2)).inv hden_ne).neg
  exact eqOn_ellipticDomain_of_eqOn_Ioo hlhs_an hrhs_an
    (fun t ht ↦ ellipticPeriodRatio_deriv_ofReal ht) hx

/-- Derivative of the complex elliptic nome on `ellipticDomain`:
`deriv ellipticNome x = ellipticNome x / (x * (1 - x) * ellipticScale x ^ 2)`. -/
theorem deriv_ellipticNome {x : ℂ} (hx : x ∈ ellipticDomain) :
    deriv ellipticNome x = ellipticNome x / (x * (1 - x) * ellipticScale x ^ 2) := by
  have hp_has : HasDerivAt ellipticPeriodRatio (-(x * (1 - x) * ellipticScale x ^ 2)⁻¹) x := by
    rw [← deriv_ellipticPeriodRatio hx]
    exact (analyticOnNhd_ellipticPeriodRatio x hx).differentiableAt.hasDerivAt
  have hn_has :
      HasDerivAt (fun w ↦ Complex.exp (-ellipticPeriodRatio w))
        (Complex.exp (-ellipticPeriodRatio x) * -(-(x * (1 - x) * ellipticScale x ^ 2)⁻¹)) x :=
    hp_has.neg.cexp
  rw [show deriv ellipticNome x = deriv (fun w ↦ Complex.exp (-ellipticPeriodRatio w)) x from rfl,
    hn_has.deriv, ← ellipticNome_def]
  ring

/-- Normalized nome-derivative chain rule on `ellipticDomain`: for any function `F : ℂ → ℂ`
differentiable at `ellipticNome x`,
`ellipticNome x * deriv F (ellipticNome x) =`
`x * (1 - x) * ellipticScale x ^ 2 * deriv (fun w ↦ F (ellipticNome w)) x`. -/
theorem ellipticNome_mul_deriv_eq {F : ℂ → ℂ} {x : ℂ} (hx : x ∈ ellipticDomain)
    (hF : DifferentiableAt ℂ F (ellipticNome x)) :
    ellipticNome x * deriv F (ellipticNome x) =
      x * (1 - x) * ellipticScale x ^ 2 * deriv (fun w ↦ F (ellipticNome w)) x := by
  have hnome :
      HasDerivAt ellipticNome (ellipticNome x / (x * (1 - x) * ellipticScale x ^ 2)) x := by
    rw [← deriv_ellipticNome hx]
    exact (analyticOnNhd_ellipticNome x hx).differentiableAt.hasDerivAt
  have hcomp := hF.hasDerivAt.comp x hnome
  rw [show F ∘ ellipticNome = fun w ↦ F (ellipticNome w) from rfl] at hcomp
  rw [hcomp.deriv]
  field_simp [ne_zero_of_mem_ellipticDomain hx, one_sub_ne_zero_of_mem_ellipticDomain hx,
    ellipticScale_ne_zero_of_mem hx]

private lemma ofReal_thetaPhi {r : ℝ} (hr : |r| < 1) :
    ((QSeries.thetaPhi r : ℝ) : ℂ) = QSeries.thetaPhi (r : ℂ) := by
  have hrR : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs] using hr
  have hrC : ‖(r : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  have hsumR := QSeries.hasSum_thetaPhi hrR
  have hsumC := QSeries.hasSum_thetaPhi hrC
  have hcast := Complex.ofRealCLM.hasSum hsumR
  simp only [Complex.ofRealCLM_apply] at hcast
  refine hcast.unique ?_
  refine hsumC.congr_fun fun k ↦ ?_
  simp only [Complex.ofReal_pow]

/-- **Jacobi's theta-hypergeometric identity on `ellipticDomain`**:
`QSeries.thetaPhi (ellipticNome x) ^ 2 = ellipticScale x`. -/
theorem thetaPhi_ellipticNome_sq {x : ℂ} (hx : x ∈ ellipticDomain) :
    QSeries.thetaPhi (ellipticNome x) ^ 2 = ellipticScale x := by
  have hlhs_an : AnalyticOnNhd ℂ (fun w ↦ QSeries.thetaPhi (ellipticNome w) ^ 2) ellipticDomain :=
    fun w hw ↦
      ((QSeries.analyticOnNhd_thetaPhi (ellipticNome w)
        (mem_ball_zero_iff.mpr (norm_ellipticNome_lt_one_of_mem hw))).comp
        (analyticOnNhd_ellipticNome w hw)).pow 2
  refine eqOn_ellipticDomain_of_eqOn_Ioo hlhs_an analyticOnNhd_ellipticScale (fun t ht ↦ ?_) hx
  obtain ⟨s, hs, rfl⟩ := Real.exists_ellipticLambda_eq ht
  have hq : |Real.exp (-Real.pi * s)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  rw [ellipticNome_ofReal_ellipticLambda hs, ← ofReal_thetaPhi hq,
    ← Real.jacobiTheta₃_eq_thetaPhi hs, ← Complex.ofReal_pow,
    ellipticScale_ofReal_ellipticLambda hs, Complex.ofReal_pow]

/-- **Dual theta-hypergeometric identity on `ellipticDomain`**:
`QSeries.thetaPhi (-ellipticNome x) ^ 4 = (1 - x) * ellipticScale x ^ 2`. -/
theorem thetaPhi_neg_ellipticNome_pow_four {x : ℂ} (hx : x ∈ ellipticDomain) :
    QSeries.thetaPhi (-ellipticNome x) ^ 4 = (1 - x) * ellipticScale x ^ 2 := by
  have hlhs_an :
      AnalyticOnNhd ℂ (fun w ↦ QSeries.thetaPhi (-ellipticNome w) ^ 4) ellipticDomain := by
    intro w hw
    have hneg : AnalyticAt ℂ (fun y ↦ -ellipticNome y) w := (analyticOnNhd_ellipticNome w hw).neg
    have hphi : AnalyticAt ℂ QSeries.thetaPhi (-ellipticNome w) :=
      QSeries.analyticOnNhd_thetaPhi (-ellipticNome w)
        (mem_ball_zero_iff.mpr (by rw [norm_neg]; exact norm_ellipticNome_lt_one_of_mem hw))
    exact (AnalyticAt.comp (g := QSeries.thetaPhi) (f := fun y ↦ -ellipticNome y) hphi hneg).pow 4
  have hrhs_an : AnalyticOnNhd ℂ (fun w ↦ (1 - w) * ellipticScale w ^ 2) ellipticDomain :=
    fun w hw ↦ (analyticAt_const.sub analyticAt_id).mul ((analyticOnNhd_ellipticScale w hw).pow 2)
  refine eqOn_ellipticDomain_of_eqOn_Ioo hlhs_an hrhs_an (fun t ht ↦ ?_) hx
  obtain ⟨s, hs, rfl⟩ := Real.exists_ellipticLambda_eq ht
  have hq : |-Real.exp (-Real.pi * s)| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  rw [ellipticNome_ofReal_ellipticLambda hs, ← Complex.ofReal_neg, ← ofReal_thetaPhi hq,
    ← Real.jacobiTheta₄_eq_thetaPhi_neg hs, ← Complex.ofReal_pow,
    ellipticScale_ofReal_ellipticLambda hs]
  have hlam := Real.ellipticLambda_def s
  have h4 : Real.jacobiTheta₄ s ^ 4 = (1 - Real.ellipticLambda s) * Real.jacobiTheta₃ s ^ 4 := by
    have h3_ne : Real.jacobiTheta₃ s ≠ 0 := (Real.jacobiTheta₃_pos hs).ne'
    field_simp [h3_ne] at hlam
    linarith [hlam]
  exact_mod_cast (by rw [h4]; ring :
    Real.jacobiTheta₄ s ^ 4 = (1 - Real.ellipticLambda s) * (Real.jacobiTheta₃ s ^ 2) ^ 2)

private lemma jacobiTheta_two_mul_ellipticTau_pow_four {x : ℂ} (hx : x ∈ ellipticDomain) :
    jacobiTheta (2 * (ellipticTau hx : ℂ)) ^ 4 = ellipticScale x ^ 2 := by
  rw [jacobiTheta_two_mul_eq_thetaPhi, qParam_one_ellipticTau,
    show QSeries.thetaPhi (ellipticNome x) ^ 4 = (QSeries.thetaPhi (ellipticNome x) ^ 2) ^ 2 by
      ring,
    thetaPhi_ellipticNome_sq hx]

private lemma jacobiTheta_two_mul_add_one_ellipticTau_pow_four {x : ℂ} (hx : x ∈ ellipticDomain) :
    jacobiTheta (2 * (ellipticTau hx : ℂ) + 1) ^ 4 = (1 - x) * ellipticScale x ^ 2 := by
  rw [jacobiTheta_two_mul_add_one_eq_thetaPhi_neg, qParam_one_ellipticTau,
    thetaPhi_neg_ellipticNome_pow_four hx]

private lemma hahnE2Form_eq_two_mul_sub (τ : ℍ) :
    hahnE2Form τ = 2 * jacobiTheta (2 * (τ : ℂ)) ^ 4 - jacobiTheta (2 * (τ : ℂ) + 1) ^ 4 := by
  have h1 := jacobiTheta_two_mul_pow_four_eq τ
  have h2 := jacobiTheta_two_mul_add_one_pow_four_eq τ
  linear_combination -2 * h1 + h2

/-- Evaluation of the level-`2` weight-`2` Eisenstein form `hahnE2Form` at `ellipticTau hx`:
`hahnE2Form (ellipticTau hx) = (1 + x) * ellipticScale x ^ 2`. -/
theorem hahnE2Form_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    hahnE2Form (ellipticTau hx) = (1 + x) * ellipticScale x ^ 2 := by
  rw [hahnE2Form_eq_two_mul_sub, jacobiTheta_two_mul_ellipticTau_pow_four hx,
    jacobiTheta_two_mul_add_one_ellipticTau_pow_four hx]
  ring

/-- Evaluation of the level-`2` weight-`4` Eisenstein form `hahnQForm` at `ellipticTau hx`:
`hahnQForm (ellipticTau hx) = (1 - x) ^ 2 * ellipticScale x ^ 4`. -/
theorem hahnQForm_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    hahnQForm (ellipticTau hx) = (1 - x) ^ 2 * ellipticScale x ^ 4 := by
  rw [hahnQForm_eq_jacobiTheta_two_mul_add_one_pow_eight,
    show jacobiTheta (2 * (ellipticTau hx : ℂ) + 1) ^ 8 =
      (jacobiTheta (2 * (ellipticTau hx : ℂ) + 1) ^ 4) ^ 2 by ring,
    jacobiTheta_two_mul_add_one_ellipticTau_pow_four hx]
  ring

/-- Evaluation of the level-`2` weight-`6` Eisenstein form `hahnRForm` at `ellipticTau hx`:
`hahnRForm (ellipticTau hx) = (1 + x) * (1 - x) ^ 2 * ellipticScale x ^ 6`. -/
theorem hahnRForm_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    hahnRForm (ellipticTau hx) = (1 + x) * (1 - x) ^ 2 * ellipticScale x ^ 6 := by
  rw [hahnRForm_eq_hahnE2Form_mul_hahnQForm, hahnE2Form_ellipticTau hx, hahnQForm_ellipticTau hx]
  ring

/-- **Ramanujan's elliptic formula for $E_4$**: for every `x ∈ ellipticDomain`,
`E₄ (ellipticTau hx) = ellipticScale x ^ 4 * (1 + 14 * x + x ^ 2)`. -/
theorem E₄_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    E₄ (ellipticTau hx) = ellipticScale x ^ 4 * (1 + 14 * x + x ^ 2) := by
  rw [E₄_eq_four_mul_hahnE2Form_sq_sub_three_mul_hahnQForm, hahnE2Form_ellipticTau hx,
    hahnQForm_ellipticTau hx]
  ring

/-- **Ramanujan's elliptic formula for $E_6$**: for every `x ∈ ellipticDomain`,
`E₆ (ellipticTau hx) = ellipticScale x ^ 6 * (1 + x) * (1 - 34 * x + x ^ 2)`. -/
theorem E₆_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    E₆ (ellipticTau hx) = ellipticScale x ^ 6 * (1 + x) * (1 - 34 * x + x ^ 2) := by
  rw [E₆_eq_neg_eight_mul_hahnE2Form_cube_add_nine_mul_hahnRForm, hahnE2Form_ellipticTau hx,
    hahnRForm_ellipticTau hx]
  ring

/-- **Ramanujan's elliptic formula for $E_4(2\tau)$**: for every `x ∈ ellipticDomain`,
`E₄ (TauCeti.scaleGL 2 • ellipticTau hx) = ellipticScale x ^ 4 * (1 - x + x ^ 2)`. -/
theorem E₄_two_mul_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    E₄ (TauCeti.scaleGL 2 • ellipticTau hx) = ellipticScale x ^ 4 * (1 - x + x ^ 2) := by
  rw [E₄_two_mul_eq, hahnE2Form_ellipticTau hx, hahnQForm_ellipticTau hx]
  ring

/-- **Ramanujan's elliptic formula for $E_6(2\tau)$**: for every `x ∈ ellipticDomain`,
`E₆ (TauCeti.scaleGL 2 • ellipticTau hx) =`
`ellipticScale x ^ 6 * (1 + x) * (1 - x / 2) * (1 - 2 * x)`. -/
theorem E₆_two_mul_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    E₆ (TauCeti.scaleGL 2 • ellipticTau hx) =
      ellipticScale x ^ 6 * (1 + x) * (1 - x / 2) * (1 - 2 * x) := by
  rw [E₆_two_mul_eq, hahnE2Form_ellipticTau hx, hahnRForm_ellipticTau hx]
  ring

private lemma E₂_ellipticTau_ofReal {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    EisensteinSeries.E2 (ellipticTau (ofReal_mem_ellipticDomain ht)) =
      (1 - 5 * (t : ℂ)) * ellipticScale (t : ℂ) ^ 2 +
        12 * (t : ℂ) * (1 - (t : ℂ)) * ellipticScale (t : ℂ) * deriv ellipticScale (t : ℂ) := by
  have hx := ofReal_mem_ellipticDomain ht
  set x : ℂ := (t : ℂ)
  set τ : ℍ := ellipticTau hx
  have hE4_cusp : ∀ w ∈ ellipticDomain,
      UpperHalfPlane.cuspFunction 1 E₄ (ellipticNome w) =
        ellipticScale w ^ 4 * (1 + 14 * w + w ^ 2) := fun w hw ↦ by
    rw [← qParam_one_ellipticTau hw,
      SlashInvariantFormClass.eq_cuspFunction E₄ (ellipticTau hw) one_mem_strictPeriods_SL
        one_ne_zero,
      E₄_ellipticTau hw]
  have hcomp_ev : (fun w ↦ UpperHalfPlane.cuspFunction 1 E₄ (ellipticNome w)) =ᶠ[𝓝 x]
      fun w ↦ ellipticScale w ^ 4 * (1 + 14 * w + w ^ 2) := by
    filter_upwards [isOpen_ellipticDomain.mem_nhds hx] with w hw
    exact hE4_cusp w hw
  have hs_has : HasDerivAt ellipticScale (deriv ellipticScale x) x :=
    (analyticOnNhd_ellipticScale x hx).differentiableAt.hasDerivAt
  have hpoly_has :
      HasDerivAt (fun w ↦ ellipticScale w ^ 4 * (1 + 14 * w + w ^ 2))
        (4 * ellipticScale x ^ 3 * deriv ellipticScale x * (1 + 14 * x + x ^ 2) +
          ellipticScale x ^ 4 * (14 + 2 * x)) x := by
    have hpow := hs_has.pow 4
    have hquad : HasDerivAt (fun w : ℂ ↦ 1 + 14 * w + w ^ 2) (14 + 2 * x) x := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 + 14 * w) 14 x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (14 : ℂ)).const_add 1
      have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * x) x :=
        (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
      exact h1.fun_add h2
    exact (hpow.fun_mul hquad).congr_deriv (by norm_num)
  have hderiv_comp :
      deriv (fun w ↦ UpperHalfPlane.cuspFunction 1 E₄ (ellipticNome w)) x =
        4 * ellipticScale x ^ 3 * deriv ellipticScale x * (1 + 14 * x + x ^ 2) +
          ellipticScale x ^ 4 * (14 + 2 * x) := by
    rw [hcomp_ev.deriv_eq, hpoly_has.deriv]
  have hc_diff : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 E₄) (ellipticNome x) :=
    ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
      (norm_ellipticNome_lt_one_of_mem hx)
  have hDE4_chain :
      Derivative.normalizedDerivOfComplex E₄ τ =
        x * (1 - x) * ellipticScale x ^ 2 *
          (4 * ellipticScale x ^ 3 * deriv ellipticScale x * (1 + 14 * x + x ^ 2) +
            ellipticScale x ^ 4 * (14 + 2 * x)) := by
    rw [← UpperHalfPlane.deriv_cuspFunction_qParam
        (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
        (E₄.holo' τ),
      qParam_one_ellipticTau hx, ellipticNome_mul_deriv_eq hx hc_diff, hderiv_comp]
  have hDE4_ram :
      Derivative.normalizedDerivOfComplex E₄ τ =
        (EisensteinSeries.E2 τ * E₄ τ - E₆ τ) / 3 := by
    have h := congrFun Derivative.normalizedDerivOfComplex_E₄ τ
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h
    rw [h]
    ring
  have hmul :
      EisensteinSeries.E2 τ * E₄ τ =
        ((1 - 5 * x) * ellipticScale x ^ 2 +
          12 * x * (1 - x) * ellipticScale x * deriv ellipticScale x) * E₄ τ := by
    have h3 : EisensteinSeries.E2 τ * E₄ τ = E₆ τ + 3 * Derivative.normalizedDerivOfComplex E₄ τ :=
      by linear_combination -3 * hDE4_ram
    rw [h3, E₄_ellipticTau hx, E₆_ellipticTau hx, hDE4_chain]
    ring
  have hpoly_ne : 1 + 14 * x + x ^ 2 ≠ 0 := by
    have hpos : 0 < 1 + 14 * t + t ^ 2 := by nlinarith [ht.1]
    dsimp only [x]
    exact_mod_cast hpos.ne'
  have hE4_ne : E₄ τ ≠ 0 := by
    rw [E₄_ellipticTau hx]
    exact mul_ne_zero (pow_ne_zero 4 (ellipticScale_ne_zero_of_mem hx)) hpoly_ne
  exact mul_right_cancel₀ hE4_ne hmul

/-- **Ramanujan's elliptic formula for $E_2$**: for every `x ∈ ellipticDomain`,
`EisensteinSeries.E2 (ellipticTau hx) =`
`(1 - 5 * x) * ellipticScale x ^ 2 + 12 * x * (1 - x) * ellipticScale x * deriv ellipticScale x`.
-/
theorem E₂_ellipticTau {x : ℂ} (hx : x ∈ ellipticDomain) :
    EisensteinSeries.E2 (ellipticTau hx) =
      (1 - 5 * x) * ellipticScale x ^ 2 +
        12 * x * (1 - x) * ellipticScale x * deriv ellipticScale x := by
  have hlhs_an :
      AnalyticOnNhd ℂ (fun w ↦ UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 (ellipticNome w))
        ellipticDomain :=
    fun w hw ↦
      (analyticOnNhd_cuspFunction_E₂ (ellipticNome w)
        (mem_ball_zero_iff.mpr (norm_ellipticNome_lt_one_of_mem hw))).comp
        (analyticOnNhd_ellipticNome w hw)
  have hrhs_an :
      AnalyticOnNhd ℂ
        (fun w ↦ (1 - 5 * w) * ellipticScale w ^ 2 +
          12 * w * (1 - w) * ellipticScale w * deriv ellipticScale w) ellipticDomain := by
    intro w hw
    have hs := analyticOnNhd_ellipticScale w hw
    exact (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul (hs.pow 2)).add
      (((((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)).mul
        hs).mul hs.deriv)))
  have hE2_cusp : ∀ {w : ℂ} (hw : w ∈ ellipticDomain),
      UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 (ellipticNome w) =
        EisensteinSeries.E2 (ellipticTau hw) := fun hw ↦ by
    rw [← qParam_one_ellipticTau hw,
      UpperHalfPlane.eq_cuspFunction (ellipticTau hw) one_ne_zero EisensteinSeries.E2_periodic]
  have heq := eqOn_ellipticDomain_of_eqOn_Ioo hlhs_an hrhs_an (fun t ht ↦ by
    rw [hE2_cusp (ofReal_mem_ellipticDomain ht)]
    exact E₂_ellipticTau_ofReal ht) hx
  dsimp only at heq
  rwa [hE2_cusp hx] at heq

end ModularForm

end
