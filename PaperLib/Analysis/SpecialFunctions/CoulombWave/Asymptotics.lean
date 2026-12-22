module

public import PaperLib.Analysis.SpecialFunctions.CoulombWave.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Large-Argument Asymptotics of Coulomb Wave Functions

Asymptotic behavior as $z \to +\infty$ (and as $R \to +\infty$ along rescaled rays $z = P R$
with $P > 0$) of the incoming and outgoing Coulomb wave functions $u^\mp_L(\eta, z)$, their
derivatives, and their logarithmic derivatives for $L \ge 0$ and $\eta \in \mathbb{R}$:

1. **Change of variables and oscillatory representation**: substituting $t = s / (2z)$ into the
   Laplace integral representation gives
   $$u^{\mathrm{sgn}}_L(\eta, z) =
     \exp\bigl(\mathrm{sgn}(z - \eta \ln(2z) - L\pi/2)\bigr)
     \bigl(1 + R^{\mathrm{sgn}}_L(\eta, z)\bigr),$$
   with explicit $O(z^{-1})$ remainder bound $\|R^{\mathrm{sgn}}_L(\eta, z)\| \le C_L(\eta) / z$
   for all $z \ge 1$.
2. **Eventual nonvanishing and $O(1)$ boundedness**: $u^\pm_L(\eta, z) = O(1)$ and
   $u^\pm_L(\eta, z) \ne 0$ for all sufficiently large $z$ (with quantitative lower bound
   $\|u^\pm_L(\eta, z)\| \ge 1/2$).
3. **First-derivative and logarithmic-derivative asymptotics**:
   $$\frac{d}{dz} u^\pm_L(\eta, z) = O(1), \qquad
     \frac{\frac{d}{dz} u^\pm_L(\eta, z)}{u^\pm_L(\eta, z)} = \pm i + O(z^{-1})
     \quad (z \to +\infty).$$
4. **Rescaled radial Coulomb and Riccati–Hankel asymptotics**: for $P > 0$,
   $$u^\pm_L(\eta, P R) = \exp\bigl(\pm i (P R - \eta \ln(2PR) - L\pi/2)\bigr) + O(R^{-1}),$$
   $$\frac{d}{dR} u^\pm_L(\eta, P R) = O(1), \qquad
     \frac{\frac{d}{dR} u^\pm_L(\eta, P R)}{u^\pm_L(\eta, P R)} = \pm i P + O(R^{-1})
     \quad (R \to +\infty),$$
   and at $\eta = 0, L = k + 3/2$ the half-integer Riccati–Hankel asymptotics
   $h^\pm_{\ell_k}(P R) = \exp\bigl(\pm i (P R - \ell_k \pi/2)\bigr) + O(R^{-1})$.

## Main declarations

* `Complex.coulombWave_asymptotic_bound`, `Complex.coulombWavePlus_asymptotic`,
  `Complex.coulombWaveMinus_asymptotic`, `Complex.coulombWavePlus_isBigO_one`,
  `Complex.coulombWaveMinus_isBigO_one`.
* `Complex.coulombWave_eventually_ne_zero`, `Complex.coulombWavePlus_eventually_ne_zero`,
  `Complex.coulombWaveMinus_eventually_ne_zero`.
* `Complex.deriv_coulombWave_sub_asymptotic`, `Complex.deriv_coulombWavePlus_isBigO_one`,
  `Complex.deriv_coulombWaveMinus_isBigO_one`, `Complex.coulombWavePlus_logDeriv_asymptotic`,
  `Complex.coulombWaveMinus_logDeriv_asymptotic`.
* `Complex.coulombWavePlus_rescaled_asymptotic`,
  `Complex.coulombWaveMinus_rescaled_asymptotic`,
  `Complex.coulombWavePlus_rescaled_isBigO_one`,
  `Complex.coulombWaveMinus_rescaled_isBigO_one`,
  `Complex.deriv_coulombWavePlus_rescaled_isBigO_one`,
  `Complex.deriv_coulombWaveMinus_rescaled_isBigO_one`,
  `Complex.coulombWavePlus_rescaled_logDeriv_asymptotic`,
  `Complex.coulombWaveMinus_rescaled_logDeriv_asymptotic`,
  `Complex.riccatiHankelHalfPlus_rescaled_asymptotic`,
  `Complex.riccatiHankelHalfMinus_rescaled_asymptotic`.

## References

* S. L. Yakovlev, *Wave function asymptotics for scattering of three-particles with Coulomb
  interaction*, arXiv:2206.07374 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Change-of-variables helpers, Gamma prefactor cancellation, and FTC remainder bounds -/

private lemma sgn_re_eq_zero {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I) : sgn.re = 0 := by
  rcases hsgn with rfl | rfl <;> simp

private lemma norm_sgn_eq_one {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I) : ‖sgn‖ = 1 := by
  rcases hsgn with rfl | rfl <;> simp

private lemma exp_sgn_mul_real_norm {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I) (x : ℝ) :
    ‖exp (sgn * (x : ℂ))‖ = 1 := by
  rcases hsgn with rfl | rfl
  · rw [mul_comm I _, norm_exp_ofReal_mul_I]
  · rw [show (-I) * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

private lemma gamma_one_add_add_sgn_mul {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    (L η : ℝ) :
    Gamma ((L : ℂ) + 1 + sgn * (η : ℂ)) =
      (‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ : ℂ) *
        exp (sgn * (coulombPhase L η : ℂ)) := by
  rw [coulombPhase_def]
  rcases hsgn with rfl | rfl
  · have h := norm_mul_exp_arg_mul_I (Gamma ((L : ℂ) + 1 + (η : ℂ) * I))
    rw [mul_comm I (η : ℂ), mul_comm I ((Gamma ((L : ℂ) + 1 + (η : ℂ) * I)).arg : ℂ)]
    exact h.symm
  · have hconj : Gamma ((L : ℂ) + 1 + (-I) * (η : ℂ)) =
        starRingEnd ℂ (Gamma ((L : ℂ) + 1 + (η : ℂ) * I)) := by
      have hs : starRingEnd ℂ ((L : ℂ) + 1 + (η : ℂ) * I) =
          (L : ℂ) + 1 + (-I) * (η : ℂ) := by
        apply Complex.ext <;> simp
      rw [← hs, Gamma_conj]
    have h := norm_mul_exp_arg_mul_I (Gamma ((L : ℂ) + 1 + (η : ℂ) * I))
    rw [hconj]
    conv_lhs => rw [← h]
    rw [map_mul, conj_ofReal, ← exp_conj]
    simp only [map_mul, conj_ofReal, conj_I]
    ring_nf

private lemma ofReal_inv_cpow_eq_exp {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ((u⁻¹ : ℝ) : ℂ) ^ w = exp (-((Real.log u : ℝ) : ℂ) * w) := by
  have huinv : (u⁻¹ : ℝ) ≠ 0 := inv_ne_zero hu.ne'
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr huinv), ← ofReal_log (inv_pos.mpr hu).le,
    Real.log_inv, ofReal_neg]

private lemma ofReal_pos_cpow_eq_exp {u : ℝ} (hu : 0 < u) (w : ℂ) :
    (u : ℂ) ^ w = exp (((Real.log u : ℝ) : ℂ) * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← ofReal_log hu.le]

private lemma coulombWave_prefactor_identity {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
        ((2 * (z : ℂ))⁻¹ * ((2 * z)⁻¹ : ℝ) ^ ((L : ℂ) + sgn * (η : ℂ))) *
        Gamma ((L : ℂ) + 1 + sgn * (η : ℂ)) =
      exp (sgn * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2)) := by
  have hz2 : 0 < 2 * z := by positivity
  have hgnorm : (‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (norm_gamma_one_add_add_I_pos hL η).ne'
  rw [coulombNormConst_def, gamma_one_add_add_sgn_mul hsgn L η,
    ofReal_pos_cpow_eq_exp hz ((L : ℂ) + 1),
    ofReal_inv_cpow_eq_exp hz2 ((L : ℂ) + sgn * (η : ℂ))]
  have h2z_inv : (2 * (z : ℂ))⁻¹ = exp (-(Real.log (2 * z) : ℂ)) := by
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_inv, ← ofReal_neg, ← ofReal_exp,
      Real.exp_neg, Real.exp_log hz2]
  have hlog : (Real.log (2 * z) : ℂ) = (Real.log 2 : ℂ) + (Real.log z : ℂ) := by
    rw [Real.log_mul two_ne_zero hz.ne', ofReal_add]
  rw [h2z_inv]
  calc ((2 : ℂ) ^ ((L : ℂ) + 1) *
          exp (-sgn * ((coulombPhase L η : ℂ) + (L : ℂ) * Real.pi / 2)) /
          (‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ : ℂ)) *
        exp ((Real.log z : ℂ) * ((L : ℂ) + 1)) * exp (sgn * (z : ℂ)) *
        (exp (-(Real.log (2 * z) : ℂ)) *
          exp (-(Real.log (2 * z) : ℂ) * ((L : ℂ) + sgn * (η : ℂ)))) *
        ((‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ : ℂ) *
          exp (sgn * (coulombPhase L η : ℂ)))
      = exp ((Real.log 2 : ℂ) * ((L : ℂ) + 1)) *
          exp (-sgn * ((coulombPhase L η : ℂ) + (L : ℂ) * Real.pi / 2)) *
          exp ((Real.log z : ℂ) * ((L : ℂ) + 1)) * exp (sgn * (z : ℂ)) *
          (exp (-(Real.log (2 * z) : ℂ)) *
            exp (-(Real.log (2 * z) : ℂ) * ((L : ℂ) + sgn * (η : ℂ)))) *
          exp (sgn * (coulombPhase L η : ℂ)) := by
        rw [← ofReal_ofNat, ofReal_pos_cpow_eq_exp zero_lt_two ((L : ℂ) + 1)]
        field_simp [hgnorm]
    _ = exp (sgn * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2)) := by
        simp only [← exp_add]
        rw [hlog]
        ring_nf

private lemma coulombWaveIntegrand_rescale {L η z s : ℝ} (hz : 0 < z) (sgn : ℂ) :
    coulombWaveIntegrand L η z ((2 * z)⁻¹ * s) sgn =
      ((2 * z)⁻¹ : ℝ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
        (exp (-(s : ℂ)) * (s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
          (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ))) := by
  rw [coulombWaveIntegrand_def]
  have hz0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  have hexp : exp (-2 * (z : ℂ) * (((2 * z)⁻¹ * s : ℝ) : ℂ)) = exp (-(s : ℂ)) := by
    push_cast
    field_simp
  have h2zi : (0 : ℝ) ≤ (2 * z)⁻¹ := by positivity
  have hpow : (((2 * z)⁻¹ * s : ℝ) : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) =
      ((2 * z)⁻¹ : ℝ) ^ ((L : ℂ) + sgn * (η : ℂ)) * (s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) := by
    rw [ofReal_mul]
    exact ofReal_mul_cpow h2zi _ _
  have h1s : 1 + sgn * (((2 * z)⁻¹ * s : ℝ) : ℂ) = 1 + sgn * (s : ℂ) / (2 * (z : ℂ)) := by
    push_cast
    ring
  rw [hexp, hpow, h1s]
  ring

private lemma norm_one_add_sgn_div_cpow_le {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 1 ≤ z) {s : ℝ} (hs : 0 < s) :
    ‖(1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ))‖ ≤
      Real.exp (Real.pi * |η|) * (1 + s) ^ L := by
  let u : ℝ := s / (2 * z)
  have hu0 : 0 ≤ u := by positivity
  have hus : u ≤ s := by
    have h2z : 1 ≤ 2 * z := by linarith
    exact div_le_self hs.le h2z
  have heq : 1 + sgn * (s : ℂ) / (2 * (z : ℂ)) = 1 + sgn * (u : ℂ) := by
    dsimp [u]; push_cast; ring
  rw [heq]
  have hle := norm_cpow_one_add_sgn_mul_le hsgn hL η hu0
  have h1u : (1 + u) ^ L ≤ (1 + s) ^ L := Real.rpow_le_rpow (by linarith) (by linarith) hL
  calc ‖(1 + sgn * (u : ℂ)) ^ ((L : ℂ) - sgn * (η : ℂ))‖
      ≤ Real.exp (Real.pi * |η|) * (1 + u) ^ L := hle
    _ ≤ Real.exp (Real.pi * |η|) * (1 + s) ^ L := by gcongr

private lemma integrableOn_pow_mul_rescaled_integrand {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 1 ≤ z) (m : ℕ) :
    IntegrableOn
      (fun s : ℝ ↦ (s : ℂ) ^ m * (exp (-(s : ℂ)) * (s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
        (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ)))) (Ioi 0) ∧
    ‖∫ s in Ioi (0 : ℝ), (s : ℂ) ^ m * (exp (-(s : ℂ)) * (s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
        (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ)))‖ ≤
      Real.exp (Real.pi * |η|) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(1 * s)) * s ^ (L + m) * (1 + s) ^ L := by
  have hsgn_re : sgn.re = 0 := sgn_re_eq_zero hsgn
  let maj : ℝ → ℝ := fun s ↦
    Real.exp (Real.pi * |η|) * (Real.exp (-(1 * s)) * s ^ (L + m) * (1 + s) ^ L)
  have hmaj_int : IntegrableOn maj (Ioi 0) :=
    (integrableOn_rpow_mul_one_add_rpow_mul_exp (by linarith) hL zero_lt_one).const_mul
      (Real.exp (Real.pi * |η|))
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (s : ℂ) ^ m * (exp (-(s : ℂ)) * (s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
        (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ))))
      (volume.restrict (Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  have hpw : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(s : ℂ) ^ m * (exp (-(s : ℂ)) * (s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
        (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ)))‖ ≤ maj s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hexp : ‖exp (-(s : ℂ))‖ = Real.exp (-(1 * s)) := by
      rw [show -(s : ℂ) = (((-(1 * s) : ℝ)) : ℂ) by push_cast; ring, norm_exp_ofReal]
    have hspow : ‖(s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ))‖ = s ^ L :=
      norm_cpow_ofReal_add_sgn_mul hsgn_re L η hs
    have h1s := norm_one_add_sgn_div_cpow_le hsgn hL η hz hs
    have hpow_merge : s ^ (m : ℝ) * s ^ L = s ^ (L + m) := by
      rw [← Real.rpow_add hs, add_comm]
    calc s ^ m * (‖exp (-(s : ℂ))‖ * ‖(s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ))‖ *
            ‖(1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ))‖)
        ≤ s ^ m * (Real.exp (-(1 * s)) * s ^ L * (Real.exp (Real.pi * |η|) * (1 + s) ^ L)) := by
          rw [hexp, hspow]
          gcongr
      _ = maj s := by
          dsimp [maj]
          rw [← Real.rpow_natCast s m, ← hpow_merge]
          ring
  refine ⟨hmaj_int.mono' hmeas hpw, ?_⟩
  calc ‖∫ s in Ioi (0 : ℝ), (s : ℂ) ^ m * (exp (-(s : ℂ)) * (s : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
          (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ)))‖
      ≤ ∫ s in Ioi (0 : ℝ), maj s := norm_integral_le_of_norm_le hmaj_int hpw
    _ = Real.exp (Real.pi * |η|) *
          ∫ s in Ioi (0 : ℝ), Real.exp (-(1 * s)) * s ^ (L + m) * (1 + s) ^ L :=
        integral_const_mul _ _

private lemma norm_one_add_sgn_div_cpow_sub_one_le {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 1 ≤ z) {s : ℝ} (hs : 0 < s) :
    ‖(1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ ((L : ℂ) - sgn * (η : ℂ)) - 1‖ ≤
      ‖(L : ℂ) - sgn * (η : ℂ)‖ * Real.exp (Real.pi * |η|) * s * (1 + s) ^ L / (2 * z) := by
  have hsgn_re : sgn.re = 0 := sgn_re_eq_zero hsgn
  have hsgn_im : |sgn.im| = 1 := by rcases hsgn with rfl | rfl <;> simp
  let β : ℂ := (L : ℂ) - sgn * (η : ℂ)
  let w : ℂ := sgn * (s : ℂ) / (2 * (z : ℂ))
  have hw_re : w.re = 0 := by
    dsimp [w]
    rw [show sgn * (s : ℂ) / (2 * (z : ℂ)) = sgn * ((s / (2 * z) : ℝ) : ℂ) by push_cast; ring,
      mul_re, hsgn_re, zero_mul, ofReal_im, mul_zero, sub_zero]
  have hslit : ∀ τ : ℝ, 1 + (τ : ℂ) * w ∈ slitPlane := by
    intro τ
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have hre : ((τ : ℂ) * w).re = 0 := by simp [hw_re]
    simp [hre]
  let f : ℝ → ℂ := fun τ ↦ (1 + (τ : ℂ) * w) ^ β
  let f' : ℝ → ℂ := fun τ ↦ β * (1 + (τ : ℂ) * w) ^ (β - 1) * w
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f (f' τ) τ := by
    intro τ
    have hin : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * w) w τ := by
      simpa using ((hasDerivAt_id τ).ofReal_comp.mul_const w).const_add 1
    have h := ((hasDerivAt_id (1 + (τ : ℂ) * w)).cpow_const (c := β)
      (hslit τ)).scomp τ hin
    simpa [Function.comp_def, f, f', mul_comm, mul_left_comm, mul_assoc] using h
  have hf'_cont : Continuous f' := by
    refine (continuous_const.mul ?_).mul continuous_const
    refine Continuous.cpow ?_ continuous_const (fun τ ↦ Or.inl ?_)
    · fun_prop
    · have hre : ((τ : ℂ) * w).re = 0 := by simp [hw_re]
      simp [hre]
  have hint_eq : (1 + w) ^ β - 1 = ∫ τ in (0 : ℝ)..1, f' τ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hf_deriv τ) (hf'_cont.intervalIntegrable 0 1)
    have hf1 : f 1 = (1 + w) ^ β := by simp [f]
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf1, hf0] at hftc
    exact hftc.symm
  have hnorm_bound : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ‖f' τ‖ ≤ ‖β‖ * Real.exp (Real.pi * |η|) * s * (1 + s) ^ L / (2 * z) := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hτ1 : τ ≤ 1 := hτ.2
    let u : ℝ := τ * s / (2 * z)
    have hu0 : 0 ≤ u := by positivity
    have hus : u ≤ s := by
      have h2z : 1 ≤ 2 * z := by linarith
      calc τ * s / (2 * z) ≤ 1 * s / 1 := by gcongr
        _ = s := by ring
    have h1τw : 1 + (τ : ℂ) * w = 1 + sgn * (u : ℂ) := by
      dsimp [w, u]
      push_cast
      ring
    have hpow_le : ‖(1 + sgn * (u : ℂ)) ^ (β - 1)‖ ≤ Real.exp (Real.pi * |η|) * (1 + s) ^ L := by
      have hne : 1 + sgn * (u : ℂ) ≠ 0 := one_add_sgn_mul_ne_zero hsgn_re u
      rw [norm_cpow_of_ne_zero hne, div_eq_mul_inv, ← Real.exp_neg]
      have hbre : (β - 1).re = L - 1 := by simp [β, hsgn_re]
      have hbim : (β - 1).im = -(sgn.im * η) := by simp [β, hsgn_re]
      rw [hbre, hbim]
      have h1 : ‖1 + sgn * (u : ℂ)‖ ^ (L - 1) ≤ (1 + s) ^ L := by
        have hge1 : 1 ≤ ‖1 + sgn * (u : ℂ)‖ := one_le_norm_one_add_sgn_mul hsgn u
        calc ‖1 + sgn * (u : ℂ)‖ ^ (L - 1)
            ≤ ‖1 + sgn * (u : ℂ)‖ ^ L :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
          _ ≤ (1 + u) ^ L :=
              Real.rpow_le_rpow (norm_nonneg _) (norm_one_add_sgn_mul_le hsgn hu0) hL
          _ ≤ (1 + s) ^ L :=
              Real.rpow_le_rpow (by linarith) (by linarith) hL
      have h2 : Real.exp (-((1 + sgn * (u : ℂ)).arg * -(sgn.im * η))) ≤
          Real.exp (Real.pi * |η|) := by
        refine Real.exp_le_exp.mpr ?_
        calc -((1 + sgn * (u : ℂ)).arg * -(sgn.im * η))
            = (1 + sgn * (u : ℂ)).arg * (sgn.im * η) := by ring
          _ ≤ |(1 + sgn * (u : ℂ)).arg * (sgn.im * η)| := le_abs_self _
          _ = |(1 + sgn * (u : ℂ)).arg| * (|sgn.im| * |η|) := by rw [abs_mul, abs_mul]
          _ ≤ Real.pi * (1 * |η|) := by
            gcongr
            · exact abs_arg_le_pi _
            · rw [hsgn_im]
          _ = Real.pi * |η| := by ring
      calc ‖1 + sgn * (u : ℂ)‖ ^ (L - 1) *
            Real.exp (-((1 + sgn * (u : ℂ)).arg * -(sgn.im * η)))
          ≤ (1 + s) ^ L * Real.exp (Real.pi * |η|) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = Real.exp (Real.pi * |η|) * (1 + s) ^ L := mul_comm _ _
    have hw_norm : ‖w‖ = s / (2 * z) := by
      dsimp [w]
      rw [norm_div, norm_mul, norm_sgn_eq_one hsgn, Complex.norm_real,
        Real.norm_of_nonneg hs.le, ← ofReal_ofNat, ← ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      ring
    dsimp [f']
    rw [norm_mul, norm_mul, h1τw, hw_norm]
    calc ‖β‖ * ‖(1 + sgn * (u : ℂ)) ^ (β - 1)‖ * (s / (2 * z))
        ≤ ‖β‖ * (Real.exp (Real.pi * |η|) * (1 + s) ^ L) * (s / (2 * z)) := by gcongr
      _ = ‖β‖ * Real.exp (Real.pi * |η|) * s * (1 + s) ^ L / (2 * z) := by ring
  rw [hint_eq]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun τ (hτ : τ ∈ uIoc (0 : ℝ) 1) ↦ hnorm_bound τ (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hτ))
  simpa [β] using hint_le

/-! ### Main $O(z^{-1})$ asymptotic bounds and nonvanishing for $u^\pm_L(\eta, z)$ -/

/-- Quantitative $O(z^{-1})$ asymptotic approximation for $u^{\mathrm{sgn}}_L(\eta, z)$:
for $\mathrm{sgn} \in \{i, -i\}$, $L \ge 0$, and $\eta \in \mathbb{R}$, there exists a constant
$C \ge 0$ such that for all $z \ge 1$,
$$\|u^{\mathrm{sgn}}_L(\eta, z) -
  \exp(\mathrm{sgn}(z - \eta \ln(2z) - L\pi/2))\| \le \frac{C}{z}.$$ -/
theorem coulombWave_asymptotic_bound {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z →
      ‖coulombWave L η z sgn -
        exp (sgn * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2))‖ ≤
        C / z := by
  have hsgn_re : sgn.re = 0 := sgn_re_eq_zero hsgn
  let K : ℝ := ∫ s in Ioi (0 : ℝ), Real.exp (-(1 * s)) * s ^ (L + 1) * (1 + s) ^ L
  have hK_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(1 * s)) * s ^ (L + 1) * (1 + s) ^ L)
      (Ioi 0) :=
    integrableOn_rpow_mul_one_add_rpow_mul_exp (by linarith) hL zero_lt_one
  have hK_nonneg : 0 ≤ K :=
    setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦ by positivity
  let M : ℝ := ‖(L : ℂ) - sgn * (η : ℂ)‖ * Real.exp (Real.pi * |η|) /
    (2 * ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖) * K
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg
      (div_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg zero_le_two (norm_nonneg _)))
      hK_nonneg
  refine ⟨M, hM_nonneg, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := by linarith
  have hb_pos : 0 < (2 * z)⁻¹ := by positivity
  let α : ℂ := (L : ℂ) + sgn * (η : ℂ)
  let β : ℂ := (L : ℂ) - sgn * (η : ℂ)
  let P : ℂ := coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
    ((2 * (z : ℂ))⁻¹ * ((2 * z)⁻¹ : ℝ) ^ α)
  have hwave_eq : coulombWave L η z sgn =
      P * ∫ s in Ioi (0 : ℝ), exp (-(s : ℂ)) * (s : ℂ) ^ α *
        (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β := by
    rw [coulombWave_def, coulombWaveIntegral_def]
    have hsub := integral_comp_mul_left_Ioi'
      (fun t : ℝ ↦ coulombWaveIntegrand L η z t sgn) 0 hb_pos
    rw [mul_zero] at hsub
    rw [← hsub, Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat]
    have hcongr : ∫ s in Ioi (0 : ℝ), coulombWaveIntegrand L η z ((2 * z)⁻¹ * s) sgn =
        ((2 * z)⁻¹ : ℝ) ^ α * ∫ s in Ioi (0 : ℝ), exp (-(s : ℂ)) * (s : ℂ) ^ α *
          (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      exact coulombWaveIntegrand_rescale hz_pos sgn
    rw [hcongr]
    dsimp [P]
    ring
  have hgamma_eq : Gamma (α + 1) =
      ∫ s in Ioi (0 : ℝ), exp (-(s : ℂ)) * (s : ℂ) ^ α := by
    have hre : 0 < (α + 1).re := by simp [α, hsgn_re]; linarith
    rw [Gamma_eq_integral hre, GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [ofReal_exp, ofReal_neg, show α + 1 - 1 = α by ring]
  have hgamma_int : IntegrableOn (fun s : ℝ ↦ exp (-(s : ℂ)) * (s : ℂ) ^ α) (Ioi 0) := by
    have hre : 0 < (α + 1).re := by simp [α, hsgn_re]; linarith
    simpa [GammaIntegral, ofReal_exp, ofReal_neg] using GammaIntegral_convergent hre
  have hfull_int : IntegrableOn
      (fun s : ℝ ↦ exp (-(s : ℂ)) * (s : ℂ) ^ α *
        (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β) (Ioi 0) := by
    simpa using (integrableOn_pow_mul_rescaled_integrand hsgn hL η hz 0).1
  have hosc_eq : exp (sgn * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2)) =
      P * ∫ s in Ioi (0 : ℝ), exp (-(s : ℂ)) * (s : ℂ) ^ α := by
    rw [← hgamma_eq]
    dsimp [P, α]
    rw [show (L : ℂ) + sgn * (η : ℂ) + 1 = (L : ℂ) + 1 + sgn * (η : ℂ) by ring]
    exact (coulombWave_prefactor_identity hsgn hL η hz_pos).symm
  have hdiff_eq : coulombWave L η z sgn -
      exp (sgn * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2)) =
      P * ∫ s in Ioi (0 : ℝ), exp (-(s : ℂ)) * (s : ℂ) ^ α *
        ((1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β - 1) := by
    rw [hwave_eq, hosc_eq, ← mul_sub, ← integral_sub hfull_int hgamma_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    ring
  have hP_norm : ‖P‖ = ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖⁻¹ := by
    dsimp [P]
    rw [show coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
        ((2 * (z : ℂ))⁻¹ * ((2 * z)⁻¹ : ℝ) ^ α) =
      coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
        (2 * (z : ℂ))⁻¹ * ((2 * z)⁻¹ : ℝ) ^ α by ring]
    rw [coulombNormConst_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_mul,
      exp_sgn_mul_real_norm hsgn z]
    have h2 : ‖(2 : ℂ) ^ ((L : ℂ) + 1)‖ = (2 : ℝ) ^ L * 2 := by
      rw [← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      simp [Real.rpow_add zero_lt_two]
    have hph : ‖exp (-sgn * ((coulombPhase L η : ℂ) + (L : ℂ) * Real.pi / 2))‖ = 1 := by
      rw [show -sgn * ((coulombPhase L η : ℂ) + (L : ℂ) * Real.pi / 2) =
        sgn * (((-(coulombPhase L η + L * Real.pi / 2) : ℝ)) : ℂ) by push_cast; ring]
      exact exp_sgn_mul_real_norm hsgn _
    have hz1 : ‖(z : ℂ) ^ ((L : ℂ) + 1)‖ = z ^ L * z := by
      rw [norm_cpow_eq_rpow_re_of_pos hz_pos]
      simp [Real.rpow_add hz_pos]
    have h2zi : ‖(2 * (z : ℂ))⁻¹‖ = (2 * z)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hz_pos.le]
    have h2za : ‖(((2 * z)⁻¹ : ℝ) : ℂ) ^ α‖ = ((2 : ℝ) ^ L * z ^ L)⁻¹ := by
      rw [norm_cpow_eq_rpow_re_of_pos hb_pos]
      have hre : α.re = L := by simp [α, hsgn_re]
      rw [hre, Real.inv_rpow (by positivity), Real.mul_rpow zero_le_two hz_pos.le]
    have hg : ‖(‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ : ℂ)‖ =
        ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [h2, hph, hz1, h2zi, h2za, hg]
    have hz0 : z ≠ 0 := hz_pos.ne'
    have h2L : (2 : ℝ) ^ L ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two L).ne'
    have hzL : z ^ L ≠ 0 := (Real.rpow_pos_of_pos hz_pos L).ne'
    have hgn : ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ ≠ 0 :=
      (norm_gamma_one_add_add_I_pos hL η).ne'
    field_simp
  have hmaj : IntegrableOn
      (fun s : ℝ ↦ (‖β‖ * Real.exp (Real.pi * |η|) / (2 * z)) *
        (Real.exp (-(1 * s)) * s ^ (L + 1) * (1 + s) ^ L)) (Ioi 0) :=
    hK_int.const_mul _
  have hpw : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖exp (-(s : ℂ)) * (s : ℂ) ^ α * ((1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β - 1)‖ ≤
      (‖β‖ * Real.exp (Real.pi * |η|) / (2 * z)) *
        (Real.exp (-(1 * s)) * s ^ (L + 1) * (1 + s) ^ L) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_mul, norm_mul]
    have hexp : ‖exp (-(s : ℂ))‖ = Real.exp (-(1 * s)) := by
      rw [show -(s : ℂ) = (((-(1 * s) : ℝ)) : ℂ) by push_cast; ring, norm_exp_ofReal]
    have hspow : ‖(s : ℂ) ^ α‖ = s ^ L := norm_cpow_ofReal_add_sgn_mul hsgn_re L η hs
    have hsub := norm_one_add_sgn_div_cpow_sub_one_le hsgn hL η hz hs
    have hs1 : s ^ L * s = s ^ (L + 1) := by
      rw [Real.rpow_add hs, Real.rpow_one]
    calc ‖exp (-(s : ℂ))‖ * ‖(s : ℂ) ^ α‖ * ‖(1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β - 1‖
        ≤ Real.exp (-(1 * s)) * s ^ L *
            (‖β‖ * Real.exp (Real.pi * |η|) * s * (1 + s) ^ L / (2 * z)) := by
          rw [hexp, hspow]
          gcongr
      _ = (‖β‖ * Real.exp (Real.pi * |η|) / (2 * z)) *
            (Real.exp (-(1 * s)) * (s ^ L * s) * (1 + s) ^ L) := by ring
      _ = _ := by rw [hs1]
  have hint_le : ‖∫ s in Ioi (0 : ℝ), exp (-(s : ℂ)) * (s : ℂ) ^ α *
      ((1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β - 1)‖ ≤
      (‖β‖ * Real.exp (Real.pi * |η|) / (2 * z)) * K := by
    calc ‖∫ s in Ioi (0 : ℝ), exp (-(s : ℂ)) * (s : ℂ) ^ α *
            ((1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β - 1)‖
        ≤ ∫ s in Ioi (0 : ℝ), (‖β‖ * Real.exp (Real.pi * |η|) / (2 * z)) *
            (Real.exp (-(1 * s)) * s ^ (L + 1) * (1 + s) ^ L) :=
          norm_integral_le_of_norm_le hmaj hpw
      _ = (‖β‖ * Real.exp (Real.pi * |η|) / (2 * z)) * K := integral_const_mul _ _
  rw [hdiff_eq, norm_mul, hP_norm]
  calc ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖⁻¹ *
        ‖∫ s in Ioi (0 : ℝ), exp (-(s : ℂ)) * (s : ℂ) ^ α *
          ((1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β - 1)‖
      ≤ ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖⁻¹ *
          ((‖β‖ * Real.exp (Real.pi * |η|) / (2 * z)) * K) := by gcongr
    _ = M / z := by
        dsimp [M, β]
        ring

/-- Outgoing Coulomb wave asymptotic expansion as $z \to +\infty$:
$u^+_L(\eta, z) = \exp\bigl(i (z - \eta \ln(2z) - L\pi/2)\bigr) + O(z^{-1})$ for $L \ge 0$. -/
theorem coulombWavePlus_asymptotic {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    (fun z : ℝ ↦ coulombWavePlus L η z -
      exp (I * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2)))
      =O[atTop] (fun z : ℝ ↦ z⁻¹) := by
  obtain ⟨C, _, hC⟩ := coulombWave_asymptotic_bound (Or.inl rfl) hL η
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  rw [coulombWavePlus_def, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), ← div_eq_mul_inv]
  exact hC z hz

/-- Incoming Coulomb wave asymptotic expansion as $z \to +\infty$:
$u^-_L(\eta, z) = \exp\bigl(-i (z - \eta \ln(2z) - L\pi/2)\bigr) + O(z^{-1})$ for $L \ge 0$. -/
theorem coulombWaveMinus_asymptotic {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    (fun z : ℝ ↦ coulombWaveMinus L η z -
      exp (-I * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2)))
      =O[atTop] (fun z : ℝ ↦ z⁻¹) := by
  obtain ⟨C, _, hC⟩ := coulombWave_asymptotic_bound (Or.inr rfl) hL η
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  rw [coulombWaveMinus_def, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), ← div_eq_mul_inv]
  exact hC z hz

lemma coulombWave_norm_le_of_one_le {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z → ‖coulombWave L η z sgn‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := coulombWave_asymptotic_bound hsgn hL η
  refine ⟨C + 1, by linarith, fun z hz ↦ ?_⟩
  let osc : ℂ := exp (sgn * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2))
  have hosc : ‖osc‖ = 1 := by
    dsimp [osc]
    rw [show ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2) =
      (((z - η * Real.log (2 * z) - L * Real.pi / 2 : ℝ)) : ℂ) by push_cast; ring]
    exact exp_sgn_mul_real_norm hsgn _
  calc ‖coulombWave L η z sgn‖
      = ‖(coulombWave L η z sgn - osc) + osc‖ := by ring_nf
    _ ≤ ‖coulombWave L η z sgn - osc‖ + ‖osc‖ := norm_add_le _ _
    _ ≤ C / z + 1 := by rw [hosc]; gcongr; exact hC z hz
    _ ≤ C / 1 + 1 := by gcongr
    _ = C + 1 := by ring

/-- Boundedness $u^+_L(\eta, z) = O(1)$ as $z \to +\infty$ for $L \ge 0$. -/
theorem coulombWavePlus_isBigO_one {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    coulombWavePlus L η =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := coulombWave_norm_le_of_one_le (Or.inl rfl) hL η
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  simpa [coulombWavePlus_def] using hC z hz

/-- Boundedness $u^-_L(\eta, z) = O(1)$ as $z \to +\infty$ for $L \ge 0$. -/
theorem coulombWaveMinus_isBigO_one {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    coulombWaveMinus L η =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := coulombWave_norm_le_of_one_le (Or.inr rfl) hL η
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  simpa [coulombWaveMinus_def] using hC z hz

/-- Quantitative lower bound and eventual nonvanishing of $u^{\mathrm{sgn}}_L(\eta, z)$:
for $\mathrm{sgn} \in \{i, -i\}$, $L \ge 0$, and $\eta \in \mathbb{R}$, there exists $R_0 \ge 1$
such that for all $z \ge R_0$, $\frac{1}{2} \le \|u^{\mathrm{sgn}}_L(\eta, z)\|$ and in
particular $u^{\mathrm{sgn}}_L(\eta, z) \ne 0$. -/
theorem coulombWave_eventually_ne_zero {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ z : ℝ, R₀ ≤ z →
      (1 / 2 : ℝ) ≤ ‖coulombWave L η z sgn‖ ∧ coulombWave L η z sgn ≠ 0 := by
  obtain ⟨C, hC0, hC⟩ := coulombWave_asymptotic_bound hsgn hL η
  refine ⟨max 1 (2 * C), le_max_left 1 (2 * C), fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ z := (le_max_left 1 (2 * C)).trans hz
  have hz2C : 2 * C ≤ z := (le_max_right 1 (2 * C)).trans hz
  have hz_pos : 0 < z := by linarith
  let osc : ℂ := exp (sgn * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2))
  have hosc : ‖osc‖ = 1 := by
    dsimp [osc]
    rw [show ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) - (L : ℂ) * Real.pi / 2) =
      (((z - η * Real.log (2 * z) - L * Real.pi / 2 : ℝ)) : ℂ) by push_cast; ring]
    exact exp_sgn_mul_real_norm hsgn _
  have herr : ‖coulombWave L η z sgn - osc‖ ≤ 1 / 2 := by
    calc ‖coulombWave L η z sgn - osc‖
        ≤ C / z := hC z hz1
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hz_pos zero_lt_two]
          linarith
  have hhalf : (1 / 2 : ℝ) ≤ ‖coulombWave L η z sgn‖ := by
    have htri : ‖osc‖ - ‖coulombWave L η z sgn - osc‖ ≤ ‖coulombWave L η z sgn‖ := by
      have h := norm_add_le (coulombWave L η z sgn) (osc - coulombWave L η z sgn)
      rw [show coulombWave L η z sgn + (osc - coulombWave L η z sgn) = osc by ring,
        norm_sub_rev] at h
      linarith
    linarith
  exact ⟨hhalf, norm_pos_iff.mp (by linarith)⟩

/-- Eventual nonvanishing of $z \mapsto u^+_L(\eta, z)$ as $z \to +\infty$ for $L \ge 0$. -/
theorem coulombWavePlus_eventually_ne_zero {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    ∀ᶠ z : ℝ in atTop, coulombWavePlus L η z ≠ 0 := by
  obtain ⟨R₀, _, hR₀⟩ := coulombWave_eventually_ne_zero (Or.inl rfl) hL η
  filter_upwards [eventually_ge_atTop R₀] with z hz
  exact (hR₀ z hz).2

/-- Eventual nonvanishing of $z \mapsto u^-_L(\eta, z)$ as $z \to +\infty$ for $L \ge 0$. -/
theorem coulombWaveMinus_eventually_ne_zero {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    ∀ᶠ z : ℝ in atTop, coulombWaveMinus L η z ≠ 0 := by
  obtain ⟨R₀, _, hR₀⟩ := coulombWave_eventually_ne_zero (Or.inr rfl) hL η
  filter_upwards [eventually_ge_atTop R₀] with z hz
  exact (hR₀ z hz).2

/-! ### Derivative and logarithmic-derivative asymptotics -/

/-- Quantitative derivative approximation $\frac{d}{dz} u^{\mathrm{sgn}}_L(\eta, z) =
\mathrm{sgn}\, u^{\mathrm{sgn}}_L(\eta, z) + O(z^{-1})$ for $z \ge 1$. -/
theorem deriv_coulombWave_sub_asymptotic {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z →
      ‖deriv (coulombWave L η · sgn) z - sgn * coulombWave L η z sgn‖ ≤ C / z := by
  have hsgn_re : sgn.re = 0 := sgn_re_eq_zero hsgn
  obtain ⟨Cw, hCw0, hCw⟩ := coulombWave_norm_le_of_one_le hsgn hL η
  let K₁ : ℝ := ∫ s in Ioi (0 : ℝ), Real.exp (-(1 * s)) * s ^ (L + 1) * (1 + s) ^ L
  have hK₁_nonneg : 0 ≤ K₁ :=
    setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦ by positivity
  let C : ℝ := |L + 1| * Cw +
    Real.exp (Real.pi * |η|) * K₁ / ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖
  have hC0 : 0 ≤ C :=
    add_nonneg (mul_nonneg (abs_nonneg _) hCw0)
      (div_nonneg (mul_nonneg (Real.exp_pos _).le hK₁_nonneg) (norm_nonneg _))
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := by linarith
  have hb_pos : 0 < (2 * z)⁻¹ := by positivity
  rw [deriv_coulombWave hsgn hL η hz_pos]
  set I₁ : ℂ := ∫ t in Ioi (0 : ℝ), (t : ℂ) * coulombWaveIntegrand L η z t sgn
  have hsplit : ((sgn + ((L : ℂ) + 1) / (z : ℂ)) * coulombWave L η z sgn -
        2 * coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) * I₁) -
      sgn * coulombWave L η z sgn =
      ((L : ℂ) + 1) / (z : ℂ) * coulombWave L η z sgn -
        2 * coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) * I₁ := by
    ring
  rw [hsplit]
  have hterm1 : ‖((L : ℂ) + 1) / (z : ℂ) * coulombWave L η z sgn‖ ≤ (|L + 1| * Cw) / z := by
    rw [norm_mul, norm_div, ← ofReal_one, ← ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le]
    calc (|L + 1| / z) * ‖coulombWave L η z sgn‖
        ≤ (|L + 1| / z) * Cw := by gcongr; exact hCw z hz
      _ = (|L + 1| * Cw) / z := by ring
  let α : ℂ := (L : ℂ) + sgn * (η : ℂ)
  let β : ℂ := (L : ℂ) - sgn * (η : ℂ)
  let J₁ : ℂ := ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ 1 *
    (exp (-(s : ℂ)) * (s : ℂ) ^ α * (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β)
  have hI₁_eq : I₁ = (2 * (z : ℂ))⁻¹ * (2 * (z : ℂ))⁻¹ * ((2 * z)⁻¹ : ℝ) ^ α * J₁ := by
    dsimp [I₁, J₁]
    have hsub := integral_comp_mul_left_Ioi'
      (fun t : ℝ ↦ (t : ℂ) * coulombWaveIntegrand L η z t sgn) 0 hb_pos
    rw [mul_zero] at hsub
    rw [← hsub, Complex.real_smul]
    have hcongr : ∫ s in Ioi (0 : ℝ),
        ((((2 * z)⁻¹ * s : ℝ) : ℂ) * coulombWaveIntegrand L η z ((2 * z)⁻¹ * s) sgn) =
        ((2 * (z : ℂ))⁻¹ * ((2 * z)⁻¹ : ℝ) ^ α) *
          ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ 1 * (exp (-(s : ℂ)) * (s : ℂ) ^ α *
            (1 + sgn * (s : ℂ) / (2 * (z : ℂ))) ^ β) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [coulombWaveIntegrand_rescale hz_pos sgn]
      push_cast
      ring
    rw [hcongr, ofReal_inv, ofReal_mul, ofReal_ofNat]
    ring
  have hJ₁_bound : ‖J₁‖ ≤ Real.exp (Real.pi * |η|) * K₁ := by
    simpa [J₁, K₁] using (integrableOn_pow_mul_rescaled_integrand hsgn hL η hz 1).2
  have hterm2 : ‖2 * coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) *
      exp (sgn * (z : ℂ)) * I₁‖ ≤
      (Real.exp (Real.pi * |η|) * K₁ / ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖) / z := by
    rw [hI₁_eq]
    rw [show 2 * coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
        ((2 * (z : ℂ))⁻¹ * (2 * (z : ℂ))⁻¹ * ((2 * z)⁻¹ : ℝ) ^ α * J₁) =
      (2 * coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
        (2 * (z : ℂ))⁻¹ * (2 * (z : ℂ))⁻¹ * ((2 * z)⁻¹ : ℝ) ^ α) * J₁ by ring]
    rw [norm_mul, coulombNormConst_def]
    simp only [norm_mul, norm_div, norm_ofNat]
    have h2 : ‖(2 : ℂ) ^ ((L : ℂ) + 1)‖ = (2 : ℝ) ^ L * 2 := by
      rw [← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      simp [Real.rpow_add zero_lt_two]
    have hph : ‖exp (-sgn * ((coulombPhase L η : ℂ) + (L : ℂ) * Real.pi / 2))‖ = 1 := by
      rw [show -sgn * ((coulombPhase L η : ℂ) + (L : ℂ) * Real.pi / 2) =
        sgn * (((-(coulombPhase L η + L * Real.pi / 2) : ℝ)) : ℂ) by push_cast; ring]
      exact exp_sgn_mul_real_norm hsgn _
    have hz1 : ‖(z : ℂ) ^ ((L : ℂ) + 1)‖ = z ^ L * z := by
      rw [norm_cpow_eq_rpow_re_of_pos hz_pos]
      simp [Real.rpow_add hz_pos]
    have h2zi : ‖(2 * (z : ℂ))⁻¹‖ = (2 * z)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hz_pos.le]
    have h2za : ‖(((2 * z)⁻¹ : ℝ) : ℂ) ^ α‖ = ((2 : ℝ) ^ L * z ^ L)⁻¹ := by
      rw [norm_cpow_eq_rpow_re_of_pos hb_pos]
      have hre : α.re = L := by simp [α, hsgn_re]
      rw [hre, Real.inv_rpow (by positivity), Real.mul_rpow zero_le_two hz_pos.le]
    have hg : ‖(‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ : ℂ)‖ =
        ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [h2, hph, hz1, exp_sgn_mul_real_norm hsgn z, h2zi, h2za, hg]
    have hpref_eq : 2 * ((2 : ℝ) ^ L * 2 * 1 / ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖) *
        (z ^ L * z) * 1 * (2 * z)⁻¹ * (2 * z)⁻¹ * ((2 : ℝ) ^ L * z ^ L)⁻¹ =
        (‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ * z)⁻¹ := by
      have hz0 : z ≠ 0 := hz_pos.ne'
      have h2L : (2 : ℝ) ^ L ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two L).ne'
      have hzL : z ^ L ≠ 0 := (Real.rpow_pos_of_pos hz_pos L).ne'
      have hgn : ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ ≠ 0 :=
        (norm_gamma_one_add_add_I_pos hL η).ne'
      field_simp
    rw [hpref_eq]
    calc (‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ * z)⁻¹ * ‖J₁‖
        ≤ (‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ * z)⁻¹ * (Real.exp (Real.pi * |η|) * K₁) := by
          gcongr
      _ = (Real.exp (Real.pi * |η|) * K₁ / ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖) / z := by
          ring
  calc ‖((L : ℂ) + 1) / (z : ℂ) * coulombWave L η z sgn -
          2 * coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) * I₁‖
      ≤ ‖((L : ℂ) + 1) / (z : ℂ) * coulombWave L η z sgn‖ +
          ‖2 * coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) * I₁‖ :=
        norm_sub_le _ _
    _ ≤ (|L + 1| * Cw) / z +
          (Real.exp (Real.pi * |η|) * K₁ / ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖) / z := by
        gcongr
    _ = C / z := by
        dsimp [C]
        ring

/-- Boundedness of the first derivative $\frac{d}{dz} u^+_L(\eta, z) = O(1)$ as $z \to +\infty$
for $L \ge 0$. -/
theorem deriv_coulombWavePlus_isBigO_one {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    deriv (coulombWavePlus L η) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨Cw, _, hCw⟩ := coulombWave_norm_le_of_one_le (Or.inl rfl) hL η
  obtain ⟨Cd, _, hCd⟩ := deriv_coulombWave_sub_asymptotic (Or.inl rfl) hL η
  refine isBigO_iff.mpr ⟨Cd + Cw, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have h1 : ‖deriv (coulombWavePlus L η) z - I * coulombWavePlus L η z‖ ≤ Cd / z := by
    change ‖deriv (fun x : ℝ ↦ coulombWave L η x I) z - I * coulombWave L η z I‖ ≤ Cd / z
    exact hCd z hz
  have h2 : ‖coulombWavePlus L η z‖ ≤ Cw := by
    change ‖coulombWave L η z I‖ ≤ Cw
    exact hCw z hz
  have htri : ‖deriv (coulombWavePlus L η) z‖ ≤
      ‖deriv (coulombWavePlus L η) z - I * coulombWavePlus L η z‖ +
        ‖I * coulombWavePlus L η z‖ := by
    have h := norm_add_le (deriv (coulombWavePlus L η) z - I * coulombWavePlus L η z)
      (I * coulombWavePlus L η z)
    simpa using h
  rw [norm_mul, norm_I, one_mul] at htri
  have hdiv : Cd / z ≤ Cd := div_le_self (by linarith) hz
  simpa using (htri.trans (add_le_add (h1.trans hdiv) h2))

/-- Boundedness of the first derivative $\frac{d}{dz} u^-_L(\eta, z) = O(1)$ as $z \to +\infty$
for $L \ge 0$. -/
theorem deriv_coulombWaveMinus_isBigO_one {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    deriv (coulombWaveMinus L η) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨Cw, _, hCw⟩ := coulombWave_norm_le_of_one_le (Or.inr rfl) hL η
  obtain ⟨Cd, _, hCd⟩ := deriv_coulombWave_sub_asymptotic (Or.inr rfl) hL η
  refine isBigO_iff.mpr ⟨Cd + Cw, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have h1 : ‖deriv (coulombWaveMinus L η) z - (-I) * coulombWaveMinus L η z‖ ≤ Cd / z := by
    change
      ‖deriv (fun x : ℝ ↦ coulombWave L η x (-I)) z - (-I) * coulombWave L η z (-I)‖ ≤ Cd / z
    exact hCd z hz
  have h2 : ‖coulombWaveMinus L η z‖ ≤ Cw := by
    change ‖coulombWave L η z (-I)‖ ≤ Cw
    exact hCw z hz
  have htri : ‖deriv (coulombWaveMinus L η) z‖ ≤
      ‖deriv (coulombWaveMinus L η) z - (-I) * coulombWaveMinus L η z‖ +
        ‖(-I) * coulombWaveMinus L η z‖ := by
    have h := norm_add_le (deriv (coulombWaveMinus L η) z - (-I) * coulombWaveMinus L η z)
      ((-I) * coulombWaveMinus L η z)
    simpa using h
  rw [norm_mul, norm_neg, norm_I, one_mul] at htri
  have hdiv : Cd / z ≤ Cd := div_le_self (by linarith) hz
  simpa using (htri.trans (add_le_add (h1.trans hdiv) h2))

private lemma coulombWave_logDeriv_asymptotic_aux {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    (fun z : ℝ ↦ deriv (coulombWave L η · sgn) z / coulombWave L η z sgn - sgn)
      =O[atTop] (fun z : ℝ ↦ z⁻¹) := by
  obtain ⟨R₀, hR₀1, hR₀⟩ := coulombWave_eventually_ne_zero hsgn hL η
  obtain ⟨Cd, _, hCd⟩ := deriv_coulombWave_sub_asymptotic hsgn hL η
  refine isBigO_iff.mpr ⟨2 * Cd, ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with z hz
  have hz1 : 1 ≤ z := hR₀1.trans hz
  have hz_pos : 0 < z := by linarith
  obtain ⟨hhalf, hne⟩ := hR₀ z hz
  rw [div_sub' hne, norm_div]
  have hnum : ‖deriv (coulombWave L η · sgn) z - coulombWave L η z sgn * sgn‖ ≤ Cd / z := by
    rw [mul_comm]
    exact hCd z hz1
  have hinv_norm : ‖coulombWave L η z sgn‖⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by positivity) hhalf
    norm_num at h
    exact h
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
  calc ‖deriv (coulombWave L η · sgn) z - coulombWave L η z sgn * sgn‖ / ‖coulombWave L η z sgn‖
      = ‖deriv (coulombWave L η · sgn) z - coulombWave L η z sgn * sgn‖ *
          ‖coulombWave L η z sgn‖⁻¹ := div_eq_mul_inv _ _
    _ ≤ (Cd / z) * 2 := by gcongr
    _ = 2 * Cd * z⁻¹ := by ring

/-- Outgoing logarithmic-derivative asymptotic:
$\frac{\frac{d}{dz} u^+_L(\eta, z)}{u^+_L(\eta, z)} = i + O(z^{-1})$ as $z \to +\infty$
for $L \ge 0$. -/
theorem coulombWavePlus_logDeriv_asymptotic {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    (fun z : ℝ ↦ deriv (coulombWavePlus L η) z / coulombWavePlus L η z - I)
      =O[atTop] (fun z : ℝ ↦ z⁻¹) := by
  change (fun z : ℝ ↦ deriv (fun x : ℝ ↦ coulombWave L η x I) z / coulombWave L η z I - I)
    =O[atTop] (fun z : ℝ ↦ z⁻¹)
  exact coulombWave_logDeriv_asymptotic_aux (Or.inl rfl) hL η

/-- Incoming logarithmic-derivative asymptotic:
$\frac{\frac{d}{dz} u^-_L(\eta, z)}{u^-_L(\eta, z)} = -i + O(z^{-1})$ as $z \to +\infty$
for $L \ge 0$. -/
theorem coulombWaveMinus_logDeriv_asymptotic {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    (fun z : ℝ ↦ deriv (coulombWaveMinus L η) z / coulombWaveMinus L η z - (-I))
      =O[atTop] (fun z : ℝ ↦ z⁻¹) := by
  change (fun z : ℝ ↦ deriv (fun x : ℝ ↦ coulombWave L η x (-I)) z / coulombWave L η z (-I) - (-I))
    =O[atTop] (fun z : ℝ ↦ z⁻¹)
  exact coulombWave_logDeriv_asymptotic_aux (Or.inr rfl) hL η

/-! ### Rescaled radial Coulomb and Riccati–Hankel asymptotics for $P > 0$ -/

private lemma tendsto_const_mul_atTop {P : ℝ} (hP : 0 < P) :
    Tendsto (fun R : ℝ ↦ P * R) atTop atTop :=
  tendsto_const_nhds.pos_mul_atTop hP tendsto_id

private lemma isBigO_inv_comp_const_mul {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ (P * R)⁻¹) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  refine isBigO_iff.mpr ⟨P⁻¹, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [mul_inv, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- Rescaled outgoing Coulomb wave asymptotic along $z = P R$ ($P > 0$):
$u^+_L(\eta, P R) = \exp\bigl(i (P R - \eta \ln(2PR) - L\pi/2)\bigr) + O(R^{-1})$
as $R \to +\infty$. -/
theorem coulombWavePlus_rescaled_asymptotic {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ coulombWavePlus L η (P * R) -
      exp (I * ((P * R : ℂ) - (η : ℂ) * (Real.log (2 * P * R) : ℂ) -
        (L : ℂ) * Real.pi / 2)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hcomp := (coulombWavePlus_asymptotic hL η).comp_tendsto (tendsto_const_mul_atTop hP)
  have heq : (fun R : ℝ ↦ coulombWavePlus L η (P * R) -
      exp (I * ((P * R : ℂ) - (η : ℂ) * (Real.log (2 * P * R) : ℂ) -
        (L : ℂ) * Real.pi / 2))) =
      ((fun z : ℝ ↦ coulombWavePlus L η z -
        exp (I * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) -
          (L : ℂ) * Real.pi / 2))) ∘ fun R : ℝ ↦ P * R) := by
    ext R
    simp only [Function.comp_def, ofReal_mul, mul_assoc]
  rw [heq]
  exact hcomp.trans (isBigO_inv_comp_const_mul hP)

/-- Rescaled incoming Coulomb wave asymptotic along $z = P R$ ($P > 0$):
$u^-_L(\eta, P R) = \exp\bigl(-i (P R - \eta \ln(2PR) - L\pi/2)\bigr) + O(R^{-1})$
as $R \to +\infty$. -/
theorem coulombWaveMinus_rescaled_asymptotic {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ coulombWaveMinus L η (P * R) -
      exp (-I * ((P * R : ℂ) - (η : ℂ) * (Real.log (2 * P * R) : ℂ) -
        (L : ℂ) * Real.pi / 2)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hcomp := (coulombWaveMinus_asymptotic hL η).comp_tendsto (tendsto_const_mul_atTop hP)
  have heq : (fun R : ℝ ↦ coulombWaveMinus L η (P * R) -
      exp (-I * ((P * R : ℂ) - (η : ℂ) * (Real.log (2 * P * R) : ℂ) -
        (L : ℂ) * Real.pi / 2))) =
      ((fun z : ℝ ↦ coulombWaveMinus L η z -
        exp (-I * ((z : ℂ) - (η : ℂ) * (Real.log (2 * z) : ℂ) -
          (L : ℂ) * Real.pi / 2))) ∘ fun R : ℝ ↦ P * R) := by
    ext R
    simp only [Function.comp_def, ofReal_mul, mul_assoc]
  rw [heq]
  exact hcomp.trans (isBigO_inv_comp_const_mul hP)

/-- Rescaled outgoing Coulomb wave boundedness $u^+_L(\eta, P R) = O(1)$ as $R \to +\infty$
for $L \ge 0$ and $P > 0$. -/
theorem coulombWavePlus_rescaled_isBigO_one {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ coulombWavePlus L η (P * R)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (coulombWavePlus_isBigO_one hL η).comp_tendsto (tendsto_const_mul_atTop hP)

/-- Rescaled incoming Coulomb wave boundedness $u^-_L(\eta, P R) = O(1)$ as $R \to +\infty$
for $L \ge 0$ and $P > 0$. -/
theorem coulombWaveMinus_rescaled_isBigO_one {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ coulombWaveMinus L η (P * R)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (coulombWaveMinus_isBigO_one hL η).comp_tendsto (tendsto_const_mul_atTop hP)

/-- Rescaled outgoing Coulomb derivative boundedness
$\frac{d}{dR} u^+_L(\eta, P R) = O(1)$ as $R \to +\infty$ for $L \ge 0$ and $P > 0$. -/
theorem deriv_coulombWavePlus_rescaled_isBigO_one {L : ℝ} (hL : 0 ≤ L) (η : ℝ)
    {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ deriv (fun r : ℝ ↦ coulombWavePlus L η (P * r)) R)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hcomp := ((deriv_coulombWavePlus_isBigO_one hL η).comp_tendsto
    (tendsto_const_mul_atTop hP)).const_mul_left (P : ℂ)
  refine hcomp.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hf : DifferentiableAt ℝ (coulombWavePlus L η) (P * R) :=
    (hasDerivAt_coulombWavePlus hL η (mul_pos hP hR)).choose_spec.differentiableAt
  have hlin : HasDerivAt (fun r : ℝ ↦ P * r) P R := by
    simpa using (hasDerivAt_id R).const_mul P
  simpa [Function.comp_def] using (hf.hasDerivAt.scomp R hlin).deriv.symm

/-- Rescaled incoming Coulomb derivative boundedness
$\frac{d}{dR} u^-_L(\eta, P R) = O(1)$ as $R \to +\infty$ for $L \ge 0$ and $P > 0$. -/
theorem deriv_coulombWaveMinus_rescaled_isBigO_one {L : ℝ} (hL : 0 ≤ L) (η : ℝ)
    {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ deriv (fun r : ℝ ↦ coulombWaveMinus L η (P * r)) R)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hcomp := ((deriv_coulombWaveMinus_isBigO_one hL η).comp_tendsto
    (tendsto_const_mul_atTop hP)).const_mul_left (P : ℂ)
  refine hcomp.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hf : DifferentiableAt ℝ (coulombWaveMinus L η) (P * R) :=
    (hasDerivAt_coulombWaveMinus hL η (mul_pos hP hR)).choose_spec.differentiableAt
  have hlin : HasDerivAt (fun r : ℝ ↦ P * r) P R := by
    simpa using (hasDerivAt_id R).const_mul P
  simpa [Function.comp_def] using (hf.hasDerivAt.scomp R hlin).deriv.symm

/-- Rescaled outgoing logarithmic-derivative asymptotic:
$\frac{\frac{d}{dR} u^+_L(\eta, P R)}{u^+_L(\eta, P R)} = i P + O(R^{-1})$ as $R \to +\infty$
for $L \ge 0$ and $P > 0$. -/
theorem coulombWavePlus_rescaled_logDeriv_asymptotic {L : ℝ} (hL : 0 ≤ L) (η : ℝ)
    {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦
      deriv (fun r : ℝ ↦ coulombWavePlus L η (P * r)) R / coulombWavePlus L η (P * R) -
        I * (P : ℂ))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hcomp := ((coulombWavePlus_logDeriv_asymptotic hL η).comp_tendsto
    (tendsto_const_mul_atTop hP)).const_mul_left (P : ℂ)
  have hbigO : (fun R : ℝ ↦ (P : ℂ) *
      (deriv (coulombWavePlus L η) (P * R) / coulombWavePlus L η (P * R) - I))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) :=
    hcomp.trans (isBigO_inv_comp_const_mul hP)
  refine hbigO.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hf : DifferentiableAt ℝ (coulombWavePlus L η) (P * R) :=
    (hasDerivAt_coulombWavePlus hL η (mul_pos hP hR)).choose_spec.differentiableAt
  have hlin : HasDerivAt (fun r : ℝ ↦ P * r) P R := by
    simpa using (hasDerivAt_id R).const_mul P
  have hderiv : deriv (fun r : ℝ ↦ coulombWavePlus L η (P * r)) R =
      (P : ℂ) * deriv (coulombWavePlus L η) (P * R) := by
    simpa [Function.comp_def, mul_comm] using (hf.hasDerivAt.scomp R hlin).deriv
  rw [hderiv]
  ring

/-- Rescaled incoming logarithmic-derivative asymptotic:
$\frac{\frac{d}{dR} u^-_L(\eta, P R)}{u^-_L(\eta, P R)} = -i P + O(R^{-1})$ as $R \to +\infty$
for $L \ge 0$ and $P > 0$. -/
theorem coulombWaveMinus_rescaled_logDeriv_asymptotic {L : ℝ} (hL : 0 ≤ L) (η : ℝ)
    {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦
      deriv (fun r : ℝ ↦ coulombWaveMinus L η (P * r)) R / coulombWaveMinus L η (P * R) -
        (-I * (P : ℂ)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hcomp := ((coulombWaveMinus_logDeriv_asymptotic hL η).comp_tendsto
    (tendsto_const_mul_atTop hP)).const_mul_left (P : ℂ)
  have hbigO : (fun R : ℝ ↦ (P : ℂ) *
      (deriv (coulombWaveMinus L η) (P * R) / coulombWaveMinus L η (P * R) - (-I)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) :=
    hcomp.trans (isBigO_inv_comp_const_mul hP)
  refine hbigO.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hf : DifferentiableAt ℝ (coulombWaveMinus L η) (P * R) :=
    (hasDerivAt_coulombWaveMinus hL η (mul_pos hP hR)).choose_spec.differentiableAt
  have hlin : HasDerivAt (fun r : ℝ ↦ P * r) P R := by
    simpa using (hasDerivAt_id R).const_mul P
  have hderiv : deriv (fun r : ℝ ↦ coulombWaveMinus L η (P * r)) R =
      (P : ℂ) * deriv (coulombWaveMinus L η) (P * R) := by
    simpa [Function.comp_def, mul_comm] using (hf.hasDerivAt.scomp R hlin).deriv
  rw [hderiv]
  ring

/-- Half-integer outgoing Riccati–Hankel asymptotic:
$h^+_{\ell_k}(P R) = \exp\bigl(i (P R - \ell_k \pi / 2)\bigr) + O(R^{-1})$ as $R \to +\infty$
with $\ell_k = k + 3/2$ and $P > 0$. -/
theorem riccatiHankelHalfPlus_rescaled_asymptotic (k : ℕ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ riccatiHankelHalfPlus k (P * R) -
      exp (I * ((P * R : ℂ) - ((k : ℂ) + 3 / 2) * Real.pi / 2)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hasymp := coulombWavePlus_rescaled_asymptotic
    (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3 / 2) 0 hP
  simpa [riccatiHankelHalfPlus_def] using hasymp

/-- Half-integer incoming Riccati–Hankel asymptotic:
$h^-_{\ell_k}(P R) = \exp\bigl(-i (P R - \ell_k \pi / 2)\bigr) + O(R^{-1})$ as $R \to +\infty$
with $\ell_k = k + 3/2$ and $P > 0$. -/
theorem riccatiHankelHalfMinus_rescaled_asymptotic (k : ℕ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ riccatiHankelHalfMinus k (P * R) -
      exp (-I * ((P * R : ℂ) - ((k : ℂ) + 3 / 2) * Real.pi / 2)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hasymp := coulombWaveMinus_rescaled_asymptotic
    (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3 / 2) 0 hP
  simpa [riccatiHankelHalfMinus_def] using hasymp

end Complex
