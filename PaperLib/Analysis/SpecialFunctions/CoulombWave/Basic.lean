module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Coulomb Wave Functions and the Radial Coulomb Differential Equation

Complex and real analytic theory of the incoming and outgoing Coulomb wave functions
$u^\mp_L(\eta, z)$ and the regular and irregular Coulomb functions $F_L(\eta, z)$ and
$G_L(\eta, z)$ for non-negative angular momentum $L \ge 0$, Sommerfeld parameter
$\eta \in \mathbb{R}$, and positive radial coordinate $z > 0$, together with their half-integer
Riccati–Hankel specialization $h^\pm_{k + 3/2}(z) = u^\pm_{k + 3/2}(0, z)$:

1. **Laplace-integral representation and Coulomb phase**: for $L \ge 0$, $\eta \in \mathbb{R}$,
   and $z > 0$,
   $$u^\pm_L(\eta, z) = \frac{2^{L+1} e^{\mp i(\sigma_L(\eta) + L\pi/2)}}
     {\|\Gamma(L + 1 + i\eta)\|} z^{L+1} e^{\pm i z}
     \int_0^\infty e^{-2zt} t^{L \pm i\eta} (1 \pm i t)^{L \mp i\eta} \, dt,$$
   where $\sigma_L(\eta) = \arg \Gamma(L + 1 + i\eta)$ is the Coulomb phase shift.
2. **Symmetries and special values**: complex-conjugation duality
   $u^-_L(\eta, z) = \overline{u^+_L(\eta, z)}$, real-valued decomposition
   $u^\pm_L(\eta, z) = e^{\mp i \sigma_L(\eta)} (G_L(\eta, z) \pm i F_L(\eta, z))$, and the
   zero-charge $s$-wave plane-wave identity $u^\pm_0(0, z) = e^{\pm i z}$.
3. **Regularity and Coulomb differential equation**: $C^2$ smoothness on $(0, \infty)$ and exact
   satisfaction of the Coulomb ODE
   $$-\frac{d^2}{dz^2} u^\pm_L(\eta, z) +
     \left(\frac{2\eta}{z} + \frac{L(L+1)}{z^2} - 1\right) u^\pm_L(\eta, z) = 0,$$
   its rescaled radial Schrödinger form for $R \mapsto u^\pm_L(d / (2P), P R)$, and the free
   centrifugal Riccati–Hankel ODE at $\eta = 0$.

## Main declarations

* `Complex.coulombPhase`, `Complex.coulombWaveIntegrand`, `Complex.coulombWaveIntegral`,
  `Complex.coulombNormConst`, `Complex.coulombWave`, `Complex.coulombWavePlus`,
  `Complex.coulombWaveMinus`, `Complex.coulombHankelPlus`, `Complex.coulombHankelMinus`,
  `Real.coulombG`, `Real.coulombF`, `Complex.riccatiHankelHalfPlus`,
  `Complex.riccatiHankelHalfMinus`.
* `Complex.coulombWaveMinus_eq_star_coulombWavePlus`,
  `Complex.coulombWavePlus_eq_coulombG_add_I_coulombF`,
  `Complex.coulombWaveMinus_eq_coulombG_sub_I_coulombF`,
  `Complex.coulombWavePlus_zero`, `Complex.coulombWaveMinus_zero`.
* `Complex.hasDerivAt_coulombWavePlus`, `Complex.hasDerivAt_coulombWaveMinus`,
  `Complex.hasDerivAt_deriv_coulombWavePlus`, `Complex.hasDerivAt_deriv_coulombWaveMinus`,
  `Complex.deriv_coulombWave`, `Complex.coulombWavePlus_ode`, `Complex.coulombWaveMinus_ode`,
  `Complex.coulombWavePlus_rescaled_ode`, `Complex.coulombWaveMinus_rescaled_ode`,
  `Complex.riccatiHankelHalfPlus_ode`, `Complex.riccatiHankelHalfMinus_ode`.

## References

* S. L. Yakovlev, *Wave function asymptotics for scattering of three-particles with Coulomb
  interaction*, arXiv:2206.07374 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Definitions of Coulomb phase, Laplace integrand, and Coulomb wave functions -/

/-- The Coulomb phase shift $\sigma_L(\eta) = \arg \Gamma(L + 1 + i\eta)$. -/
def coulombPhase (L η : ℝ) : ℝ :=
  (Gamma ((L : ℂ) + 1 + (η : ℂ) * I)).arg

theorem coulombPhase_def (L η : ℝ) :
    coulombPhase L η = (Gamma ((L : ℂ) + 1 + (η : ℂ) * I)).arg := rfl

@[simp, grind =]
theorem coulombPhase_zero_zero : coulombPhase 0 0 = 0 := by
  simp [coulombPhase_def]

/-- The Laplace integrand
$e^{-2zt} t^{L + \mathrm{sgn}\,\eta} (1 + \mathrm{sgn}\,t)^{L - \mathrm{sgn}\,\eta}$
for the Coulomb wave integral on $(0, \infty)$. -/
def coulombWaveIntegrand (L η z t : ℝ) (sgn : ℂ) : ℂ :=
  exp (-2 * (z : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
    (1 + sgn * (t : ℂ)) ^ ((L : ℂ) - sgn * (η : ℂ))

theorem coulombWaveIntegrand_def (L η z t : ℝ) (sgn : ℂ) :
    coulombWaveIntegrand L η z t sgn =
      exp (-2 * (z : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
        (1 + sgn * (t : ℂ)) ^ ((L : ℂ) - sgn * (η : ℂ)) := rfl

/-- The half-line Laplace integral
$\int_0^\infty e^{-2zt} t^{L + \mathrm{sgn}\,\eta}
(1 + \mathrm{sgn}\,t)^{L - \mathrm{sgn}\,\eta}\,dt$. -/
def coulombWaveIntegral (L η z : ℝ) (sgn : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), coulombWaveIntegrand L η z t sgn

theorem coulombWaveIntegral_def (L η z : ℝ) (sgn : ℂ) :
    coulombWaveIntegral L η z sgn =
      ∫ t in Ioi (0 : ℝ), coulombWaveIntegrand L η z t sgn := rfl

/-- The normalization prefactor
$2^{L+1} e^{-\mathrm{sgn}(\sigma_L(\eta) + L\pi/2)} / \|\Gamma(L + 1 + i\eta)\|$. -/
def coulombNormConst (L η : ℝ) (sgn : ℂ) : ℂ :=
  (2 : ℂ) ^ ((L : ℂ) + 1) *
    exp (-sgn * ((coulombPhase L η : ℂ) + (L : ℂ) * Real.pi / 2)) /
    ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖

theorem coulombNormConst_def (L η : ℝ) (sgn : ℂ) :
    coulombNormConst L η sgn =
      (2 : ℂ) ^ ((L : ℂ) + 1) *
        exp (-sgn * ((coulombPhase L η : ℂ) + (L : ℂ) * Real.pi / 2)) /
        ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ := rfl

/-- Unified Coulomb wave function $u^{\mathrm{sgn}}_L(\eta, z)$ for $\mathrm{sgn} = \pm i$. -/
def coulombWave (L η z : ℝ) (sgn : ℂ) : ℂ :=
  coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
    coulombWaveIntegral L η z sgn

theorem coulombWave_def (L η z : ℝ) (sgn : ℂ) :
    coulombWave L η z sgn =
      coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
        coulombWaveIntegral L η z sgn := rfl

/-- Outgoing Coulomb wave function
$u^+_L(\eta, z) = e^{-i\sigma_L(\eta)} (G_L(\eta, z) + i F_L(\eta, z))$. -/
def coulombWavePlus (L η z : ℝ) : ℂ := coulombWave L η z I

theorem coulombWavePlus_def (L η z : ℝ) :
    coulombWavePlus L η z = coulombWave L η z I := rfl

/-- Incoming Coulomb wave function
$u^-_L(\eta, z) = e^{+i\sigma_L(\eta)} (G_L(\eta, z) - i F_L(\eta, z))$. -/
def coulombWaveMinus (L η z : ℝ) : ℂ := coulombWave L η z (-I)

theorem coulombWaveMinus_def (L η z : ℝ) :
    coulombWaveMinus L η z = coulombWave L η z (-I) := rfl

/-- Outgoing Coulomb–Hankel combination
$H^+_L(\eta, z) = e^{i\sigma_L(\eta)} u^+_L(\eta, z) = G_L(\eta, z) + i F_L(\eta, z)$. -/
def coulombHankelPlus (L η z : ℝ) : ℂ :=
  exp (I * (coulombPhase L η : ℂ)) * coulombWavePlus L η z

theorem coulombHankelPlus_def (L η z : ℝ) :
    coulombHankelPlus L η z = exp (I * (coulombPhase L η : ℂ)) * coulombWavePlus L η z := rfl

/-- Incoming Coulomb–Hankel combination
$H^-_L(\eta, z) = e^{-i\sigma_L(\eta)} u^-_L(\eta, z) = G_L(\eta, z) - i F_L(\eta, z)$. -/
def coulombHankelMinus (L η z : ℝ) : ℂ :=
  exp (-I * (coulombPhase L η : ℂ)) * coulombWaveMinus L η z

theorem coulombHankelMinus_def (L η z : ℝ) :
    coulombHankelMinus L η z =
      exp (-I * (coulombPhase L η : ℂ)) * coulombWaveMinus L η z := rfl

/-- Half-integer outgoing Riccati–Hankel function
$h^+_{\ell_k}(z) = u^+_{k + 3/2}(0, z)$ with $\ell_k = k + 3/2$. -/
def riccatiHankelHalfPlus (k : ℕ) (z : ℝ) : ℂ :=
  coulombWavePlus ((k : ℝ) + 3 / 2) 0 z

theorem riccatiHankelHalfPlus_def (k : ℕ) (z : ℝ) :
    riccatiHankelHalfPlus k z = coulombWavePlus ((k : ℝ) + 3 / 2) 0 z := rfl

/-- Half-integer incoming Riccati–Hankel function
$h^-_{\ell_k}(z) = u^-_{k + 3/2}(0, z)$ with $\ell_k = k + 3/2$. -/
def riccatiHankelHalfMinus (k : ℕ) (z : ℝ) : ℂ :=
  coulombWaveMinus ((k : ℝ) + 3 / 2) 0 z

theorem riccatiHankelHalfMinus_def (k : ℕ) (z : ℝ) :
    riccatiHankelHalfMinus k z = coulombWaveMinus ((k : ℝ) + 3 / 2) 0 z := rfl

end Complex

namespace Real

/-- The irregular Coulomb wave function $G_L(\eta, z)$. -/
def coulombG (L η z : ℝ) : ℝ := (Complex.coulombHankelPlus L η z).re

theorem coulombG_def (L η z : ℝ) :
    coulombG L η z = (Complex.coulombHankelPlus L η z).re := rfl

/-- The regular Coulomb wave function $F_L(\eta, z)$. -/
def coulombF (L η z : ℝ) : ℝ := (Complex.coulombHankelPlus L η z).im

theorem coulombF_def (L η z : ℝ) :
    coulombF L η z = (Complex.coulombHankelPlus L η z).im := rfl

end Real

namespace Complex

/-! ### Internal helpers for branch-free complex powers and integrability -/

private lemma gamma_one_add_add_I_ne_zero {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    Gamma ((L : ℂ) + 1 + (η : ℂ) * I) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simp; linarith)

lemma norm_gamma_one_add_add_I_pos {L : ℝ} (hL : 0 ≤ L) (η : ℝ) :
    0 < ‖Gamma ((L : ℂ) + 1 + (η : ℂ) * I)‖ :=
  norm_pos_iff.mpr (gamma_one_add_add_I_ne_zero hL η)

private lemma one_add_sgn_mul_re_pos {sgn : ℂ} (hsgn : sgn.re = 0) (t : ℝ) :
    0 < (1 + sgn * (t : ℂ)).re := by
  simp [hsgn]

lemma one_add_sgn_mul_ne_zero {sgn : ℂ} (hsgn : sgn.re = 0) (t : ℝ) :
    1 + sgn * (t : ℂ) ≠ 0 :=
  fun h ↦ (one_add_sgn_mul_re_pos hsgn t).ne' (by rw [h]; simp)

lemma one_add_sgn_mul_mem_slitPlane {sgn : ℂ} (hsgn : sgn.re = 0) (t : ℝ) :
    1 + sgn * (t : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (one_add_sgn_mul_re_pos hsgn t))

lemma norm_one_add_sgn_mul_sq {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I) (t : ℝ) :
    ‖1 + sgn * (t : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
  rcases hsgn with rfl | rfl
  · rw [← normSq_eq_norm_sq,
      show (1 : ℂ) + I * (t : ℂ) = ⟨1, t⟩ by apply Complex.ext <;> simp, normSq_mk]
    ring
  · rw [← normSq_eq_norm_sq,
      show (1 : ℂ) + (-I) * (t : ℂ) = ⟨1, -t⟩ by apply Complex.ext <;> simp, normSq_mk]
    ring

lemma one_le_norm_one_add_sgn_mul {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I) (t : ℝ) :
    1 ≤ ‖1 + sgn * (t : ℂ)‖ := by
  have hsq : 1 ≤ ‖1 + sgn * (t : ℂ)‖ ^ 2 := by
    rw [norm_one_add_sgn_mul_sq hsgn t]; linarith [sq_nonneg t]
  nlinarith [norm_nonneg (1 + sgn * (t : ℂ))]

lemma norm_one_add_sgn_mul_le {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I) {t : ℝ} (ht : 0 ≤ t) :
    ‖1 + sgn * (t : ℂ)‖ ≤ 1 + t := by
  have hsq : ‖1 + sgn * (t : ℂ)‖ ^ 2 ≤ (1 + t) ^ 2 := by
    rw [norm_one_add_sgn_mul_sq hsgn t]; nlinarith
  nlinarith [norm_nonneg (1 + sgn * (t : ℂ))]

lemma norm_cpow_one_add_sgn_mul_le {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 + sgn * (t : ℂ)) ^ ((L : ℂ) - sgn * (η : ℂ))‖ ≤
      Real.exp (Real.pi * |η|) * (1 + t) ^ L := by
  have hsgn_re : sgn.re = 0 := by rcases hsgn with rfl | rfl <;> simp
  have hsgn_im : |sgn.im| = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hw : 1 + sgn * (t : ℂ) ≠ 0 := one_add_sgn_mul_ne_zero hsgn_re t
  rw [norm_cpow_of_ne_zero hw, div_eq_mul_inv, ← Real.exp_neg]
  simp only [sub_re, ofReal_re, mul_re, hsgn_re, zero_mul, ofReal_im, mul_zero, sub_zero,
    sub_im, ofReal_im, mul_im, zero_add, zero_sub]
  have h1 : ‖1 + sgn * (t : ℂ)‖ ^ L ≤ (1 + t) ^ L :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_one_add_sgn_mul_le hsgn ht) hL
  have h2 : Real.exp (-((1 + sgn * (t : ℂ)).arg * -(sgn.im * η))) ≤ Real.exp (Real.pi * |η|) := by
    refine Real.exp_le_exp.mpr ?_
    calc -((1 + sgn * (t : ℂ)).arg * -(sgn.im * η))
        = (1 + sgn * (t : ℂ)).arg * (sgn.im * η) := by ring
      _ ≤ |(1 + sgn * (t : ℂ)).arg * (sgn.im * η)| := le_abs_self _
      _ = |(1 + sgn * (t : ℂ)).arg| * (|sgn.im| * |η|) := by rw [abs_mul, abs_mul]
      _ ≤ Real.pi * (1 * |η|) := by
        gcongr
        · exact abs_arg_le_pi _
        · rw [hsgn_im]
      _ = Real.pi * |η| := by ring
  calc ‖1 + sgn * (t : ℂ)‖ ^ L * Real.exp (-((1 + sgn * (t : ℂ)).arg * -(sgn.im * η)))
      ≤ (1 + t) ^ L * Real.exp (Real.pi * |η|) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = Real.exp (Real.pi * |η|) * (1 + t) ^ L := mul_comm _ _

lemma norm_cpow_ofReal_add_sgn_mul {sgn : ℂ} (hsgn : sgn.re = 0)
    (L η : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ))‖ = t ^ L := by
  rw [norm_cpow_eq_rpow_re_of_pos ht]
  simp [hsgn]

lemma norm_coulombWaveIntegrand_le {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η z : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖coulombWaveIntegrand L η z t sgn‖ ≤
      Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * t)) * t ^ L * (1 + t) ^ L := by
  have hsgn_re : sgn.re = 0 := by rcases hsgn with rfl | rfl <;> simp
  rw [coulombWaveIntegrand_def, norm_mul, norm_mul]
  have hexp : ‖exp (-2 * (z : ℂ) * (t : ℂ))‖ = Real.exp (-(2 * z * t)) := by
    rw [show -2 * (z : ℂ) * (t : ℂ) = ((-(2 * z * t) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_ofReal]
  rw [hexp, norm_cpow_ofReal_add_sgn_mul hsgn_re L η ht]
  have hcp := norm_cpow_one_add_sgn_mul_le hsgn hL η ht.le
  calc Real.exp (-(2 * z * t)) * t ^ L * ‖(1 + sgn * (t : ℂ)) ^ ((L : ℂ) - sgn * (η : ℂ))‖
      ≤ Real.exp (-(2 * z * t)) * t ^ L * (Real.exp (Real.pi * |η|) * (1 + t) ^ L) := by
        gcongr
    _ = Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * t)) * t ^ L * (1 + t) ^ L := by ring

lemma rpow_one_add_le {L : ℝ} (hL : 0 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ L ≤ (2 : ℝ) ^ L * (1 + t ^ L) := by
  rcases le_total t 1 with ht1 | ht1
  · have h1 : (1 + t) ^ L ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow (by linarith) (by linarith) hL
    have h2 : (1 : ℝ) ≤ 1 + t ^ L := by linarith [Real.rpow_nonneg ht L]
    calc (1 + t) ^ L ≤ (2 : ℝ) ^ L * 1 := by simpa using h1
      _ ≤ (2 : ℝ) ^ L * (1 + t ^ L) := by gcongr
  · have h1 : (1 + t) ^ L ≤ (2 * t) ^ L := Real.rpow_le_rpow (by linarith) (by linarith) hL
    rw [Real.mul_rpow zero_le_two ht] at h1
    have h2 : t ^ L ≤ 1 + t ^ L := by linarith
    calc (1 + t) ^ L ≤ (2 : ℝ) ^ L * t ^ L := h1
      _ ≤ (2 : ℝ) ^ L * (1 + t ^ L) := by gcongr

lemma integrableOn_rpow_mul_one_add_rpow_mul_exp {a b r : ℝ} (ha : -1 < a) (hb : 0 ≤ b)
    (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * t ^ a * (1 + t) ^ b) (Ioi 0) := by
  have hi1 : IntegrableOn (fun t : ℝ ↦ t ^ ((a + 1) - 1) * Real.exp (-(r * t))) (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr
  have hi2 : IntegrableOn (fun t : ℝ ↦ t ^ ((a + b + 1) - 1) * Real.exp (-(r * t))) (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr
  have hsum : IntegrableOn
      (fun t : ℝ ↦ (2 : ℝ) ^ b * (t ^ ((a + 1) - 1) * Real.exp (-(r * t)) +
        t ^ ((a + b + 1) - 1) * Real.exp (-(r * t)))) (Ioi 0) :=
    (hi1.add hi2).const_mul ((2 : ℝ) ^ b)
  refine hsum.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1t := rpow_one_add_le hb ht.le
  have hpow : t ^ a * t ^ b = t ^ (a + b) := (Real.rpow_add ht a b).symm
  calc Real.exp (-(r * t)) * t ^ a * (1 + t) ^ b
      ≤ Real.exp (-(r * t)) * t ^ a * ((2 : ℝ) ^ b * (1 + t ^ b)) := by gcongr
    _ = (2 : ℝ) ^ b * (t ^ a * Real.exp (-(r * t)) +
          (t ^ a * t ^ b) * Real.exp (-(r * t))) := by ring
    _ = (2 : ℝ) ^ b * (t ^ ((a + 1) - 1) * Real.exp (-(r * t)) +
          t ^ ((a + b + 1) - 1) * Real.exp (-(r * t))) := by
        rw [hpow]; ring_nf

lemma aestronglyMeasurable_coulombWaveIntegrand (L η z : ℝ) (sgn : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ coulombWaveIntegrand L η z t sgn)
      (volume.restrict (Ioi 0)) := by
  unfold coulombWaveIntegrand
  refine Measurable.aestronglyMeasurable ?_
  fun_prop

lemma integrableOn_pow_mul_coulombWaveIntegrand {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ m * coulombWaveIntegrand L η z t sgn) (Ioi 0) := by
  have hmaj : IntegrableOn
      (fun t : ℝ ↦ Real.exp (Real.pi * |η|) *
        (Real.exp (-(2 * z * t)) * t ^ (L + m) * (1 + t) ^ L)) (Ioi 0) :=
    (integrableOn_rpow_mul_one_add_rpow_mul_exp (by linarith) hL (by linarith)).const_mul _
  refine hmaj.mono' ((Measurable.aestronglyMeasurable (by fun_prop)).mul
    (aestronglyMeasurable_coulombWaveIntegrand L η z sgn)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hle := norm_coulombWaveIntegrand_le hsgn hL η z ht
  have hpow : t ^ (m : ℝ) * t ^ L = t ^ (L + m) := by
    rw [← Real.rpow_add ht, add_comm]
  calc t ^ m * ‖coulombWaveIntegrand L η z t sgn‖
      ≤ t ^ m * (Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * t)) * t ^ L * (1 + t) ^ L) := by
        gcongr
    _ = Real.exp (Real.pi * |η|) *
          (Real.exp (-(2 * z * t)) * t ^ (L + m) * (1 + t) ^ L) := by
        rw [← Real.rpow_natCast t m, ← hpow]; ring

/-! ### Conjugation symmetry, real-imaginary decomposition, and special values -/

private lemma conj_coulombWaveIntegrand {L η z t : ℝ} (ht : 0 < t) :
    starRingEnd ℂ (coulombWaveIntegrand L η z t I) =
      coulombWaveIntegrand L η z t (-I) := by
  rw [coulombWaveIntegrand_def, coulombWaveIntegrand_def, map_mul, map_mul]
  have h1 : starRingEnd ℂ (exp (-2 * (z : ℂ) * (t : ℂ))) = exp (-2 * (z : ℂ) * (t : ℂ)) := by
    rw [← exp_conj]
    simp only [map_neg, map_mul, map_ofNat, conj_ofReal]
  have h2 : starRingEnd ℂ ((t : ℂ) ^ ((L : ℂ) + I * (η : ℂ))) =
      (t : ℂ) ^ ((L : ℂ) + (-I) * (η : ℂ)) := by
    have harg : (t : ℂ).arg ≠ Real.pi := by
      rw [arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne
    have hconj := cpow_conj (t : ℂ) ((L : ℂ) + I * (η : ℂ)) harg
    simp only [conj_ofReal, map_add, map_mul, conj_I] at hconj
    exact hconj.symm
  have h3 : starRingEnd ℂ ((1 + I * (t : ℂ)) ^ ((L : ℂ) - I * (η : ℂ))) =
      (1 + (-I) * (t : ℂ)) ^ ((L : ℂ) - (-I) * (η : ℂ)) := by
    have harg : (1 - I * (t : ℂ)).arg ≠ Real.pi :=
      slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (Or.inl (by simp)))
    have hconj := cpow_conj (1 - I * (t : ℂ)) ((L : ℂ) - I * (η : ℂ)) harg
    have hbase : starRingEnd ℂ (1 - I * (t : ℂ)) = 1 + I * (t : ℂ) := by
      apply Complex.ext <;> simp
    have hexp : starRingEnd ℂ ((L : ℂ) - I * (η : ℂ)) = (L : ℂ) + I * (η : ℂ) := by
      apply Complex.ext <;> simp
    rw [hbase, hexp] at hconj
    rw [← hconj, show (1 : ℂ) + (-I) * (t : ℂ) = 1 - I * (t : ℂ) by ring,
      show (L : ℂ) - (-I) * (η : ℂ) = (L : ℂ) + I * (η : ℂ) by ring]
  rw [h1, h2, h3]

/-- Conjugation symmetry $u^-_L(\eta, z) = \overline{u^+_L(\eta, z)}$ for $L \ge 0$,
$\eta \in \mathbb{R}$, and $z > 0$. -/
theorem coulombWaveMinus_eq_star_coulombWavePlus (L η : ℝ) {z : ℝ} (hz : 0 < z) :
    coulombWaveMinus L η z = star (coulombWavePlus L η z) := by
  rw [coulombWaveMinus_def, coulombWavePlus_def, coulombWave_def, coulombWave_def]
  change _ = starRingEnd ℂ _
  simp only [map_mul, map_div₀, coulombNormConst_def, ← exp_conj]
  have h2 : starRingEnd ℂ ((2 : ℂ) ^ ((L : ℂ) + 1)) = (2 : ℂ) ^ ((L : ℂ) + 1) := by
    rw [← ofReal_ofNat, ← ofReal_one, ← ofReal_add, ← ofReal_cpow zero_le_two, conj_ofReal]
  have hz_pow : starRingEnd ℂ ((z : ℂ) ^ ((L : ℂ) + 1)) = (z : ℂ) ^ ((L : ℂ) + 1) := by
    rw [← ofReal_one, ← ofReal_add, ← ofReal_cpow hz.le, conj_ofReal]
  have hint : starRingEnd ℂ (coulombWaveIntegral L η z I) = coulombWaveIntegral L η z (-I) := by
    rw [coulombWaveIntegral_def, coulombWaveIntegral_def, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    exact conj_coulombWaveIntegrand ht
  simp only [map_neg, map_mul, map_div₀, map_add, conj_I, conj_ofReal, conj_ofNat, neg_neg]
  rw [h2, hz_pow, hint]

/-- Outgoing decomposition
$u^+_L(\eta, z) = e^{-i\sigma_L(\eta)} (G_L(\eta, z) + i F_L(\eta, z))$. -/
theorem coulombWavePlus_eq_coulombG_add_I_coulombF (L η z : ℝ) :
    coulombWavePlus L η z =
      exp (-I * (coulombPhase L η : ℂ)) *
        ((Real.coulombG L η z : ℂ) + I * (Real.coulombF L η z : ℂ)) := by
  rw [Real.coulombG_def, Real.coulombF_def, mul_comm I _, re_add_im, coulombHankelPlus_def,
    ← mul_assoc, ← exp_add]
  simp

/-- Incoming decomposition $u^-_L(\eta, z) = e^{+i\sigma_L(\eta)} (G_L(\eta, z) - i F_L(\eta, z))$
for $L \ge 0$, $\eta \in \mathbb{R}$, and $z > 0$. -/
theorem coulombWaveMinus_eq_coulombG_sub_I_coulombF (L η : ℝ) {z : ℝ} (hz : 0 < z) :
    coulombWaveMinus L η z =
      exp (I * (coulombPhase L η : ℂ)) *
        ((Real.coulombG L η z : ℂ) - I * (Real.coulombF L η z : ℂ)) := by
  rw [coulombWaveMinus_eq_star_coulombWavePlus L η hz,
    coulombWavePlus_eq_coulombG_add_I_coulombF]
  change starRingEnd ℂ _ = _
  rw [map_mul, ← exp_conj]
  simp [sub_eq_add_neg]

/-- Zero-charge $s$-wave identity $u^+_0(0, z) = e^{iz}$ for $z > 0$. -/
theorem coulombWavePlus_zero {z : ℝ} (hz : 0 < z) :
    coulombWavePlus 0 0 z = exp (I * (z : ℂ)) := by
  rw [coulombWavePlus_def, coulombWave_def, coulombNormConst_def, coulombWaveIntegral_def]
  have hint : ∫ t in Ioi (0 : ℝ), coulombWaveIntegrand 0 0 z t I = (2 * (z : ℂ))⁻¹ := by
    have hcongr : ∫ t in Ioi (0 : ℝ), coulombWaveIntegrand 0 0 z t I =
        ∫ t in Ioi (0 : ℝ), exp ((-2 * (z : ℂ)) * (t : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [coulombWaveIntegrand_def]
      simp [mul_assoc]
    rw [hcongr, integral_exp_mul_complex_Ioi (a := -2 * (z : ℂ)) (by simpa using hz) 0]
    simp [div_eq_mul_inv]
  rw [hint]
  have hz0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  simp only [ofReal_zero, zero_add, coulombPhase_zero_zero, cpow_one, mul_zero, zero_mul,
    zero_div, exp_zero, mul_one, add_zero, Gamma_one, norm_one, ofReal_one, div_one]
  field_simp

/-- Zero-charge $s$-wave incoming identity $u^-_0(0, z) = e^{-iz}$ for $z > 0$. -/
theorem coulombWaveMinus_zero {z : ℝ} (hz : 0 < z) :
    coulombWaveMinus 0 0 z = exp (-I * (z : ℂ)) := by
  rw [coulombWaveMinus_eq_star_coulombWavePlus 0 0 hz, coulombWavePlus_zero hz]
  change starRingEnd ℂ _ = _
  rw [← exp_conj]
  simp

/-! ### Differentiation under the integral sign and the Coulomb ODE -/

lemma hasDerivAt_coulombWaveIntegral {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) (m : ℕ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * coulombWaveIntegrand L η x t sgn)
      (∫ t in Ioi (0 : ℝ), (-2 : ℂ) * (t : ℂ) ^ (m + 1) * coulombWaveIntegrand L η z t sgn) z := by
  let z₀ : ℝ := z / 2
  have hz₀ : 0 < z₀ := by dsimp [z₀]; positivity
  have hz_gt : z₀ < z := by dsimp [z₀]; linarith
  let bound : ℝ → ℝ := fun t ↦ 2 * Real.exp (Real.pi * |η|) *
    (Real.exp (-(2 * z₀ * t)) * t ^ (L + (m + 1)) * (1 + t) ^ L)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_rpow_mul_one_add_rpow_mul_exp (by linarith) hL (by linarith)).const_mul
      (2 * Real.exp (Real.pi * |η|))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (E := ℂ) (s := Ioi z₀)
    (F := fun (x t : ℝ) ↦ (t : ℂ) ^ m * coulombWaveIntegrand L η x t sgn)
    (F' := fun (x t : ℝ) ↦ (-2 : ℂ) * (t : ℂ) ^ (m + 1) * coulombWaveIntegrand L η x t sgn)
    (Ioi_mem_nhds hz_gt) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · filter_upwards [Ioi_mem_nhds hz_gt] with x _
    exact (Measurable.aestronglyMeasurable (by fun_prop)).mul
      (aestronglyMeasurable_coulombWaveIntegrand L η x sgn)
  · exact integrableOn_pow_mul_coulombWaveIntegrand hsgn hL η hz m
  · exact (Measurable.aestronglyMeasurable (by fun_prop)).mul
      (aestronglyMeasurable_coulombWaveIntegrand L η z sgn)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x (hx : z₀ < x)
    rw [norm_mul, norm_mul, norm_neg, norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have hle := norm_coulombWaveIntegrand_le hsgn hL η x ht
    have hexp : Real.exp (-(2 * x * t)) ≤ Real.exp (-(2 * z₀ * t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpow : t ^ ((m + 1 : ℕ) : ℝ) * t ^ L = t ^ (L + (m + 1)) := by
      rw [← Real.rpow_add ht, add_comm]; push_cast; rfl
    calc 2 * t ^ (m + 1) * ‖coulombWaveIntegrand L η x t sgn‖
        ≤ 2 * t ^ (m + 1) *
            (Real.exp (Real.pi * |η|) * Real.exp (-(2 * x * t)) * t ^ L * (1 + t) ^ L) := by
          gcongr
      _ ≤ 2 * t ^ (m + 1) *
            (Real.exp (Real.pi * |η|) * Real.exp (-(2 * z₀ * t)) * t ^ L * (1 + t) ^ L) := by
          gcongr
      _ = bound t := by
          dsimp [bound]
          rw [← Real.rpow_natCast t (m + 1), ← hpow]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ x _
    have hexp : HasDerivAt (fun u : ℝ ↦ exp (-2 * (u : ℂ) * (t : ℂ)))
        (exp (-2 * (x : ℂ) * (t : ℂ)) * (-2 * (t : ℂ))) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -2 * (u : ℂ) * (t : ℂ)) (-2 * (t : ℂ)) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (-2 : ℂ)).mul_const (t : ℂ)
      exact hlin.cexp
    have hfull := (hexp.mul_const ((t : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) *
      (1 + sgn * (t : ℂ)) ^ ((L : ℂ) - sgn * (η : ℂ)))).const_mul ((t : ℂ) ^ m)
    refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp only [coulombWaveIntegrand_def]; ring
    · simp only [coulombWaveIntegrand_def, pow_succ]; ring

private lemma coulombWaveIntegral_ibp_integrand_deriv {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    (L η z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦ exp (-2 * (z : ℂ) * (u : ℂ)) * (u : ℂ) ^ ((L : ℂ) + 1 + sgn * (η : ℂ)) *
        (1 + sgn * (u : ℂ)) ^ ((L : ℂ) + 1 - sgn * (η : ℂ)))
      ((-2 * (z : ℂ) * (t : ℂ) * (1 + sgn * (t : ℂ)) +
          ((L : ℂ) + 1 + sgn * (η : ℂ)) * (1 + sgn * (t : ℂ)) +
          sgn * ((L : ℂ) + 1 - sgn * (η : ℂ)) * (t : ℂ)) *
        coulombWaveIntegrand L η z t sgn) t := by
  have hsgn_re : sgn.re = 0 := by rcases hsgn with rfl | rfl <;> simp
  have h1 : HasDerivAt (fun u : ℝ ↦ exp (-2 * (z : ℂ) * (u : ℂ)))
      (exp (-2 * (z : ℂ) * (t : ℂ)) * (-2 * (z : ℂ))) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-2 * (z : ℂ))).cexp
  have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ ((L : ℂ) + 1 + sgn * (η : ℂ)))
      (((L : ℂ) + 1 + sgn * (η : ℂ)) * (t : ℂ) ^ ((L : ℂ) + 1 + sgn * (η : ℂ) - 1)) t := by
    have h := ((hasDerivAt_id (t : ℂ)).cpow_const (c := (L : ℂ) + 1 + sgn * (η : ℂ))
      (mem_slitPlane_iff.mpr (Or.inl ht))).scomp t ((hasDerivAt_id t).ofReal_comp)
    simpa [Function.comp_def] using h
  have h3 : HasDerivAt (fun u : ℝ ↦ (1 + sgn * (u : ℂ)) ^ ((L : ℂ) + 1 - sgn * (η : ℂ)))
      (((L : ℂ) + 1 - sgn * (η : ℂ)) * (1 + sgn * (t : ℂ)) ^ ((L : ℂ) + 1 - sgn * (η : ℂ) - 1) *
        sgn) t := by
    have hin : HasDerivAt (fun u : ℝ ↦ 1 + sgn * (u : ℂ)) sgn t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul sgn).const_add 1
    have h := ((hasDerivAt_id (1 + sgn * (t : ℂ))).cpow_const
      (c := (L : ℂ) + 1 - sgn * (η : ℂ))
      (one_add_sgn_mul_mem_slitPlane hsgn_re t)).scomp t hin
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h
  have hpow_t : (t : ℂ) ^ ((L : ℂ) + 1 + sgn * (η : ℂ)) =
      (t : ℂ) ^ ((L : ℂ) + sgn * (η : ℂ)) * (t : ℂ) := by
    rw [show (L : ℂ) + 1 + sgn * (η : ℂ) = ((L : ℂ) + sgn * (η : ℂ)) + 1 by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), cpow_one]
  have hpow_1t : (1 + sgn * (t : ℂ)) ^ ((L : ℂ) + 1 - sgn * (η : ℂ)) =
      (1 + sgn * (t : ℂ)) ^ ((L : ℂ) - sgn * (η : ℂ)) * (1 + sgn * (t : ℂ)) := by
    rw [show (L : ℂ) + 1 - sgn * (η : ℂ) = ((L : ℂ) - sgn * (η : ℂ)) + 1 by ring,
      cpow_add _ _ (one_add_sgn_mul_ne_zero hsgn_re t), cpow_one]
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [show (L : ℂ) + 1 + sgn * (η : ℂ) - 1 = (L : ℂ) + sgn * (η : ℂ) by ring,
    show (L : ℂ) + 1 - sgn * (η : ℂ) - 1 = (L : ℂ) - sgn * (η : ℂ) by ring,
    hpow_t, hpow_1t, coulombWaveIntegrand_def]
  ring

private lemma coulombWaveIntegral_ode_identity {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    (z : ℂ) * (4 * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 2 * coulombWaveIntegrand L η z t sgn) +
      (2 * (L : ℂ) + 2 + 2 * sgn * (z : ℂ)) *
        (-2 * ∫ t in Ioi (0 : ℝ), (t : ℂ) * coulombWaveIntegrand L η z t sgn) +
      (2 * sgn * ((L : ℂ) + 1) - 2 * (η : ℂ)) *
        (∫ t in Ioi (0 : ℝ), coulombWaveIntegrand L η z t sgn) = 0 := by
  have hsgn2 : sgn ^ 2 = -1 := by rcases hsgn with rfl | rfl <;> ring_nf <;> simp
  have hsgn_re : sgn.re = 0 := by rcases hsgn with rfl | rfl <;> simp
  let B : ℝ → ℂ := fun u ↦ exp (-2 * (z : ℂ) * (u : ℂ)) *
    (u : ℂ) ^ ((L : ℂ) + 1 + sgn * (η : ℂ)) *
    (1 + sgn * (u : ℂ)) ^ ((L : ℂ) + 1 - sgn * (η : ℂ))
  let G : ℝ → ℂ := fun u ↦
    (z : ℂ) * (4 * ((u : ℂ) ^ 2 * coulombWaveIntegrand L η z u sgn)) +
    (2 * (L : ℂ) + 2 + 2 * sgn * (z : ℂ)) *
      (-2 * ((u : ℂ) * coulombWaveIntegrand L η z u sgn)) +
    (2 * sgn * ((L : ℂ) + 1) - 2 * (η : ℂ)) * coulombWaveIntegrand L η z u sgn
  have hG_eq : ∀ u : ℝ, G u = 2 * sgn *
      ((-2 * (z : ℂ) * (u : ℂ) * (1 + sgn * (u : ℂ)) +
        ((L : ℂ) + 1 + sgn * (η : ℂ)) * (1 + sgn * (u : ℂ)) +
        sgn * ((L : ℂ) + 1 - sgn * (η : ℂ)) * (u : ℂ)) *
      coulombWaveIntegrand L η z u sgn) := by
    intro u
    dsimp [G]
    ring_nf
    rw [hsgn2]
    ring
  have hi0 := integrableOn_pow_mul_coulombWaveIntegrand hsgn hL η hz 0
  have hi1 := integrableOn_pow_mul_coulombWaveIntegrand hsgn hL η hz 1
  have hi2 := integrableOn_pow_mul_coulombWaveIntegrand hsgn hL η hz 2
  have h0' : IntegrableOn (fun u : ℝ ↦ coulombWaveIntegrand L η z u sgn) (Ioi 0) := by
    simpa using hi0
  have h1' : IntegrableOn (fun u : ℝ ↦ (u : ℂ) * coulombWaveIntegrand L η z u sgn) (Ioi 0) := by
    simpa using hi1
  have hG_int : IntegrableOn G (Ioi 0) :=
    ((hi2.const_mul 4).const_mul (z : ℂ)).add
      ((h1'.const_mul (-2)).const_mul (2 * (L : ℂ) + 2 + 2 * sgn * (z : ℂ))) |>.add
      (h0'.const_mul (2 * sgn * ((L : ℂ) + 1) - 2 * (η : ℂ)))
  have hB_norm : ∀ u : ℝ, 0 < u →
      ‖B u‖ ≤ Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * u)) *
        u ^ (L + 1) * (1 + u) ^ (L + 1) := by
    intro u hu
    dsimp [B]
    rw [norm_mul, norm_mul]
    have hexp : ‖exp (-2 * (z : ℂ) * (u : ℂ))‖ = Real.exp (-(2 * z * u)) := by
      rw [show -2 * (z : ℂ) * (u : ℂ) = ((-(2 * z * u) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_ofReal]
    have hu1 : ‖(u : ℂ) ^ ((L : ℂ) + 1 + sgn * (η : ℂ))‖ = u ^ (L + 1) := by
      rw [show (L : ℂ) + 1 + sgn * (η : ℂ) = (((L + 1 : ℝ) : ℂ) + sgn * (η : ℂ)) by
        push_cast; ring]
      exact norm_cpow_ofReal_add_sgn_mul hsgn_re (L + 1) η hu
    have hu2 : ‖(1 + sgn * (u : ℂ)) ^ ((L : ℂ) + 1 - sgn * (η : ℂ))‖ ≤
        Real.exp (Real.pi * |η|) * (1 + u) ^ (L + 1) := by
      rw [show (L : ℂ) + 1 - sgn * (η : ℂ) = (((L + 1 : ℝ) : ℂ) - sgn * (η : ℂ)) by
        push_cast; ring]
      exact norm_cpow_one_add_sgn_mul_le hsgn (by linarith) η hu.le
    rw [hexp, hu1]
    calc Real.exp (-(2 * z * u)) * u ^ (L + 1) *
          ‖(1 + sgn * (u : ℂ)) ^ ((L : ℂ) + 1 - sgn * (η : ℂ))‖
        ≤ Real.exp (-(2 * z * u)) * u ^ (L + 1) *
            (Real.exp (Real.pi * |η|) * (1 + u) ^ (L + 1)) := by gcongr
      _ = Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * u)) *
            u ^ (L + 1) * (1 + u) ^ (L + 1) := by ring
  have hB_top : Tendsto (fun N : ℕ ↦ B ((N : ℝ) + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ hB_norm ((N : ℝ) + 1) (by positivity)) ?_
    have hsub : Tendsto (fun u : ℝ ↦ Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * u)) *
        u ^ (L + 1) * (1 + u) ^ (L + 1)) atTop (𝓝 0) := by
      have h1 : ∀ u : ℝ, 1 ≤ u →
          Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * u)) *
            u ^ (L + 1) * (1 + u) ^ (L + 1) ≤
          Real.exp (Real.pi * |η|) * (2 : ℝ) ^ (L + 1) *
            (u ^ (2 * (L + 1)) * Real.exp (-(2 * z * u))) := by
        intro u hu
        have h1u : (1 + u) ^ (L + 1) ≤ (2 * u) ^ (L + 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        rw [Real.mul_rpow zero_le_two (by linarith)] at h1u
        have hu2 : u ^ (L + 1) * u ^ (L + 1) = u ^ (2 * (L + 1)) := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
        calc Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * u)) *
              u ^ (L + 1) * (1 + u) ^ (L + 1)
            ≤ Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * u)) *
                u ^ (L + 1) * ((2 : ℝ) ^ (L + 1) * u ^ (L + 1)) := by gcongr
          _ = Real.exp (Real.pi * |η|) * (2 : ℝ) ^ (L + 1) *
                ((u ^ (L + 1) * u ^ (L + 1)) * Real.exp (-(2 * z * u))) := by ring
          _ = _ := by rw [hu2]
      have hlim0 : Tendsto (fun u : ℝ ↦ Real.exp (Real.pi * |η|) * (2 : ℝ) ^ (L + 1) *
          (u ^ (2 * (L + 1)) * Real.exp (-(2 * z * u)))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (L + 1)) (2 * z)
          (by positivity)).const_mul (Real.exp (Real.pi * |η|) * (2 : ℝ) ^ (L + 1))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦ by positivity)
        (eventually_ge_atTop 1 |>.mono h1)
    exact hsub.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htail : ∀ a : ℝ, 0 < a → ∫ u in Ioi a, G u = -2 * sgn * B a := by
    intro a ha
    have hlim : Tendsto (fun N : ℕ ↦ ∫ u in a..((N : ℝ) + 1), G u)
        atTop (𝓝 (∫ u in Ioi a, G u)) :=
      intervalIntegral_tendsto_integral_Ioi a (hG_int.mono_set (Ioi_subset_Ioi ha.le))
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hftc : ∀ᶠ N : ℕ in atTop, ∫ u in a..((N : ℝ) + 1), G u =
        2 * sgn * (B ((N : ℝ) + 1) - B a) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil a)] with N hN
      have hab : a ≤ (N : ℝ) + 1 :=
        (Nat.le_ceil a).trans (by exact_mod_cast (by omega : Nat.ceil a ≤ N + 1))
      have hderiv : ∀ u ∈ uIcc a ((N : ℝ) + 1), HasDerivAt (fun x ↦ 2 * sgn * B x) (G u) u := by
        intro u hu
        rw [uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        rw [hG_eq u]
        exact (coulombWaveIntegral_ibp_integrand_deriv hsgn L η z hu_pos).const_mul (2 * sgn)
      have hint : IntervalIntegrable G volume a ((N : ℝ) + 1) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact hG_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_sub]
    have hlim2 : Tendsto (fun N : ℕ ↦ 2 * sgn * (B ((N : ℝ) + 1) - B a))
        atTop (𝓝 (-2 * sgn * B a)) := by
      have h := (hB_top.sub_const (B a)).const_mul (2 * sgn)
      simpa [mul_sub, sub_eq_add_neg, mul_assoc] using h
    exact tendsto_nhds_unique hlim (hlim2.congr' (hftc.mono fun N hN ↦ hN.symm))
  have hG_zero : ∫ u in Ioi (0 : ℝ), G u = 0 := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hB_bot : Tendsto (fun N : ℕ ↦ -2 * sgn * B (((N : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have hnorm0 : Tendsto (fun N : ℕ ↦ B (((N : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun N ↦ hB_norm (((N : ℝ) + 1)⁻¹) (by positivity)) ?_
        have hcont : ContinuousAt (fun u : ℝ ↦ Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * u)) *
            u ^ (L + 1) * (1 + u) ^ (L + 1)) 0 := by
          refine (((continuousAt_const.mul (ContinuousAt.rexp (by fun_prop))).mul
            (continuousAt_id.rpow_const (Or.inr (by linarith)))).mul
            ((continuousAt_const.add continuousAt_id).rpow_const (Or.inr (by linarith))))
        have h0 : Real.exp (Real.pi * |η|) * Real.exp (-(2 * z * 0)) *
            (0 : ℝ) ^ (L + 1) * (1 + 0) ^ (L + 1) = 0 := by
          simp [Real.zero_rpow (by linarith : L + 1 ≠ 0)]
        exact (hcont.tendsto.comp hinv).trans_eq (congrArg 𝓝 h0)
      simpa using hnorm0.const_mul (-2 * sgn)
    have hint_lim : Tendsto
        (fun N : ℕ ↦ ∫ u in Ioi (0 : ℝ), (Ioi (((N : ℝ) + 1)⁻¹)).indicator G u)
        atTop (𝓝 (∫ u in Ioi (0 : ℝ), G u)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖G u‖)
        (Eventually.of_forall fun N ↦ hG_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Eventually.of_forall fun N ↦ Eventually.of_forall fun u ↦ norm_indicator_le_norm_self G u)
        hG_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hev : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1)⁻¹ < u := hinv.eventually (gt_mem_nhds hu)
      refine tendsto_const_nhds.congr' (hev.mono fun N hN ↦ ?_)
      simp [indicator_of_mem (mem_Ioi.mpr hN)]
    have heq_seq : ∀ N : ℕ,
        ∫ u in Ioi (0 : ℝ), (Ioi (((N : ℝ) + 1)⁻¹)).indicator G u =
          -2 * sgn * B (((N : ℝ) + 1)⁻¹) := by
      intro N
      have hpos : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := by positivity
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi hpos.le), htail _ hpos]
    exact tendsto_nhds_unique hint_lim (hB_bot.congr fun N ↦ (heq_seq N).symm)
  have hA1 : IntegrableOn (fun u : ℝ ↦
      (z : ℂ) * (4 * ((u : ℂ) ^ 2 * coulombWaveIntegrand L η z u sgn)) +
      (2 * (L : ℂ) + 2 + 2 * sgn * (z : ℂ)) *
        (-2 * ((u : ℂ) * coulombWaveIntegrand L η z u sgn))) (Ioi 0) :=
    ((hi2.const_mul 4).const_mul (z : ℂ)).add
      ((h1'.const_mul (-2)).const_mul (2 * (L : ℂ) + 2 + 2 * sgn * (z : ℂ)))
  have hA2 : IntegrableOn (fun u : ℝ ↦
      (2 * sgn * ((L : ℂ) + 1) - 2 * (η : ℂ)) * coulombWaveIntegrand L η z u sgn) (Ioi 0) :=
    h0'.const_mul (2 * sgn * ((L : ℂ) + 1) - 2 * (η : ℂ))
  have hsplit : ∫ u in Ioi (0 : ℝ), G u =
      (z : ℂ) * (4 * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 2 * coulombWaveIntegrand L η z t sgn) +
      (2 * (L : ℂ) + 2 + 2 * sgn * (z : ℂ)) *
        (-2 * ∫ t in Ioi (0 : ℝ), (t : ℂ) * coulombWaveIntegrand L η z t sgn) +
      (2 * sgn * ((L : ℂ) + 1) - 2 * (η : ℂ)) *
        (∫ t in Ioi (0 : ℝ), coulombWaveIntegrand L η z t sgn) := by
    dsimp [G]
    rw [integral_add hA1 hA2, integral_add ((hi2.const_mul 4).const_mul (z : ℂ))
      ((h1'.const_mul (-2)).const_mul (2 * (L : ℂ) + 2 + 2 * sgn * (z : ℂ)))]
    simp only [integral_const_mul]
  exact hsplit.symm.trans hG_zero

private lemma hasDerivAt_coulombWave_aux {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    let C := coulombNormConst L η sgn
    let f0 := fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), coulombWaveIntegrand L η x t sgn
    let f1 := fun x : ℝ ↦ -2 * ∫ t in Ioi (0 : ℝ), (t : ℂ) * coulombWaveIntegrand L η x t sgn
    let f2 := fun x : ℝ ↦ 4 * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 2 * coulombWaveIntegrand L η x t sgn
    HasDerivAt (coulombWave L η · sgn)
      (C * (z : ℂ) ^ (L : ℂ) * exp (sgn * (z : ℂ)) *
        ((z : ℂ) * f1 z + ((L : ℂ) + 1 + sgn * (z : ℂ)) * f0 z)) z ∧
    HasDerivAt (deriv (coulombWave L η · sgn))
      (C * (z : ℂ) ^ ((L : ℂ) - 1) * exp (sgn * (z : ℂ)) *
        ((z : ℂ) ^ 2 * f2 z +
          2 * (z : ℂ) * ((L : ℂ) + 1 + sgn * (z : ℂ)) * f1 z +
          ((L : ℂ) * ((L : ℂ) + 1) + 2 * sgn * ((L : ℂ) + 1) * (z : ℂ) - (z : ℂ) ^ 2) * f0 z))
      z := by
  intro C f0 f1 f2
  have hsgn2 : sgn ^ 2 = -1 := by rcases hsgn with rfl | rfl <;> ring_nf <;> simp
  have hf0_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f0 (f1 x) x := by
    intro x hx
    have h := hasDerivAt_coulombWaveIntegral hsgn hL η hx 0
    simp only [pow_zero, one_mul, zero_add, pow_one] at h
    refine h.congr_deriv ?_
    dsimp [f1]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  have hf1_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f1 (f2 x) x := by
    intro x hx
    have h := (hasDerivAt_coulombWaveIntegral hsgn hL η hx 1).const_mul (-2 : ℂ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp [f1]; simp [pow_one]
    · dsimp [f2]
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
  have hfirst : ∀ x : ℝ, 0 < x → HasDerivAt (coulombWave L η · sgn)
      (C * (x : ℂ) ^ (L : ℂ) * exp (sgn * (x : ℂ)) *
        ((x : ℂ) * f1 x + ((L : ℂ) + 1 + sgn * (x : ℂ)) * f0 x)) x := by
    intro x hx
    have hxp : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ ((L : ℂ) + 1))
        (((L : ℂ) + 1) * (x : ℂ) ^ (L : ℂ)) x := by
      have h := ((hasDerivAt_id (x : ℂ)).cpow_const (c := (L : ℂ) + 1)
        (mem_slitPlane_iff.mpr (Or.inl hx))).scomp x ((hasDerivAt_id x).ofReal_comp)
      simpa [Function.comp_def] using h
    have hexp : HasDerivAt (fun u : ℝ ↦ exp (sgn * (u : ℂ)))
        (exp (sgn * (x : ℂ)) * sgn) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul sgn).cexp
    have hprod := (((hxp.mul hexp).mul (hf0_deriv x hx)).const_mul C)
    have hxpow : (x : ℂ) ^ ((L : ℂ) + 1) = (x : ℂ) ^ (L : ℂ) * (x : ℂ) := by
      rw [cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one]
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp only [coulombWave_def, coulombWaveIntegral_def, Pi.mul_apply, C, f0]
      ring
    · simp only [Pi.mul_apply]
      rw [hxpow]; ring
  refine ⟨hfirst z hz, ?_⟩
  have heq : deriv (coulombWave L η · sgn) =ᶠ[𝓝 z] fun x : ℝ ↦
      C * (x : ℂ) ^ (L : ℂ) * exp (sgn * (x : ℂ)) *
        ((x : ℂ) * f1 x + ((L : ℂ) + 1 + sgn * (x : ℂ)) * f0 x) := by
    filter_upwards [Ioi_mem_nhds hz] with x (hx : 0 < x)
    exact (hfirst x hx).deriv
  have hxp : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (L : ℂ))
      ((L : ℂ) * (z : ℂ) ^ ((L : ℂ) - 1)) z := by
    have h := ((hasDerivAt_id (z : ℂ)).cpow_const (c := (L : ℂ))
      (mem_slitPlane_iff.mpr (Or.inl hz))).scomp z ((hasDerivAt_id z).ofReal_comp)
    simpa [Function.comp_def] using h
  have hexp : HasDerivAt (fun u : ℝ ↦ exp (sgn * (u : ℂ)))
      (exp (sgn * (z : ℂ)) * sgn) z := by
    simpa using ((hasDerivAt_id z).ofReal_comp.const_mul sgn).cexp
  have hbr : HasDerivAt
      (fun u : ℝ ↦ (u : ℂ) * f1 u + ((L : ℂ) + 1 + sgn * (u : ℂ)) * f0 u)
      ((1 * f1 z + (z : ℂ) * f2 z) +
        (sgn * f0 z + ((L : ℂ) + 1 + sgn * (z : ℂ)) * f1 z)) z := by
    have hterm1 := (hasDerivAt_id z).ofReal_comp.mul (hf1_deriv z hz)
    have hlin : HasDerivAt (fun u : ℝ ↦ (L : ℂ) + 1 + sgn * (u : ℂ)) sgn z := by
      simpa using ((hasDerivAt_id z).ofReal_comp.const_mul sgn).const_add ((L : ℂ) + 1)
    have hterm2 := hlin.mul (hf0_deriv z hz)
    refine (hterm1.add hterm2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.add_apply, Pi.mul_apply, id_eq]
  have heq' : deriv (coulombWave L η · sgn) =ᶠ[𝓝 z]
      (fun u : ℝ ↦ C * (((u : ℂ) ^ (L : ℂ) * exp (sgn * (u : ℂ))) *
        ((u : ℂ) * f1 u + ((L : ℂ) + 1 + sgn * (u : ℂ)) * f0 u))) :=
    heq.trans (Eventually.of_forall fun u ↦ by ring)
  refine ((((hxp.mul hexp).mul hbr).const_mul C).congr_of_eventuallyEq heq').congr_deriv ?_
  have hzpow : (z : ℂ) ^ (L : ℂ) = (z : ℂ) ^ ((L : ℂ) - 1) * (z : ℂ) := by
    nth_rw 1 [show (L : ℂ) = ((L : ℂ) - 1) + 1 by ring]
    rw [cpow_add _ _ (ofReal_ne_zero.mpr hz.ne'), cpow_one]
  simp only [Pi.mul_apply]
  rw [hzpow]
  linear_combination C * (z : ℂ) ^ ((L : ℂ) - 1) * exp (sgn * (z : ℂ)) *
    (z : ℂ) ^ 2 * f0 z * hsgn2

private lemma coulombWave_ode_aux {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    -deriv (deriv (coulombWave L η · sgn)) z +
      ((2 * (η : ℂ)) / (z : ℂ) + ((L : ℂ) * ((L : ℂ) + 1)) / (z : ℂ) ^ 2 - 1) *
        coulombWave L η z sgn = 0 := by
  have haux := hasDerivAt_coulombWave_aux hsgn hL η hz
  rw [haux.2.deriv]
  have hode := coulombWaveIntegral_ode_identity hsgn hL η hz
  have hzpow : (z : ℂ) ^ ((L : ℂ) + 1) = (z : ℂ) ^ ((L : ℂ) - 1) * (z : ℂ) ^ 2 := by
    rw [show (L : ℂ) + 1 = ((L : ℂ) - 1) + 2 by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hz.ne'), cpow_two]
  have hz0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  rw [coulombWave_def, coulombWaveIntegral_def, hzpow]
  set I0 := ∫ t in Ioi (0 : ℝ), coulombWaveIntegrand L η z t sgn
  set I1 := ∫ t in Ioi (0 : ℝ), (t : ℂ) * coulombWaveIntegrand L η z t sgn
  set I2 := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 2 * coulombWaveIntegrand L η z t sgn
  field_simp
  linear_combination -coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) - 1) *
    exp (sgn * (z : ℂ)) * (z : ℂ) * hode

/-- First derivative identity for $z \mapsto u^{\mathrm{sgn}}_L(\eta, z)$ on $(0, \infty)$:
$\frac{d}{dz} u^{\mathrm{sgn}}_L(\eta, z) =
\left(\mathrm{sgn} + \frac{L+1}{z}\right) u^{\mathrm{sgn}}_L(\eta, z) -
2 C_L(\eta, \mathrm{sgn}) z^{L+1} e^{\mathrm{sgn}\,z}
\int_0^\infty t \, \mathrm{integrand}(L, \eta, z, t, \mathrm{sgn})\,dt$. -/
theorem deriv_coulombWave {sgn : ℂ} (hsgn : sgn = I ∨ sgn = -I)
    {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (coulombWave L η · sgn) z =
      (sgn + ((L : ℂ) + 1) / (z : ℂ)) * coulombWave L η z sgn -
        2 * coulombNormConst L η sgn * (z : ℂ) ^ ((L : ℂ) + 1) * exp (sgn * (z : ℂ)) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) * coulombWaveIntegrand L η z t sgn := by
  have h1 := (hasDerivAt_coulombWave_aux hsgn hL η hz).1.deriv
  rw [h1, coulombWave_def, coulombWaveIntegral_def]
  have hzpow : (z : ℂ) ^ ((L : ℂ) + 1) = (z : ℂ) ^ (L : ℂ) * (z : ℂ) := by
    rw [cpow_add _ _ (ofReal_ne_zero.mpr hz.ne'), cpow_one]
  have hz0 : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  rw [hzpow]
  field_simp
  ring

/-- Differentiability of $z \mapsto u^+_L(\eta, z)$ on $(0, \infty)$ for $L \ge 0$. -/
theorem hasDerivAt_coulombWavePlus {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ w', HasDerivAt (coulombWavePlus L η) w' z :=
  ⟨_, (hasDerivAt_coulombWave_aux (Or.inl rfl) hL η hz).1⟩

/-- Differentiability of $z \mapsto u^-_L(\eta, z)$ on $(0, \infty)$ for $L \ge 0$. -/
theorem hasDerivAt_coulombWaveMinus {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ w', HasDerivAt (coulombWaveMinus L η) w' z :=
  ⟨_, (hasDerivAt_coulombWave_aux (Or.inr rfl) hL η hz).1⟩

/-- Second-order differentiability of $z \mapsto u^+_L(\eta, z)$ on $(0, \infty)$ for $L \ge 0$. -/
theorem hasDerivAt_deriv_coulombWavePlus {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ w'', HasDerivAt (deriv (coulombWavePlus L η)) w'' z :=
  ⟨_, (hasDerivAt_coulombWave_aux (Or.inl rfl) hL η hz).2⟩

/-- Second-order differentiability of $z \mapsto u^-_L(\eta, z)$ on $(0, \infty)$ for $L \ge 0$. -/
theorem hasDerivAt_deriv_coulombWaveMinus {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ w'', HasDerivAt (deriv (coulombWaveMinus L η)) w'' z :=
  ⟨_, (hasDerivAt_coulombWave_aux (Or.inr rfl) hL η hz).2⟩

/-- **Coulomb differential equation (outgoing wave)**: for $L \ge 0$, $\eta \in \mathbb{R}$,
and $z > 0$, $-\frac{d^2}{dz^2} u^+_L(\eta, z) +
\left(\frac{2\eta}{z} + \frac{L(L+1)}{z^2} - 1\right) u^+_L(\eta, z) = 0$. -/
theorem coulombWavePlus_ode {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    -deriv (deriv (coulombWavePlus L η)) z +
      ((2 * (η : ℂ)) / (z : ℂ) + ((L : ℂ) * ((L : ℂ) + 1)) / (z : ℂ) ^ 2 - 1) *
        coulombWavePlus L η z = 0 :=
  coulombWave_ode_aux (Or.inl rfl) hL η hz

/-- **Coulomb differential equation (incoming wave)**: for $L \ge 0$, $\eta \in \mathbb{R}$,
and $z > 0$, $-\frac{d^2}{dz^2} u^-_L(\eta, z) +
\left(\frac{2\eta}{z} + \frac{L(L+1)}{z^2} - 1\right) u^-_L(\eta, z) = 0$. -/
theorem coulombWaveMinus_ode {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    -deriv (deriv (coulombWaveMinus L η)) z +
      ((2 * (η : ℂ)) / (z : ℂ) + ((L : ℂ) * ((L : ℂ) + 1)) / (z : ℂ) ^ 2 - 1) *
        coulombWaveMinus L η z = 0 :=
  coulombWave_ode_aux (Or.inr rfl) hL η hz

private lemma deriv_comp_const_mul {f : ℝ → ℂ} {P R : ℝ}
    (hf : DifferentiableAt ℝ f (P * R)) :
    deriv (fun r : ℝ ↦ f (P * r)) R = P * deriv f (P * R) := by
  have hlin : HasDerivAt (fun r : ℝ ↦ P * r) P R := by
    simpa using (hasDerivAt_id R).const_mul P
  have hcomp := hf.hasDerivAt.scomp R hlin
  simpa [Function.comp_def, mul_comm] using hcomp.deriv

private lemma second_deriv_comp_const_mul {f : ℝ → ℂ} {P R : ℝ}
    (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hf2 : DifferentiableAt ℝ (deriv f) (P * R)) (hPR : 0 < P * R) :
    deriv (deriv (fun r : ℝ ↦ f (P * r))) R = P ^ 2 * deriv (deriv f) (P * R) := by
  have hev : deriv (fun r : ℝ ↦ f (P * r)) =ᶠ[𝓝 R] fun r : ℝ ↦ (P : ℂ) * deriv f (P * r) := by
    have hmem : {r : ℝ | 0 < P * r} ∈ 𝓝 R :=
      (continuous_const.mul continuous_id).isOpen_preimage _ isOpen_Ioi |>.mem_nhds hPR
    filter_upwards [hmem] with r hr
    exact deriv_comp_const_mul (hf (P * r) hr)
  have hcomp : DifferentiableAt ℝ (fun r : ℝ ↦ deriv f (P * r)) R :=
    hf2.comp R (differentiableAt_id.const_mul P)
  rw [hev.deriv_eq, deriv_const_mul (P : ℂ) hcomp, deriv_comp_const_mul hf2]
  ring

/-- **Rescaled radial Coulomb–centrifugal ODE (outgoing wave)**: for $L \ge 0$, $d \in \mathbb{R}$,
$P > 0$, and $R > 0$ with $\eta = d / (2P)$, $-\frac{d^2}{dR^2} u^+_L(\eta, P R) +
\left(\frac{d}{R} + \frac{L(L+1)}{R^2} - P^2\right) u^+_L(\eta, P R) = 0$. -/
theorem coulombWavePlus_rescaled_ode {L : ℝ} (hL : 0 ≤ L) (d : ℝ) {P R : ℝ}
    (hP : 0 < P) (hR : 0 < R) :
    -deriv (deriv (fun r : ℝ ↦ coulombWavePlus L (d / (2 * P)) (P * r))) R +
      ((d : ℂ) / (R : ℂ) + ((L : ℂ) * ((L : ℂ) + 1)) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
        coulombWavePlus L (d / (2 * P)) (P * R) = 0 := by
  have hPR : 0 < P * R := mul_pos hP hR
  have hf1 : ∀ r, 0 < r → DifferentiableAt ℝ (coulombWavePlus L (d / (2 * P))) r :=
    fun r hr ↦ (hasDerivAt_coulombWavePlus hL (d / (2 * P)) hr).choose_spec.differentiableAt
  have hf2 : DifferentiableAt ℝ (deriv (coulombWavePlus L (d / (2 * P)))) (P * R) :=
    (hasDerivAt_deriv_coulombWavePlus hL (d / (2 * P)) hPR).choose_spec.differentiableAt
  rw [second_deriv_comp_const_mul hf1 hf2 hPR]
  have hode := coulombWavePlus_ode hL (d / (2 * P)) hPR
  have hP0 : (P : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  simp only [ofReal_div, ofReal_mul, ofReal_ofNat] at hode ⊢
  field_simp at hode ⊢
  linear_combination hode

/-- **Rescaled radial Coulomb–centrifugal ODE (incoming wave)**: for $L \ge 0$, $d \in \mathbb{R}$,
$P > 0$, and $R > 0$ with $\eta = d / (2P)$, $-\frac{d^2}{dR^2} u^-_L(\eta, P R) +
\left(\frac{d}{R} + \frac{L(L+1)}{R^2} - P^2\right) u^-_L(\eta, P R) = 0$. -/
theorem coulombWaveMinus_rescaled_ode {L : ℝ} (hL : 0 ≤ L) (d : ℝ) {P R : ℝ}
    (hP : 0 < P) (hR : 0 < R) :
    -deriv (deriv (fun r : ℝ ↦ coulombWaveMinus L (d / (2 * P)) (P * r))) R +
      ((d : ℂ) / (R : ℂ) + ((L : ℂ) * ((L : ℂ) + 1)) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
        coulombWaveMinus L (d / (2 * P)) (P * R) = 0 := by
  have hPR : 0 < P * R := mul_pos hP hR
  have hf1 : ∀ r, 0 < r → DifferentiableAt ℝ (coulombWaveMinus L (d / (2 * P))) r :=
    fun r hr ↦ (hasDerivAt_coulombWaveMinus hL (d / (2 * P)) hr).choose_spec.differentiableAt
  have hf2 : DifferentiableAt ℝ (deriv (coulombWaveMinus L (d / (2 * P)))) (P * R) :=
    (hasDerivAt_deriv_coulombWaveMinus hL (d / (2 * P)) hPR).choose_spec.differentiableAt
  rw [second_deriv_comp_const_mul hf1 hf2 hPR]
  have hode := coulombWaveMinus_ode hL (d / (2 * P)) hPR
  have hP0 : (P : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  simp only [ofReal_div, ofReal_mul, ofReal_ofNat] at hode ⊢
  field_simp at hode ⊢
  linear_combination hode

/-- **Half-integer Riccati–Hankel ODE (outgoing wave)**: for $k \in \mathbb{N}$ with
$\ell_k = k + 3/2$ and $P, R > 0$,
$-\frac{d^2}{dR^2} h^+_{\ell_k}(P R) + \left(\frac{\ell_k(\ell_k+1)}{R^2} - P^2\right)
h^+_{\ell_k}(P R) = 0$. -/
theorem riccatiHankelHalfPlus_ode (k : ℕ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    -deriv (deriv (fun r : ℝ ↦ riccatiHankelHalfPlus k (P * r))) R +
      (((k : ℂ) + 3 / 2) * ((k : ℂ) + 3 / 2 + 1) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
        riccatiHankelHalfPlus k (P * R) = 0 := by
  have hode := coulombWavePlus_rescaled_ode (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3 / 2) 0 hP hR
  simp only [zero_div, ofReal_zero, zero_add] at hode
  simpa [riccatiHankelHalfPlus_def] using hode

/-- **Half-integer Riccati–Hankel ODE (incoming wave)**: for $k \in \mathbb{N}$ with
$\ell_k = k + 3/2$ and $P, R > 0$,
$-\frac{d^2}{dR^2} h^-_{\ell_k}(P R) + \left(\frac{\ell_k(\ell_k+1)}{R^2} - P^2\right)
h^-_{\ell_k}(P R) = 0$. -/
theorem riccatiHankelHalfMinus_ode (k : ℕ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    -deriv (deriv (fun r : ℝ ↦ riccatiHankelHalfMinus k (P * r))) R +
      (((k : ℂ) + 3 / 2) * ((k : ℂ) + 3 / 2 + 1) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
        riccatiHankelHalfMinus k (P * R) = 0 := by
  have hode := coulombWaveMinus_rescaled_ode (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3 / 2) 0 hP hR
  simp only [zero_div, ofReal_zero, zero_add] at hode
  simpa [riccatiHankelHalfMinus_def] using hode

end Complex
