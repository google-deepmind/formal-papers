module

public import PaperLib.NumberTheory.ModularForms.AppellLerch.Basic
public import PaperLib.NumberTheory.ModularForms.AppellLerch.DenominatorIdentity
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import Mathlib.Data.ZMod.Basic

import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Modular Transformations and Bridges for Kac–Wakimoto Level-$m$ Theta Series

Bridges between the Kac–Wakimoto level-$m$ theta series
`PaperLib.UpperHalfPlane.kacWakimotoTheta` and `PaperLib.UpperHalfPlane.kacWakimotoAltTheta` and
Mumford's classical theta functions $\theta_{00}$, $\theta_{01}$, and $\theta_{11}$, together with
Gauss's $\eta$-quotient evaluation at $(0, 0)$, nonvanishing along $z = 0$, index periodicity and
elliptic translation laws, and modular $S$- and $T$-transformation formulas under standard Lean
axioms.

## Main declarations

- **Mumford bridges, nonvanishing, and derivatives**:
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_eq_theta00`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_eq_theta01`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_zero_left_zero_eq_eta`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_zero_ne_zero`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_half_half_eq_zero_iff`,
  `PaperLib.UpperHalfPlane.hasDerivAt_kacWakimotoAltTheta_half_half_zero`.
- **Index periodicity, reflection, and elliptic shifts**:
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_index_add_two_mul_int`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_index_add_two_mul_int`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_two_mul_sub_neg`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_two_mul_sub_neg`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_self_zero`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_add_div`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_add_div`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_add_tau_shift`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_add_tau_shift`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_add_div_mul_tau`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_add_div_mul_tau`.
- **Modular $S$- and $T$-transformations**:
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_S`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_S_zmod`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_S_shift`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_S_shift_range`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_add_half_S`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_half_half_S`,
  `PaperLib.UpperHalfPlane.kacWakimotoTheta_T`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_add_half_T`,
  `PaperLib.UpperHalfPlane.kacWakimotoAltTheta_half_half_T`.

## References

* Minoru Wakimoto, *Mock theta functions and indefinite modular forms III*, arXiv:2312.12103
  (2023) (source licensed under CC0 1.0).
-/

public noncomputable section

open Complex Filter Set Topology
open scoped MatrixGroups ModularForm Real UpperHalfPlane

namespace PaperLib.UpperHalfPlane

open _root_.UpperHalfPlane

/-! ### 1. Mumford Bridges, Nonvanishing, and Derivatives -/

/-- Bridge from `PaperLib.UpperHalfPlane.kacWakimotoTheta` to Mumford's
`PaperLib.UpperHalfPlane.theta00` for $m > 0$:
$\theta_{r, m}(\tau, z) = \exp(\pi i r^2 \tau / (2m) + \pi i r z)\,
\theta_{00}(2m\tau, mz + r\tau)$. -/
theorem kacWakimotoTheta_eq_theta00 (r : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta r m τ z =
      cexp (π * Complex.I * (r : ℂ) ^ 2 * (τ : ℂ) / (2 * (m : ℂ)) +
          π * Complex.I * (r : ℂ) * z) *
        theta00 (scalePos (2 * m) (mul_pos two_pos hm) τ) ((m : ℂ) * z + (r : ℂ) * (τ : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [kacWakimotoTheta_eq_jacobiThetaChar r hm τ z, jacobiThetaChar_def, theta00_eq_jacobiTheta₂,
    coe_scalePos]
  congr 1
  · congr 1; push_cast; field_simp [hm0]; ring
  · congr 1; push_cast; field_simp [hm0]; ring

/-- Bridge from `PaperLib.UpperHalfPlane.kacWakimotoAltTheta` to Mumford's
`PaperLib.UpperHalfPlane.theta01` for $m > 0$: $\theta_{r, m}^{(-)}(\tau, z) =
\exp(\pi i r^2 \tau / (2m) + \pi i r z)\,\theta_{01}(2m\tau, mz + r\tau)$. -/
theorem kacWakimotoAltTheta_eq_theta01 (r : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta r m τ z =
      cexp (π * Complex.I * (r : ℂ) ^ 2 * (τ : ℂ) / (2 * (m : ℂ)) +
          π * Complex.I * (r : ℂ) * z) *
        theta01 (scalePos (2 * m) (mul_pos two_pos hm) τ) ((m : ℂ) * z + (r : ℂ) * (τ : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [kacWakimotoAltTheta_eq_jacobiThetaChar r hm τ z, jacobiThetaChar_def, theta01_eq_jacobiTheta₂,
    coe_scalePos, ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1; push_cast; field_simp [hm0]; ring
  · congr 1; push_cast; field_simp [hm0]

/-- **Gauss's identity** for $\theta_{0, m}(\tau, 0)$ ($m > 0$):
$\theta_{0, m}(\tau, 0) = \eta(2m\tau)^5 / (\eta(m\tau)^2 \eta(4m\tau)^2)$. -/
theorem kacWakimotoTheta_zero_left_zero_eq_eta {m : ℝ} (hm : 0 < m) (τ : ℍ) :
    kacWakimotoTheta 0 m τ 0 =
      η (2 * (m : ℂ) * (τ : ℂ)) ^ 5 /
        (η ((m : ℂ) * (τ : ℂ)) ^ 2 * η (4 * (m : ℂ) * (τ : ℂ)) ^ 2) := by
  rw [kacWakimotoTheta_eq_theta00 0 hm τ 0]
  simp only [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, add_zero,
    Complex.exp_zero, one_mul, theta00_zero_eq_eta, coe_scalePos]
  rw [show ((2 * m : ℝ) : ℂ) * (τ : ℂ) = 2 * (m : ℂ) * (τ : ℂ) by push_cast; ring,
    show 2 * (m : ℂ) * (τ : ℂ) / 2 = (m : ℂ) * (τ : ℂ) by ring,
    show 2 * (2 * (m : ℂ) * (τ : ℂ)) = 4 * (m : ℂ) * (τ : ℂ) by ring]

/-- For every $r \in \mathbb{R}$, $m > 0$, and $\tau \in \mathbb{H}$,
$\theta_{r, m}(\tau, 0) \neq 0$. -/
theorem kacWakimotoTheta_zero_ne_zero (r : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) :
    kacWakimotoTheta r m τ 0 ≠ 0 := by
  rw [kacWakimotoTheta_eq_theta00 r hm τ 0]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  rw [mul_zero, zero_add, ne_eq, theta00_eq_zero_iff]
  intro hmem
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one, coe_scalePos] at hab
  have hab_im := congrArg Complex.im hab
  rw [show (a : ℂ) * (((2 * m : ℝ) : ℂ) * (τ : ℂ)) + (b : ℂ) =
      (((2 * (a : ℝ) * m) : ℝ) : ℂ) * (τ : ℂ) + ((b : ℝ) : ℂ) by push_cast; ring,
    show (r : ℂ) * (τ : ℂ) + (1 + ((2 * m : ℝ) : ℂ) * (τ : ℂ)) / 2 =
      (((r + m : ℝ) : ℂ)) * (τ : ℂ) + ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    add_im, add_im, im_ofReal_mul, im_ofReal_mul, ofReal_im, ofReal_im, add_zero, add_zero,
    coe_im] at hab_im
  have hcoeff : 2 * (a : ℝ) * m = r + m := mul_right_cancel₀ τ.im_pos.ne' hab_im
  have hcoeff_c : 2 * (a : ℂ) * (m : ℂ) = (r : ℂ) + (m : ℂ) := by exact_mod_cast hcoeff
  have hb_half : (b : ℂ) = (1 / 2 : ℂ) := by
    push_cast at hab
    linear_combination hab - (τ : ℂ) * hcoeff_c
  have hb_two : (2 * b : ℤ) = (1 : ℤ) := by
    exact_mod_cast (show ((2 * b : ℤ) : ℂ) = ((1 : ℤ) : ℂ) by
      push_cast; linear_combination 2 * hb_half)
  omega

/-- Exact zero locus of $\theta_{1/2, 1/2}^{(-)}(\tau, z)$:
$\theta_{1/2, 1/2}^{(-)}(\tau, z) = 0 \iff z / 2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
@[grind =]
theorem kacWakimotoAltTheta_half_half_eq_zero_iff (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (1 / 2) (1 / 2) τ z = 0 ↔ z / 2 ∈ τ.periodPair.lattice := by
  have h := kacWakimotoAltTheta_half_half τ (z / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [h, mul_eq_zero, or_iff_right (neg_ne_zero.mpr Complex.I_ne_zero), theta11_eq_zero_iff]

/-- Derivative of $\theta_{1/2, 1/2}^{(-)}(\tau, z)$ at $z = 0$:
$(\partial_z \theta_{1/2, 1/2}^{(-)})(\tau, 0) = \pi i\,\eta(\tau)^3$. -/
theorem hasDerivAt_kacWakimotoAltTheta_half_half_zero (τ : ℍ) :
    HasDerivAt (fun z ↦ kacWakimotoAltTheta (1 / 2) (1 / 2) τ z)
      (π * Complex.I * η (τ : ℂ) ^ 3) 0 := by
  have hdθ : HasDerivAt (theta11 τ) (-2 * π * η (τ : ℂ) ^ 3) 0 := by
    rw [← deriv_theta11_zero_eq τ]
    exact (differentiable_theta11 τ 0).hasDerivAt
  have hinner : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
  have hcomp := (hdθ.comp_of_eq (0 : ℂ) hinner (by simp)).const_mul (-Complex.I)
  rw [show -Complex.I * ((-2 * π * η (τ : ℂ) ^ 3) * (1 / 2 : ℂ)) =
      π * Complex.I * η (τ : ℂ) ^ 3 by ring] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  have h := kacWakimotoAltTheta_half_half τ (z / 2)
  rwa [mul_div_cancel₀ _ two_ne_zero] at h

/-! ### 2. Index Periodicity, Reflection, and Elliptic Shifts -/

/-- Integer index periodicity of `kacWakimotoTheta` under $r \mapsto r + 2mp$ ($p \in \mathbb{Z}$,
$m > 0$): $\theta_{r + 2mp, m}(\tau, z) = \theta_{r, m}(\tau, z)$. -/
theorem kacWakimotoTheta_index_add_two_mul_int (r : ℝ) {m : ℝ} (hm : 0 < m)
    (p : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (r + 2 * m * (p : ℝ)) m τ z = kacWakimotoTheta r m τ z := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [kacWakimotoTheta_def, kacWakimotoTheta_def, ← (Equiv.subRight p).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.subRight_apply]
  have hshift : ((j - p : ℤ) : ℂ) + ((r + 2 * m * (p : ℝ) : ℝ) : ℂ) / (2 * (m : ℂ)) =
      (j : ℂ) + (r : ℂ) / (2 * (m : ℂ)) := by
    push_cast; field_simp [hm0]; ring
  rw [hshift]

/-- Integer index quasi-periodicity of `kacWakimotoAltTheta` under $r \mapsto r + 2mp$
($p \in \mathbb{Z}$, $m > 0$):
$\theta_{r + 2mp, m}^{(-)}(\tau, z) = (-1)^p\,\theta_{r, m}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_index_add_two_mul_int (r : ℝ) {m : ℝ} (hm : 0 < m)
    (p : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (r + 2 * m * (p : ℝ)) m τ z =
      (-1 : ℂ) ^ p * kacWakimotoAltTheta r m τ z := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [kacWakimotoAltTheta_def, kacWakimotoAltTheta_def, ← (Equiv.subRight p).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.subRight_apply]
  have hshift : ((j - p : ℤ) : ℂ) + ((r + 2 * m * (p : ℝ) : ℝ) : ℂ) / (2 * (m : ℂ)) =
      (j : ℂ) + (r : ℂ) / (2 * (m : ℂ)) := by
    push_cast; field_simp [hm0]; ring
  have hsign : (-1 : ℂ) ^ (j - p) = (-1 : ℂ) ^ p * (-1 : ℂ) ^ j := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, ← inv_zpow, inv_neg, inv_one, mul_comm]
  rw [hshift, hsign, mul_assoc]

/-- Index reflection law ($m > 0$):
$\theta_{2m - r, m}(\tau, -z) = \theta_{r, m}(\tau, z)$. -/
theorem kacWakimotoTheta_two_mul_sub_neg (r : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (2 * m - r) m τ (-z) = kacWakimotoTheta r m τ z := by
  rw [show 2 * m - r = -r + 2 * m by ring, kacWakimotoTheta_add_two_mul (-r) hm.ne',
    kacWakimotoTheta_neg_neg]

/-- Index reflection law ($m > 0$):
$\theta_{2m - r, m}^{(-)}(\tau, -z) = -\theta_{r, m}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_two_mul_sub_neg (r : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (2 * m - r) m τ (-z) = -kacWakimotoAltTheta r m τ z := by
  rw [show 2 * m - r = -r + 2 * m by ring, kacWakimotoAltTheta_add_two_mul (-r) hm.ne',
    kacWakimotoAltTheta_neg_neg]

/-- Diagonal vanishing of $\theta_{m, m}^{(-)}(\tau, 0)$ for $m > 0$. -/
@[simp]
theorem kacWakimotoAltTheta_self_zero {m : ℝ} (hm : 0 < m) (τ : ℍ) :
    kacWakimotoAltTheta m m τ 0 = 0 := by
  have h := kacWakimotoAltTheta_two_mul_sub_neg m hm τ 0
  rw [show 2 * m - m = m by ring, neg_zero] at h
  exact CharZero.eq_neg_self_iff.mp h

private lemma kacWakimoto_exp_add_div (r : ℝ) {m : ℝ} (hm : 0 < m) (ℓ j : ℤ) (τ : ℍ) (z : ℂ) :
    cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (r : ℂ) / (2 * (m : ℂ))) *
          (z + (ℓ : ℂ) / (m : ℂ)) +
        2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (r : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) =
      cexp (π * Complex.I * (r : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
        cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (r : ℂ) / (2 * (m : ℂ))) * z +
          2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (r : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨j * ℓ, by push_cast; field_simp [hm0]; ring⟩

/-- Rational translation law along $\ell / m$ ($\ell \in \mathbb{Z}$, $m > 0$):
$\theta_{r, m}(\tau, z + \ell / m) = e^{\pi i r \ell / m}\,\theta_{r, m}(\tau, z)$. -/
theorem kacWakimotoTheta_add_div (r : ℝ) {m : ℝ} (hm : 0 < m) (ℓ : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta r m τ (z + (ℓ : ℂ) / (m : ℂ)) =
      cexp (π * Complex.I * (r : ℂ) * (ℓ : ℂ) / (m : ℂ)) * kacWakimotoTheta r m τ z := by
  rw [kacWakimotoTheta_def, kacWakimotoTheta_def, ← tsum_mul_left]
  exact tsum_congr fun j ↦ kacWakimoto_exp_add_div r hm ℓ j τ z

/-- Rational translation law along $\ell / m$ ($\ell \in \mathbb{Z}$, $m > 0$):
$\theta_{r, m}^{(-)}(\tau, z + \ell / m) = e^{\pi i r \ell / m}\,\theta_{r, m}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_add_div (r : ℝ) {m : ℝ} (hm : 0 < m) (ℓ : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta r m τ (z + (ℓ : ℂ) / (m : ℂ)) =
      cexp (π * Complex.I * (r : ℂ) * (ℓ : ℂ) / (m : ℂ)) * kacWakimotoAltTheta r m τ z := by
  rw [kacWakimotoAltTheta_def, kacWakimotoAltTheta_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [kacWakimoto_exp_add_div r hm ℓ j τ z]
  ring

private lemma kacWakimoto_exp_add_tau_shift (r a : ℝ) {m : ℝ} (hm : 0 < m) (j : ℤ)
    (τ : ℍ) (z : ℂ) :
    cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (r : ℂ) / (2 * (m : ℂ))) *
          (z + (a : ℂ) * (τ : ℂ)) +
        2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (r : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) =
      cexp (-π * Complex.I * (m : ℂ) * (a : ℂ) ^ 2 * (τ : ℂ) / 2 -
          π * Complex.I * (m : ℂ) * (a : ℂ) * z) *
        cexp (2 * π * Complex.I * (m : ℂ) *
            ((j : ℂ) + ((r + m * a : ℝ) : ℂ) / (2 * (m : ℂ))) * z +
          2 * π * Complex.I * (m : ℂ) *
            ((j : ℂ) + ((r + m * a : ℝ) : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [← Complex.exp_add]
  congr 1; push_cast; field_simp [hm0]; ring

/-- Elliptic $\tau$-shift law ($a \in \mathbb{R}$, $m > 0$):
$\theta_{r, m}(\tau, z + a\tau) =
\exp(-\pi i m a^2 \tau / 2 - \pi i m a z)\,\theta_{r + ma, m}(\tau, z)$. -/
theorem kacWakimotoTheta_add_tau_shift (r a : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta r m τ (z + (a : ℂ) * (τ : ℂ)) =
      cexp (-π * Complex.I * (m : ℂ) * (a : ℂ) ^ 2 * (τ : ℂ) / 2 -
          π * Complex.I * (m : ℂ) * (a : ℂ) * z) *
        kacWakimotoTheta (r + m * a) m τ z := by
  rw [kacWakimotoTheta_def, kacWakimotoTheta_def, ← tsum_mul_left]
  exact tsum_congr fun j ↦ kacWakimoto_exp_add_tau_shift r a hm j τ z

/-- Elliptic $\tau$-shift law ($a \in \mathbb{R}$, $m > 0$):
$\theta_{r, m}^{(-)}(\tau, z + a\tau) =
\exp(-\pi i m a^2 \tau / 2 - \pi i m a z)\,\theta_{r + ma, m}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_add_tau_shift (r a : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta r m τ (z + (a : ℂ) * (τ : ℂ)) =
      cexp (-π * Complex.I * (m : ℂ) * (a : ℂ) ^ 2 * (τ : ℂ) / 2 -
          π * Complex.I * (m : ℂ) * (a : ℂ) * z) *
        kacWakimotoAltTheta (r + m * a) m τ z := by
  rw [kacWakimotoAltTheta_def, kacWakimotoAltTheta_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [kacWakimoto_exp_add_tau_shift r a hm j τ z]
  ring

/-- Scaled elliptic $\tau$-shift law along $b\tau / m$ ($b \in \mathbb{R}$, $m > 0$):
$\theta_{r, m}(\tau, z + b\tau / m) =
\exp(-\pi i b^2 \tau / (2m) - \pi i b z)\,\theta_{r + b, m}(\tau, z)$. -/
theorem kacWakimotoTheta_add_div_mul_tau (r b : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta r m τ (z + (b : ℂ) * (τ : ℂ) / (m : ℂ)) =
      cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (2 * (m : ℂ)) -
          π * Complex.I * (b : ℂ) * z) *
        kacWakimotoTheta (r + b) m τ z := by
  have hm0 : m ≠ 0 := hm.ne'
  have hm0_c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0
  have h := kacWakimotoTheta_add_tau_shift r (b / m) hm τ z
  rw [show z + ((b / m : ℝ) : ℂ) * (τ : ℂ) = z + (b : ℂ) * (τ : ℂ) / (m : ℂ) by
        push_cast; ring,
    show r + m * (b / m) = r + b by field_simp [hm0],
    show -π * Complex.I * (m : ℂ) * ((b / m : ℝ) : ℂ) ^ 2 * (τ : ℂ) / 2 -
          π * Complex.I * (m : ℂ) * ((b / m : ℝ) : ℂ) * z =
        -π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (2 * (m : ℂ)) -
          π * Complex.I * (b : ℂ) * z by push_cast; field_simp [hm0_c]] at h
  exact h

/-- Scaled elliptic $\tau$-shift law along $b\tau / m$ ($b \in \mathbb{R}$, $m > 0$):
$\theta_{r, m}^{(-)}(\tau, z + b\tau / m) =
\exp(-\pi i b^2 \tau / (2m) - \pi i b z)\,\theta_{r + b, m}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_add_div_mul_tau (r b : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta r m τ (z + (b : ℂ) * (τ : ℂ) / (m : ℂ)) =
      cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (2 * (m : ℂ)) -
          π * Complex.I * (b : ℂ) * z) *
        kacWakimotoAltTheta (r + b) m τ z := by
  have hm0 : m ≠ 0 := hm.ne'
  have hm0_c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0
  have h := kacWakimotoAltTheta_add_tau_shift r (b / m) hm τ z
  rw [show z + ((b / m : ℝ) : ℂ) * (τ : ℂ) = z + (b : ℂ) * (τ : ℂ) / (m : ℂ) by
        push_cast; ring,
    show r + m * (b / m) = r + b by field_simp [hm0],
    show -π * Complex.I * (m : ℂ) * ((b / m : ℝ) : ℂ) ^ 2 * (τ : ℂ) / 2 -
          π * Complex.I * (m : ℂ) * ((b / m : ℝ) : ℂ) * z =
        -π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (2 * (m : ℂ)) -
          π * Complex.I * (b : ℂ) * z by push_cast; field_simp [hm0_c]] at h
  exact h

/-! ### 3. Modular $S$- and $T$-Transformations -/

private lemma periodic_eq_of_modEq {α : Type*} {f : ℤ → α} {M : ℤ} (hf : Function.Periodic f M)
    {a b : ℤ} (hab : a ≡ b [ZMOD M]) : f a = f b := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hab
  rw [show b = a + k * M by linarith]
  exact (hf.int_mul k a).symm

private lemma zmod_sum_intCast_val_eq_sum_range {α : Type*} [AddCommMonoid α] {M : ℕ} [NeZero M]
    (f : ℤ → α) :
    ∑ ℓ : ZMod M, f (ℓ.val : ℤ) = ∑ ℓ ∈ Finset.range M, f (ℓ : ℤ) :=
  ZMod.sum_val_eq_sum_range fun k : ℕ ↦ f (k : ℤ)

private lemma zmod_sum_add_int_of_periodic {α : Type*} [AddCommMonoid α] {M : ℕ} [NeZero M]
    {f : ℤ → α} (hf : Function.Periodic f (M : ℤ)) (c : ℤ) :
    ∑ ℓ : ZMod M, f ((ℓ.val : ℤ) + c) = ∑ ℓ : ZMod M, f (ℓ.val : ℤ) := by
  have hcongr : ∀ ℓ : ZMod M, f ((ℓ.val : ℤ) + c) = f (((ℓ + (c : ZMod M)).val : ℕ) : ℤ) :=
    fun ℓ ↦ periodic_eq_of_modEq hf ((ZMod.intCast_eq_intCast_iff _ _ M).mp (by simp))
  simp_rw [hcongr]
  exact Fintype.sum_equiv (Equiv.addRight (c : ZMod M))
    (fun ℓ ↦ f (((ℓ + (c : ZMod M)).val : ℕ) : ℤ)) (fun ℓ ↦ f (ℓ.val : ℤ)) (fun _ ↦ rfl)

private lemma cexp_add_int_mul_two_pi_I (x : ℂ) (k : ℤ) :
    cexp (x + (k : ℂ) * (2 * π * Complex.I)) = cexp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma coe_S_smul_eq (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [modular_S_smul, coe_mk]; ring

private lemma coe_T_smul_eq (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = 1 + (τ : ℂ) := by
  rw [modular_T_smul, coe_vadd, Complex.ofReal_one]

private lemma neg_I_mul_coe_re_pos (τ : ℍ) : 0 < (-Complex.I * (τ : ℂ)).re := by
  simpa using τ.im_pos

private lemma neg_I_mul_coe_ne_zero (τ : ℍ) : -Complex.I * (τ : ℂ) ≠ 0 := fun h ↦ by
  have hre := neg_I_mul_coe_re_pos τ
  rw [h, zero_re] at hre
  exact lt_irrefl 0 hre

private lemma neg_I_mul_coe_cpow_half_sq (τ : ℍ) :
    ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -Complex.I * (τ : ℂ) := by
  simpa only [one_div] using Complex.cpow_ofNat_inv_pow (-Complex.I * (τ : ℂ)) 2

private lemma neg_I_mul_coe_cpow_half_ne_zero (τ : ℍ) :
    (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
  have hsq := neg_I_mul_coe_cpow_half_sq τ
  rw [h0, zero_pow two_ne_zero] at hsq
  exact neg_I_mul_coe_ne_zero τ hsq.symm

private lemma cpow_half_neg_I_mul_div_ofReal (τ : ℍ) {c : ℝ} (hc : 0 < c) :
    (-Complex.I * ((τ : ℂ) / (c : ℂ))) ^ (1 / 2 : ℂ) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt c : ℂ) := by
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hmem : -Complex.I * (τ : ℂ) ∈ slitPlane := Or.inl (neg_I_mul_coe_re_pos τ)
  have hre_base : 0 < ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)).re := by
    have h := (Complex.sqrt_re_pos_iff (-Complex.I * (τ : ℂ))).mpr hmem
    rwa [Complex.sqrt, ← one_div] at h
  set w : ℂ := (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt c : ℂ)
  have hw_re : 0 < w.re := by
    have hw_eq : w = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
      dsimp only [w]; push_cast; ring
    rw [hw_eq, re_ofReal_mul]
    exact mul_pos (inv_pos.mpr hsqrt_pos) hre_base
  have hw_sq : w ^ 2 = -Complex.I * ((τ : ℂ) / (c : ℂ)) := by
    dsimp only [w]
    rw [div_pow, neg_I_mul_coe_cpow_half_sq, ← ofReal_pow, Real.sq_sqrt hc.le, mul_div_assoc]
  rw [← hw_sq, one_div]
  exact sq_cpow_two_inv hw_re

private lemma cpow_half_div_sqrt_mul_inv (τ : ℍ) {c : ℝ} (hc : 0 < c) :
    (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt c : ℂ) *
      (1 / (-Complex.I * ((τ : ℂ) / (c : ℂ))) ^ (1 / 2 : ℂ)) = 1 := by
  have hsqrt_ne : (Real.sqrt c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  rw [cpow_half_neg_I_mul_div_ofReal τ hc]
  exact mul_one_div_cancel (div_ne_zero (neg_I_mul_coe_cpow_half_ne_zero τ) hsqrt_ne)

private lemma im_coe_div_nat_pos {M : ℕ} (hM : 0 < M) (τ : ℍ) :
    0 < ((τ : ℂ) / (M : ℂ)).im := by
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [show (τ : ℂ) / (M : ℂ) = (((M : ℝ)⁻¹ : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring,
    im_ofReal_mul, coe_im]
  exact mul_pos (inv_pos.mpr hM_r) τ.im_pos

/-- **Modular $S$-transformation of $\theta_{n, M/2}$** over `Finset.range M`: for a positive
integer $M > 0$, $n \in \mathbb{Z}$, $\tau \in \mathbb{H}$, and $z \in \mathbb{C}$,
$\theta_{n, M/2}(-1/\tau, z/\tau) = \frac{(-i\tau)^{1/2}}{\sqrt{M}} e^{\pi i M z^2 / (4\tau)}
\sum_{k=0}^{M-1} e^{-2\pi i n k / M} \theta_{k, M/2}(\tau, z)$. -/
theorem kacWakimotoTheta_S {M : ℕ} (hM : 0 < M) (n : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (n : ℝ) ((M : ℝ) / 2) (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
        ∑ k ∈ Finset.range M,
          cexp (-2 * π * Complex.I * (n : ℂ) * (k : ℂ) / (M : ℂ)) *
            kacWakimotoTheta (k : ℝ) ((M : ℝ) / 2) τ z := by
  have hM_ne : NeZero M := ⟨hM.ne'⟩
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm_pos : (0 : ℝ) < (M : ℝ) / 2 := half_pos hM_pos_r
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  set σ : ℂ := (τ : ℂ) / (M : ℂ)
  set w : ℂ := (z - 2 * (n : ℂ) / (M : ℂ)) / 2
  have hσ_im : 0 < σ.im := im_coe_div_nat_pos hM τ
  have hterm : ∀ (k : ℕ) (q : ℤ),
      cexp (-2 * π * Complex.I * (n : ℂ) * (k : ℂ) / (M : ℂ)) *
          cexp (2 * π * Complex.I * (((M : ℝ) / 2 : ℝ) : ℂ) *
              ((q : ℂ) + ((k : ℝ) : ℂ) / (2 * (((M : ℝ) / 2 : ℝ) : ℂ))) * z +
            2 * π * Complex.I * (((M : ℝ) / 2 : ℝ) : ℂ) *
              ((q : ℂ) + ((k : ℝ) : ℂ) / (2 * (((M : ℝ) / 2 : ℝ) : ℂ))) ^ 2 * (τ : ℂ)) =
        jacobiTheta₂_term (q * (M : ℤ) + (k : ℤ)) w σ := fun k q ↦ by
    rw [jacobiTheta₂_term, ← Complex.exp_add, ← cexp_add_int_mul_two_pi_I _ (-(q * n))]
    congr 1; dsimp only [w, σ]; push_cast; field_simp [hM0]; ring
  have hsum_eq :
      ∑ k ∈ Finset.range M,
          cexp (-2 * π * Complex.I * (n : ℂ) * (k : ℂ) / (M : ℂ)) *
            kacWakimotoTheta (k : ℝ) ((M : ℝ) / 2) τ z =
        jacobiTheta₂ w σ := by
    rw [jacobiTheta₂, Summable.tsum_int_eq_sum_fin_tsum
      ((summable_jacobiTheta₂_term_iff w σ).mpr hσ_im) M]
    have hfin := Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ ∑' q : ℤ, jacobiTheta₂_term (q * (M : ℤ) + (k : ℤ)) w σ) M
    rw [hfin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kacWakimotoTheta_def, ← tsum_mul_left]
    exact tsum_congr fun q ↦ hterm k q
  have hS := coe_S_smul_eq τ
  have hkac_lhs :
      kacWakimotoTheta (n : ℝ) ((M : ℝ) / 2) (ModularGroup.S • τ) (z / (τ : ℂ)) =
        cexp (π * Complex.I * (n : ℂ) ^ 2 * (-1 / (τ : ℂ)) / (M : ℂ) +
            π * Complex.I * (n : ℂ) * (z / (τ : ℂ))) *
          jacobiTheta₂ (w / σ) (-1 / σ) := by
    rw [kacWakimotoTheta_eq_theta00 (n : ℝ) hm_pos (ModularGroup.S • τ) (z / (τ : ℂ)),
      theta00_eq_jacobiTheta₂, coe_scalePos, hS]
    congr 1
    · congr 1; push_cast; field_simp [hM0, hτ0]
    · have hwσ : (((M : ℝ) / 2 : ℝ) : ℂ) * (z / (τ : ℂ)) + ((n : ℝ) : ℂ) * (-1 / (τ : ℂ)) =
          w / σ := by dsimp only [w, σ]; push_cast; field_simp [hM0, hτ0]; ring
      have hσ_inv : ((2 * ((M : ℝ) / 2) : ℝ) : ℂ) * (-1 / (τ : ℂ)) = -1 / σ := by
        dsimp only [σ]; push_cast; field_simp [hM0, hτ0]
      rw [hwσ, hσ_inv]
  have hexp_eq :
      cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
          cexp (-π * Complex.I * w ^ 2 / σ) =
        cexp (π * Complex.I * (n : ℂ) ^ 2 * (-1 / (τ : ℂ)) / (M : ℂ) +
          π * Complex.I * (n : ℂ) * (z / (τ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1; dsimp only [w, σ]; field_simp [hM0, hτ0]; ring
  have hsqrt_eq :
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        (1 / (-Complex.I * σ) ^ (1 / 2 : ℂ)) = 1 :=
    cpow_half_div_sqrt_mul_inv τ hM_pos_r
  rw [hsum_eq, jacobiTheta₂_functional_equation w σ, hkac_lhs]
  calc
    cexp (π * Complex.I * (n : ℂ) ^ 2 * (-1 / (τ : ℂ)) / (M : ℂ) +
          π * Complex.I * (n : ℂ) * (z / (τ : ℂ))) *
        jacobiTheta₂ (w / σ) (-1 / σ)
      = 1 * (cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
          cexp (-π * Complex.I * w ^ 2 / σ)) *
          jacobiTheta₂ (w / σ) (-1 / σ) := by rw [one_mul, hexp_eq]
    _ = ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
          (1 / (-Complex.I * σ) ^ (1 / 2 : ℂ))) *
          (cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
            cexp (-π * Complex.I * w ^ 2 / σ)) *
          jacobiTheta₂ (w / σ) (-1 / σ) := by rw [hsqrt_eq]
    _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
          cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
          (1 / (-Complex.I * σ) ^ (1 / 2 : ℂ) * cexp (-π * Complex.I * w ^ 2 / σ) *
            jacobiTheta₂ (w / σ) (-1 / σ)) := by ring

/-- **Modular $S$-transformation of $\theta_{n, M/2}$** indexed over `ZMod M`. -/
theorem kacWakimotoTheta_S_zmod {M : ℕ} [NeZero M] (n : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (n : ℝ) ((M : ℝ) / 2) (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
        ∑ k : ZMod M,
          cexp (-2 * π * Complex.I * (n : ℂ) * ((k.val : ℕ) : ℂ) / (M : ℂ)) *
            kacWakimotoTheta ((k.val : ℕ) : ℝ) ((M : ℝ) / 2) τ z := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [kacWakimotoTheta_S hM n τ z]
  congr 1
  have hsum := zmod_sum_intCast_val_eq_sum_range (M := M)
    (fun x : ℤ ↦ cexp (-2 * π * Complex.I * (n : ℂ) * (x : ℂ) / (M : ℂ)) *
      kacWakimotoTheta (x : ℝ) ((M : ℝ) / 2) τ z)
  simpa only [Int.cast_natCast] using hsum.symm

private lemma periodic_exp_mul_kacWakimotoTheta {M : ℕ} (hM : 0 < M) (c : ℤ) (τ : ℍ) (z : ℂ) :
    Function.Periodic
      (fun x : ℤ ↦ cexp (-2 * π * Complex.I * (c : ℂ) * (x : ℂ) / (M : ℂ)) *
        kacWakimotoTheta (x : ℝ) ((M : ℝ) / 2) τ z)
      (M : ℤ) := fun x ↦ by
  dsimp only
  have hm_pos : (0 : ℝ) < (M : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hM)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcast : ((x + (M : ℤ) : ℤ) : ℝ) = (x : ℝ) + 2 * ((M : ℝ) / 2) * ((1 : ℤ) : ℝ) := by
    push_cast; ring
  have hkac : kacWakimotoTheta ((x + (M : ℤ) : ℤ) : ℝ) ((M : ℝ) / 2) τ z =
      kacWakimotoTheta (x : ℝ) ((M : ℝ) / 2) τ z := by
    rw [hcast, kacWakimotoTheta_index_add_two_mul_int (x : ℝ) hm_pos 1]
  have hexp :
      cexp (-2 * π * Complex.I * (c : ℂ) * ((x + (M : ℤ) : ℤ) : ℂ) / (M : ℂ)) =
        cexp (-2 * π * Complex.I * (c : ℂ) * (x : ℂ) / (M : ℂ)) := by
    rw [← cexp_add_int_mul_two_pi_I (-2 * π * Complex.I * (c : ℂ) * (x : ℂ) / (M : ℂ)) (-c)]
    congr 1; push_cast; field_simp [hM0]; ring
  rw [hkac, hexp]

/-- **Shifted modular $S$-transformation of $\theta_{n, M/2}$** indexed over `ZMod M`:
$\theta_{n, M/2}(-1/\tau, z/\tau - 2a/(M\tau) + 2b/M) = \frac{(-i\tau)^{1/2}}{\sqrt{M}}
e^{2\pi i n b / M} e^{\pi i M (z - 2a/M)^2 / (4\tau)}
\sum_{k \in \mathbb{Z}/M\mathbb{Z}} e^{-2\pi i (n + a) k / M} \theta_{k, M/2}(\tau, z)$. -/
theorem kacWakimotoTheta_S_shift {M : ℕ} [NeZero M] (n a b : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (n : ℝ) ((M : ℝ) / 2) (ModularGroup.S • τ)
        (z / (τ : ℂ) - 2 * (a : ℂ) / ((M : ℂ) * (τ : ℂ)) + 2 * (b : ℂ) / (M : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        cexp (2 * π * Complex.I * (n : ℂ) * (b : ℂ) / (M : ℂ)) *
        cexp (π * Complex.I * (M : ℂ) * (z - 2 * (a : ℂ) / (M : ℂ)) ^ 2 / (4 * (τ : ℂ))) *
        ∑ k : ZMod M,
          cexp (-2 * π * Complex.I * ((n : ℂ) + (a : ℂ)) * ((k.val : ℕ) : ℂ) / (M : ℂ)) *
            kacWakimotoTheta ((k.val : ℕ) : ℝ) ((M : ℝ) / 2) τ z := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hm_pos : (0 : ℝ) < (M : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hM)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  set z₀ : ℂ := z - 2 * (a : ℂ) / (M : ℂ)
  set z₁ : ℂ := z₀ + 2 * (b : ℂ) * (τ : ℂ) / (M : ℂ)
  have hz₁_div : z₁ / (τ : ℂ) =
      z / (τ : ℂ) - 2 * (a : ℂ) / ((M : ℂ) * (τ : ℂ)) + 2 * (b : ℂ) / (M : ℂ) := by
    dsimp only [z₁, z₀]; field_simp [hM0, hτ0]
  rw [← hz₁_div, kacWakimotoTheta_S_zmod n τ z₁]
  let f : ℤ → ℂ := fun x ↦
    cexp (-2 * π * Complex.I * ((n : ℂ) + (a : ℂ)) * (x : ℂ) / (M : ℂ)) *
      kacWakimotoTheta (x : ℝ) ((M : ℝ) / 2) τ z
  have hshift_k : ∀ k : ZMod M,
      cexp (-2 * π * Complex.I * (n : ℂ) * ((k.val : ℕ) : ℂ) / (M : ℂ)) *
          kacWakimotoTheta ((k.val : ℕ) : ℝ) ((M : ℝ) / 2) τ z₁ =
        (cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (M : ℂ) -
            π * Complex.I * (b : ℂ) * z₀) *
          cexp (2 * π * Complex.I * (n : ℂ) * (b : ℂ) / (M : ℂ))) *
          f ((k.val : ℤ) + b) := fun k ↦ by
    have hτ_shift := kacWakimotoTheta_add_div_mul_tau ((k.val : ℕ) : ℝ) (b : ℝ) hm_pos τ z₀
    have ha_shift := kacWakimotoTheta_add_div (((k.val : ℕ) : ℝ) + (b : ℝ)) hm_pos (-a) τ z
    have hz₀_eq : z + ((-a : ℤ) : ℂ) / (((M : ℝ) / 2 : ℝ) : ℂ) = z₀ := by
      dsimp only [z₀]; push_cast; field_simp [hM0]; ring
    have hz₁_eq : z₁ = z₀ + ((b : ℝ) : ℂ) * (τ : ℂ) / (((M : ℝ) / 2 : ℝ) : ℂ) := by
      dsimp only [z₁]; push_cast; field_simp [hM0]
    rw [hz₀_eq] at ha_shift
    rw [hz₁_eq, hτ_shift, ha_shift,
      show ((k.val : ℕ) : ℝ) + (b : ℝ) = (((k.val : ℤ) + b : ℤ) : ℝ) by push_cast; rfl]
    dsimp only [f]
    have hpref :
        cexp (-π * Complex.I * ((b : ℝ) : ℂ) ^ 2 * (τ : ℂ) / (2 * (((M : ℝ) / 2 : ℝ) : ℂ)) -
            π * Complex.I * ((b : ℝ) : ℂ) * z₀) =
          cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (M : ℂ) -
            π * Complex.I * (b : ℂ) * z₀) := by
      congr 1; push_cast; field_simp [hM0]
    have hexp_k :
        cexp (-2 * π * Complex.I * (n : ℂ) * ((k.val : ℕ) : ℂ) / (M : ℂ)) *
            cexp (π * Complex.I * (((((k.val : ℤ) + b : ℤ) : ℝ) : ℂ)) * ((-a : ℤ) : ℂ) /
              (((M : ℝ) / 2 : ℝ) : ℂ)) =
          cexp (2 * π * Complex.I * (n : ℂ) * (b : ℂ) / (M : ℂ)) *
            cexp (-2 * π * Complex.I * ((n : ℂ) + (a : ℂ)) *
              (((k.val : ℤ) + b : ℤ) : ℂ) / (M : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hM0]; ring
    rw [hpref]
    linear_combination cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (M : ℂ) -
        π * Complex.I * (b : ℂ) * z₀) *
      kacWakimotoTheta (((k.val : ℤ) + b : ℤ) : ℝ) ((M : ℝ) / 2) τ z * hexp_k
  have hf_per : Function.Periodic f (M : ℤ) := by
    simpa only [f, Int.cast_add] using periodic_exp_mul_kacWakimotoTheta hM (n + a) τ z
  have hsum_per :
      ∑ k : ZMod M, f ((k.val : ℤ) + b) = ∑ k : ZMod M, f (k.val : ℤ) :=
    zmod_sum_add_int_of_periodic hf_per b
  have hexp_z₁ :
      cexp (π * Complex.I * (M : ℂ) * z₁ ^ 2 / (4 * (τ : ℂ))) *
          cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (M : ℂ) -
            π * Complex.I * (b : ℂ) * z₀) =
        cexp (π * Complex.I * (M : ℂ) * z₀ ^ 2 / (4 * (τ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1; dsimp only [z₁]; field_simp [hM0, hτ0]; ring
  have hsum_rew :
      ∑ k : ZMod M,
          cexp (-2 * π * Complex.I * (n : ℂ) * ((k.val : ℕ) : ℂ) / (M : ℂ)) *
            kacWakimotoTheta ((k.val : ℕ) : ℝ) ((M : ℝ) / 2) τ z₁ =
        (cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (M : ℂ) -
            π * Complex.I * (b : ℂ) * z₀) *
          cexp (2 * π * Complex.I * (n : ℂ) * (b : ℂ) / (M : ℂ))) *
          ∑ k : ZMod M, f (k.val : ℤ) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hshift_k k, ← Finset.mul_sum, hsum_per]
  rw [hsum_rew]
  have hf_sum : ∑ k : ZMod M, f (k.val : ℤ) =
      ∑ k : ZMod M,
        cexp (-2 * π * Complex.I * ((n : ℂ) + (a : ℂ)) * ((k.val : ℕ) : ℂ) / (M : ℂ)) *
          kacWakimotoTheta ((k.val : ℕ) : ℝ) ((M : ℝ) / 2) τ z := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, Int.cast_natCast]
  rw [hf_sum]
  calc
    (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        cexp (π * Complex.I * (M : ℂ) * z₁ ^ 2 / (4 * (τ : ℂ))) *
        ((cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (M : ℂ) -
            π * Complex.I * (b : ℂ) * z₀) *
          cexp (2 * π * Complex.I * (n : ℂ) * (b : ℂ) / (M : ℂ))) *
          ∑ k : ZMod M,
            cexp (-2 * π * Complex.I * ((n : ℂ) + (a : ℂ)) * ((k.val : ℕ) : ℂ) / (M : ℂ)) *
              kacWakimotoTheta ((k.val : ℕ) : ℝ) ((M : ℝ) / 2) τ z)
      = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
          cexp (2 * π * Complex.I * (n : ℂ) * (b : ℂ) / (M : ℂ)) *
          (cexp (π * Complex.I * (M : ℂ) * z₁ ^ 2 / (4 * (τ : ℂ))) *
            cexp (-π * Complex.I * (b : ℂ) ^ 2 * (τ : ℂ) / (M : ℂ) -
              π * Complex.I * (b : ℂ) * z₀)) *
          ∑ k : ZMod M,
            cexp (-2 * π * Complex.I * ((n : ℂ) + (a : ℂ)) * ((k.val : ℕ) : ℂ) / (M : ℂ)) *
              kacWakimotoTheta ((k.val : ℕ) : ℝ) ((M : ℝ) / 2) τ z := by ring
    _ = _ := by rw [hexp_z₁]

/-- Range-indexed counterpart of `PaperLib.UpperHalfPlane.kacWakimotoTheta_S_shift`. -/
theorem kacWakimotoTheta_S_shift_range {M : ℕ} (hM : 0 < M) (n a b : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (n : ℝ) ((M : ℝ) / 2) (ModularGroup.S • τ)
        (z / (τ : ℂ) - 2 * (a : ℂ) / ((M : ℂ) * (τ : ℂ)) + 2 * (b : ℂ) / (M : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        cexp (2 * π * Complex.I * (n : ℂ) * (b : ℂ) / (M : ℂ)) *
        cexp (π * Complex.I * (M : ℂ) * (z - 2 * (a : ℂ) / (M : ℂ)) ^ 2 / (4 * (τ : ℂ))) *
        ∑ k ∈ Finset.range M,
          cexp (-2 * π * Complex.I * ((n : ℂ) + (a : ℂ)) * (k : ℂ) / (M : ℂ)) *
            kacWakimotoTheta (k : ℝ) ((M : ℝ) / 2) τ z := by
  have : NeZero M := ⟨hM.ne'⟩
  rw [kacWakimotoTheta_S_shift n a b τ z]
  congr 1
  have hsum := zmod_sum_intCast_val_eq_sum_range (M := M)
    (fun x : ℤ ↦ cexp (-2 * π * Complex.I * ((n : ℂ) + (a : ℂ)) * (x : ℂ) / (M : ℂ)) *
      kacWakimotoTheta (x : ℝ) ((M : ℝ) / 2) τ z)
  simpa only [Int.cast_natCast] using hsum

/-- **Modular $S$-transformation of $\theta_{\nu + 1/2, M/2}^{(-)}$**: for $M > 0$,
$\nu \in \mathbb{Z}$, $\tau \in \mathbb{H}$, and $z \in \mathbb{C}$,
$\theta_{\nu + 1/2, M/2}^{(-)}(-1/\tau, z/\tau) = \frac{(-i\tau)^{1/2}}{\sqrt{M}}
e^{\pi i M z^2 / (4\tau)} \sum_{k=0}^{M-1} e^{-2\pi i (\nu + 1/2)(k + 1/2) / M}
\theta_{k + 1/2, M/2}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_add_half_S {M : ℕ} (hM : 0 < M) (ν : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta ((ν : ℝ) + 1 / 2) ((M : ℝ) / 2) (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
        ∑ k ∈ Finset.range M,
          cexp (-2 * π * Complex.I * ((ν : ℂ) + 1 / 2) * ((k : ℂ) + 1 / 2) / (M : ℂ)) *
            kacWakimotoAltTheta ((k : ℝ) + 1 / 2) ((M : ℝ) / 2) τ z := by
  have hM_ne : NeZero M := ⟨hM.ne'⟩
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm_pos : (0 : ℝ) < (M : ℝ) / 2 := half_pos hM_pos_r
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  set R : ℂ := (ν : ℂ) + 1 / 2
  set σ : ℂ := (τ : ℂ) / (M : ℂ)
  set u : ℂ := (z - 2 * R / (M : ℂ)) / 2
  set w : ℂ := u + σ / 2
  have hσ_im : 0 < σ.im := im_coe_div_nat_pos hM τ
  have hterm : ∀ (k : ℕ) (q : ℤ),
      cexp (-2 * π * Complex.I * R * ((k : ℂ) + 1 / 2) / (M : ℂ)) *
          ((-1 : ℂ) ^ q *
            cexp (2 * π * Complex.I * (((M : ℝ) / 2 : ℝ) : ℂ) *
                ((q : ℂ) + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) / (2 * (((M : ℝ) / 2 : ℝ) : ℂ))) * z +
              2 * π * Complex.I * (((M : ℝ) / 2 : ℝ) : ℂ) *
                ((q : ℂ) + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) /
                  (2 * (((M : ℝ) / 2 : ℝ) : ℂ))) ^ 2 * (τ : ℂ))) =
        cexp (π * Complex.I * σ / 4 + π * Complex.I * u) *
          jacobiTheta₂_term (q * (M : ℤ) + (k : ℤ)) w σ := fun k q ↦ by
    have hsign : (-1 : ℂ) ^ q = cexp ((q : ℂ) * (π * Complex.I)) := by
      rw [exp_intCast_mul, Complex.exp_pi_mul_I]
    rw [hsign, jacobiTheta₂_term, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← cexp_add_int_mul_two_pi_I (_ + _) (-(q * (ν + 1)))]
    congr 1; dsimp only [w, u, σ, R]; push_cast; field_simp [hM0]; ring
  have hsum_eq :
      ∑ k ∈ Finset.range M,
          cexp (-2 * π * Complex.I * R * ((k : ℂ) + 1 / 2) / (M : ℂ)) *
            kacWakimotoAltTheta ((k : ℝ) + 1 / 2) ((M : ℝ) / 2) τ z =
        cexp (π * Complex.I * σ / 4 + π * Complex.I * u) * jacobiTheta₂ w σ := by
    rw [jacobiTheta₂, Summable.tsum_int_eq_sum_fin_tsum
      ((summable_jacobiTheta₂_term_iff w σ).mpr hσ_im) M]
    have hfin := Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ ∑' q : ℤ, jacobiTheta₂_term (q * (M : ℤ) + (k : ℤ)) w σ) M
    rw [hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kacWakimotoAltTheta_def, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun q ↦ hterm k q
  have hS := coe_S_smul_eq τ
  have hkac_lhs :
      kacWakimotoAltTheta ((ν : ℝ) + 1 / 2) ((M : ℝ) / 2) (ModularGroup.S • τ) (z / (τ : ℂ)) =
        cexp (π * Complex.I * R ^ 2 * (-1 / (τ : ℂ)) / (M : ℂ) +
            π * Complex.I * R * (z / (τ : ℂ))) *
          jacobiTheta₂ (w / σ) (-1 / σ) := by
    rw [kacWakimotoAltTheta_eq_theta01 ((ν : ℝ) + 1 / 2) hm_pos (ModularGroup.S • τ) (z / (τ : ℂ)),
      theta01_eq_jacobiTheta₂, coe_scalePos, hS]
    have hR_cast : (((ν : ℝ) + 1 / 2 : ℝ) : ℂ) = R := by dsimp only [R]; push_cast; rfl
    rw [hR_cast]
    congr 1
    · congr 1; push_cast; field_simp [hM0, hτ0]
    · have hwσ : (((M : ℝ) / 2 : ℝ) : ℂ) * (z / (τ : ℂ)) + R * (-1 / (τ : ℂ)) + 1 / 2 =
          w / σ := by dsimp only [w, u, σ]; push_cast; field_simp [hM0, hτ0]; ring
      have hσ_inv : ((2 * ((M : ℝ) / 2) : ℝ) : ℂ) * (-1 / (τ : ℂ)) = -1 / σ := by
        dsimp only [σ]; push_cast; field_simp [hM0, hτ0]
      rw [hwσ, hσ_inv]
  have hexp_eq :
      cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
          cexp (π * Complex.I * σ / 4 + π * Complex.I * u) *
          cexp (-π * Complex.I * w ^ 2 / σ) =
        cexp (π * Complex.I * R ^ 2 * (-1 / (τ : ℂ)) / (M : ℂ) +
          π * Complex.I * R * (z / (τ : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [w, u, σ]; field_simp [hM0, hτ0]; ring
  have hsqrt_eq :
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        (1 / (-Complex.I * σ) ^ (1 / 2 : ℂ)) = 1 :=
    cpow_half_div_sqrt_mul_inv τ hM_pos_r
  change
    kacWakimotoAltTheta ((ν : ℝ) + 1 / 2) ((M : ℝ) / 2) (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
        ∑ k ∈ Finset.range M,
          cexp (-2 * π * Complex.I * R * ((k : ℂ) + 1 / 2) / (M : ℂ)) *
            kacWakimotoAltTheta ((k : ℝ) + 1 / 2) ((M : ℝ) / 2) τ z
  rw [hsum_eq, jacobiTheta₂_functional_equation w σ, hkac_lhs]
  calc
    cexp (π * Complex.I * R ^ 2 * (-1 / (τ : ℂ)) / (M : ℂ) +
          π * Complex.I * R * (z / (τ : ℂ))) *
        jacobiTheta₂ (w / σ) (-1 / σ)
      = 1 * (cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
          cexp (π * Complex.I * σ / 4 + π * Complex.I * u) *
          cexp (-π * Complex.I * w ^ 2 / σ)) *
          jacobiTheta₂ (w / σ) (-1 / σ) := by rw [one_mul, hexp_eq]
    _ = ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
          (1 / (-Complex.I * σ) ^ (1 / 2 : ℂ))) *
          (cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
            cexp (π * Complex.I * σ / 4 + π * Complex.I * u) *
            cexp (-π * Complex.I * w ^ 2 / σ)) *
          jacobiTheta₂ (w / σ) (-1 / σ) := by rw [hsqrt_eq]
    _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
          cexp (π * Complex.I * (M : ℂ) * z ^ 2 / (4 * (τ : ℂ))) *
          (cexp (π * Complex.I * σ / 4 + π * Complex.I * u) *
            (1 / (-Complex.I * σ) ^ (1 / 2 : ℂ) * cexp (-π * Complex.I * w ^ 2 / σ) *
              jacobiTheta₂ (w / σ) (-1 / σ))) := by ring

/-- **Modular $S$-transformation of $\theta_{1/2, 1/2}^{(-)}$**: for $\tau \in \mathbb{H}$ and
$z \in \mathbb{C}$,
$\theta_{1/2, 1/2}^{(-)}(-1/\tau, z/\tau) = -i (-i\tau)^{1/2} e^{\pi i z^2 / (4\tau)}
\theta_{1/2, 1/2}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_half_half_S (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (1 / 2) (1 / 2) (ModularGroup.S • τ) (z / (τ : ℂ)) =
      -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I * z ^ 2 / (4 * (τ : ℂ))) *
        kacWakimotoAltTheta (1 / 2) (1 / 2) τ z := by
  have h1 := kacWakimotoAltTheta_half_half (ModularGroup.S • τ) (z / 2 / (τ : ℂ))
  have h2 := kacWakimotoAltTheta_half_half τ (z / 2)
  rw [show 2 * (z / 2 / (τ : ℂ)) = z / (τ : ℂ) by ring] at h1
  rw [mul_div_cancel₀ _ two_ne_zero] at h2
  rw [h1, h2, theta11_S τ (z / 2)]
  rw [show π * Complex.I * (z / 2) ^ 2 / (τ : ℂ) = π * Complex.I * z ^ 2 / (4 * (τ : ℂ)) by ring]
  ring

/-- **Modular $T$-transformation of $\theta_{n, m}$** for positive integer level $m \in \mathbb{N}$
($m > 0$): $\theta_{n, m}(T \cdot \tau, z) = e^{\pi i n^2 / (2m)} \theta_{n, m}(\tau, z)$. -/
theorem kacWakimotoTheta_T {m : ℕ} (hm : 0 < m) (n : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (n : ℝ) (m : ℝ) (ModularGroup.T • τ) z =
      cexp (π * Complex.I * (n : ℂ) ^ 2 / (2 * (m : ℂ))) *
        kacWakimotoTheta (n : ℝ) (m : ℝ) τ z := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [kacWakimotoTheta_def, kacWakimotoTheta_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [coe_T_smul_eq, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨(m : ℤ) * k ^ 2 + k * n, by push_cast; field_simp [hm0]; ring⟩

private lemma two_mul_level_shift_sq {M : ℂ} (hM : M ≠ 0) (k R : ℂ) :
    2 * (M * (k + R / (2 * M)) ^ 2) = 2 * M * k ^ 2 + 2 * k * R + R ^ 2 / (2 * M) := by
  field_simp [hM]; ring

/-- **Modular $T$-transformation of $\theta_{\nu + 1/2, m + 1/2}^{(-)}$** for $m \in \mathbb{N}$
and $\nu \in \mathbb{Z}$:
$\theta_{\nu + 1/2, m + 1/2}^{(-)}(T \cdot \tau, z) =
e^{\pi i (\nu + 1/2)^2 / (2(m + 1/2))} \theta_{\nu + 1/2, m + 1/2}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_add_half_T (m : ℕ) (ν : ℤ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta ((ν : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) (ModularGroup.T • τ) z =
      cexp (π * Complex.I * ((ν : ℂ) + 1 / 2) ^ 2 / (2 * ((m : ℂ) + 1 / 2))) *
        kacWakimotoAltTheta ((ν : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ z := by
  have hM0 : ((m : ℂ) + 1 / 2) ≠ 0 := by
    have hre : (0 : ℝ) < ((m : ℂ) + 1 / 2).re := by
      simp only [one_div, add_re, natCast_re, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self']
      positivity
    exact fun h0 ↦ by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  rw [kacWakimotoAltTheta_def, kacWakimotoAltTheta_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  obtain ⟨u, hu⟩ : ∃ u : ℤ, k ^ 2 + k = 2 * u := by
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exact ⟨2 * j ^ 2 + j, by ring⟩
    · exact ⟨2 * j ^ 2 + 3 * j + 1, by ring⟩
  have hu_c : (k : ℂ) ^ 2 + (k : ℂ) = 2 * (u : ℂ) := by exact_mod_cast hu
  have hexp :
      cexp (2 * π * Complex.I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) *
            ((k : ℂ) + (((ν : ℝ) + 1 / 2 : ℝ) : ℂ) / (2 * (((m : ℝ) + 1 / 2 : ℝ) : ℂ))) * z +
          2 * π * Complex.I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) *
            ((k : ℂ) + (((ν : ℝ) + 1 / 2 : ℝ) : ℂ) /
              (2 * (((m : ℝ) + 1 / 2 : ℝ) : ℂ))) ^ 2 * ((ModularGroup.T • τ : ℍ) : ℂ)) =
        cexp (π * Complex.I * ((ν : ℂ) + 1 / 2) ^ 2 / (2 * ((m : ℂ) + 1 / 2))) *
          cexp (2 * π * Complex.I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) *
              ((k : ℂ) + (((ν : ℝ) + 1 / 2 : ℝ) : ℂ) / (2 * (((m : ℝ) + 1 / 2 : ℝ) : ℂ))) * z +
            2 * π * Complex.I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) *
              ((k : ℂ) + (((ν : ℝ) + 1 / 2 : ℝ) : ℂ) /
                (2 * (((m : ℝ) + 1 / 2 : ℝ) : ℂ))) ^ 2 * (τ : ℂ)) := by
    rw [coe_T_smul_eq, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(m : ℤ) * k ^ 2 + k * ν + u, ?_⟩
    push_cast
    have hsq := two_mul_level_shift_sq hM0 (k : ℂ) ((ν : ℂ) + 1 / 2)
    linear_combination π * Complex.I * (1 + (τ : ℂ)) * hsq - π * Complex.I * (τ : ℂ) * hsq +
      π * Complex.I * hu_c
  rw [hexp]; ring

/-- **Modular $T$-transformation of $\theta_{1/2, 1/2}^{(-)}$**: for $\tau \in \mathbb{H}$ and
$z \in \mathbb{C}$, $\theta_{1/2, 1/2}^{(-)}(T \cdot \tau, z) =
e^{\pi i / 4} \theta_{1/2, 1/2}^{(-)}(\tau, z)$. -/
theorem kacWakimotoAltTheta_half_half_T (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (1 / 2) (1 / 2) (ModularGroup.T • τ) z =
      cexp (π * Complex.I / 4) * kacWakimotoAltTheta (1 / 2) (1 / 2) τ z := by
  have h := kacWakimotoAltTheta_add_half_T 0 0 τ z
  simp only [Nat.cast_zero, Int.cast_zero, zero_add] at h
  have hexp : cexp (π * Complex.I * (1 / 2) ^ 2 / (2 * (1 / 2))) = cexp (π * Complex.I / 4) := by
    congr 1; ring
  rwa [hexp] at h

end PaperLib.UpperHalfPlane

end
