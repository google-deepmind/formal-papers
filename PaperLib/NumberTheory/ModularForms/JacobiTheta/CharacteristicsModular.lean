module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.Characteristics

import PaperLib.NumberTheory.ModularForms.MumfordTheta.Duplication
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Duplication, 2-Isogeny, and Modular Transformations of Jacobi Theta Characteristics

This module develops the duplication, 2-isogeny, and modular $T$ and $S$ transformation laws
for the four complex Jacobi/Mumford theta functions `ModularForm.jacobiTheta00`,
`ModularForm.jacobiTheta01`, `ModularForm.jacobiTheta10`, and `ModularForm.jacobiTheta11`,
delegating the underlying upper-half-plane proofs to
`PaperLib.NumberTheory.ModularForms.MumfordTheta`.

## Main declarations

- Duplication and 2-isogeny identities: `jacobiTheta00_mul_jacobiTheta01`,
  `jacobiTheta10_mul_jacobiTheta11`, `jacobiTheta00_two_mul_jacobiTheta10_two`,
  `jacobiTheta01_two_mul_jacobiTheta11_two`, `eta_cube_mul_jacobiTheta11_two_mul`,
  and the Wakimoto half-tau shifted variants
  `jacobiTheta00_two_add_half_mul_jacobiTheta10`,
  `jacobiTheta01_two_add_half_mul_jacobiTheta11`,
  `jacobiTheta00_two_sub_half_mul_jacobiTheta10`,
  `jacobiTheta01_two_sub_half_mul_jacobiTheta11`.
- Modular $T$ and $S$ transformations: `jacobiTheta00_add_one`, `jacobiTheta01_add_one`,
  `jacobiTheta10_add_one`, `jacobiTheta11_add_one`, `jacobiTheta00_neg_one_div`,
  `jacobiTheta01_neg_one_div`, `jacobiTheta10_neg_one_div`, `jacobiTheta11_neg_one_div`,
  squared branch-free $S$-laws (`*_sq_neg_one_div`), and
  `eta_cube_mul_jacobiTheta11_neg_one_div`.

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex
open scoped Real ModularForm UpperHalfPlane

namespace ModularForm

private lemma im_two_mul_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (2 * τ).im := by
  simpa using mul_pos two_pos hτ

private lemma mk_two_mul_eq_scalePos {τ : ℂ} (hτ : 0 < τ.im) :
    (⟨2 * τ, im_two_mul_pos hτ⟩ : ℍ) = PaperLib.UpperHalfPlane.scalePos 2 two_pos ⟨τ, hτ⟩ := by
  ext; simp

private lemma mk_add_one_eq_T_smul {τ : ℂ} (hτ : 0 < τ.im) (h1 : 0 < (τ + 1).im) :
    (⟨τ + 1, h1⟩ : ℍ) = ModularGroup.T • (⟨τ, hτ⟩ : ℍ) := by
  rw [UpperHalfPlane.modular_T_smul]; ext; simp [add_comm]

private lemma im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩

private lemma mk_neg_one_div_eq_S_smul {τ : ℂ} (hτ : 0 < τ.im) :
    (⟨-1 / τ, im_neg_one_div_pos hτ⟩ : ℍ) = ModularGroup.S • (⟨τ, hτ⟩ : ℍ) := by
  rw [UpperHalfPlane.modular_S_smul]; ext; simp [neg_div, one_div]

/-! ### 1. Duplication and 2-Isogeny Identities -/

/-- 2-isogeny product identity:
$\vartheta_{00}(\tau, z)\,\vartheta_{01}(\tau, z) =
\frac{\eta(\tau)^2}{\eta(2\tau)} \vartheta_{01}(2\tau, 2z)$. -/
theorem jacobiTheta00_mul_jacobiTheta01 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 τ z * jacobiTheta01 τ z =
      (η τ ^ 2 / η (2 * τ)) * jacobiTheta01 (2 * τ) (2 * z) := by
  rw [jacobiTheta00_eq_theta00 hτ, jacobiTheta01_eq_theta01 hτ,
    jacobiTheta01_eq_theta01 (im_two_mul_pos hτ), mk_two_mul_eq_scalePos hτ]
  exact PaperLib.UpperHalfPlane.theta00_mul_theta01_eq_eta ⟨τ, hτ⟩ z

/-- 2-isogeny product identity:
$\vartheta_{10}(\tau, z)\,\vartheta_{11}(\tau, z) =
\frac{\eta(\tau)^2}{\eta(2\tau)} \vartheta_{11}(2\tau, 2z)$. -/
theorem jacobiTheta10_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 τ z * jacobiTheta11 τ z =
      (η τ ^ 2 / η (2 * τ)) * jacobiTheta11 (2 * τ) (2 * z) := by
  rw [jacobiTheta10_eq_theta10 hτ, jacobiTheta11_eq_theta11 hτ,
    jacobiTheta11_eq_theta11 (im_two_mul_pos hτ), mk_two_mul_eq_scalePos hτ]
  exact PaperLib.UpperHalfPlane.theta10_mul_theta11_eq_eta ⟨τ, hτ⟩ z

/-- Dual 2-isogeny product identity:
$\vartheta_{00}(2\tau, z)\,\vartheta_{10}(2\tau, z) =
\frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta00_two_mul_jacobiTheta10_two {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (2 * τ) z * jacobiTheta10 (2 * τ) z =
      (η (2 * τ) ^ 2 / η τ) * jacobiTheta10 τ z := by
  rw [jacobiTheta00_eq_theta00 (im_two_mul_pos hτ), jacobiTheta10_eq_theta10 (im_two_mul_pos hτ),
    jacobiTheta10_eq_theta10 hτ, mk_two_mul_eq_scalePos hτ]
  exact PaperLib.UpperHalfPlane.theta00_two_mul_theta10_two ⟨τ, hτ⟩ z

/-- Dual 2-isogeny product identity:
$\vartheta_{01}(2\tau, z)\,\vartheta_{11}(2\tau, z) =
\frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta01_two_mul_jacobiTheta11_two {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (2 * τ) z * jacobiTheta11 (2 * τ) z =
      (η (2 * τ) ^ 2 / η τ) * jacobiTheta11 τ z := by
  rw [jacobiTheta01_eq_theta01 (im_two_mul_pos hτ), jacobiTheta11_eq_theta11 (im_two_mul_pos hτ),
    jacobiTheta11_eq_theta11 hτ, mk_two_mul_eq_scalePos hτ]
  exact PaperLib.UpperHalfPlane.theta01_two_mul_theta11_two ⟨τ, hτ⟩ z

/-- Quartic duplication identity:
$\eta(\tau)^3\,\vartheta_{11}(\tau, 2z) =
\vartheta_{00}(\tau, z)\,\vartheta_{01}(\tau, z)\,\vartheta_{10}(\tau, z)\,\vartheta_{11}(\tau, z)$.
-/
theorem eta_cube_mul_jacobiTheta11_two_mul {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    η τ ^ 3 * jacobiTheta11 τ (2 * z) =
      jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z := by
  rw [jacobiTheta00_eq_theta00 hτ, jacobiTheta01_eq_theta01 hτ, jacobiTheta10_eq_theta10 hτ,
    jacobiTheta11_eq_theta11 hτ, jacobiTheta11_eq_theta11 hτ]
  exact PaperLib.UpperHalfPlane.theta11_two_mul_mul_eta_cube ⟨τ, hτ⟩ z

/-- Wakimoto half-tau shifted 2-isogeny identity:
$\vartheta_{00}(2\tau, z + \tau/2)\,\vartheta_{10}(2\tau, z + \tau/2) =
e^{-\pi i \tau / 4 - \pi i z} \frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_two_add_half_mul_jacobiTheta10 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (2 * τ) (z + τ / 2) * jacobiTheta10 (2 * τ) (z + τ / 2) =
      cexp (-π * I * τ / 4 - π * I * z) * (η (2 * τ) ^ 2 / η τ) * jacobiTheta00 τ z := by
  rw [jacobiTheta00_two_mul_jacobiTheta10_two hτ (z + τ / 2), jacobiTheta10_add_half_tau]; ring

/-- Wakimoto half-tau shifted 2-isogeny identity:
$\vartheta_{01}(2\tau, z + \tau/2)\,\vartheta_{11}(2\tau, z + \tau/2) =
-i e^{-\pi i \tau / 4 - \pi i z} \frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_two_add_half_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (2 * τ) (z + τ / 2) * jacobiTheta11 (2 * τ) (z + τ / 2) =
      -I * cexp (-π * I * τ / 4 - π * I * z) * (η (2 * τ) ^ 2 / η τ) * jacobiTheta01 τ z := by
  rw [jacobiTheta01_two_mul_jacobiTheta11_two hτ (z + τ / 2), jacobiTheta11_add_half_tau]; ring

/-- Wakimoto negative half-tau shifted 2-isogeny identity:
$\vartheta_{00}(2\tau, z - \tau/2)\,\vartheta_{10}(2\tau, z - \tau/2) =
e^{-\pi i \tau / 4 + \pi i z} \frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_two_sub_half_mul_jacobiTheta10 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (2 * τ) (z - τ / 2) * jacobiTheta10 (2 * τ) (z - τ / 2) =
      cexp (-π * I * τ / 4 + π * I * z) * (η (2 * τ) ^ 2 / η τ) * jacobiTheta00 τ z := by
  rw [jacobiTheta00_two_mul_jacobiTheta10_two hτ (z - τ / 2), jacobiTheta10_sub_half_tau]; ring

/-- Wakimoto negative half-tau shifted 2-isogeny identity:
$\vartheta_{01}(2\tau, z - \tau/2)\,\vartheta_{11}(2\tau, z - \tau/2) =
i e^{-\pi i \tau / 4 + \pi i z} \frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_two_sub_half_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (2 * τ) (z - τ / 2) * jacobiTheta11 (2 * τ) (z - τ / 2) =
      I * cexp (-π * I * τ / 4 + π * I * z) * (η (2 * τ) ^ 2 / η τ) * jacobiTheta01 τ z := by
  rw [jacobiTheta01_two_mul_jacobiTheta11_two hτ (z - τ / 2), jacobiTheta11_sub_half_tau]; ring

/-! ### 2. Modular `T` and `S` Transformations -/

/-- Modular $T$-transformation: $\vartheta_{00}(\tau + 1, z) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta00_add_one (τ z : ℂ) : jacobiTheta00 (τ + 1) z = jacobiTheta01 τ z := by
  by_cases hτ : 0 < τ.im
  · have h1 : 0 < (τ + 1).im := by simpa using hτ
    rw [jacobiTheta00_eq_theta00 h1, jacobiTheta01_eq_theta01 hτ, mk_add_one_eq_T_smul hτ h1]
    exact PaperLib.UpperHalfPlane.theta00_T ⟨τ, hτ⟩ z
  · have h1 : (τ + 1).im ≤ 0 := by simpa using not_lt.mp hτ
    rw [jacobiTheta00_def, jacobiTheta01_def, jacobiTheta₂_undef _ h1,
      jacobiTheta₂_undef _ (not_lt.mp hτ)]

/-- Modular $T$-transformation: $\vartheta_{01}(\tau + 1, z) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta01_add_one (τ z : ℂ) : jacobiTheta01 (τ + 1) z = jacobiTheta00 τ z := by
  by_cases hτ : 0 < τ.im
  · have h1 : 0 < (τ + 1).im := by simpa using hτ
    rw [jacobiTheta01_eq_theta01 h1, jacobiTheta00_eq_theta00 hτ, mk_add_one_eq_T_smul hτ h1]
    exact PaperLib.UpperHalfPlane.theta01_T ⟨τ, hτ⟩ z
  · have h1 : (τ + 1).im ≤ 0 := by simpa using not_lt.mp hτ
    rw [jacobiTheta01_def, jacobiTheta00_def, jacobiTheta₂_undef _ h1,
      jacobiTheta₂_undef _ (not_lt.mp hτ)]

/-- Modular $T$-transformation:
$\vartheta_{10}(\tau + 1, z) = e^{\pi i / 4} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_add_one (τ z : ℂ) :
    jacobiTheta10 (τ + 1) z = cexp (π * I / 4) * jacobiTheta10 τ z := by
  by_cases hτ : 0 < τ.im
  · have h1 : 0 < (τ + 1).im := by simpa using hτ
    rw [jacobiTheta10_eq_theta10 h1, jacobiTheta10_eq_theta10 hτ, mk_add_one_eq_T_smul hτ h1]
    exact PaperLib.UpperHalfPlane.theta10_T ⟨τ, hτ⟩ z
  · have h1 : (τ + 1).im ≤ 0 := by simpa using not_lt.mp hτ
    rw [jacobiTheta10_def, jacobiTheta10_def, jacobiTheta₂_undef _ h1,
      jacobiTheta₂_undef _ (not_lt.mp hτ), mul_zero, mul_zero, mul_zero]

/-- Modular $T$-transformation:
$\vartheta_{11}(\tau + 1, z) = e^{\pi i / 4} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_add_one (τ z : ℂ) :
    jacobiTheta11 (τ + 1) z = cexp (π * I / 4) * jacobiTheta11 τ z := by
  by_cases hτ : 0 < τ.im
  · have h1 : 0 < (τ + 1).im := by simpa using hτ
    rw [jacobiTheta11_eq_theta11 h1, jacobiTheta11_eq_theta11 hτ, mk_add_one_eq_T_smul hτ h1]
    exact PaperLib.UpperHalfPlane.theta11_T ⟨τ, hτ⟩ z
  · have h1 : (τ + 1).im ≤ 0 := by simpa using not_lt.mp hτ
    rw [jacobiTheta11_def, jacobiTheta11_def, jacobiTheta₂_undef _ h1,
      jacobiTheta₂_undef _ (not_lt.mp hτ), mul_zero, mul_zero, mul_zero]

/-- Modular $S$-transformation:
$\vartheta_{00}(-1/\tau, z/\tau) = (-i\tau)^{1/2} e^{\pi i z^2 / \tau} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta00 τ z := by
  rw [jacobiTheta00_eq_theta00 (im_neg_one_div_pos hτ), jacobiTheta00_eq_theta00 hτ,
    mk_neg_one_div_eq_S_smul hτ]
  exact PaperLib.UpperHalfPlane.theta00_S ⟨τ, hτ⟩ z

/-- Modular $S$-transformation:
$\vartheta_{01}(-1/\tau, z/\tau) = (-i\tau)^{1/2} e^{\pi i z^2 / \tau} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta01_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta10 τ z := by
  rw [jacobiTheta01_eq_theta01 (im_neg_one_div_pos hτ), jacobiTheta10_eq_theta10 hτ,
    mk_neg_one_div_eq_S_smul hτ]
  exact PaperLib.UpperHalfPlane.theta01_S ⟨τ, hτ⟩ z

/-- Modular $S$-transformation:
$\vartheta_{10}(-1/\tau, z/\tau) = (-i\tau)^{1/2} e^{\pi i z^2 / \tau} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta10_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta01 τ z := by
  rw [jacobiTheta10_eq_theta10 (im_neg_one_div_pos hτ), jacobiTheta01_eq_theta01 hτ,
    mk_neg_one_div_eq_S_smul hτ]
  exact PaperLib.UpperHalfPlane.theta10_S ⟨τ, hτ⟩ z

/-- Modular $S$-transformation:
$\vartheta_{11}(-1/\tau, z/\tau) =
-i (-i\tau)^{1/2} e^{\pi i z^2 / \tau} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 (-1 / τ) (z / τ) =
      -I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta11 τ z := by
  rw [jacobiTheta11_eq_theta11 (im_neg_one_div_pos hτ), jacobiTheta11_eq_theta11 hτ,
    mk_neg_one_div_eq_S_smul hτ]
  exact PaperLib.UpperHalfPlane.theta11_S ⟨τ, hτ⟩ z

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [one_div]; exact Complex.cpow_ofNat_inv_pow w 2

private lemma sq_neg_one_div_factor (τ z a : ℂ) :
    ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * a) ^ 2 =
      -I * τ * cexp (2 * π * I * z ^ 2 / τ) * a ^ 2 := by
  rw [mul_pow, mul_pow, cpow_half_sq, ← exp_natCast_mul]
  congr 2; congr 1; push_cast; ring

/-- Squared branch-free modular $S$-transformation for $\vartheta_{00}$. -/
theorem jacobiTheta00_sq_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (-1 / τ) (z / τ) ^ 2 =
      -I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta00 τ z ^ 2 := by
  rw [jacobiTheta00_neg_one_div hτ, sq_neg_one_div_factor]

/-- Squared branch-free modular $S$-transformation for $\vartheta_{01}$. -/
theorem jacobiTheta01_sq_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (-1 / τ) (z / τ) ^ 2 =
      -I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta10 τ z ^ 2 := by
  rw [jacobiTheta01_neg_one_div hτ, sq_neg_one_div_factor]

/-- Squared branch-free modular $S$-transformation for $\vartheta_{10}$. -/
theorem jacobiTheta10_sq_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 (-1 / τ) (z / τ) ^ 2 =
      -I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta01 τ z ^ 2 := by
  rw [jacobiTheta10_neg_one_div hτ, sq_neg_one_div_factor]

/-- Squared branch-free modular $S$-transformation for $\vartheta_{11}$. -/
theorem jacobiTheta11_sq_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 (-1 / τ) (z / τ) ^ 2 =
      I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta11 τ z ^ 2 := by
  rw [jacobiTheta11_neg_one_div hτ]
  calc
    (-I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta11 τ z) ^ 2
      = (-I) ^ 2 *
          ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta11 τ z) ^ 2 := by
        ring
    _ = (-I) ^ 2 * (-I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta11 τ z ^ 2) := by
        rw [sq_neg_one_div_factor]
    _ = _ := by rw [neg_sq, I_sq]; ring

/-- Branch-free weight-$2$ modular $S$-transformation of $\eta(\tau)^3\,\vartheta_{11}(\tau, z)$
(note $-i (-i\tau)^2 = i \tau^2$). -/
theorem eta_cube_mul_jacobiTheta11_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    η (-1 / τ) ^ 3 * jacobiTheta11 (-1 / τ) (z / τ) =
      I * τ ^ 2 * cexp (π * I * z ^ 2 / τ) * (η τ ^ 3 * jacobiTheta11 τ z) := by
  rw [jacobiTheta11_eq_exp_mul_eta_mul_qTheta (im_neg_one_div_pos hτ),
    jacobiTheta11_eq_exp_mul_eta_mul_qTheta hτ, TauCeti.qTheta_exp_neg_one_div hτ z]
  have heta4 : η (-1 / τ) ^ 4 = (-I * τ) ^ 2 * η τ ^ 4 := by
    calc
      η (-1 / τ) ^ 4 = (η (-1 / τ) ^ 2) ^ 2 := by ring
      _ = (-I * τ * η τ ^ 2) ^ 2 := by rw [TauCeti.ModularForm.eta_neg_one_div_sq hτ]
      _ = (-I * τ) ^ 2 * η τ ^ 4 := by ring
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hexp :
      cexp (π * I * (-1 / τ) / 6 - π * I * (z / τ)) *
          cexp (π * I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z)) =
        cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 6 - π * I * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
  have hI : (-I) * (-I) * (-I * τ) ^ 2 = (I * τ ^ 2) * (-I) := by
    calc
      (-I) * (-I) * (-I * τ) ^ 2 = (I ^ 2) ^ 2 * τ ^ 2 := by ring
      _ = τ ^ 2 := by rw [I_sq]; ring
      _ = -(I ^ 2) * τ ^ 2 := by rw [I_sq]; ring
      _ = (I * τ ^ 2) * (-I) := by ring
  calc
    _ = ((-I) * (-I) * η (-1 / τ) ^ 4) *
          (cexp (π * I * (-1 / τ) / 6 - π * I * (z / τ)) *
            cexp (π * I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z))) *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by ring
    _ = ((-I) * (-I) * (-I * τ) ^ 2) *
          (cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 6 - π * I * z)) * η τ ^ 4 *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
        rw [heta4, hexp]; ring
    _ = _ := by rw [hI]; ring

end ModularForm

end
