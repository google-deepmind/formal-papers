module

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import PaperLib.NumberTheory.ModularForms.MockModular

import PaperLib.Analysis.Asymptotics.IntegrableEulerMaclaurin
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Series
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Jacobi's Derivative Identity, Quasi-Period Evaluation, and Hecke's Trick for $G_2^\star$

This module develops three interconnected analytic pillars linking elliptic theta functions,
Weierstrass quasi-periods and $\sigma$-functions, Dedekind's $\eta$-function, and the
non-holomorphic weight-$2$ Eisenstein series:

1. **Odd Jacobi theta triple product and Jacobi's derivative identity**: expresses
   `UpperHalfPlane.jacobiOddTheta` and the shifted `jacobiTheta₂` quotient via
   `TauCeti.qTheta` and `ModularForm.eta`, and proves Jacobi's cube derivative formula
   $\vartheta'(\tau, 0) = -2\pi\,\eta(\tau)^3$.
2. **Quasi-period identification $\eta_2(\tau) = G_2(\tau)$ and the $\sigma$--$\vartheta$
   product formula**: identifies the Weierstrass quasi-period of $1 \in \mathbb{Z}\tau + \mathbb{Z}$
   with `EisensteinSeries.G2` (and `PeriodPair.eisensteinS` with
   $G_2(\tau) - \pi / \mathrm{Im}\,\tau$), and deduces the explicit Dedekind-$\eta$ and
   infinite-product formulas for `PeriodPair.weierstrassSigma`.
3. **Hecke's trick for $G_2^\star$ and coprime-ray factorization**: proves via first-order
   Euler--Maclaurin summation that the radially damped lattice series
   $\sum_{(m, n) \neq (0, 0)} (m\tau + n)^{-2} |m\tau + n|^{-s}$ converges as $s \to 0^+$ to
   $G_2(\tau) - \pi / \mathrm{Im}\,\tau = \frac{\pi^2}{3} E_2^\star(\tau)$, factors it across
   coprime rays `EisensteinSeries.gammaSet 1 1 0`, and evaluates the Gaussian lattice benchmark
   $\tau = i$ ($G_2(i) = \pi$, $E_2(i) = 3/\pi \neq 0$, $E_2^\star(i) = 0$).

## Main declarations

- `UpperHalfPlane.jacobiOddTheta_eq_qTheta`,
  `UpperHalfPlane.jacobiOddTheta_eq_eta_pow_three_mul`,
  `UpperHalfPlane.jacobiTheta₂_shift_div_eta_pow_three`,
  `UpperHalfPlane.hasDerivAt_jacobiOddTheta_zero`,
  `UpperHalfPlane.deriv_jacobiOddTheta_zero`: infinite-product representations of
  $\vartheta(\tau, z)$ and Jacobi's derivative formula $\vartheta'(\tau, 0) = -2\pi\,\eta(\tau)^3$.
- `UpperHalfPlane.quasiPeriod_one_eq_G2`,
  `UpperHalfPlane.quasiPeriod_one_eq_pi_sq_div_three_mul_E2`,
  `UpperHalfPlane.quasiPeriod_coe_eq_G2_mul_sub`, `UpperHalfPlane.eisensteinS_periodPair`,
  `UpperHalfPlane.weierstrassSigma_periodPair_eq`,
  `UpperHalfPlane.weierstrassSigma_periodPair_eq_jacobiTheta₂`,
  `UpperHalfPlane.weierstrassSigma_periodPair_eq_tprod`: quasi-period evaluations and explicit
  theta/product formulas for $\sigma_{\Lambda_\tau}(z)$.
- `EisensteinSeries.G2_sub_pi_div_im_eq_mul_E2Star`, `EisensteinSeries.summable_norm_hecke_G2`,
  `EisensteinSeries.summable_hecke_G2`, `EisensteinSeries.summable_hecke_G2_gammaSet`,
  `EisensteinSeries.tsum_hecke_G2_eq_riemannZeta_mul_gammaSet`,
  `EisensteinSeries.tendsto_tsum_hecke_G2`, `EisensteinSeries.tendsto_tsum_hecke_G2_gammaSet`,
  `EisensteinSeries.tendsto_tsum_nat_gammaSet_hecke_G2`: Hecke's $s \to 0^+$ regularization of
  $G_2^\star$ and its coprime-ray $\zeta(2 + s)$ and $\zeta(2)$ factorizations.
- `EisensteinSeries.G2_I`, `EisensteinSeries.E2_I`, `EisensteinSeries.E2_I_ne_zero`,
  `ModularForm.E2Star_I`, `UpperHalfPlane.quasiPeriod_I_one_and_coe`,
  `EisensteinSeries.tendsto_tsum_hecke_G2_I`: exact evaluations on the Gaussian lattice
  $\mathbb{Z}i + \mathbb{Z}$.

## References

* Tewodros Amdeberhan, Michael Griffin, Ken Ono, *Some topological genera and Jacobi forms*,
  arXiv:2502.02432 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory PeriodPair Set Topology
open scoped MatrixGroups ModularForm Real UpperHalfPlane

/-! ### Part 1: Jacobi Triple Product for `jacobiOddTheta` and Jacobi's Derivative Identity -/

namespace UpperHalfPlane

private lemma qTheta_eq_qPochhammerInf_mul {q w : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qTheta q w = TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (q / w) q := by
  rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq w, QSeries.qPochhammerInf_eq_tprod w hq,
    QSeries.qPochhammerInf_eq_tprod (q / w) hq]
  have hm : Multipliable fun n : ℕ ↦ 1 - w * q ^ (n + 1) := by
    refine (TauCeti.multipliable_one_sub_pow_mul hq w).congr fun n ↦ ?_
    rw [mul_comm]
  have h1 : (∏' n : ℕ, (1 - w * q ^ n)) = (1 - w) * ∏' n : ℕ, (1 - q ^ (n + 1) * w) := by
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - w * q ^ n) hm, pow_zero, mul_one]
    exact congrArg ((1 - w) * ·) (tprod_congr fun n ↦ by ring)
  have h2 : (∏' n : ℕ, (1 - q / w * q ^ n)) = ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) :=
    tprod_congr fun n ↦ by rw [div_eq_mul_inv, pow_succ']; ring
  rw [h1, h2, mul_assoc]

private lemma hasProd_div_aux {f g : ℕ → ℂ} {A B : ℂ} (hf : HasProd f A) (hg : HasProd g B)
    (hB : B ≠ 0) : HasProd (fun n : ℕ ↦ f n / g n) (A / B) := by
  have hf' : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, f n) atTop (𝓝 A) := hf
  have hg' : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, g n) atTop (𝓝 B) := hg
  exact (hf'.div hg' hB).congr fun _ ↦ (Finset.prod_div_distrib f g).symm

private lemma tprod_div_of_multipliable {f g : ℕ → ℂ} (hf : Multipliable f)
    (hg : Multipliable g) (hg0 : ∏' n : ℕ, g n ≠ 0) :
    (∏' n : ℕ, f n / g n) = (∏' n : ℕ, f n) / (∏' n : ℕ, g n) :=
  (hasProd_div_aux hf.hasProd hg.hasProd hg0).tprod_eq

private lemma cexp_pi_div_two_mul_I : cexp (π * Complex.I / 2) = Complex.I := by
  rw [show π * Complex.I / 2 = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma eta_pow_three_eq (τ : ℍ) :
    ModularForm.eta τ ^ 3 = cexp (π * Complex.I * (τ : ℂ) / 4) *
      (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) ^ 3 := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod (τ : ℂ), mul_pow]
  have hexp : cexp (2 * π * Complex.I * (τ : ℂ) / 24) ^ 3 = cexp (π * Complex.I * (τ : ℂ) / 4) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [hexp]

/-- **Jacobi triple product representation of `UpperHalfPlane.jacobiOddTheta`** in terms of the
Euler product and `TauCeti.qTheta`: for $q = e^{2\pi i \tau}$ and $u = e^{2\pi i z}$,
$\vartheta(\tau, z) = -i\,e^{\pi i \tau / 4 - \pi i z}\,\prod_{n=1}^{\infty}(1 - q^n)\,\theta_q(u)$.
-/
theorem jacobiOddTheta_eq_qTheta (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta z =
      -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
        (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) *
        TauCeti.qTheta (cexp (2 * π * Complex.I * (τ : ℂ))) (cexp (2 * π * Complex.I * z)) := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  set u : ℂ := cexp (2 * π * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hu_inv : u⁻¹ ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  have hsum := (Equiv.neg ℤ).hasSum_iff.mpr (τ.hasSum_jacobiOddTheta z)
  have hjtp := (QCalculus.hasSum_jacobi_triple_product hq hu_inv).mul_left
    (Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z))
  have hterm : ∀ m : ℤ,
      ((fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))) ∘ ⇑(Equiv.neg ℤ)) m =
        Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) *
          ((-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * (u⁻¹) ^ m) := fun m ↦ by
    change cexp (π * Complex.I * (((-m : ℤ) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * (((-m : ℤ) : ℂ) + 1 / 2) * (z + 1 / 2)) = _
    have hevenC : (2 : ℂ) * ((m * (m - 1) / 2 : ℤ) : ℂ) = (m : ℂ) * ((m : ℂ) - 1) := by
      exact_mod_cast Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))
    have hI : cexp (π * Complex.I / 2 + (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z)) =
        Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) := by
      rw [Complex.exp_add, cexp_pi_div_two_mul_I]
    have hsign : (-1 : ℂ) ^ m = cexp ((m : ℂ) * (-(π * Complex.I))) := by
      rw [exp_intCast_mul, Complex.exp_neg_pi_mul_I]
    have hqm : q ^ (m * (m - 1) / 2) =
        cexp (((m * (m - 1) / 2 : ℤ) : ℂ) * (2 * π * Complex.I * (τ : ℂ))) := by
      rw [exp_intCast_mul]
    have hum : (u⁻¹) ^ m = cexp ((m : ℂ) * (-2 * π * Complex.I * z)) := by
      rw [exp_intCast_mul, show u⁻¹ = cexp (-2 * π * Complex.I * z) by
        dsimp [u]; rw [← Complex.exp_neg]; congr 1; ring]
    rw [← hI, hsign, hqm, hum]
    simp only [← mul_assoc, ← Complex.exp_add, Int.cast_neg]
    congr 1; linear_combination -π * Complex.I * (τ : ℂ) * hevenC
  rw [hsum.unique (hjtp.congr_fun hterm), mul_assoc (TauCeti.qPochhammerInf q q),
    ← qTheta_eq_qPochhammerInf_mul hq, QSeries.qPochhammerInf_self_eq_tprod hq]
  have hsymm : cexp (π * Complex.I * z) * TauCeti.qTheta q u⁻¹ =
      -cexp (-π * Complex.I * z) * TauCeti.qTheta q u := by
    rw [TauCeti.qTheta_def, TauCeti.qTheta_def, inv_inv,
      tprod_congr fun n ↦ mul_comm (1 - q ^ (n + 1) * u⁻¹) (1 - q ^ (n + 1) * u),
      ← mul_assoc, ← mul_assoc]
    congr 1
    have h1 : cexp (π * Complex.I * z) * u⁻¹ = cexp (-π * Complex.I * z) := by
      rw [show u⁻¹ = cexp (-2 * π * Complex.I * z) by
        dsimp [u]; rw [← Complex.exp_neg]; congr 1; ring, ← Complex.exp_add]; congr 1; ring
    have h2 : cexp (-π * Complex.I * z) * u = cexp (π * Complex.I * z) := by
      dsimp [u]; rw [← Complex.exp_add]; congr 1; ring
    linear_combination -h1 - h2
  have hs1 : cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) =
      cexp (π * Complex.I * (τ : ℂ) / 4) * cexp (π * Complex.I * z) := Complex.exp_add _ _
  have hs2 : cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) =
      cexp (π * Complex.I * (τ : ℂ) / 4) * cexp (-π * Complex.I * z) := by
    rw [sub_eq_add_neg, Complex.exp_add]; congr 2; ring
  calc Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) *
        ((∏' n : ℕ, (1 - q ^ (n + 1))) * TauCeti.qTheta q u⁻¹)
      = Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
          (cexp (π * Complex.I * z) * TauCeti.qTheta q u⁻¹) := by rw [hs1]; ring
    _ = -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
          (∏' n : ℕ, (1 - q ^ (n + 1))) * TauCeti.qTheta q u := by rw [hsymm, hs2]; ring

/-- **Product formula for `UpperHalfPlane.jacobiOddTheta` in terms of $\eta(\tau)^3$**:
for $q = e^{2\pi i \tau}$,
$\vartheta(\tau, z) = i\,\eta(\tau)^3 (e^{\pi i z} - e^{-\pi i z})
\prod_{n=1}^{\infty} \frac{(1 - e^{2\pi i z} q^n)(1 - e^{-2\pi i z} q^n)}{(1 - q^n)^2}$. -/
theorem jacobiOddTheta_eq_eta_pow_three_mul (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta z =
      Complex.I * ModularForm.eta τ ^ 3 * (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
        ∏' n : ℕ,
          ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
            (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
              (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2) := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  set u : ℂ := cexp (2 * π * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hP_ne : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq
  have hu_inv : cexp (-2 * π * Complex.I * z) = u⁻¹ := by
    dsimp [u]; rw [← Complex.exp_neg]; congr 1; ring
  have hm_num : Multipliable fun n : ℕ ↦
      (1 - u * q ^ (n + 1)) * (1 - cexp (-2 * π * Complex.I * z) * q ^ (n + 1)) := by
    rw [hu_inv]; exact (TauCeti.multipliable_qTheta hq u).congr fun n ↦ by ring
  have hm_den : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ 2 := by
    simpa only [sq] using
      (ModularForm.multipliable_one_sub_pow hq).mul (ModularForm.multipliable_one_sub_pow hq)
  have hden_eq : (∏' n : ℕ, (1 - q ^ (n + 1)) ^ 2) = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 :=
    (ModularForm.multipliable_one_sub_pow hq).tprod_pow 2
  rw [jacobiOddTheta_eq_qTheta, eta_pow_three_eq τ,
    tprod_div_of_multipliable hm_num hm_den (hden_eq ▸ pow_ne_zero 2 hP_ne),
    hden_eq, TauCeti.qTheta_def]
  change -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
      (∏' n : ℕ, (1 - q ^ (n + 1))) *
      ((1 - u) * ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹)) =
    Complex.I * (cexp (π * Complex.I * (τ : ℂ) / 4) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3) *
      (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
      ((∏' n : ℕ, (1 - u * q ^ (n + 1)) * (1 - cexp (-2 * π * Complex.I * z) * q ^ (n + 1))) /
        (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2)
  rw [show (∏' n : ℕ, (1 - u * q ^ (n + 1)) * (1 - cexp (-2 * π * Complex.I * z) * q ^ (n + 1))) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹) by
    rw [hu_inv]; exact tprod_congr fun n ↦ by ring]
  set P : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
  set Q : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹)
  set Eτ : ℂ := cexp (π * Complex.I * (τ : ℂ) / 4)
  set Ez : ℂ := cexp (π * Complex.I * z)
  set Emz : ℂ := cexp (-π * Complex.I * z)
  have hexp1 : cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) = Eτ * Emz := by
    dsimp [Eτ, Emz]; rw [sub_eq_add_neg, Complex.exp_add]; congr 2; ring
  have hexp2 : Emz * u = Ez := by dsimp [Emz, Ez, u]; rw [← Complex.exp_add]; congr 1; ring
  have hP2 : P ^ 3 * (Q / P ^ 2) = P * Q := by field_simp [hP_ne]
  rw [hexp1]
  calc -Complex.I * (Eτ * Emz) * P * ((1 - u) * Q)
      = Complex.I * Eτ * (P * Q) * (Emz * u - Emz) := by ring
    _ = Complex.I * (Eτ * P ^ 3) * (Ez - Emz) * (Q / P ^ 2) := by rw [← hP2, hexp2]; ring

/-- **Shifted `jacobiTheta₂` product identity**: for $q = e^{2\pi i \tau}$ and $u = e^{2\pi i z}$,
$\frac{e^{\pi i z} e^{\pi i \tau / 4} \theta(z + (1 + \tau)/2, \tau)}{\eta(\tau)^3} =
(e^{\pi i z} - e^{-\pi i z}) \prod_{n=1}^{\infty}
\frac{(1 - u q^n)(1 - u^{-1} q^n)}{(1 - q^n)^2}$. -/
theorem jacobiTheta₂_shift_div_eta_pow_three (τ : ℍ) (z : ℂ) :
    cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
        jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ / ModularForm.eta τ ^ 3 =
      (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
        ∏' n : ℕ,
          ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
            (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
              (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2) := by
  have heta : ModularForm.eta (τ : ℂ) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (ModularForm.eta_ne_zero τ.coe_im_pos)
  have hrel : -Complex.I * τ.jacobiOddTheta z =
      cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
        jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ := by
    rw [jacobiOddTheta_def]
    have hexp : Complex.I * (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4)) =
        cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
      calc Complex.I * (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4))
          = cexp (π * Complex.I / 2) *
              (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4)) := by
              rw [cexp_pi_div_two_mul_I]
        _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [← hexp]
    linear_combination
      -(cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
        jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ) * Complex.I_sq
  rw [← hrel, jacobiOddTheta_eq_eta_pow_three_mul]
  set R : ℂ := (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
    ∏' n : ℕ,
      ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
        (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
          (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2)
  set E3 : ℂ := ModularForm.eta (τ : ℂ) ^ 3
  rw [show Complex.I * E3 * (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) * _ =
    Complex.I * E3 * R by rw [mul_assoc]]
  rw [show -Complex.I * (Complex.I * E3 * R) = E3 * R by linear_combination -E3 * R * Complex.I_sq,
    mul_div_cancel_left₀ R heta]

/-- **Jacobi's derivative formula (`HasDerivAt` form)**: for every $\tau \in \mathbb{H}$,
$z \mapsto \vartheta(\tau, z)$ has derivative $-2\pi\,\eta(\tau)^3$ at $z = 0$. -/
theorem hasDerivAt_jacobiOddTheta_zero (τ : ℍ) :
    HasDerivAt τ.jacobiOddTheta (-2 * π * ModularForm.eta τ ^ 3) 0 := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  let A : ℂ → ℂ := fun z ↦
    -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
      ∏' n : ℕ, (1 - q ^ (n + 1))
  let B : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (cexp (2 * π * Complex.I * z))
  have hA : DifferentiableAt ℂ A 0 :=
    ((((differentiableAt_const _).sub ((differentiableAt_id).const_mul _)).cexp).const_mul _).mul
      (differentiableAt_const _)
  have hB : HasDerivAt B (-(2 * π * Complex.I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) 0 :=
    TauCeti.hasDerivAt_qTheta_exp_zero hq
  have hprod := (hA.hasDerivAt.fun_mul hB).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ jacobiOddTheta_eq_qTheta τ z)
  refine hprod.congr_deriv ?_
  have hB0 : B 0 = 0 := by simp [B]
  rw [hB0, mul_zero, zero_add, eta_pow_three_eq τ]
  dsimp [A, q]; simp only [mul_zero, sub_zero]
  linear_combination
    2 * (π : ℂ) * cexp (π * Complex.I * (τ : ℂ) / 4) *
      (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) ^ 3 * Complex.I_sq

/-- **Jacobi's derivative formula**: for every $\tau \in \mathbb{H}$,
$\vartheta'(\tau, 0) = -2\pi\,\eta(\tau)^3$. -/
@[simp, grind =]
theorem deriv_jacobiOddTheta_zero (τ : ℍ) :
    deriv τ.jacobiOddTheta 0 = -2 * π * ModularForm.eta τ ^ 3 :=
  (hasDerivAt_jacobiOddTheta_zero τ).deriv

/-! ### Part 2: Quasi-Period Evaluation `η₂(τ) = G₂(τ)` and the `σ`–`ϑ` Formula -/

private lemma tendsto_finset_Icc_int_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
  tendsto_atTop_finset_of_monotone
    (fun _ _ _ _ hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
    (fun m ↦ ⟨m.natAbs, by rw [Finset.mem_Icc]; omega⟩)

private lemma cot_half_sub_add_cot_half_add (w : ℂ) :
    Complex.cot (π * (1 / 2 - w)) + Complex.cot (π * (1 / 2 + w)) = 0 := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
    show π * (1 / 2 - w) = π / 2 - π * w by ring,
    show π * (1 / 2 + w) = π / 2 + π * w by ring,
    Complex.cos_sub, Complex.sin_sub, Complex.cos_add, Complex.sin_add,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp [← add_div]

/-- **Evaluation of the Weierstrass quasi-period $\eta_2(\tau)$**: for every $\tau \in \mathbb{H}$,
the quasi-period of $1 \in \mathbb{Z}\tau + \mathbb{Z}$ equals the weight-$2$ Eisenstein series
`EisensteinSeries.G2 τ`. -/
@[simp, grind =]
theorem quasiPeriod_one_eq_G2 (τ : ℍ) :
    τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ = EisensteinSeries.G2 τ := by
  have hη : τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ =
      2 * τ.periodPair.weierstrassZeta (1 / 2) := by
    simpa using τ.periodPair.quasiPeriod_eq_two_mul_weierstrassZeta
      ⟨1, τ.one_mem_lattice_periodPair⟩
  have hhalf : (1 : ℂ) / 2 ∉ τ.periodPair.lattice := by
    simpa using τ.periodPair.ω₂_div_two_notMem_lattice
  set g : ℤ → ℂ := fun m ↦
    2 * (π * Complex.cot (π * (1 / 2 - m * (τ : ℂ))) + π * Complex.cot (π * (m * (τ : ℂ))) +
      1 / 2 * TauCeti.UpperHalfPlane.rowSum (m * (τ : ℂ)))
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) atTop
      (𝓝 (2 * τ.periodPair.weierstrassZeta (1 / 2))) :=
    ((hasSum_weierstrassZeta_periodPair_rows τ hhalf).mul_left 2).comp tendsto_finset_Icc_int_atTop
  have hpair : ∀ m : ℤ, g m + g (-m) = 2 * EisensteinSeries.e2Summand m τ := fun m ↦ by
    dsimp [g]
    have hcot1 : Complex.cot (π * (1 / 2 - (-m : ℤ) * (τ : ℂ))) =
        Complex.cot (π * (1 / 2 + m * (τ : ℂ))) := by congr 1; push_cast; ring
    have hcot2 : Complex.cot (π * ((-m : ℤ) * (τ : ℂ))) = -Complex.cot (π * (m * (τ : ℂ))) := by
      rw [Int.cast_neg, neg_mul, mul_neg, Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
        Complex.cos_neg, Complex.sin_neg, div_neg]
    have hrow : TauCeti.UpperHalfPlane.rowSum ((-m : ℤ) * (τ : ℂ)) =
        TauCeti.UpperHalfPlane.rowSum (m * (τ : ℂ)) := by
      rw [Int.cast_neg, neg_mul, TauCeti.UpperHalfPlane.rowSum_neg]
    have he2 : TauCeti.UpperHalfPlane.rowSum (m * (τ : ℂ)) = EisensteinSeries.e2Summand m τ := by
      rw [TauCeti.UpperHalfPlane.rowSum_def]
      exact tsum_congr fun n ↦ by simp [EisensteinSeries.eisSummand, zpow_neg, zpow_ofNat, one_div]
    rw [hcot1, hcot2, hrow, he2]
    linear_combination 2 * (π : ℂ) * cot_half_sub_add_cot_half_add (m * (τ : ℂ))
  have hsum_eq : ∀ N : ℕ, (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), EisensteinSeries.e2Summand m τ := fun N ↦ by
    have hrefl : (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (-m)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m :=
      Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩) fun _ _ ↦ rfl
    refine mul_left_cancel₀ two_ne_zero ?_
    calc 2 * (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m)
        = (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) +
            ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (-m) := by rw [hrefl, two_mul]
      _ = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (g m + g (-m)) := Finset.sum_add_distrib.symm
      _ = 2 * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), EisensteinSeries.e2Summand m τ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ hpair m
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      EisensteinSeries.e2Summand m τ) atTop (𝓝 (EisensteinSeries.G2 τ)) := by
    have hs := EisensteinSeries.hasSum_e2Summand_symmetricIcc τ
    rw [← EisensteinSeries.G2_eq_tsum_cexp] at hs
    simpa only [HasSum, SummationFilter.symmetricIcc_eq_map_Icc_nat, tendsto_map'_iff,
      Function.comp_def] using hs
  rw [hη]
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun N ↦ (hsum_eq N).symm)

/-- Expression of the quasi-period $\eta_2(\tau)$ in terms of the normalized weight-$2$ Eisenstein
series $E_2(\tau)$: $\eta_2(\tau) = \frac{\pi^2}{3}\,E_2(\tau)$. -/
theorem quasiPeriod_one_eq_pi_sq_div_three_mul_E2 (τ : ℍ) :
    τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ =
      (π ^ 2 / 3) * EisensteinSeries.E2 τ := by
  rw [quasiPeriod_one_eq_G2]
  simp only [EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Evaluation of the Weierstrass quasi-period $\eta_1(\tau)$ of $\tau \in \mathbb{Z}\tau +
\mathbb{Z}$ via Legendre's relation: $\eta_1(\tau) = G_2(\tau)\,\tau - 2\pi i$. -/
theorem quasiPeriod_coe_eq_G2_mul_sub (τ : ℍ) :
    τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ =
      EisensteinSeries.G2 τ * (τ : ℂ) - 2 * π * Complex.I := by
  have hleg := τ.legendre_relation
  rw [quasiPeriod_one_eq_G2] at hleg
  linear_combination -hleg

/-- On the normalized period pair $\mathbb{Z}\tau + \mathbb{Z}$, Eisenstein's constant
`PeriodPair.eisensteinS` equals $G_2(\tau) - \pi / \mathrm{Im}\,\tau$. -/
@[simp, grind =]
theorem eisensteinS_periodPair (τ : ℍ) :
    τ.periodPair.eisensteinS = EisensteinSeries.G2 τ - π / (τ.im : ℂ) := by
  rw [PeriodPair.eisensteinS_def]
  have hq : τ.periodPair.quasiPeriod ⟨τ.periodPair.ω₂, τ.periodPair.ω₂_mem_lattice⟩ =
      τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ := by
    congr 1; ext; exact periodPair_ω₂ τ
  rw [hq, quasiPeriod_one_eq_G2]
  simp [PeriodPair.orientedArea_periodPair]

/-- **Weierstrass $\sigma$--$\vartheta$ formula** on the normalized lattice $\mathbb{Z}\tau +
\mathbb{Z}$:
$\sigma_{\Lambda_\tau}(z) = \exp\!\left(\frac{G_2(\tau)}{2}\,z^2\right)
\frac{-\vartheta(\tau, z)}{2\pi\,\eta(\tau)^3}$. -/
theorem weierstrassSigma_periodPair_eq (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      cexp (EisensteinSeries.G2 τ / 2 * z ^ 2) *
        (-τ.jacobiOddTheta z / (2 * π * ModularForm.eta τ ^ 3)) := by
  have hpos : 0 < τ.periodPair.orientedArea := by
    rw [PeriodPair.orientedArea_periodPair]; exact τ.im_pos
  rw [τ.periodPair.weierstrassSigma_eq_of_orientedArea_pos hpos z]
  dsimp only
  have hτ : (⟨τ.periodPair.ω₁ / τ.periodPair.ω₂,
      (τ.periodPair.orientedArea_pos_iff).mp hpos⟩ : ℍ) = τ := by ext; simp
  have hq : τ.periodPair.quasiPeriod ⟨τ.periodPair.ω₂, τ.periodPair.ω₂_mem_lattice⟩ =
      EisensteinSeries.G2 τ := by
    rw [← quasiPeriod_one_eq_G2]; congr 1; ext; exact periodPair_ω₂ τ
  rw [hτ, hq, periodPair_ω₂, deriv_jacobiOddTheta_zero]
  simp only [mul_one, div_one, one_mul]
  set E : ℂ := cexp (EisensteinSeries.G2 τ / 2 * z ^ 2)
  set Th : ℂ := τ.jacobiOddTheta z
  set D : ℂ := ModularForm.eta (τ : ℂ) ^ 3
  have heta : D ≠ 0 := pow_ne_zero 3 (ModularForm.eta_ne_zero τ.coe_im_pos)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [heta, hpi]

/-- **Weierstrass $\sigma$ formula in terms of `jacobiTheta₂` and $\eta(\tau)^3$**:
$\sigma_{\Lambda_\tau}(z) = (2\pi i)^{-1} \exp\!\left(-\frac{G_2(\tau)}{8\pi^2}(2\pi i z)^2\right)
\frac{e^{\pi i z} e^{\pi i \tau / 4} \theta(z + (1 + \tau)/2, \tau)}{\eta(\tau)^3}$. -/
theorem weierstrassSigma_periodPair_eq_jacobiTheta₂ (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      (2 * π * Complex.I)⁻¹ *
        cexp (-EisensteinSeries.G2 τ / (8 * π ^ 2) * (2 * π * Complex.I * z) ^ 2) *
        (cexp (π * Complex.I * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
          jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ / ModularForm.eta τ ^ 3) := by
  rw [weierstrassSigma_periodPair_eq, jacobiTheta₂_shift_div_eta_pow_three,
    jacobiOddTheta_eq_eta_pow_three_mul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : -EisensteinSeries.G2 τ / (8 * π ^ 2) * (2 * π * Complex.I * z) ^ 2 =
      EisensteinSeries.G2 τ / 2 * z ^ 2 := by
    rw [show (2 * (π : ℂ) * Complex.I * z) ^ 2 = -(4 * (π : ℂ) ^ 2 * z ^ 2) by
      linear_combination 4 * (π : ℂ) ^ 2 * z ^ 2 * Complex.I_sq]
    field_simp [hpi]; ring
  rw [hexp]
  set E : ℂ := cexp (EisensteinSeries.G2 τ / 2 * z ^ 2)
  set D : ℂ := ModularForm.eta (τ : ℂ) ^ 3
  set R : ℂ := (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
    ∏' n : ℕ,
      ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
        (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
          (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2)
  have heta : D ≠ 0 := pow_ne_zero 3 (ModularForm.eta_ne_zero τ.coe_im_pos)
  rw [show Complex.I * D * (cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) * _ =
    Complex.I * D * R by rw [mul_assoc]]
  field_simp [heta, hpi, Complex.I_ne_zero]
  linear_combination -E * R * Complex.I_sq

/-- **Infinite $q$-product formula for `PeriodPair.weierstrassSigma`** on $\mathbb{Z}\tau +
\mathbb{Z}$:
$\sigma_{\Lambda_\tau}(z) = (2\pi i)^{-1} \exp\!\left(-\frac{G_2(\tau)}{8\pi^2}(2\pi i z)^2\right)
(e^{\pi i z} - e^{-\pi i z}) \prod_{n=1}^{\infty}
\frac{(1 - e^{2\pi i z} q^n)(1 - e^{-2\pi i z} q^n)}{(1 - q^n)^2}$. -/
theorem weierstrassSigma_periodPair_eq_tprod (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassSigma z =
      (2 * π * Complex.I)⁻¹ *
        cexp (-EisensteinSeries.G2 τ / (8 * π ^ 2) * (2 * π * Complex.I * z) ^ 2) *
        ((cexp (π * Complex.I * z) - cexp (-π * Complex.I * z)) *
          ∏' n : ℕ,
            ((1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
              (1 - cexp (-2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) /
                (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) ^ 2)) := by
  rw [weierstrassSigma_periodPair_eq_jacobiTheta₂, jacobiTheta₂_shift_div_eta_pow_three]

end UpperHalfPlane

/-! ### Part 3: Hecke's Trick for $G_2^\star(\tau)$ and Coprime-Ray Factorization -/

namespace EisensteinSeries

/-- Bridge between the non-holomorphic weight-$2$ Eisenstein combination
$G_2(\tau) - \pi / \mathrm{Im}\,\tau$ and `ModularForm.E2Star`:
$G_2(\tau) - \frac{\pi}{\mathrm{Im}\,\tau} = \frac{\pi^2}{3}\,E_2^\star(\tau)$. -/
theorem G2_sub_pi_div_im_eq_mul_E2Star (τ : ℍ) :
    G2 τ - π / (τ.im : ℂ) = (π ^ 2 / 3) * ModularForm.E2Star τ := by
  rw [ModularForm.E2Star_apply]
  simp only [E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  field_simp [hpi, him]; ring

private def heckeVecTerm (τ : ℍ) (s : ℝ) (v : Fin 2 → ℤ) : ℂ :=
  if v = 0 then 0
  else (((v 0 : ℂ) * (τ : ℂ) + v 1) ^ 2 * ((‖(v 0 : ℂ) * (τ : ℂ) + v 1‖ ^ s : ℝ) : ℂ))⁻¹

private lemma pair_vec_eq_zero_iff (a b : ℤ) :
    (![a, b] : Fin 2 → ℤ) = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
   fun ⟨ha, hb⟩ ↦ funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩)⟩

private lemma linear_ne_zero_of_vec_ne_zero (τ : ℍ) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    (v 0 : ℂ) * (τ : ℂ) + v 1 ≠ 0 := by
  intro h0
  have hpos : 0 < r τ * ‖v‖ := mul_pos (r_pos τ) (norm_pos_iff.mpr hv)
  have hle := r_mul_max_le τ hv
  rw [h0, norm_zero] at hle; linarith

private lemma norm_hecke_term_eq (τ : ℍ) (s : ℝ) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    ‖(((v 0 : ℂ) * (τ : ℂ) + v 1) ^ 2 * ((‖(v 0 : ℂ) * (τ : ℂ) + v 1‖ ^ s : ℝ) : ℂ))⁻¹‖ =
      ‖(v 0 : ℂ) * (τ : ℂ) + v 1‖ ^ (-(2 + s)) := by
  set w : ℂ := (v 0 : ℂ) * (τ : ℂ) + v 1
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (linear_ne_zero_of_vec_ne_zero τ hv)
  rw [norm_inv, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hw.le s),
    ← Real.rpow_natCast ‖w‖ 2, Nat.cast_ofNat, ← Real.rpow_add hw, ← Real.rpow_neg hw.le]

private lemma summable_norm_heckeVecTerm (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun v : Fin 2 → ℤ ↦ ‖heckeVecTerm τ s v‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    ((summable_one_div_norm_rpow (by linarith : 2 < 2 + s)).mul_left ((r τ) ^ (-(2 + s))))
  by_cases hv : v = 0
  · simp only [heckeVecTerm, hv, ↓reduceIte, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (r_pos τ).le _) (Real.rpow_nonneg le_rfl _)
  · simp only [heckeVecTerm, hv, ↓reduceIte]
    rw [norm_hecke_term_eq τ s hv]; exact summand_bound τ (by linarith : 0 ≤ 2 + s) v

private lemma summable_heckeVecTerm (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable (heckeVecTerm τ s) := (summable_norm_heckeVecTerm τ hs).of_norm

private lemma tsum_subtype_eq_tsum_heckeVecTerm (τ : ℍ) (s : ℝ) :
    (∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.val 0 : ℂ) * (τ : ℂ) + v.val 1) ^ 2 *
          ((‖(v.val 0 : ℂ) * (τ : ℂ) + v.val 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      ∑' v : Fin 2 → ℤ, heckeVecTerm τ s v := by
  rw [show (∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.val 0 : ℂ) * (τ : ℂ) + v.val 1) ^ 2 *
          ((‖(v.val 0 : ℂ) * (τ : ℂ) + v.val 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      ∑' v : {v : Fin 2 → ℤ | v ≠ 0}, heckeVecTerm τ s v from
    tsum_congr fun v ↦ by simp [heckeVecTerm, v.property],
    tsum_subtype {v : Fin 2 → ℤ | v ≠ 0} (heckeVecTerm τ s)]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v = 0 <;> simp [Set.indicator, heckeVecTerm, hv]

/-- Absolute summability of the Hecke-regularized weight-$2$ lattice series for $s > 0$. -/
theorem summable_norm_hecke_G2 (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦
      ‖(((v.val 0 : ℂ) * (τ : ℂ) + v.val 1) ^ 2 *
          ((‖(v.val 0 : ℂ) * (τ : ℂ) + v.val 1‖ ^ s : ℝ) : ℂ))⁻¹‖ :=
  ((summable_norm_heckeVecTerm τ hs).subtype _).congr fun v ↦ by simp [heckeVecTerm, v.property]

/-- Unconditional summability of the Hecke-regularized weight-$2$ lattice series for $s > 0$. -/
theorem summable_hecke_G2 (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦
      (((v.val 0 : ℂ) * (τ : ℂ) + v.val 1) ^ 2 *
        ((‖(v.val 0 : ℂ) * (τ : ℂ) + v.val 1‖ ^ s : ℝ) : ℂ))⁻¹ :=
  (summable_norm_hecke_G2 τ hs).of_norm

private lemma vec_ne_zero_of_mem_gammaSet_one {u : Fin 2 → ℤ} (hu : u ∈ gammaSet 1 1 0) :
    u ≠ 0 := by
  intro h0
  have hgcd : (u 0).gcd (u 1) = 1 := hu.2
  rw [h0] at hgcd
  simp only [Pi.zero_apply, Int.gcd_zero_left, Int.natAbs_zero] at hgcd
  exact Nat.zero_ne_one hgcd

/-- Unconditional summability of the Hecke-regularized weight-$2$ series over coprime integer
pairs `EisensteinSeries.gammaSet 1 1 0` for $s > 0$. -/
theorem summable_hecke_G2_gammaSet (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun u : gammaSet 1 1 0 ↦
      (((u.val 0 : ℂ) * (τ : ℂ) + u.val 1) ^ 2 *
        ((‖(u.val 0 : ℂ) * (τ : ℂ) + u.val 1‖ ^ s : ℝ) : ℂ))⁻¹ := by
  let ι : gammaSet 1 1 0 → {v : Fin 2 → ℤ // v ≠ 0} :=
    fun u ↦ ⟨u.val, vec_ne_zero_of_mem_gammaSet_one u.property⟩
  have hι : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {v : Fin 2 → ℤ // v ≠ 0} ↦ x.val) h)
  exact ((summable_hecke_G2 τ hs).comp_injective hι).congr fun _ ↦ rfl

private lemma nat_succ_cpow_two_add (k : ℕ) (s : ℝ) :
    (((k : ℂ) + 1) ^ ((2 : ℂ) + s)) =
      ((k + 1 : ℕ) : ℂ) ^ 2 * ((((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
  set r : ℕ := k + 1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h1 : (((r : ℝ) ^ (2 + s) : ℝ) : ℂ) = ((r : ℝ) : ℂ) ^ ((2 + s : ℝ) : ℂ) :=
    Complex.ofReal_cpow hr_pos.le (2 + s)
  rw [Real.rpow_add hr_pos 2 s, Real.rpow_ofNat] at h1
  simpa [r] using h1.symm

/-- **Coprime-ray factorization of the Hecke-regularized weight-$2$ Eisenstein series**:
for $s > 0$, factoring out $r = \mathrm{gcd}(m, n) \ge 1$ expresses the nonzero lattice sum as
$\zeta(2 + s)$ times the coprime-ray sum over `EisensteinSeries.gammaSet 1 1 0`. -/
theorem tsum_hecke_G2_eq_riemannZeta_mul_gammaSet (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    (∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.val 0 : ℂ) * (τ : ℂ) + v.val 1) ^ 2 *
          ((‖(v.val 0 : ℂ) * (τ : ℂ) + v.val 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      riemannZeta (2 + s) *
        ∑' u : gammaSet 1 1 0,
          (((u.val 0 : ℂ) * (τ : ℂ) + u.val 1) ^ 2 *
            ((‖(u.val 0 : ℂ) * (τ : ℂ) + u.val 1‖ ^ s : ℝ) : ℂ))⁻¹ := by
  rw [tsum_subtype_eq_tsum_heckeVecTerm]
  have hσ := gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr (summable_heckeVecTerm τ hs)
  rw [Function.comp_def] at hσ
  rw [← gammaSetDivGcdSigmaEquiv.symm.tsum_eq, hσ.tsum_sigma, hσ.sigma.tsum_eq_zero_add]
  simp only [gammaSetDivGcdSigmaEquiv_symm_eq]
  have hzero : (∑' x : gammaSet 1 0 0, heckeVecTerm τ s x.val) = 0 := by
    have h0 : ∀ x : gammaSet 1 0 0, x.val = 0 := fun x ↦ by
      simpa using gammaSet_eq_gcd_mul_divIntMap x.property
    simp [heckeVecTerm, h0]
  rw [hzero, zero_add]
  have hsucc : ∀ k : ℕ,
      (∑' x : gammaSet 1 (k + 1) 0, heckeVecTerm τ s x.val) =
        (1 / ((k : ℂ) + 1) ^ ((2 : ℂ) + s)) *
          ∑' u : gammaSet 1 1 0,
            (((u.val 0 : ℂ) * (τ : ℂ) + u.val 1) ^ 2 *
              ((‖(u.val 0 : ℂ) * (τ : ℂ) + u.val 1‖ ^ s : ℝ) : ℂ))⁻¹ := fun k ↦ by
    set r : ℕ := k + 1
    have hr : r ≠ 0 := Nat.succ_ne_zero k
    have : NeZero r := ⟨hr⟩
    rw [← (gammaSetDivGcdEquiv r).symm.tsum_eq]
    have hterm : ∀ u : gammaSet 1 1 0,
        heckeVecTerm τ s (((gammaSetDivGcdEquiv r).symm u).val) =
          (1 / ((k : ℂ) + 1) ^ ((2 : ℂ) + s)) *
            (((u.val 0 : ℂ) * (τ : ℂ) + u.val 1) ^ 2 *
              ((‖(u.val 0 : ℂ) * (τ : ℂ) + u.val 1‖ ^ s : ℝ) : ℂ))⁻¹ := fun u ↦ by
      have hmul : ((gammaSetDivGcdEquiv r).symm u).val = r • u.val := by
        conv_lhs => rw [gammaSet_eq_gcd_mul_divIntMap ((gammaSetDivGcdEquiv r).symm u).property]
        rw [← gammaSetDivGcdEquiv_eq, Equiv.apply_symm_apply]
      rw [hmul]
      have hru_ne : r • u.val ≠ 0 := fun h0 ↦ vec_ne_zero_of_mem_gammaSet_one u.property <| by
        ext i; have hi := congrFun h0 i
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero,
          Int.natCast_eq_zero] at hi
        exact hi.resolve_left hr
      simp only [heckeVecTerm, hru_ne, ↓reduceIte]
      simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      set w : ℂ := (u.val 0 : ℂ) * (τ : ℂ) + u.val 1
      rw [show (r : ℂ) * (u.val 0 : ℂ) * (τ : ℂ) + (r : ℂ) * (u.val 1 : ℂ) = (r : ℂ) * w by
        dsimp [w]; ring, norm_mul, Complex.norm_natCast,
        Real.mul_rpow (Nat.cast_nonneg r) (norm_nonneg w), nat_succ_cpow_two_add k s,
        Complex.ofReal_mul, one_div]
      calc (((r : ℂ) * w) ^ 2 * ((((r : ℝ) ^ s : ℝ) : ℂ) * ((‖w‖ ^ s : ℝ) : ℂ)))⁻¹
          = (((r : ℂ) ^ 2 * (((r : ℝ) ^ s : ℝ) : ℂ)) * (w ^ 2 * ((‖w‖ ^ s : ℝ) : ℂ)))⁻¹ := by
            congr 1; ring
        _ = (((k + 1 : ℕ) : ℂ) ^ 2 * ((((k + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ))⁻¹ *
              (w ^ 2 * ((‖w‖ ^ s : ℝ) : ℂ))⁻¹ := mul_inv _ _
    rw [tsum_congr hterm, tsum_mul_left]
  rw [tsum_congr hsucc, tsum_mul_right,
    ← zeta_eq_tsum_one_div_nat_add_one_cpow (s := (2 : ℂ) + s) (by simp; linarith)]

/-! #### Euler–Maclaurin Analysis of the Positive Rows `m = k + 1` -/

private lemma sum_Icc_eq_integral_first_order_complex {f f' : ℝ → ℂ} {a b : ℤ} (hab : a ≤ b)
    (hf : Continuous f) (hf' : Continuous f') (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) :
    ∑ n ∈ Finset.Icc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f a + f b) / 2 +
        ∫ x in (a : ℝ)..(b : ℝ), (periodicBernoulli 1 x : ℂ) * f' x := by
  have hre_c : Continuous fun x : ℝ ↦ (f x).re := Complex.continuous_re.comp hf
  have hre_c' : Continuous fun x : ℝ ↦ (f' x).re := Complex.continuous_re.comp hf'
  have him_c : Continuous fun x : ℝ ↦ (f x).im := Complex.continuous_im.comp hf
  have him_c' : Continuous fun x : ℝ ↦ (f' x).im := Complex.continuous_im.comp hf'
  have hre := sum_Icc_eq_integral_first_order_of_continuousOn
    (f := fun x ↦ (f x).re) (f' := fun x ↦ (f' x).re) hab hre_c.continuousOn
    (fun x _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x))
    (hre_c'.intervalIntegrable _ _)
  have him := sum_Icc_eq_integral_first_order_of_continuousOn
    (f := fun x ↦ (f x).im) (f' := fun x ↦ (f' x).im) hab him_c.continuousOn
    (fun x _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x))
    (him_c'.intervalIntegrable _ _)
  have hint_f : IntervalIntegrable f volume (a : ℝ) (b : ℝ) := hf.intervalIntegrable _ _
  have hm : Measurable fun x : ℝ ↦ (periodicBernoulli 1 x : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (measurable_periodicBernoulli 1)
  have hb : ∀ x : ℝ, ‖(periodicBernoulli 1 x : ℂ)‖ ≤ bernoulliPolyBound 1 := fun x ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      abs_periodicBernoulli_le_bernoulliPolyBound 1 x
  have hint_f' : IntervalIntegrable f' volume (a : ℝ) (b : ℝ) := hf'.intervalIntegrable _ _
  have hint_pb : IntervalIntegrable (fun x ↦ (periodicBernoulli 1 x : ℂ) * f' x)
      volume (a : ℝ) (b : ℝ) :=
    ⟨hint_f'.1.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb),
     hint_f'.2.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb)⟩
  apply Complex.ext
  · have h1 : (∫ x in (a : ℝ)..(b : ℝ), f x).re = ∫ x in (a : ℝ)..(b : ℝ), (f x).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint_f).symm
    have h2 : (∫ x in (a : ℝ)..(b : ℝ), (periodicBernoulli 1 x : ℂ) * f' x).re =
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * (f' x).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hint_pb).symm
    rw [Complex.re_sum, Complex.add_re, Complex.add_re, h1, h2,
      show ((f a + f b) / 2).re = ((f a).re + (f b).re) / 2 by simp [div_eq_mul_inv]]
    exact hre
  · have h1 : (∫ x in (a : ℝ)..(b : ℝ), f x).im = ∫ x in (a : ℝ)..(b : ℝ), (f x).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hint_f).symm
    have h2 : (∫ x in (a : ℝ)..(b : ℝ), (periodicBernoulli 1 x : ℂ) * f' x).im =
        ∫ x in (a : ℝ)..(b : ℝ), periodicBernoulli 1 x * (f' x).im := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm hint_pb).symm
    rw [Complex.im_sum, Complex.add_im, Complex.add_im, h1, h2,
      show ((f a + f b) / 2).im = ((f a).im + (f b).im) / 2 by simp [div_eq_mul_inv]]
    exact him

private def rowPhi (τ : ℍ) (k : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  ((((k : ℂ) + 1) * (τ : ℂ) + t) ^ 2)⁻¹ *
    ((((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-s / 2) : ℝ) : ℂ)

private def rowPhiDeriv (τ : ℍ) (k : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  (-2) * ((((k : ℂ) + 1) * (τ : ℂ) + t) ^ 3)⁻¹ *
      ((((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-s / 2) : ℝ) : ℂ) -
    ((((k : ℂ) + 1) * (τ : ℂ) + t) ^ 2)⁻¹ *
      ((s * (((k : ℝ) + 1) * τ.re + t) *
        ((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-s / 2 - 1) : ℝ) : ℂ)

private lemma norm_sq_row_linear (τ : ℍ) (k : ℕ) (t : ℝ) :
    ‖((k : ℂ) + 1) * (τ : ℂ) + t‖ ^ 2 =
      (((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2 := by
  have h : ((k : ℂ) + 1) * (τ : ℂ) + t =
      ((((k : ℝ) + 1) * τ.re + t : ℝ) : ℂ) + ((((k : ℝ) + 1) * τ.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  rw [Complex.sq_norm, h, Complex.normSq_add_mul_I]

private lemma norm_row_linear_eq_rpow (τ : ℍ) (k : ℕ) (t : ℝ) :
    ‖((k : ℂ) + 1) * (τ : ℂ) + t‖ =
      ((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← norm_sq_row_linear τ k t, Real.sqrt_sq (norm_nonneg _)]

private lemma row_linear_ne_zero (τ : ℍ) (k : ℕ) (t : ℝ) :
    ((k : ℂ) + 1) * (τ : ℂ) + t ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.one_re, Complex.add_re,
    UpperHalfPlane.coe_im, Complex.natCast_im, Complex.one_im, UpperHalfPlane.coe_re, add_zero,
    zero_mul, Complex.ofReal_im, Complex.zero_im] at him
  linarith [mul_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) τ.im_pos]

private lemma rowPhi_int_eq (τ : ℍ) (k : ℕ) (s : ℝ) (n : ℤ) :
    rowPhi τ k s n = heckeVecTerm τ s ![(k : ℤ) + 1, n] := by
  have hne : (![(k : ℤ) + 1, n] : Fin 2 → ℤ) ≠ 0 :=
    fun h ↦ by have h0 := (pair_vec_eq_zero_iff _ _).mp h; omega
  simp only [heckeVecTerm, hne, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_add, Int.cast_natCast, Int.cast_one]
  dsimp [rowPhi]
  rw [← norm_sq_row_linear τ k n]
  set w : ℂ := ((k : ℂ) + 1) * (τ : ℂ) + (n : ℂ)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (by simpa [w] using row_linear_ne_zero τ k n)
  have hrpow : (‖w‖ ^ 2) ^ (-s / 2) = (‖w‖ ^ s)⁻¹ := by
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hw_pos.le, Nat.cast_ofNat,
      show (2 : ℝ) * (-s / 2) = -s by ring, Real.rpow_neg hw_pos.le]
  change (w ^ 2)⁻¹ * (((‖w‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) = (w ^ 2 * ((‖w‖ ^ s : ℝ) : ℂ))⁻¹
  rw [hrpow, Complex.ofReal_inv, mul_inv]

private lemma continuous_row_linear (τ : ℍ) (k : ℕ) :
    Continuous fun t : ℝ ↦ ((k : ℂ) + 1) * (τ : ℂ) + t :=
  continuous_const.add Complex.continuous_ofReal

private lemma continuous_quad (X Y : ℝ) : Continuous fun t : ℝ ↦ (X + t) ^ 2 + Y ^ 2 :=
  ((continuous_const.add continuous_id).pow 2).add continuous_const

private lemma continuous_rowPhi (τ : ℍ) (k : ℕ) (s : ℝ) : Continuous (rowPhi τ k s) := by
  have hY : 0 < ((k : ℝ) + 1) * τ.im := mul_pos (by positivity) τ.im_pos
  refine Continuous.mul ?_ ?_
  · exact ((continuous_row_linear τ k).pow 2).inv₀ fun t ↦ pow_ne_zero 2 (row_linear_ne_zero τ k t)
  · exact Complex.continuous_ofReal.comp
      ((continuous_quad (((k : ℝ) + 1) * τ.re) (((k : ℝ) + 1) * τ.im)).rpow_const
        fun _ ↦ Or.inl (by positivity))

private lemma continuous_rowPhiDeriv (τ : ℍ) (k : ℕ) (s : ℝ) :
    Continuous (rowPhiDeriv τ k s) := by
  have hY : 0 < ((k : ℝ) + 1) * τ.im := mul_pos (by positivity) τ.im_pos
  have hcw := continuous_row_linear τ k
  have hcq := continuous_quad (((k : ℝ) + 1) * τ.re) (((k : ℝ) + 1) * τ.im)
  refine Continuous.sub (Continuous.mul ?_ ?_) (Continuous.mul ?_ ?_)
  · exact continuous_const.mul ((hcw.pow 3).inv₀ fun t ↦ pow_ne_zero 3 (row_linear_ne_zero τ k t))
  · exact Complex.continuous_ofReal.comp (hcq.rpow_const fun _ ↦ Or.inl (by positivity))
  · exact (hcw.pow 2).inv₀ fun t ↦ pow_ne_zero 2 (row_linear_ne_zero τ k t)
  · refine Complex.continuous_ofReal.comp (Continuous.mul ?_ ?_)
    · exact continuous_const.mul (continuous_const.add continuous_id)
    · exact hcq.rpow_const fun _ ↦ Or.inl (by positivity)

private lemma hasDerivAt_row_linear (τ : ℍ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ((k : ℂ) + 1) * (τ : ℂ) + u) 1 t :=
  ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).const_add
    (((k : ℂ) + 1) * (τ : ℂ))).congr_deriv (by simp)

private lemma hasDerivAt_quad (X Y t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (X + u) ^ 2 + Y ^ 2) (2 * (X + t)) t :=
  ((((hasDerivAt_id' t).const_add X).pow 2).add_const (Y ^ 2)).congr_deriv (by ring)

private lemma hasDerivAt_rowPhi (τ : ℍ) (k : ℕ) (s : ℝ) (t : ℝ) :
    HasDerivAt (rowPhi τ k s) (rowPhiDeriv τ k s t) t := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  let w : ℝ → ℂ := fun u ↦ ((k : ℂ) + 1) * (τ : ℂ) + u
  let Q : ℝ → ℝ := fun u ↦ (X + u) ^ 2 + Y ^ 2
  have hQt : 0 < Q t := by dsimp [Q]; positivity
  have hwt : w t ≠ 0 := row_linear_ne_zero τ k t
  have hwinv : HasDerivAt (fun u : ℝ ↦ (w u)⁻¹) (-(w t ^ 2)⁻¹) t :=
    ((hasDerivAt_row_linear τ k t).inv hwt).congr_deriv (by ring)
  have hw2_deriv : HasDerivAt (fun u : ℝ ↦ (w u ^ 2)⁻¹) ((-2) * (w t ^ 3)⁻¹) t := by
    refine ((hwinv.fun_mul hwinv).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by rw [sq, mul_inv])).congr_deriv ?_
    field_simp [hwt]; ring
  have hr1 : HasDerivAt (fun u : ℝ ↦ Q u ^ (-s / 2))
      (-(s * (X + t) * Q t ^ (-s / 2 - 1))) t :=
    ((hasDerivAt_quad X Y t).rpow_const (p := -s / 2) (Or.inl hQt.ne')).congr_deriv (by ring)
  have hQrpow : HasDerivAt (fun u : ℝ ↦ ((Q u ^ (-s / 2) : ℝ) : ℂ))
      (-((s * (X + t) * Q t ^ (-s / 2 - 1) : ℝ) : ℂ)) t :=
    hr1.ofReal_comp.congr_deriv (by rw [Complex.ofReal_neg])
  refine (hw2_deriv.fun_mul hQrpow).congr_deriv ?_
  dsimp [rowPhiDeriv, w, Q, X, Y]; ring

private lemma hasDerivAt_rowPhi_antideriv (τ : ℍ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    let X : ℝ := ((k : ℝ) + 1) * τ.re; let Y : ℝ := ((k : ℝ) + 1) * τ.im
    let w : ℝ → ℂ := fun u ↦ ((k : ℂ) + 1) * (τ : ℂ) + u
    let Q : ℝ → ℝ := fun u ↦ (X + u) ^ 2 + Y ^ 2
    HasDerivAt (fun u : ℝ ↦ -((2 / (s + 2) : ℝ) : ℂ) * (w u)⁻¹ * ((Q u ^ (-s / 2) : ℝ) : ℂ))
      (rowPhi τ k s t + (((s / (s + 2)) * Q t ^ (-(s + 2) / 2) : ℝ) : ℂ)) t := by
  intro X Y w Q
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  have hQt : 0 < Q t := by dsimp [Q]; positivity
  have hs2 : s + 2 ≠ 0 := by linarith
  have hwt : w t ≠ 0 := row_linear_ne_zero τ k t
  have hwinv : HasDerivAt (fun u : ℝ ↦ (w u)⁻¹) (-(w t ^ 2)⁻¹) t :=
    ((hasDerivAt_row_linear τ k t).inv hwt).congr_deriv (by ring)
  have hr1 : HasDerivAt (fun u : ℝ ↦ Q u ^ (-s / 2)) (-(s * (X + t) * Q t ^ (-s / 2 - 1))) t :=
    ((hasDerivAt_quad X Y t).rpow_const (p := -s / 2) (Or.inl hQt.ne')).congr_deriv (by ring)
  have hQrpow : HasDerivAt (fun u : ℝ ↦ ((Q u ^ (-s / 2) : ℝ) : ℂ))
      (-((s * (X + t) * Q t ^ (-s / 2 - 1) : ℝ) : ℂ)) t :=
    hr1.ofReal_comp.congr_deriv (by rw [Complex.ofReal_neg])
  refine ((hwinv.const_mul (-((2 / (s + 2) : ℝ) : ℂ))).fun_mul hQrpow).congr_deriv ?_
  have hw_alg : (w t) ^ 2 + (Q t : ℂ) = 2 * ((X : ℂ) + t) * w t := by
    have hw_re_im : w t = ((X + t : ℝ) : ℂ) + (Y : ℂ) * Complex.I := by
      dsimp [w, X, Y]; apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rw [hw_re_im]; dsimp [Q]; push_cast; linear_combination (Y : ℂ) ^ 2 * Complex.I_sq
  have hQ_subC : (Q t : ℂ) * ((Q t ^ (-s / 2 - 1) : ℝ) : ℂ) = ((Q t ^ (-s / 2) : ℝ) : ℂ) := by
    exact_mod_cast (by rw [mul_comm, Real.rpow_sub_one hQt.ne', div_mul_cancel₀ _ hQt.ne'] :
      Q t * Q t ^ (-s / 2 - 1) = Q t ^ (-s / 2))
  dsimp [rowPhi]
  change -((2 / (s + 2) : ℝ) : ℂ) * -(w t ^ 2)⁻¹ * ((Q t ^ (-s / 2) : ℝ) : ℂ) +
      -((2 / (s + 2) : ℝ) : ℂ) * (w t)⁻¹ * -((s * (X + t) * Q t ^ (-s / 2 - 1) : ℝ) : ℂ) =
    (w t ^ 2)⁻¹ * ((Q t ^ (-s / 2) : ℝ) : ℂ) + ((s / (s + 2) * Q t ^ (-(s + 2) / 2) : ℝ) : ℂ)
  rw [show -(s + 2) / 2 = -s / 2 - 1 by ring]; push_cast
  have hs2C : (s : ℂ) + 2 ≠ 0 := by exact_mod_cast hs2
  set R1 : ℂ := ((Q t ^ (-s / 2 - 1) : ℝ) : ℂ)
  set R0 : ℂ := ((Q t ^ (-s / 2) : ℝ) : ℂ)
  have h2w : 2 * ((X : ℂ) + t) * (w t)⁻¹ = 1 + (Q t : ℂ) * (w t ^ 2)⁻¹ := by
    field_simp [hwt]; linear_combination -hw_alg
  calc -(2 / ((s : ℂ) + 2)) * -(w t ^ 2)⁻¹ * R0 +
        -(2 / ((s : ℂ) + 2)) * (w t)⁻¹ * -((s : ℂ) * ((X : ℂ) + t) * R1)
      = (2 / ((s : ℂ) + 2)) * (w t ^ 2)⁻¹ * R0 +
          ((s : ℂ) / ((s : ℂ) + 2)) * (2 * ((X : ℂ) + t) * (w t)⁻¹) * R1 := by ring
    _ = (2 / ((s : ℂ) + 2)) * (w t ^ 2)⁻¹ * R0 + ((s : ℂ) / ((s : ℂ) + 2)) * R1 +
          ((s : ℂ) / ((s : ℂ) + 2)) * (w t ^ 2)⁻¹ * ((Q t : ℂ) * R1) := by rw [h2w]; ring
    _ = (w t ^ 2)⁻¹ * R0 + (s : ℂ) / ((s : ℂ) + 2) * R1 := by
          rw [hQ_subC]; field_simp [hs2C]; ring

private lemma quad_rpow_le_inv_one_add_sq (X : ℝ) {Y p : ℝ} (hY : 0 < Y) (hp : p ≤ -1) (t : ℝ) :
    ((X + t) ^ 2 + Y ^ 2) ^ p ≤ Y ^ (2 * p) * (1 + ((X + t) / Y) ^ 2)⁻¹ := by
  have h1 : 1 ≤ 1 + ((X + t) / Y) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  rw [show (X + t) ^ 2 + Y ^ 2 = Y ^ 2 * (1 + ((X + t) / Y) ^ 2) by field_simp [hY.ne']; ring,
    Real.mul_rpow (sq_nonneg Y) (by positivity), ← Real.rpow_natCast Y 2,
    ← Real.rpow_mul hY.le, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le h1 hp).trans_eq (Real.rpow_neg_one _))
    (Real.rpow_nonneg hY.le _)

private lemma integrable_quad_rpow (X : ℝ) {Y p : ℝ} (hY : 0 < Y) (hp : p ≤ -1) :
    Integrable fun t : ℝ ↦ ((X + t) ^ 2 + Y ^ 2) ^ p :=
  (((integrable_inv_one_add_sq.comp_div hY.ne').comp_add_left X).const_mul (Y ^ (2 * p))).mono'
    ((continuous_quad X Y).rpow_const fun _ ↦ Or.inl (by positivity)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) p)]
      exact quad_rpow_le_inv_one_add_sq X hY hp t)

private lemma integral_quad_rpow_eq (X : ℝ) {Y s : ℝ} (hY : 0 < Y) :
    (∫ t : ℝ, (((X + t) ^ 2 + Y ^ 2) ^ (-(s + 2) / 2))) =
      Y ^ (-1 - s) * ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  let g : ℝ → ℝ := fun u ↦ (1 + u ^ 2) ^ (-(s + 2) / 2)
  have hcongr : (fun t : ℝ ↦ ((X + t) ^ 2 + Y ^ 2) ^ (-(s + 2) / 2)) =
      fun t ↦ Y ^ (-(s + 2)) * g ((X + t) / Y) := by
    ext t
    rw [show (X + t) ^ 2 + Y ^ 2 = Y ^ 2 * (1 + ((X + t) / Y) ^ 2) by field_simp [hY.ne']; ring,
      Real.mul_rpow (sq_nonneg Y) (by positivity), ← Real.rpow_natCast Y 2,
      ← Real.rpow_mul hY.le, Nat.cast_ofNat]
    congr 2; ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_add_left_eq_self (fun t : ℝ ↦ g (t / Y)) X,
    Measure.integral_comp_div g Y, abs_of_pos hY, smul_eq_mul, ← mul_assoc]
  congr 1
  calc Y ^ (-(s + 2)) * Y = Y ^ (-(s + 2)) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = Y ^ (-1 - s) := by rw [← Real.rpow_add hY]; congr 1; ring

private lemma norm_rowPhi_eq (τ : ℍ) (k : ℕ) (s : ℝ) (t : ℝ) :
    ‖rowPhi τ k s t‖ =
      ((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-(s + 2) / 2) := by
  set Q : ℝ := (((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2
  have hY : 0 < ((k : ℝ) + 1) * τ.im := mul_pos (by positivity) τ.im_pos
  have hQt : 0 < Q := by dsimp [Q]; positivity
  dsimp [rowPhi]
  rw [norm_mul, norm_inv, norm_pow, norm_sq_row_linear, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hQt.le _), ← Real.rpow_neg_one Q, ← Real.rpow_add hQt]
  congr 1; ring

private lemma tendsto_quad_atTop (X Y : ℝ) :
    Tendsto (fun t : ℝ ↦ (X + t) ^ 2 + Y ^ 2) atTop atTop :=
  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_const_nhds.add_atTop tendsto_id)).atTop_add tendsto_const_nhds

private lemma tendsto_quad_atBot (X Y : ℝ) :
    Tendsto (fun t : ℝ ↦ (X + t) ^ 2 + Y ^ 2) atBot atTop := by
  have hneg : Tendsto (fun t : ℝ ↦ -(X + t)) atBot atTop :=
    ((tendsto_const_nhds (x := -X)).add_atTop tendsto_neg_atBot_atTop).congr fun t ↦ by ring
  exact ((show Tendsto (fun t : ℝ ↦ (X + t) ^ 2) atBot atTop by
    simpa only [Function.comp_def, neg_sq] using
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hneg)).atTop_add tendsto_const_nhds

private lemma integral_rowPhi_eq (τ : ℍ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t : ℝ, rowPhi τ k s t) =
      -(((s / (s + 2) * (((k : ℝ) + 1) * τ.im) ^ (-1 - s) *
          ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2) : ℝ)) : ℂ) := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  let w : ℝ → ℂ := fun u ↦ ((k : ℂ) + 1) * (τ : ℂ) + u
  let Q : ℝ → ℝ := fun u ↦ (X + u) ^ 2 + Y ^ 2
  let H : ℝ → ℂ := fun u ↦ -((2 / (s + 2) : ℝ) : ℂ) * (w u)⁻¹ * ((Q u ^ (-s / 2) : ℝ) : ℂ)
  have hint_Q : Integrable fun t : ℝ ↦ Q t ^ (-(s + 2) / 2) :=
    integrable_quad_rpow X hY (by linarith)
  have hint_phi : Integrable (rowPhi τ k s) :=
    hint_Q.mono' (continuous_rowPhi τ k s).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (norm_rowPhi_eq τ k s t).le)
  have hint_2 : Integrable fun t : ℝ ↦ (((s / (s + 2)) * Q t ^ (-(s + 2) / 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integrable_comp (hint_Q.const_mul (s / (s + 2)))
  have hH_norm : ∀ t : ℝ, ‖H t‖ = (2 / (s + 2)) * Q t ^ (-(s + 1) / 2) := fun t ↦ by
    have hQt : 0 < Q t := by dsimp [Q]; positivity
    dsimp [H]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 / (s + 2)), norm_inv, norm_row_linear_eq_rpow,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hQt.le _), mul_assoc,
      ← Real.rpow_neg hQt.le, ← Real.rpow_add hQt]
    congr 2; ring
  have hH_top : Tendsto H atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun t : ℝ ↦ (2 / (s + 2)) * Q t ^ (-((s + 1) / 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (s + 1) / 2)).comp
        (tendsto_quad_atTop X Y)).const_mul (2 / (s + 2))
    exact h0.congr fun t ↦ by rw [hH_norm, neg_div]
  have hH_bot : Tendsto H atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun t : ℝ ↦ (2 / (s + 2)) * Q t ^ (-((s + 1) / 2))) atBot (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (s + 1) / 2)).comp
        (tendsto_quad_atBot X Y)).const_mul (2 / (s + 2))
    exact h0.congr fun t ↦ by rw [hH_norm, neg_div]
  have hftc := integral_of_hasDerivAt_of_tendsto (hasDerivAt_rowPhi_antideriv τ k hs)
    (hint_phi.add hint_2) hH_bot hH_top
  rw [sub_self, integral_add hint_phi hint_2] at hftc
  have hint2_eq : (∫ t : ℝ, (((s / (s + 2)) * Q t ^ (-(s + 2) / 2) : ℝ) : ℂ)) =
      (((s / (s + 2) * Y ^ (-1 - s) * ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2) : ℝ)) : ℂ) := by
    have hc := (Complex.ofRealCLM.integral_comp_comm (hint_Q.const_mul (s / (s + 2)))).symm
    simp only [Complex.ofRealCLM_apply] at hc
    rw [← hc, MeasureTheory.integral_const_mul, integral_quad_rpow_eq X hY, ← mul_assoc]
  rw [hint2_eq] at hftc
  exact eq_neg_of_add_eq_zero_left hftc

private lemma norm_rowPhiDeriv_le (τ : ℍ) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℝ) :
    ‖rowPhiDeriv τ k s t‖ ≤
      3 * max 1 (τ.im)⁻¹ *
        ((((k : ℝ) + 1) * τ.re + t) ^ 2 + (((k : ℝ) + 1) * τ.im) ^ 2) ^ (-3 / 2 : ℝ) := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  set Q : ℝ := (X + t) ^ 2 + Y ^ 2
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  have him_le_Y : τ.im ≤ Y := by dsimp [Y]; nlinarith [τ.im_pos]
  have hQt : 0 < Q := by dsimp [Q]; positivity
  have hQrpow_le : Q ^ (-s / 2) ≤ max 1 (τ.im)⁻¹ := by
    rcases le_or_gt 1 Q with hQ1 | hQ1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)).trans (le_max_left _ _)
    · have him2_le : τ.im ^ 2 ≤ Q := by dsimp [Q]; nlinarith [sq_nonneg (X + t), him_le_Y, τ.im_pos]
      have hinv_ge : 1 ≤ (τ.im)⁻¹ := (one_le_inv₀ τ.im_pos).mpr (by nlinarith [τ.im_pos])
      calc Q ^ (-s / 2)
          ≤ (τ.im ^ 2) ^ (-s / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos τ.im_pos) him2_le (by linarith)
        _ = ((τ.im)⁻¹) ^ s := by
            rw [← Real.rpow_natCast τ.im 2, ← Real.rpow_mul τ.im_pos.le, Nat.cast_ofNat,
              show (2 : ℝ) * (-s / 2) = -s by ring, Real.rpow_neg τ.im_pos.le,
              Real.inv_rpow τ.im_pos.le]
        _ ≤ (τ.im)⁻¹ := (Real.rpow_le_rpow_of_exponent_le hinv_ge hs1).trans_eq (Real.rpow_one _)
        _ ≤ max 1 (τ.im)⁻¹ := le_max_right _ _
  set w : ℂ := ((k : ℂ) + 1) * (τ : ℂ) + t
  have hw3_inv : ‖(w ^ 3)⁻¹‖ = Q ^ (-3 / 2 : ℝ) := by
    rw [norm_inv, norm_pow, norm_row_linear_eq_rpow, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hQt.le, Nat.cast_ofNat, ← Real.rpow_neg hQt.le]
    congr 1; ring
  have hw2_inv : ‖(w ^ 2)⁻¹‖ = Q ^ (-1 : ℝ) := by
    rw [norm_inv, norm_pow, norm_sq_row_linear, Real.rpow_neg_one]
  have hXt_le : |X + t| ≤ Q ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [Q]; linarith [sq_nonneg Y])
  change ‖(-2) * (w ^ 3)⁻¹ * ((Q ^ (-s / 2) : ℝ) : ℂ) -
    (w ^ 2)⁻¹ * ((s * (X + t) * Q ^ (-s / 2 - 1) : ℝ) : ℂ)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have ht1 : ‖(-2) * (w ^ 3)⁻¹ * ((Q ^ (-s / 2) : ℝ) : ℂ)‖ =
      2 * Q ^ (-s / 2) * Q ^ (-3 / 2 : ℝ) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, hw3_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hQt.le _)]; ring
  have ht2 : ‖(w ^ 2)⁻¹ * ((s * (X + t) * Q ^ (-s / 2 - 1) : ℝ) : ℂ)‖ ≤
      s * Q ^ (-s / 2) * Q ^ (-3 / 2 : ℝ) := by
    rw [norm_mul, hw2_inv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hs0, abs_of_nonneg (Real.rpow_nonneg hQt.le _)]
    calc Q ^ (-1 : ℝ) * (s * |X + t| * Q ^ (-s / 2 - 1))
        ≤ Q ^ (-1 : ℝ) * (s * Q ^ (1 / 2 : ℝ) * Q ^ (-s / 2 - 1)) := by gcongr
      _ = s * (Q ^ (-1 : ℝ) * Q ^ (1 / 2 : ℝ) * Q ^ (-s / 2 - 1)) := by ring
      _ = s * Q ^ (-s / 2) * Q ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add hQt, ← Real.rpow_add hQt, mul_assoc, ← Real.rpow_add hQt]
          congr 2; ring
  calc ‖(-2) * (w ^ 3)⁻¹ * ((Q ^ (-s / 2) : ℝ) : ℂ)‖ +
        ‖(w ^ 2)⁻¹ * ((s * (X + t) * Q ^ (-s / 2 - 1) : ℝ) : ℂ)‖
      ≤ (2 + s) * Q ^ (-s / 2) * Q ^ (-3 / 2 : ℝ) := by rw [ht1]; linarith
    _ ≤ 3 * max 1 (τ.im)⁻¹ * Q ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hQrpow_le (Real.rpow_nonneg hQt.le _) (by positivity))
          (Real.rpow_nonneg hQt.le _)

private lemma tsum_int_rowPhi_eq (τ : ℍ) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑' n : ℤ, rowPhi τ k s n) =
      (∫ t : ℝ, rowPhi τ k s t) +
        ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  have hint_phi : Integrable (rowPhi τ k s) :=
    (integrable_quad_rpow X hY (p := -(s + 2) / 2) (by linarith)).mono'
      (continuous_rowPhi τ k s).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (norm_rowPhi_eq τ k s t).le)
  have hint_rem : Integrable fun t : ℝ ↦ (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t := by
    refine ((integrable_quad_rpow X hY (p := -3 / 2) (by norm_num)).const_mul
        ((3 / 2) * max 1 (τ.im)⁻¹)).mono'
      ((Complex.continuous_ofReal.measurable.comp (measurable_periodicBernoulli 1)).mul
        (continuous_rowPhiDeriv τ k s).measurable).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |periodicBernoulli 1 t| * ‖rowPhiDeriv τ k s t‖
        ≤ (1 / 2) * (3 * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ)) :=
          mul_le_mul (abs_periodicBernoulli_one_le t) (norm_rowPhiDeriv_le τ k hs0 hs1 t)
            (norm_nonneg _) (by positivity)
      _ = (3 / 2) * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ) := by ring
  have hsum_int : Summable fun n : ℤ ↦ rowPhi τ k s n := by
    rcases hs0.eq_or_lt with rfl | hs_pos
    · exact (linear_right_summable (τ : ℂ) ((k : ℤ) + 1) (k := 2) le_rfl).congr fun n ↦ by
        simp [rowPhi]
    · exact (((finTwoArrowEquiv ℤ).symm.summable_iff.mpr
        (summable_heckeVecTerm τ hs_pos)).prod_factor ((k : ℤ) + 1)).congr
        fun n ↦ (rowPhi_int_eq τ k s n).symm
  have hsum_lim := hsum_int.hasSum.comp UpperHalfPlane.tendsto_finset_Icc_int_atTop
  have hneg_nat : Tendsto (fun N : ℕ ↦ ((-(N : ℤ) : ℤ) : ℝ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).congr fun N ↦ by simp
  have hpos_nat : Tendsto (fun N : ℕ ↦ ((N : ℤ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.congr fun N ↦ by simp
  have hphi_top : Tendsto (rowPhi τ k s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact ((tendsto_rpow_neg_atTop (by linarith : 0 < (s + 2) / 2)).comp
      (tendsto_quad_atTop X Y)).congr fun t ↦ by rw [Function.comp_apply, norm_rowPhi_eq, neg_div]
  have hphi_bot : Tendsto (rowPhi τ k s) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact ((tendsto_rpow_neg_atTop (by linarith : 0 < (s + 2) / 2)).comp
      (tendsto_quad_atBot X Y)).congr fun t ↦ by rw [Function.comp_apply, norm_rowPhi_eq, neg_div]
  have hend_lim : Tendsto
      (fun N : ℕ ↦ (rowPhi τ k s (-(N : ℤ) : ℤ) + rowPhi τ k s (N : ℤ)) / 2) atTop (𝓝 0) := by
    simpa using ((hphi_bot.comp hneg_nat).add (hphi_top.comp hpos_nat)).div_const (2 : ℂ)
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ (∫ x in ((-(N : ℤ) : ℤ) : ℝ)..((N : ℤ) : ℝ), rowPhi τ k s x) +
        (rowPhi τ k s (-(N : ℤ) : ℤ) + rowPhi τ k s (N : ℤ)) / 2 +
        ∫ x in ((-(N : ℤ) : ℤ) : ℝ)..((N : ℤ) : ℝ),
          (periodicBernoulli 1 x : ℂ) * rowPhiDeriv τ k s x)
      atTop (𝓝 ((∫ t : ℝ, rowPhi τ k s t) +
        ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t)) := by
    simpa only [add_zero] using
      ((intervalIntegral_tendsto_integral hint_phi hneg_nat hpos_nat).add hend_lim).add
        (intervalIntegral_tendsto_integral hint_rem hneg_nat hpos_nat)
  exact tendsto_nhds_unique hsum_lim (hrhs_lim.congr fun N ↦
    (sum_Icc_eq_integral_first_order_complex (by omega : -(N : ℤ) ≤ (N : ℤ))
      (continuous_rowPhi τ k s) (continuous_rowPhiDeriv τ k s) (hasDerivAt_rowPhi τ k s)).symm)

private lemma e2Summand_succ_eq_integral_rem (τ : ℍ) (k : ℕ) :
    e2Summand ((k : ℤ) + 1) τ =
      ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k 0 t := by
  have h := tsum_int_rowPhi_eq τ k le_rfl zero_le_one
  rw [integral_rowPhi_eq τ k le_rfl] at h
  simp only [zero_div, zero_mul, Complex.ofReal_zero, neg_zero, zero_add] at h
  rw [← h]; exact tsum_congr fun n ↦ by simp [eisSummand, rowPhi, zpow_neg, zpow_ofNat]

private lemma norm_integral_rem_le (τ : ℍ) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t‖ ≤
      ((3 / 2) * max 1 (τ.im)⁻¹ * π / τ.im ^ 2) * (((k : ℝ) + 1) ^ 2)⁻¹ := by
  set X : ℝ := ((k : ℝ) + 1) * τ.re
  set Y : ℝ := ((k : ℝ) + 1) * τ.im
  have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
  let B : ℝ → ℝ := fun t ↦
    (3 / 2) * max 1 (τ.im)⁻¹ * (Y ^ (-3 : ℝ) * (1 + ((X + t) / Y) ^ 2)⁻¹)
  have hB_int : Integrable B :=
    (((integrable_inv_one_add_sq.comp_div hY.ne').comp_add_left X).const_mul
      (Y ^ (-3 : ℝ))).const_mul _
  have hle : ∀ t : ℝ, ‖(periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t‖ ≤ B t := fun t ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hq := quad_rpow_le_inv_one_add_sq X hY (by norm_num : (-3 / 2 : ℝ) ≤ -1) t
    rw [show (2 : ℝ) * (-3 / 2 : ℝ) = -3 by ring] at hq
    calc |periodicBernoulli 1 t| * ‖rowPhiDeriv τ k s t‖
        ≤ (1 / 2) * (3 * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ)) :=
          mul_le_mul (abs_periodicBernoulli_one_le t) (norm_rowPhiDeriv_le τ k hs0 hs1 t)
            (norm_nonneg _) (by positivity)
      _ = (3 / 2) * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ) := by ring
      _ ≤ B t := mul_le_mul_of_nonneg_left hq (by positivity)
  refine (norm_integral_le_of_norm_le hB_int (Eventually.of_forall hle)).trans_eq ?_
  dsimp [B]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_add_left_eq_self (fun t : ℝ ↦ (1 + (t / Y) ^ 2)⁻¹) X,
    Measure.integral_comp_div (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) Y, abs_of_pos hY,
    smul_eq_mul, integral_univ_inv_one_add_sq]
  have hY3 : Y ^ (-3 : ℝ) * (Y * π) = π / Y ^ 2 := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
    field_simp [hY.ne']
  rw [hY3]; dsimp [Y]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [τ.im_ne_zero, hk]

private lemma summable_rem_majorant (τ : ℍ) :
    Summable fun k : ℕ ↦
      ((3 / 2) * max 1 (τ.im)⁻¹ * π / τ.im ^ 2) * (((k : ℝ) + 1) ^ 2)⁻¹ :=
  Summable.mul_left _ <|
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr
      fun k ↦ by push_cast; rfl

private lemma G2_eq_zero_add_two_mul_tsum_nat (τ : ℍ) :
    G2 τ = e2Summand 0 τ + 2 * ∑' k : ℕ, e2Summand ((k : ℤ) + 1) τ := by
  have hsum_nat : Summable fun k : ℕ ↦ e2Summand ((k : ℤ) + 1) τ :=
    Summable.of_norm_bounded (summable_rem_majorant τ) fun k ↦ by
      rw [e2Summand_succ_eq_integral_rem]; exact norm_integral_rem_le τ k le_rfl zero_le_one
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), e2Summand m τ)
      atTop (𝓝 (G2 τ)) := by
    have hs := hasSum_e2Summand_symmetricIcc τ
    rw [← G2_eq_tsum_cexp] at hs
    simpa only [HasSum, SummationFilter.symmetricIcc_eq_map_Icc_nat, tendsto_map'_iff,
      Function.comp_def] using hs
  refine tendsto_nhds_unique hlim1
    ((((hsum_nat.hasSum.comp tendsto_finset_range).const_mul 2).const_add (e2Summand 0 τ)).congr
      fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Finset.sum_Icc_of_even_eq_range (e2Summand_even τ), Finset.sum_range_succ',
    smul_add, nsmul_eq_mul, Nat.cast_zero, Nat.cast_ofNat]
  simp only [Nat.cast_add, Nat.cast_one]; ring

private lemma tendsto_tsum_integral_rem (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' k : ℕ, ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t)
      (𝓝[>] 0) (𝓝 (∑' k : ℕ, e2Summand ((k : ℤ) + 1) τ)) := by
  have hev : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hpt : ∀ k : ℕ, Tendsto
      (fun s : ℝ ↦ ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t)
      (𝓝[>] 0) (𝓝 (e2Summand ((k : ℤ) + 1) τ)) := fun k ↦ by
    rw [e2Summand_succ_eq_integral_rem]
    set X : ℝ := ((k : ℝ) + 1) * τ.re
    set Y : ℝ := ((k : ℝ) + 1) * τ.im
    have hY : 0 < Y := mul_pos (by positivity) τ.im_pos
    let B : ℝ → ℝ := fun t ↦ (3 / 2) * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ)
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun s ↦
        ((Complex.continuous_ofReal.measurable.comp (measurable_periodicBernoulli 1)).mul
          (continuous_rowPhiDeriv τ k s).measurable).aestronglyMeasurable)
      ?_ ((integrable_quad_rpow X hY (p := -3 / 2) (by norm_num)).const_mul _) ?_
    · filter_upwards [hev] with s hs
      refine Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |periodicBernoulli 1 t| * ‖rowPhiDeriv τ k s t‖
          ≤ (1 / 2) * (3 * max 1 (τ.im)⁻¹ * ((X + t) ^ 2 + Y ^ 2) ^ (-3 / 2 : ℝ)) :=
            mul_le_mul (abs_periodicBernoulli_one_le t)
              (norm_rowPhiDeriv_le τ k hs.1.le hs.2.le t) (norm_nonneg _) (by positivity)
        _ = B t := by dsimp [B]; ring
    · refine Eventually.of_forall fun t ↦ ?_
      have hQ_pos : 0 < (X + t) ^ 2 + Y ^ 2 := by positivity
      have hc1 : Continuous fun s : ℝ ↦ -s / 2 := (continuous_id.neg).div_const 2
      have hc2 : Continuous fun s : ℝ ↦ -s / 2 - 1 := hc1.sub continuous_const
      have hcont_s : Continuous fun s : ℝ ↦
          (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t := by
        refine continuous_const.mul (Continuous.sub (Continuous.mul continuous_const ?_)
          (Continuous.mul continuous_const ?_))
        · exact Complex.continuous_ofReal.comp ((Real.continuous_const_rpow hQ_pos.ne').comp hc1)
        · refine Complex.continuous_ofReal.comp (Continuous.mul ?_ ?_)
          · exact continuous_id.mul continuous_const
          · exact (Real.continuous_const_rpow hQ_pos.ne').comp hc2
      exact (hcont_s.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_tsum_of_dominated_convergence (summable_rem_majorant τ) hpt ?_
  filter_upwards [hev] with s hs k
  exact norm_integral_rem_le τ k hs.1.le hs.2.le

private lemma tendsto_integral_one_add_sq_rpow :
    Tendsto (fun s : ℝ ↦ ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2)) (𝓝[>] 0) (𝓝 π) := by
  rw [← integral_univ_inv_one_add_sq]
  have hev : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hc_base : Continuous fun u : ℝ ↦ 1 + u ^ 2 := continuous_const.add (continuous_pow 2)
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
    (Eventually.of_forall fun s ↦
      (hc_base.rpow_const fun u ↦ Or.inl (by positivity)).aestronglyMeasurable)
    ?_ integrable_inv_one_add_sq ?_
  · filter_upwards [hev] with s hs
    refine Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg u))
      (by linarith [hs.1])).trans_eq (Real.rpow_neg_one _)
  · refine Eventually.of_forall fun u ↦ ?_
    have hu_pos : 0 < 1 + u ^ 2 := by positivity
    have hcont : Continuous fun s : ℝ ↦ (1 + u ^ 2) ^ (-(s + 2) / 2) :=
      (Real.continuous_const_rpow hu_pos.ne').comp
        (((continuous_id.add continuous_const).neg).div_const 2)
    simpa only [zero_add, show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_tsum_succ_rpow :
    Tendsto (fun s : ℝ ↦ s * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-1 - s)) (𝓝[>] 0) (𝓝 1) := by
  have hc_add : Continuous fun s : ℝ ↦ 1 + s := continuous_const.add continuous_id
  have hshift : Tendsto (fun s : ℝ ↦ 1 + s) (𝓝[>] 0) (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hc_add.tendsto 0).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact mem_Ioi.mpr (by linarith)⟩
  refine (tendsto_sub_mul_tsum_nat_rpow.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [Function.comp_apply]
  rw [show (1 + s) - 1 = s by ring]
  congr 1
  have hsum_nat : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 + s) := by
    simpa [one_div, Real.rpow_neg (Nat.cast_nonneg _)] using
      Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + s)
  rw [hsum_nat.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : 1 + s ≠ 0),
    div_zero, zero_add]
  exact tsum_congr fun k ↦ by
    rw [Nat.cast_add, Nat.cast_one, one_div, ← Real.rpow_neg (by positivity)]; congr 1; ring

private lemma tendsto_tsum_integral_rowPhi (τ : ℍ) :
    Tendsto (fun s : ℝ ↦ ∑' k : ℕ, ∫ t : ℝ, rowPhi τ k s t) (𝓝[>] 0)
      (𝓝 (-((π / (2 * τ.im) : ℝ) : ℂ))) := by
  have h1 : Tendsto (fun s : ℝ ↦ 1 / (s + 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ 1 / (s + 2)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ ↦ (τ.im) ^ (-1 - s)) (𝓝[>] 0) (𝓝 ((τ.im)⁻¹)) := by
    have hc : Continuous fun s : ℝ ↦ (τ.im) ^ (-1 - s) :=
      (Real.continuous_const_rpow τ.im_ne_zero).comp (continuous_const.sub continuous_id)
    simpa [Real.rpow_neg_one] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_real : Tendsto (fun s : ℝ ↦ -(1 / (s + 2) * (τ.im) ^ (-1 - s) *
      (∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2)) * (s * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-1 - s))))
      (𝓝[>] 0) (𝓝 (-(π / (2 * τ.im)))) := by
    convert (((h1.mul h2).mul tendsto_integral_one_add_sq_rpow).mul
      tendsto_mul_tsum_succ_rpow).neg using 2; ring
  have hlim_c := (Complex.continuous_ofReal.tendsto _).comp hlim_real
  rw [Complex.ofReal_neg] at hlim_c
  refine hlim_c.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [Function.comp_apply]
  have hterm : ∀ k : ℕ, (∫ t : ℝ, rowPhi τ k s t) =
      ((( -(s / (s + 2) * (τ.im) ^ (-1 - s) * ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2)) *
          ((k : ℝ) + 1) ^ (-1 - s) : ℝ)) : ℂ) := fun k ↦ by
    rw [integral_rowPhi_eq τ k hs.le,
      Real.mul_rpow (by positivity : 0 ≤ (k : ℝ) + 1) τ.im_pos.le]
    push_cast; ring
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, tsum_mul_left]; push_cast; ring

private lemma hecke_tsum_decomp (τ : ℍ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.val 0 : ℂ) * (τ : ℂ) + v.val 1) ^ 2 *
          ((‖(v.val 0 : ℂ) * (τ : ℂ) + v.val 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      2 * riemannZeta ((2 : ℂ) + s) +
        2 * ((∑' k : ℕ, ∫ t : ℝ, rowPhi τ k s t) +
          ∑' k : ℕ, ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t) := by
  rw [tsum_subtype_eq_tsum_heckeVecTerm]
  have hprod : Summable fun p : ℤ × ℤ ↦ heckeVecTerm τ s ![p.1, p.2] :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_heckeVecTerm τ hs0)
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  simp only [finTwoArrowEquiv_symm_apply]
  rw [hprod.tsum_prod]
  let row : ℤ → ℂ := fun m ↦ ∑' n : ℤ, heckeVecTerm τ s ![m, n]
  have hrow_even : Function.Even row := fun m ↦ by
    dsimp [row]; rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change heckeVecTerm τ s ![-m, -n] = heckeVecTerm τ s ![m, n]
    have hzero_iff : (![-m, -n] : Fin 2 → ℤ) = 0 ↔ (![m, n] : Fin 2 → ℤ) = 0 := by
      rw [pair_vec_eq_zero_iff, pair_vec_eq_zero_iff, neg_eq_zero, neg_eq_zero]
    by_cases hv : (![m, n] : Fin 2 → ℤ) = 0
    · simp [heckeVecTerm, hv, hzero_iff.mpr hv]
    · simp only [heckeVecTerm, hv, mt hzero_iff.mp hv, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_neg]
      rw [show -(m : ℂ) * (τ : ℂ) + -(n : ℂ) = -((m : ℂ) * (τ : ℂ) + n) by ring, neg_sq, norm_neg]
  have hint_even : (∑' m : ℤ, row m) = row 0 + 2 * ∑' k : ℕ, row ((k : ℤ) + 1) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hrow_even hprod.prod,
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ row k)]; simp [Nat.cast_add, Nat.cast_one]
  rw [show (∑' m : ℤ, ∑' n : ℤ, heckeVecTerm τ s ![m, n]) = ∑' m : ℤ, row m from rfl, hint_even]
  have h0_eq : row 0 = 2 * riemannZeta ((2 : ℂ) + s) := by
    dsimp [row]
    have h0_ev : Function.Even (fun n : ℤ ↦ heckeVecTerm τ s ![0, n]) := fun n ↦ by
      dsimp only
      by_cases hn : n = 0
      · simp [hn]
      · have h1 : (![0, n] : Fin 2 → ℤ) ≠ 0 := fun h ↦ hn ((pair_vec_eq_zero_iff _ _).mp h).2
        have h2 : (![0, -n] : Fin 2 → ℤ) ≠ 0 :=
          fun h ↦ hn (neg_eq_zero.mp ((pair_vec_eq_zero_iff _ _).mp h).2)
        simp [heckeVecTerm, h1, h2]
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat h0_ev (hprod.prod_factor 0),
      show heckeVecTerm τ s ![0, 0] = 0 by
        simp [heckeVecTerm, (pair_vec_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩],
      zero_add, nsmul_eq_mul, Nat.cast_ofNat,
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ heckeVecTerm τ s ![0, k]),
      zeta_eq_tsum_one_div_nat_add_one_cpow (s := (2 : ℂ) + s) (by simp; linarith)]
    congr 1; refine tsum_congr fun k ↦ ?_
    have hk_ne : (![0, ((k + 1 : ℕ) : ℤ)] : Fin 2 → ℤ) ≠ 0 :=
      fun h ↦ by have h0 := (pair_vec_eq_zero_iff _ _).mp h; omega
    simp only [heckeVecTerm, hk_ne, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, Complex.norm_natCast]
    rw [nat_succ_cpow_two_add k s, one_div]
  have hk_eq : ∀ k : ℕ, row ((k : ℤ) + 1) = (∫ t : ℝ, rowPhi τ k s t) +
      ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t := fun k ↦ by
    rw [← tsum_int_rowPhi_eq τ k hs0.le hs1.le]
    exact tsum_congr fun n ↦ (rowPhi_int_eq τ k s n).symm
  have hsum1 : Summable fun k : ℕ ↦ ∫ t : ℝ, rowPhi τ k s t := by
    have h1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-1 - s) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + s))).congr fun k ↦ by
        rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity)]; congr 1; ring
    refine (Complex.ofRealCLM.summable (h1.mul_left (-(s / (s + 2) * (τ.im) ^ (-1 - s) *
      ∫ u : ℝ, (1 + u ^ 2) ^ (-(s + 2) / 2))))).congr fun k ↦ ?_
    rw [integral_rowPhi_eq τ k hs0.le, Real.mul_rpow (by positivity : 0 ≤ (k : ℝ) + 1) τ.im_pos.le]
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hsum2 : Summable fun k : ℕ ↦ ∫ t : ℝ, (periodicBernoulli 1 t : ℂ) * rowPhiDeriv τ k s t :=
    Summable.of_norm_bounded (summable_rem_majorant τ)
      fun k ↦ norm_integral_rem_le τ k hs0.le hs1.le
  rw [h0_eq, tsum_congr hk_eq, hsum1.tsum_add hsum2]

private lemma tendsto_riemannZeta_two_add :
    Tendsto (fun s : ℝ ↦ riemannZeta ((2 : ℂ) + s)) (𝓝[>] 0) (𝓝 (riemannZeta 2)) := by
  have hd : DifferentiableAt ℂ riemannZeta 2 := differentiableAt_riemannZeta (by norm_num)
  have hc_inner : Continuous fun s : ℝ ↦ (2 : ℂ) + s :=
    continuous_const.add Complex.continuous_ofReal
  have hc0 : Tendsto (fun s : ℝ ↦ (2 : ℂ) + s) (𝓝 0) (𝓝 2) := by simpa using hc_inner.tendsto 0
  exact (hd.continuousAt.tendsto.comp hc0).mono_left nhdsWithin_le_nhds

/-- **Hecke's trick for the weight-$2$ Eisenstein series**: as $s \to 0^+$, the radially damped
lattice series $\sum_{(m, n) \neq (0, 0)} (m\tau + n)^{-2} |m\tau + n|^{-s}$ converges to the
non-holomorphic modular form $G_2(\tau) - \pi / \mathrm{Im}\,\tau$. -/
theorem tendsto_tsum_hecke_G2 (τ : ℍ) :
    Tendsto (fun s : ℝ ↦ ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.val 0 : ℂ) * (τ : ℂ) + v.val 1) ^ 2 *
          ((‖(v.val 0 : ℂ) * (τ : ℂ) + v.val 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 (G2 τ - π / (τ.im : ℂ))) := by
  have hrow0 : Tendsto (fun s : ℝ ↦ 2 * riemannZeta ((2 : ℂ) + s)) (𝓝[>] 0)
      (𝓝 (e2Summand 0 τ)) := by
    rw [e2Summand_zero_eq_two_riemannZeta_two]; exact tendsto_riemannZeta_two_add.const_mul 2
  have hall := hrow0.add
    (((tendsto_tsum_integral_rowPhi τ).add (tendsto_tsum_integral_rem τ)).const_mul 2)
  have htarget : e2Summand 0 τ +
      2 * (-((π / (2 * τ.im) : ℝ) : ℂ) + ∑' k : ℕ, e2Summand ((k : ℤ) + 1) τ) =
      G2 τ - π / (τ.im : ℂ) := by
    rw [G2_eq_zero_add_two_mul_tsum_nat τ]
    have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
    push_cast; field_simp [him]; ring
  rw [htarget] at hall
  refine hall.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using (hecke_tsum_decomp τ hs.1 hs.2).symm

/-- **Hecke's trick along coprime rays (`gammaSet 1 1 0`)**: as $s \to 0^+$,
$\sum_{\mathrm{gcd}(m, n) = 1} (m\tau + n)^{-2} |m\tau + n|^{-s} \to
\bigl(G_2(\tau) - \pi / \mathrm{Im}\,\tau\bigr) / \zeta(2)$. -/
theorem tendsto_tsum_hecke_G2_gammaSet (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' u : gammaSet 1 1 0,
        (((u.val 0 : ℂ) * (τ : ℂ) + u.val 1) ^ 2 *
          ((‖(u.val 0 : ℂ) * (τ : ℂ) + u.val 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 ((G2 τ - π / (τ.im : ℂ)) / riemannZeta 2)) := by
  have hzeta2_ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  refine ((tendsto_tsum_hecke_G2 τ).div tendsto_riemannZeta_two_add hzeta2_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_riemannZeta_two_add.eventually_ne hzeta2_ne] with s (hs : 0 < s) hzne
  dsimp only [Pi.div_apply]
  rw [tsum_hecke_G2_eq_riemannZeta_mul_gammaSet τ hs, mul_div_cancel_left₀ _ hzne]

/-- **Coprime-ray $k^{-2}$ Hecke limit**: as $s \to 0^+$,
$\sum_{k = 0}^{\infty} \sum_{\mathrm{gcd}(m, n) = 1}
((k + 1)^2 (m\tau + n)^2 |m\tau + n|^s)^{-1} \to G_2(\tau) - \pi / \mathrm{Im}\,\tau$. -/
theorem tendsto_tsum_nat_gammaSet_hecke_G2 (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' k : ℕ, ∑' u : gammaSet 1 1 0,
        (((k : ℂ) + 1) ^ 2 * ((u.val 0 : ℂ) * (τ : ℂ) + u.val 1) ^ 2 *
          ((‖(u.val 0 : ℂ) * (τ : ℂ) + u.val 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 (G2 τ - π / (τ.im : ℂ))) := by
  have hzeta2_ne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hzeta2_sum : (∑' k : ℕ, (((k : ℂ) + 1) ^ 2)⁻¹) = riemannZeta 2 := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := (2 : ℂ)) (by norm_num)]
    exact tsum_congr fun k ↦ by simp [one_div, cpow_ofNat]
  have hmul := (tendsto_tsum_hecke_G2_gammaSet τ).const_mul (riemannZeta 2)
  rw [mul_div_cancel₀ _ hzeta2_ne] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
  rw [← hzeta2_sum, ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun _ ↦ by rw [← mul_inv, mul_assoc]

/-! ### Part 4: Exact Gaussian Lattice Evaluations at $\tau = i$ -/

/-- At the Gaussian point $\tau = i \in \mathbb{H}$, the holomorphic weight-$2$ Eisenstein series
evaluates to $G_2(i) = \pi$. -/
@[simp, grind =]
theorem G2_I : G2 UpperHalfPlane.I = π := by
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    change (-Complex.I)⁻¹ = Complex.I
    simp
  have hS := G2_S_transform UpperHalfPlane.I
  rw [hSI, UpperHalfPlane.coe_I, Complex.I_sq,
    mul_div_cancel_right₀ (-2 * (π : ℂ)) Complex.I_ne_zero] at hS
  linear_combination hS / 2

/-- At the Gaussian point $\tau = i \in \mathbb{H}$, the normalized holomorphic weight-$2$
Eisenstein series evaluates to $E_2(i) = 3 / \pi$. -/
@[simp, grind =]
theorem E2_I : E2 UpperHalfPlane.I = 3 / π := by
  simp only [E2, Pi.smul_apply, smul_eq_mul, G2_I, riemannZeta_two]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Nonvanishing of the holomorphic weight-$2$ Eisenstein series at the Gaussian point:
$E_2(i) = 3 / \pi \neq 0$. -/
theorem E2_I_ne_zero : E2 UpperHalfPlane.I ≠ 0 := by
  rw [E2_I]; exact div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- At the Gaussian point $\tau = i \in \mathbb{H}$, the radially regularized Hecke limit vanishes
($G_2(i) - \pi / \mathrm{Im}\,i = 0$), strictly separating the non-holomorphic Hecke limit from
the conditional holomorphic series $G_2(i) = \pi \neq 0$. -/
theorem tendsto_tsum_hecke_G2_I :
    Tendsto (fun s : ℝ ↦ ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.val 0 : ℂ) * Complex.I + v.val 1) ^ 2 *
          ((‖(v.val 0 : ℂ) * Complex.I + v.val 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
  simpa [G2_I] using tendsto_tsum_hecke_G2 UpperHalfPlane.I

end EisensteinSeries

namespace ModularForm

/-- At the Gaussian point $\tau = i \in \mathbb{H}$, Ramanujan's completed weight-$2$ Eisenstein
series $E_2^\star(i)$ vanishes. -/
@[grind =]
theorem E2Star_I : E2Star UpperHalfPlane.I = 0 := by rw [E2Star_apply, EisensteinSeries.E2_I]; simp

end ModularForm

namespace UpperHalfPlane

/-- Exact quasi-periods of the Gaussian lattice $\mathbb{Z}i + \mathbb{Z}$:
$\eta_2(i) = \pi$ and $\eta_1(i) = -\pi i$. -/
theorem quasiPeriod_I_one_and_coe :
    UpperHalfPlane.I.periodPair.quasiPeriod ⟨1, UpperHalfPlane.I.one_mem_lattice_periodPair⟩ = π ∧
      UpperHalfPlane.I.periodPair.quasiPeriod
        ⟨Complex.I, UpperHalfPlane.I.coe_mem_lattice_periodPair⟩ = -π * Complex.I := by
  refine ⟨by rw [quasiPeriod_one_eq_G2, EisensteinSeries.G2_I], ?_⟩
  have h := quasiPeriod_coe_eq_G2_mul_sub UpperHalfPlane.I
  rw [EisensteinSeries.G2_I] at h; exact h.trans (by rw [UpperHalfPlane.coe_I]; ring)

end UpperHalfPlane

end
