module

public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis

import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Quadratic Duplication, Half-Period Addition, and Small-Argument Asymptotics for Mumford Theta

This module establishes the quadratic duplication identities, half-period addition and product
formulas, and small-`τ` asymptotics along the positive imaginary axis for Mumford's four
classical Jacobi theta functions $\theta_{00}, \theta_{01}, \theta_{10}, \theta_{11}$.

## Main declarations

- **Quadratic duplication identities**:
  `PaperLib.UpperHalfPlane.theta00_sq_add_theta01_sq_eq`,
  `PaperLib.UpperHalfPlane.theta00_sq_add_theta01_sq`,
  `PaperLib.UpperHalfPlane.theta00_sq_sub_theta01_sq_eq`,
  `PaperLib.UpperHalfPlane.theta00_sq_sub_theta01_sq`,
  `PaperLib.UpperHalfPlane.theta10_sq_add_theta11_sq_eq`,
  `PaperLib.UpperHalfPlane.theta10_sq_add_theta11_sq`,
  `PaperLib.UpperHalfPlane.theta10_sq_sub_theta11_sq_eq`,
  `PaperLib.UpperHalfPlane.theta10_sq_sub_theta11_sq`.
- **Half-tau bilinear and duplication identities**:
  `PaperLib.UpperHalfPlane.theta00_mul_theta01_eq`,
  `PaperLib.UpperHalfPlane.theta00_mul_theta01_eq_eta`,
  `PaperLib.UpperHalfPlane.theta11_mul_theta10_eq`,
  `PaperLib.UpperHalfPlane.theta10_mul_theta11_eq_eta`,
  `PaperLib.UpperHalfPlane.theta01_two_mul_theta11_two`,
  `PaperLib.UpperHalfPlane.theta00_two_mul_theta10_two`,
  `PaperLib.UpperHalfPlane.theta11_half_mul_theta10_half_sub`,
  `PaperLib.UpperHalfPlane.theta11_half_mul_theta10_zero`,
  `PaperLib.UpperHalfPlane.theta10_half_mul_theta01_mul_theta11`,
  `PaperLib.UpperHalfPlane.theta11_two_mul_mul_eta_cube`.
- **Small-$\tau$ asymptotics along the positive imaginary axis ($\mathcal{N}_{>0}(0)$)**:
  `PaperLib.UpperHalfPlane.isEquivalent_theta00_resToImagAxis`,
  `PaperLib.UpperHalfPlane.isEquivalent_theta01_resToImagAxis`,
  `PaperLib.UpperHalfPlane.isEquivalent_theta10_resToImagAxis`,
  `PaperLib.UpperHalfPlane.isEquivalent_theta11_resToImagAxis`.
- **Concrete non-vacuity witnesses at $\tau = i$**:
  `PaperLib.UpperHalfPlane.theta00_sq_add_theta01_sq_I_zero`,
  `PaperLib.UpperHalfPlane.theta11_half_mul_theta10_zero_I`.

## References

* Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{sl}(2|1)$ and $\widehat{osp}(3|2)$*, arXiv:2305.08618 (2023) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Asymptotics Complex Filter Topology
open scoped ModularForm Real UpperHalfPlane

namespace PaperLib.UpperHalfPlane

open _root_.UpperHalfPlane hiding I

/-! ### Parity Decomposition and Absolute Summability Helpers -/

private def intProdParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl (u, v) => (u + v, u - v)
    | .inr (u, v) => (u + v + 1, u - v)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then .inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else .inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv
    | .inl (u, v) => by
      have h : (u + v + (u - v)) % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]; omega
    | .inr (u, v) => by
      have h : (u + v + 1 + (u - v)) % 2 ≠ 0 := by omega
      simp only [h, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]; omega
  right_inv
    | (m, n) => by by_cases h : (m + n) % 2 = 0 <;> simp [h] <;> omega

private lemma hasSum_intProd_parity {F : ℤ × ℤ → ℂ} {s s₁ s₂ : ℂ} (hF : Summable F)
    (hFs : HasSum F s) (h1 : HasSum (fun q ↦ F (intProdParityEquiv (.inl q))) s₁)
    (h2 : HasSum (fun q ↦ F (intProdParityEquiv (.inr q))) s₂) : s = s₁ + s₂ := by
  have hcomp : Summable fun q : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦ F (intProdParityEquiv q) :=
    (Equiv.summable_iff intProdParityEquiv).mpr hF
  rw [← hFs.tsum_eq, ← intProdParityEquiv.tsum_eq F]
  change (∑' q : (ℤ × ℤ) ⊕ (ℤ × ℤ), F (intProdParityEquiv q)) = s₁ + s₂
  rw [Summable.tsum_sum (hcomp.comp_injective Sum.inl_injective)
    (hcomp.comp_injective Sum.inr_injective), h1.tsum_eq, h2.tsum_eq]

private lemma summable_norm_jacobiThetaChar (a b : ℂ) (τ : ℍ) (z : ℂ) :
    Summable fun n : ℤ ↦
      ‖cexp (π * Complex.I * ((n : ℂ) + a) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + a) * (z + b))‖ := by
  let C : ℝ := ‖cexp (π * Complex.I * a ^ 2 * (τ : ℂ) + 2 * π * Complex.I * a * (z + b))‖
  have hbound := (summable_pow_mul_jacobiTheta₂_term_bound
    |(z + a * (τ : ℂ) + b).im| τ.im_pos 0).mul_left C
  simp only [pow_zero, one_mul] at hbound
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have heq : cexp (π * Complex.I * ((n : ℂ) + a) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + a) * (z + b)) =
      cexp (π * Complex.I * a ^ 2 * (τ : ℂ) + 2 * π * Complex.I * a * (z + b)) *
        jacobiTheta₂_term n (z + a * (τ : ℂ) + b) τ := by
    rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; ring
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_jacobiTheta₂_term_le τ.im_pos (le_refl |(z + a * (τ : ℂ) + b).im|) le_rfl n)
    (norm_nonneg _)

private lemma summable_norm_theta00 (τ : ℍ) (z : ℂ) : Summable fun n : ℤ ↦
    ‖cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (n : ℂ) * z)‖ := by
  simpa using summable_norm_jacobiThetaChar 0 0 τ z

private lemma summable_norm_theta01 (τ : ℍ) (z : ℂ) : Summable fun n : ℤ ↦
    ‖cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (n : ℂ) * (z + 1 / 2))‖ := by
  simpa using summable_norm_jacobiThetaChar 0 (1 / 2) τ z

private lemma summable_norm_theta10 (τ : ℍ) (z : ℂ) : Summable fun n : ℤ ↦
    ‖cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * z)‖ := by
  simpa using summable_norm_jacobiThetaChar (1 / 2) 0 τ z

private lemma summable_norm_theta11 (τ : ℍ) (z : ℂ) : Summable fun n : ℤ ↦
    ‖cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))‖ := by
  simpa using summable_norm_jacobiThetaChar (1 / 2) (1 / 2) τ z

private lemma neg_one_zpow_two_mul_complex (k : ℤ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [zpow_mul]; norm_num

private lemma neg_one_zpow_two_mul_add_one_complex (k : ℤ) : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num), neg_one_zpow_two_mul_complex]; norm_num

private lemma neg_one_zpow_sub_complex (a b : ℤ) :
    (-1 : ℂ) ^ (a - b) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b := by
  have h : (-1 : ℂ) ^ (-b) = (-1 : ℂ) ^ b := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), h]

private lemma cexp_theta01_factor (n : ℤ) :
    cexp (2 * π * Complex.I * (n : ℂ) * (1 / 2 : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show 2 * π * Complex.I * (n : ℂ) * (1 / 2 : ℂ) = (n : ℂ) * (π * Complex.I) by ring,
    exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma cexp_theta01_term_eq (τ : ℍ) (z : ℂ) (n : ℤ) :
    cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (n : ℂ) * (z + 1 / 2)) =
      (-1 : ℂ) ^ n *
        cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (n : ℂ) * z) := by
  rw [mul_add, ← add_assoc, Complex.exp_add, cexp_theta01_factor]; ring

private lemma cexp_theta11_factor (n : ℤ) :
    cexp (2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ)) = Complex.I * (-1 : ℂ) ^ n := by
  rw [show 2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (1 / 2 : ℂ) =
      π / 2 * Complex.I + (n : ℂ) * (π * Complex.I) by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I, exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma cexp_theta11_term_eq (τ : ℍ) (z : ℂ) (n : ℤ) :
    cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) =
      Complex.I * (-1 : ℂ) ^ n * cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * z) := by
  rw [mul_add, ← add_assoc, Complex.exp_add, cexp_theta11_factor]; ring

/-! ### Four Quadratic Duplication Identities -/

private def theta00SqPair (τ : ℍ) (z ε : ℂ) (p : ℤ × ℤ) : ℂ :=
  (1 + ε * (-1 : ℂ) ^ (p.1 + p.2)) *
    (cexp (π * Complex.I * (p.1 : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (p.1 : ℂ) * z) *
     cexp (π * Complex.I * (p.2 : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (p.2 : ℂ) * z))

private lemma hasSum_theta00SqPair (τ : ℍ) (z ε : ℂ) :
    HasSum (theta00SqPair τ z ε) (theta00 τ z ^ 2 + ε * theta01 τ z ^ 2) := by
  let f00 : ℤ → ℂ := fun n ↦
    cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (n : ℂ) * z)
  let f01 : ℤ → ℂ := fun n ↦
    cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (n : ℂ) * (z + 1 / 2))
  have h00_prod : HasSum (fun p : ℤ × ℤ ↦ f00 p.1 * f00 p.2) (theta00 τ z ^ 2) := by
    rw [sq]; exact (hasSum_theta00 τ z).mul (hasSum_theta00 τ z)
      (summable_mul_of_summable_norm (summable_norm_theta00 τ z) (summable_norm_theta00 τ z))
  have h01_prod : HasSum (fun p : ℤ × ℤ ↦ f01 p.1 * f01 p.2) (theta01 τ z ^ 2) := by
    rw [sq]; exact (hasSum_theta01 τ z).mul (hasSum_theta01 τ z)
      (summable_mul_of_summable_norm (summable_norm_theta01 τ z) (summable_norm_theta01 τ z))
  refine (h00_prod.add (h01_prod.mul_left ε)).congr_fun fun p ↦ ?_
  simp only [theta00SqPair, f01, f00, cexp_theta01_term_eq]
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring

/-- Quadratic duplication identity:
$\theta_{00}(\tau, z)^2 + \theta_{01}(\tau, z)^2 =
2\,\theta_{00}(2\tau, 0)\,\theta_{00}(2\tau, 2z)$. -/
theorem theta00_sq_add_theta01_sq_eq (τ : ℍ) (z : ℂ) :
    theta00 τ z ^ 2 + theta01 τ z ^ 2 =
      2 * theta00 (scalePos 2 two_pos τ) 0 * theta00 (scalePos 2 two_pos τ) (2 * z) := by
  let τ2 := scalePos 2 two_pos τ
  have hF_sum : HasSum (theta00SqPair τ z 1) (theta00 τ z ^ 2 + theta01 τ z ^ 2) := by
    simpa only [one_mul] using hasSum_theta00SqPair τ z 1
  have heven : HasSum (fun q ↦ theta00SqPair τ z 1 (intProdParityEquiv (.inl q)))
      (2 * theta00 τ2 0 * theta00 τ2 (2 * z)) := by
    have hprod := ((hasSum_theta00 τ2 (2 * z)).mul (hasSum_theta00 τ2 0)
      (summable_mul_of_summable_norm (summable_norm_theta00 τ2 (2 * z))
        (summable_norm_theta00 τ2 0))).mul_left (2 : ℂ)
    rw [show (2 : ℂ) * (theta00 τ2 (2 * z) * theta00 τ2 0) =
        2 * theta00 τ2 0 * theta00 τ2 (2 * z) by ring] at hprod
    refine hprod.congr_fun fun ⟨k, l⟩ ↦ ?_
    simp only [theta00SqPair, intProdParityEquiv, Equiv.coe_fn_mk, one_mul,
      show k + l + (k - l) = 2 * k by ring, neg_one_zpow_two_mul_complex,
      ← Complex.exp_add, τ2, coe_scalePos]
    rw [show (π * Complex.I * (k : ℂ) ^ 2 * ((2 : ℝ) * (τ : ℂ)) +
          2 * π * Complex.I * (k : ℂ) * (2 * z)) +
          (π * Complex.I * (l : ℂ) ^ 2 * ((2 : ℝ) * (τ : ℂ)) + 2 * π * Complex.I * (l : ℂ) * 0) =
        (π * Complex.I * (↑(k + l) : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (↑(k + l) : ℂ) * z) +
          (π * Complex.I * (↑(k - l) : ℂ) ^ 2 * (τ : ℂ) +
            2 * π * Complex.I * (↑(k - l) : ℂ) * z) by push_cast; ring]; ring
  have hodd : HasSum (fun q ↦ theta00SqPair τ z 1 (intProdParityEquiv (.inr q))) 0 := by
    refine hasSum_zero.congr_fun fun ⟨k, l⟩ ↦ ?_
    simp only [theta00SqPair, intProdParityEquiv, Equiv.coe_fn_mk, one_mul,
      show k + l + 1 + (k - l) = 2 * k + 1 by ring, neg_one_zpow_two_mul_add_one_complex,
      add_neg_cancel, zero_mul]
  rw [hasSum_intProd_parity hF_sum.summable hF_sum heven hodd, add_zero]

private lemma two_mul_theta00_two_zero_eq (τ : ℍ) :
    2 * theta00 (scalePos 2 two_pos τ) 0 =
      2 * η (2 * (τ : ℂ)) * (η (2 * (τ : ℂ)) ^ 2 / (η (τ : ℂ) * η (4 * (τ : ℂ)))) ^ 2 := by
  have hη1 : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hη2 : η (2 * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simpa using τ.im_pos)
  have hη4 : η (4 * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simpa using τ.im_pos)
  have h := theta00_zero_eq_eta (scalePos 2 two_pos τ)
  simp only [coe_scalePos, show ((2 : ℝ) : ℂ) = 2 by norm_num,
    show 2 * (τ : ℂ) / 2 = (τ : ℂ) by ring, show 2 * (2 * (τ : ℂ)) = 4 * (τ : ℂ) by ring] at h
  rw [h]; field_simp [hη1, hη2, hη4]

private lemma two_mul_theta10_two_zero_eq (τ : ℍ) :
    2 * theta10 (scalePos 2 two_pos τ) 0 =
      4 * η (2 * (τ : ℂ)) * (η (4 * (τ : ℂ)) / η (2 * (τ : ℂ))) ^ 2 := by
  have hη2 : η (2 * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simpa using τ.im_pos)
  have h := theta10_zero_eq_eta (scalePos 2 two_pos τ)
  simp only [coe_scalePos, show ((2 : ℝ) : ℂ) = 2 by norm_num,
    show 2 * (2 * (τ : ℂ)) = 4 * (τ : ℂ) by ring] at h
  rw [h]; field_simp [hη2]; ring

/-- Dedekind-eta evaluation of $\theta_{00}(\tau, z)^2 + \theta_{01}(\tau, z)^2$. -/
theorem theta00_sq_add_theta01_sq (τ : ℍ) (z : ℂ) :
    theta00 τ z ^ 2 + theta01 τ z ^ 2 =
      2 * η (2 * (τ : ℂ)) * (η (2 * (τ : ℂ)) ^ 2 / (η (τ : ℂ) * η (4 * (τ : ℂ)))) ^ 2 *
        theta00 (scalePos 2 two_pos τ) (2 * z) := by
  rw [theta00_sq_add_theta01_sq_eq, two_mul_theta00_two_zero_eq]

/-- Quadratic duplication identity:
$\theta_{00}(\tau, z)^2 - \theta_{01}(\tau, z)^2 =
2\,\theta_{10}(2\tau, 0)\,\theta_{10}(2\tau, 2z)$. -/
theorem theta00_sq_sub_theta01_sq_eq (τ : ℍ) (z : ℂ) :
    theta00 τ z ^ 2 - theta01 τ z ^ 2 =
      2 * theta10 (scalePos 2 two_pos τ) 0 * theta10 (scalePos 2 two_pos τ) (2 * z) := by
  let τ2 := scalePos 2 two_pos τ
  have hF_sum : HasSum (theta00SqPair τ z (-1)) (theta00 τ z ^ 2 - theta01 τ z ^ 2) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hasSum_theta00SqPair τ z (-1)
  have heven : HasSum (fun q ↦ theta00SqPair τ z (-1) (intProdParityEquiv (.inl q))) 0 := by
    refine hasSum_zero.congr_fun fun ⟨k, l⟩ ↦ ?_
    simp only [theta00SqPair, intProdParityEquiv, Equiv.coe_fn_mk,
      show k + l + (k - l) = 2 * k by ring, neg_one_zpow_two_mul_complex,
      mul_one, add_neg_cancel, zero_mul]
  have hodd : HasSum (fun q ↦ theta00SqPair τ z (-1) (intProdParityEquiv (.inr q)))
      (2 * theta10 τ2 0 * theta10 τ2 (2 * z)) := by
    have hprod := ((hasSum_theta10 τ2 (2 * z)).mul (hasSum_theta10 τ2 0)
      (summable_mul_of_summable_norm (summable_norm_theta10 τ2 (2 * z))
        (summable_norm_theta10 τ2 0))).mul_left (2 : ℂ)
    rw [show (2 : ℂ) * (theta10 τ2 (2 * z) * theta10 τ2 0) =
        2 * theta10 τ2 0 * theta10 τ2 (2 * z) by ring] at hprod
    refine hprod.congr_fun fun ⟨k, l⟩ ↦ ?_
    simp only [theta00SqPair, intProdParityEquiv, Equiv.coe_fn_mk,
      show k + l + 1 + (k - l) = 2 * k + 1 by ring, neg_one_zpow_two_mul_add_one_complex,
      ← Complex.exp_add, τ2, coe_scalePos]
    rw [show (π * Complex.I * ((k : ℂ) + 1 / 2) ^ 2 * ((2 : ℝ) * (τ : ℂ)) +
          2 * π * Complex.I * ((k : ℂ) + 1 / 2) * (2 * z)) +
          (π * Complex.I * ((l : ℂ) + 1 / 2) ^ 2 * ((2 : ℝ) * (τ : ℂ)) +
            2 * π * Complex.I * ((l : ℂ) + 1 / 2) * 0) =
        (π * Complex.I * (↑(k + l + 1) : ℂ) ^ 2 * (τ : ℂ) +
            2 * π * Complex.I * (↑(k + l + 1) : ℂ) * z) +
          (π * Complex.I * (↑(k - l) : ℂ) ^ 2 * (τ : ℂ) +
            2 * π * Complex.I * (↑(k - l) : ℂ) * z) by push_cast; ring]; ring
  rw [hasSum_intProd_parity hF_sum.summable hF_sum heven hodd, zero_add]

/-- Dedekind-eta evaluation of $\theta_{00}(\tau, z)^2 - \theta_{01}(\tau, z)^2$. -/
theorem theta00_sq_sub_theta01_sq (τ : ℍ) (z : ℂ) :
    theta00 τ z ^ 2 - theta01 τ z ^ 2 =
      4 * η (2 * (τ : ℂ)) * (η (4 * (τ : ℂ)) / η (2 * (τ : ℂ))) ^ 2 *
        theta10 (scalePos 2 two_pos τ) (2 * z) := by
  rw [theta00_sq_sub_theta01_sq_eq, two_mul_theta10_two_zero_eq]

private lemma exp_half_tau_sq_eq (τ : ℍ) (z : ℂ) :
    cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) ^ 2 =
      cexp (-π * Complex.I * ((scalePos 2 two_pos τ : ℍ) : ℂ) / 4 - π * Complex.I * (2 * z)) := by
  rw [← exp_natCast_mul, coe_scalePos]; congr 1; push_cast; ring

private lemma neg_I_mul_sq (E x : ℂ) : (-Complex.I * E * x) ^ 2 = -(E ^ 2 * x ^ 2) := by
  calc (-Complex.I * E * x) ^ 2 = Complex.I ^ 2 * (E ^ 2 * x ^ 2) := by ring
    _ = -(E ^ 2 * x ^ 2) := by rw [Complex.I_sq]; ring

/-- Quadratic duplication identity:
$\theta_{10}(\tau, z)^2 + \theta_{11}(\tau, z)^2 =
2\,\theta_{10}(2\tau, 0)\,\theta_{00}(2\tau, 2z)$. -/
theorem theta10_sq_add_theta11_sq_eq (τ : ℍ) (z : ℂ) :
    theta10 τ z ^ 2 + theta11 τ z ^ 2 =
      2 * theta10 (scalePos 2 two_pos τ) 0 * theta00 (scalePos 2 two_pos τ) (2 * z) := by
  let τ2 := scalePos 2 two_pos τ
  have hshift := theta00_sq_sub_theta01_sq_eq τ (z + (τ : ℂ) / 2)
  rw [theta00_add_half_tau, theta01_add_half_tau,
    show 2 * (z + (τ : ℂ) / 2) = 2 * z + (τ2 : ℂ) / 2 by
      simp only [τ2, coe_scalePos]; push_cast; ring,
    theta10_add_half_tau, neg_I_mul_sq, ← exp_half_tau_sq_eq τ z] at hshift
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.exp_ne_zero (-π * Complex.I * (τ : ℂ) / 4 -
    π * Complex.I * z)))
  linear_combination hshift

/-- Dedekind-eta evaluation of $\theta_{10}(\tau, z)^2 + \theta_{11}(\tau, z)^2$. -/
theorem theta10_sq_add_theta11_sq (τ : ℍ) (z : ℂ) :
    theta10 τ z ^ 2 + theta11 τ z ^ 2 =
      4 * η (2 * (τ : ℂ)) * (η (4 * (τ : ℂ)) / η (2 * (τ : ℂ))) ^ 2 *
        theta00 (scalePos 2 two_pos τ) (2 * z) := by
  rw [theta10_sq_add_theta11_sq_eq, two_mul_theta10_two_zero_eq]

/-- Quadratic duplication identity:
$\theta_{10}(\tau, z)^2 - \theta_{11}(\tau, z)^2 =
2\,\theta_{00}(2\tau, 0)\,\theta_{10}(2\tau, 2z)$. -/
theorem theta10_sq_sub_theta11_sq_eq (τ : ℍ) (z : ℂ) :
    theta10 τ z ^ 2 - theta11 τ z ^ 2 =
      2 * theta00 (scalePos 2 two_pos τ) 0 * theta10 (scalePos 2 two_pos τ) (2 * z) := by
  let τ2 := scalePos 2 two_pos τ
  have hshift := theta00_sq_add_theta01_sq_eq τ (z + (τ : ℂ) / 2)
  rw [theta00_add_half_tau, theta01_add_half_tau,
    show 2 * (z + (τ : ℂ) / 2) = 2 * z + (τ2 : ℂ) / 2 by
      simp only [τ2, coe_scalePos]; push_cast; ring,
    theta00_add_half_tau, neg_I_mul_sq, ← exp_half_tau_sq_eq τ z] at hshift
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.exp_ne_zero (-π * Complex.I * (τ : ℂ) / 4 -
    π * Complex.I * z)))
  linear_combination hshift

/-- Dedekind-eta evaluation of $\theta_{10}(\tau, z)^2 - \theta_{11}(\tau, z)^2$. -/
theorem theta10_sq_sub_theta11_sq (τ : ℍ) (z : ℂ) :
    theta10 τ z ^ 2 - theta11 τ z ^ 2 =
      2 * η (2 * (τ : ℂ)) * (η (2 * (τ : ℂ)) ^ 2 / (η (τ : ℂ) * η (4 * (τ : ℂ)))) ^ 2 *
        theta10 (scalePos 2 two_pos τ) (2 * z) := by
  rw [theta10_sq_sub_theta11_sq_eq, two_mul_theta00_two_zero_eq]

/-! ### Half-Tau Bilinear and Duplication Identities -/

/-- Multiplicative duplication identity:
$\theta_{00}(\tau, z)\,\theta_{01}(\tau, z) =
\theta_{01}(2\tau, 0)\,\theta_{01}(2\tau, 2z)$. -/
theorem theta00_mul_theta01_eq (τ : ℍ) (z : ℂ) :
    theta00 τ z * theta01 τ z =
      theta01 (scalePos 2 two_pos τ) 0 * theta01 (scalePos 2 two_pos τ) (2 * z) := by
  let τ2 := scalePos 2 two_pos τ
  let f00 : ℤ → ℂ := fun n ↦
    cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (n : ℂ) * z)
  let f01 : ℤ → ℂ := fun n ↦
    cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (n : ℂ) * (z + 1 / 2))
  let F : ℤ × ℤ → ℂ := fun p ↦ f00 p.1 * f01 p.2
  have hF_sum : HasSum F (theta00 τ z * theta01 τ z) :=
    (hasSum_theta00 τ z).mul (hasSum_theta01 τ z)
      (summable_mul_of_summable_norm (summable_norm_theta00 τ z) (summable_norm_theta01 τ z))
  have heven : HasSum (fun q ↦ F (intProdParityEquiv (.inl q)))
      (theta01 τ2 0 * theta01 τ2 (2 * z)) := by
    have hprod := (hasSum_theta01 τ2 (2 * z)).mul (hasSum_theta01 τ2 0)
      (summable_mul_of_summable_norm (summable_norm_theta01 τ2 (2 * z))
        (summable_norm_theta01 τ2 0))
    rw [mul_comm (theta01 τ2 (2 * z))] at hprod
    refine hprod.congr_fun fun ⟨k, l⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk, f01, f00, cexp_theta01_term_eq]
    have hpow := neg_one_zpow_sub_complex k l
    have hexp : cexp (π * Complex.I * (↑(k + l) : ℂ) ^ 2 * (τ : ℂ) +
          2 * π * Complex.I * (↑(k + l) : ℂ) * z) *
          cexp (π * Complex.I * (↑(k - l) : ℂ) ^ 2 * (τ : ℂ) +
            2 * π * Complex.I * (↑(k - l) : ℂ) * z) =
        cexp (π * Complex.I * (k : ℂ) ^ 2 * (τ2 : ℂ) + 2 * π * Complex.I * (k : ℂ) * (2 * z)) *
          cexp (π * Complex.I * (l : ℂ) ^ 2 * (τ2 : ℂ) + 2 * π * Complex.I * (l : ℂ) * 0) := by
      simp only [← Complex.exp_add, τ2, coe_scalePos]; congr 1; push_cast; ring
    rw [hpow]; linear_combination (-1 : ℂ) ^ k * (-1 : ℂ) ^ l * hexp
  have hodd_sum : Summable fun q : ℤ × ℤ ↦ F (intProdParityEquiv (.inr q)) :=
    ((Equiv.summable_iff intProdParityEquiv).mpr hF_sum.summable).comp_injective Sum.inr_injective
  have hodd : HasSum (fun q ↦ F (intProdParityEquiv (.inr q))) 0 := by
    let swap : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q ↦ (q.1, -q.2 - 1), invFun := fun q ↦ (q.1, -q.2 - 1)
        left_inv := fun ⟨_, _⟩ ↦ by simp only [Prod.mk.injEq, true_and]; omega
        right_inv := fun ⟨_, _⟩ ↦ by simp only [Prod.mk.injEq, true_and]; omega }
    have hneg : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) =
        -(∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q))) := by
      conv_lhs => rw [← swap.tsum_eq (fun q ↦ F (intProdParityEquiv (.inr q)))]
      rw [← tsum_neg]; refine tsum_congr fun ⟨k, l⟩ ↦ ?_
      simp only [F, intProdParityEquiv, swap, Equiv.coe_fn_mk, f01, f00, cexp_theta01_term_eq]
      have hsign : (-1 : ℂ) ^ (k + l + 1) = -((-1 : ℂ) ^ (k - l)) := by
        rw [show k + l + 1 = (k - l) + (2 * l + 1) by ring,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_two_mul_add_one_complex]; ring
      rw [show k + (-l - 1) + 1 = k - l by ring, show k - (-l - 1) = k + l + 1 by ring, hsign]
      ring
    have htsum0 : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) = 0 :=
      (mul_eq_zero.mp (by linear_combination hneg :
        (2 : ℂ) * ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) = 0)).resolve_left two_ne_zero
    rw [← htsum0]; exact hodd_sum.hasSum
  rw [hasSum_intProd_parity hF_sum.summable hF_sum heven hodd, add_zero]

/-- Multiplicative duplication identity:
$\theta_{11}(\tau, z)\,\theta_{10}(\tau, z) =
\theta_{01}(2\tau, 0)\,\theta_{11}(2\tau, 2z)$. -/
theorem theta11_mul_theta10_eq (τ : ℍ) (z : ℂ) :
    theta11 τ z * theta10 τ z =
      theta01 (scalePos 2 two_pos τ) 0 * theta11 (scalePos 2 two_pos τ) (2 * z) := by
  let τ2 := scalePos 2 two_pos τ
  have hshift := theta00_mul_theta01_eq τ (z + (τ : ℂ) / 2)
  rw [theta00_add_half_tau, theta01_add_half_tau,
    show 2 * (z + (τ : ℂ) / 2) = 2 * z + (τ2 : ℂ) / 2 by
      simp only [τ2, coe_scalePos]; push_cast; ring,
    theta01_add_half_tau, ← exp_half_tau_sq_eq τ z] at hshift
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (pow_ne_zero 2 (Complex.exp_ne_zero (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z))))
  linear_combination hshift

/-- Half-tau bilinear addition identity:
$\theta_{11}(\tau/2, u)\,\theta_{10}(\tau/2, v) -
\theta_{10}(\tau/2, u)\,\theta_{11}(\tau/2, v) =
2\,\theta_{01}(\tau, u + v)\,\theta_{11}(\tau, u - v)$. -/
theorem theta11_half_mul_theta10_half_sub (τ : ℍ) (u v : ℂ) :
    theta11 (scalePos (1 / 2) (by norm_num) τ) u *
        theta10 (scalePos (1 / 2) (by norm_num) τ) v -
      theta10 (scalePos (1 / 2) (by norm_num) τ) u *
        theta11 (scalePos (1 / 2) (by norm_num) τ) v =
      2 * theta01 τ (u + v) * theta11 τ (u - v) := by
  let τh := scalePos (1 / 2) (by norm_num) τ
  let g10 : ℂ → ℤ → ℂ := fun w n ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τh : ℂ) +
    2 * π * Complex.I * ((n : ℂ) + 1 / 2) * w)
  let g11 : ℂ → ℤ → ℂ := fun w n ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τh : ℂ) +
    2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (w + 1 / 2))
  let F : ℤ × ℤ → ℂ := fun p ↦ g11 u p.1 * g10 v p.2 - g10 u p.1 * g11 v p.2
  have hF_sum : HasSum F (theta11 τh u * theta10 τh v - theta10 τh u * theta11 τh v) :=
    ((hasSum_theta11 τh u).mul (hasSum_theta10 τh v)
      (summable_mul_of_summable_norm (summable_norm_theta11 τh u) (summable_norm_theta10 τh v))).sub
    ((hasSum_theta10 τh u).mul (hasSum_theta11 τh v)
      (summable_mul_of_summable_norm (summable_norm_theta10 τh u) (summable_norm_theta11 τh v)))
  have hF_eq : ∀ p : ℤ × ℤ,
      F p = Complex.I * ((-1 : ℂ) ^ p.1 - (-1 : ℂ) ^ p.2) * (g10 u p.1 * g10 v p.2) := fun p ↦ by
    simp only [F, g11, g10, cexp_theta11_term_eq]; ring
  have heven : HasSum (fun q ↦ F (intProdParityEquiv (.inl q))) 0 := by
    refine hasSum_zero.congr_fun fun ⟨k, l⟩ ↦ ?_
    simp only [hF_eq, intProdParityEquiv, Equiv.coe_fn_mk]
    rw [show k + l = (k - l) + 2 * l by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      neg_one_zpow_two_mul_complex, mul_one, sub_self, mul_zero, zero_mul]
  have hodd : HasSum (fun q ↦ F (intProdParityEquiv (.inr q)))
      (2 * theta01 τ (u + v) * theta11 τ (u - v)) := by
    have hprod := ((hasSum_theta01 τ (u + v)).mul (hasSum_theta11 τ (u - v))
      (summable_mul_of_summable_norm (summable_norm_theta01 τ (u + v))
        (summable_norm_theta11 τ (u - v)))).mul_left (2 : ℂ)
    rw [show (2 : ℂ) * (theta01 τ (u + v) * theta11 τ (u - v)) =
        2 * theta01 τ (u + v) * theta11 τ (u - v) by ring] at hprod
    let eShift : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)
    rw [← eShift.hasSum_iff] at hprod
    refine hprod.congr_fun fun ⟨k, l⟩ ↦ ?_
    have hpow : (-1 : ℂ) ^ (k + l + 1) - (-1 : ℂ) ^ (k - l) =
        2 * (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ l := by
      have h1 : (-1 : ℂ) ^ (k + l + 1) = (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ l := by
        rw [show k + l + 1 = (k + 1) + l by ring, zpow_add₀ (by norm_num)]
      have h2 : (-1 : ℂ) ^ (k - l) = -((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ l) := by
        rw [show k - l = (k + 1) + l + (-2 * l - 1) by ring, zpow_add₀ (by norm_num),
          show (-2 * l - 1 : ℤ) = 2 * (-l - 1) + 1 by ring,
          neg_one_zpow_two_mul_add_one_complex, zpow_add₀ (by norm_num)]; ring
      rw [h1, h2]; ring
    have hexp : g10 u (k + l + 1) * g10 v (k - l) =
        cexp (π * Complex.I * ((k : ℂ) + 1) ^ 2 * (τ : ℂ) +
            2 * π * Complex.I * ((k : ℂ) + 1) * (u + v)) *
          cexp (π * Complex.I * ((l : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
            2 * π * Complex.I * ((l : ℂ) + 1 / 2) * (u - v)) := by
      simp only [g10, ← Complex.exp_add, τh, coe_scalePos]; congr 1; push_cast; ring
    simp only [Function.comp_def, eShift, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight,
      Equiv.coe_refl, id_eq, hF_eq, intProdParityEquiv, Equiv.coe_fn_mk, cexp_theta01_term_eq,
      cexp_theta11_term_eq]
    push_cast; rw [hpow, hexp]; ring
  rw [hasSum_intProd_parity hF_sum.summable hF_sum heven hodd, zero_add]

/-- Specialization of the half-tau bilinear identity at $v = 0$:
$\theta_{11}(\tau/2, w)\,\theta_{10}(\tau/2, 0) =
2\,\theta_{01}(\tau, w)\,\theta_{11}(\tau, w)$. -/
theorem theta11_half_mul_theta10_zero (τ : ℍ) (w : ℂ) :
    theta11 (scalePos (1 / 2) (by norm_num) τ) w *
        theta10 (scalePos (1 / 2) (by norm_num) τ) 0 =
      2 * theta01 τ w * theta11 τ w := by
  have h := theta11_half_mul_theta10_half_sub τ w 0
  simp only [theta11_zero, mul_zero, sub_zero, add_zero] at h; exact h

/-- Dedekind-eta form of the $2$-isogeny product identity:
$\theta_{00}(\tau, z)\,\theta_{01}(\tau, z) =
\frac{\eta(\tau)^2}{\eta(2\tau)}\,\theta_{01}(2\tau, 2z)$. -/
theorem theta00_mul_theta01_eq_eta (τ : ℍ) (z : ℂ) :
    theta00 τ z * theta01 τ z =
      (η (τ : ℂ) ^ 2 / η (2 * (τ : ℂ))) * theta01 (scalePos 2 two_pos τ) (2 * z) := by
  rw [theta00_mul_theta01_eq, theta01_zero_eq_eta, coe_scalePos,
    show ((2 : ℝ) : ℂ) * (τ : ℂ) = 2 * (τ : ℂ) by push_cast; rfl,
    show 2 * (τ : ℂ) / 2 = (τ : ℂ) by ring]

/-- Dedekind-eta form of the $2$-isogeny product identity:
$\theta_{10}(\tau, z)\,\theta_{11}(\tau, z) =
\frac{\eta(\tau)^2}{\eta(2\tau)}\,\theta_{11}(2\tau, 2z)$. -/
theorem theta10_mul_theta11_eq_eta (τ : ℍ) (z : ℂ) :
    theta10 τ z * theta11 τ z =
      (η (τ : ℂ) ^ 2 / η (2 * (τ : ℂ))) * theta11 (scalePos 2 two_pos τ) (2 * z) := by
  rw [mul_comm, theta11_mul_theta10_eq, theta01_zero_eq_eta, coe_scalePos,
    show ((2 : ℝ) : ℂ) * (τ : ℂ) = 2 * (τ : ℂ) by push_cast; rfl,
    show 2 * (τ : ℂ) / 2 = (τ : ℂ) by ring]

/-- Dual $2$-isogeny product identity:
$\theta_{01}(2\tau, z)\,\theta_{11}(2\tau, z) =
\frac{\eta(2\tau)^2}{\eta(\tau)}\,\theta_{11}(\tau, z)$. -/
theorem theta01_two_mul_theta11_two (τ : ℍ) (z : ℂ) :
    theta01 (scalePos 2 two_pos τ) z * theta11 (scalePos 2 two_pos τ) z =
      (η (2 * (τ : ℂ)) ^ 2 / η (τ : ℂ)) * theta11 τ z := by
  have h := theta11_half_mul_theta10_zero (scalePos 2 two_pos τ) z
  have hhalf : scalePos (1 / 2) (by norm_num) (scalePos 2 two_pos τ) = τ := by
    rw [scalePos_scalePos]; ext; simp
  rw [hhalf, theta10_zero_eq_eta] at h
  linear_combination -h / 2

/-- Dual $2$-isogeny product identity:
$\theta_{00}(2\tau, z)\,\theta_{10}(2\tau, z) =
\frac{\eta(2\tau)^2}{\eta(\tau)}\,\theta_{10}(\tau, z)$. -/
theorem theta00_two_mul_theta10_two (τ : ℍ) (z : ℂ) :
    theta00 (scalePos 2 two_pos τ) z * theta10 (scalePos 2 two_pos τ) z =
      (η (2 * (τ : ℂ)) ^ 2 / η (τ : ℂ)) * theta10 τ z := by
  have h := theta01_two_mul_theta11_two τ (z + 1 / 2)
  rw [theta01_add_half, theta11_add_half, theta11_add_half] at h
  linear_combination -h

private lemma scalePos_half_two (τ : ℍ) :
    scalePos 2 two_pos (scalePos (1 / 2) (by norm_num) τ) = τ := by
  rw [scalePos_scalePos]; ext; simp

/-- Half-tau triple product identity:
$\theta_{10}(\tau/2, w)\,\theta_{01}(\tau, w)\,\theta_{11}(\tau, w) =
\eta(\tau)\,\eta(\tau/2)\,\theta_{11}(\tau, 2w)$. -/
theorem theta10_half_mul_theta01_mul_theta11 (τ : ℍ) (w : ℂ) :
    theta10 (scalePos (1 / 2) (by norm_num) τ) w * theta01 τ w * theta11 τ w =
      η (τ : ℂ) * η ((τ : ℂ) / 2) * theta11 τ (2 * w) := by
  have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hηh : η ((τ : ℂ) / 2) ≠ 0 := ModularForm.eta_ne_zero (by simpa using τ.im_pos)
  have h1 := theta11_mul_theta10_eq (scalePos (1 / 2) (by norm_num) τ) w
  rw [scalePos_half_two] at h1
  have h2 := theta11_half_mul_theta10_zero τ w
  have h01 : theta01 τ 0 = η ((τ : ℂ) / 2) ^ 2 / η (τ : ℂ) := theta01_zero_eq_eta τ
  have h10 : theta10 (scalePos (1 / 2) (by norm_num) τ) 0 =
      2 * η (τ : ℂ) ^ 2 / η ((τ : ℂ) / 2) := by
    have h := theta10_zero_eq_eta (scalePos (1 / 2) (by norm_num) τ)
    rw [coe_scalePos, show ((1 / 2 : ℝ) : ℂ) * (τ : ℂ) = (τ : ℂ) / 2 by push_cast; ring,
      show 2 * ((τ : ℂ) / 2) = (τ : ℂ) by ring] at h
    exact h
  have hmul : 2 * (theta10 (scalePos (1 / 2) (by norm_num) τ) w * theta01 τ w * theta11 τ w) =
      2 * (η (τ : ℂ) * η ((τ : ℂ) / 2) * theta11 τ (2 * w)) := by
    calc 2 * (theta10 (scalePos (1 / 2) (by norm_num) τ) w * theta01 τ w * theta11 τ w)
        = theta10 (scalePos (1 / 2) (by norm_num) τ) w * (2 * theta01 τ w * theta11 τ w) := by ring
      _ = (theta11 (scalePos (1 / 2) (by norm_num) τ) w *
            theta10 (scalePos (1 / 2) (by norm_num) τ) w) *
            theta10 (scalePos (1 / 2) (by norm_num) τ) 0 := by rw [← h2]; ring
      _ = 2 * (η (τ : ℂ) * η ((τ : ℂ) / 2) * theta11 τ (2 * w)) := by
          rw [h1, h01, h10]; field_simp [hη, hηh]
  exact mul_left_cancel₀ two_ne_zero hmul

/-- Classical duplication formula connecting $\theta_{11}(\tau, 2z)$ and the product of all four
Mumford theta functions:
$\eta(\tau)^3\,\theta_{11}(\tau, 2z) =
\theta_{00}(\tau, z)\,\theta_{01}(\tau, z)\,\theta_{10}(\tau, z)\,\theta_{11}(\tau, z)$. -/
theorem theta11_two_mul_mul_eta_cube (τ : ℍ) (z : ℂ) :
    η (τ : ℂ) ^ 3 * theta11 τ (2 * z) =
      theta00 τ z * theta01 τ z * theta10 τ z * theta11 τ z := by
  by_cases h2z : theta11 τ (2 * z) = 0
  · rw [h2z, mul_zero]
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp ((theta11_eq_zero_iff τ (2 * z)).mp h2z)
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
    have hz : z = (m : ℂ) / 2 * (τ : ℂ) + (n : ℂ) / 2 := by linear_combination -hmn / 2
    have hlat : ∀ (a b r s : ℤ),
        (m : ℂ) = 2 * (a : ℂ) + (r : ℂ) → (n : ℂ) = 2 * (b : ℂ) + (s : ℂ) →
        z + (r : ℂ) * ((τ : ℂ) / 2) + (s : ℂ) * (1 / 2) ∈ τ.periodPair.lattice :=
      fun a b r s hm hn ↦ PeriodPair.mem_lattice.mpr ⟨a + r, b + s, by
        simp only [periodPair_ω₁, periodPair_ω₂, mul_one]; rw [hz, hm, hn]; push_cast; ring⟩
    rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
      rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · have h11 : theta11 τ z = 0 := (theta11_eq_zero_iff τ z).mpr (by
        simpa using hlat (m / 2) (n / 2) 0 0 (by exact_mod_cast (by omega : m = 2 * (m / 2) + 0))
          (by exact_mod_cast (by omega : n = 2 * (n / 2) + 0)))
      simp [h11]
    · have h10 : theta10 τ z = 0 := (theta10_eq_zero_iff τ z).mpr (by
        simpa using hlat (m / 2) (n / 2) 0 1 (by exact_mod_cast (by omega : m = 2 * (m / 2) + 0))
          (by exact_mod_cast (by omega : n = 2 * (n / 2) + 1)))
      simp [h10]
    · have h01 : theta01 τ z = 0 := (theta01_eq_zero_iff τ z).mpr (by
        simpa using hlat (m / 2) (n / 2) 1 0 (by exact_mod_cast (by omega : m = 2 * (m / 2) + 1))
          (by exact_mod_cast (by omega : n = 2 * (n / 2) + 0)))
      simp [h01]
    · have h00 : theta00 τ z = 0 := (theta00_eq_zero_iff τ z).mpr (by
        have h := hlat (m / 2) (n / 2) 1 1 (by exact_mod_cast (by omega : m = 2 * (m / 2) + 1))
          (by exact_mod_cast (by omega : n = 2 * (n / 2) + 1))
        simpa only [Int.cast_one, one_mul] using by convert h using 1; ring)
      simp [h00]
  · have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
    have hηh : η ((τ : ℂ) / 2) ≠ 0 := ModularForm.eta_ne_zero (by simpa using τ.im_pos)
    have hA := theta10_half_mul_theta01_mul_theta11 τ z
    have hB := theta10_half_mul_theta01_mul_theta11 τ (z + 1 / 2)
    rw [theta10_add_half, theta01_add_half, theta11_add_half,
      show 2 * (z + 1 / 2) = 2 * z + 1 by ring, theta11_add_one] at hB
    have hprod_half := theta11_mul_theta10_eq (scalePos (1 / 2) (by norm_num) τ) z
    rw [scalePos_half_two, theta01_zero_eq_eta] at hprod_half
    have hmul : (η ((τ : ℂ) / 2) ^ 2 / η (τ : ℂ) * theta11 τ (2 * z)) *
          (theta00 τ z * theta01 τ z * theta10 τ z * theta11 τ z) =
        (η (τ : ℂ) * η ((τ : ℂ) / 2) * theta11 τ (2 * z)) *
          (η (τ : ℂ) * η ((τ : ℂ) / 2) * theta11 τ (2 * z)) := by
      rw [← hprod_half]; linear_combination -(congrArg₂ (· * ·) hA hB)
    have hmul' := congrArg (η (τ : ℂ) * ·) hmul
    field_simp [hη, hηh] at hmul'; exact hmul'.symm

/-! ### Small-`τ` Asymptotics Along the Positive Imaginary Axis -/

private lemma modular_S_smul_imag_inv {t : ℝ} (ht : 0 < t) :
    ModularGroup.S • (⟨Complex.I * (t⁻¹ : ℝ), by simpa using inv_pos.mpr ht⟩ : ℍ) =
      ⟨Complex.I * t, by simpa using ht⟩ := by
  ext1
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [modular_S_smul, coe_mk, inv_neg, Complex.ofReal_inv]
  field_simp [Complex.I_ne_zero, ht0]; rw [Complex.I_sq]

private lemma neg_I_mul_imag_cpow_neg_half (t : ℝ) :
    (-Complex.I * (Complex.I * (t : ℂ))) ^ (-(1 / 2 : ℂ)) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private lemma neg_I_mul_imag_inv_cpow_half {t : ℝ} (ht : 0 < t) :
    (-Complex.I * (Complex.I * ((t⁻¹ : ℝ) : ℂ))) ^ (1 / 2 : ℂ) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have h1 : (-Complex.I * (Complex.I * ((t⁻¹ : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      ((t⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow (inv_pos.mpr ht).le]
  have h2 : (t : ℂ) ^ (-(1 / 2 : ℂ)) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow ht.le]
  rw [h1, h2, Real.inv_rpow ht.le, Real.rpow_neg ht.le]

private lemma tendsto_tsum_pair_zero {F : ℝ → ℤ → ℂ} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ k : ℕ,
      ‖F T (k + 1) + F T (-(k + 2))‖ ≤ 2 * Real.exp (-(c * T)) ^ (k + 1)) :
    Tendsto (fun T : ℝ ↦ ∑' k : ℕ, (F T (k + 1) + F T (-(k + 2)))) atTop (𝓝 0) := by
  let r : ℝ → ℝ := fun T ↦ Real.exp (-(c * T))
  have hr0 : Tendsto r atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).congr fun T ↦ by simp [neg_mul])
  have hgeom : Tendsto (fun T : ℝ ↦ 2 * r T / (1 - r T)) atTop (𝓝 0) := by
    have h := (hr0.const_mul 2).div (tendsto_const_nhds.sub hr0) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    change Tendsto (fun T : ℝ ↦ 2 * r T / (1 - r T)) atTop (𝓝 (2 * 0 / (1 - 0))) at h
    simpa only [mul_zero, sub_zero, div_one] using h
  refine squeeze_zero_norm' ?_ hgeom
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with T hT hT0
  have hr_nonneg : 0 ≤ r T := (Real.exp_pos _).le
  have hr_lt : r T < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hsum_geom : Summable fun k : ℕ ↦ 2 * r T ^ (k + 1) := by
    simpa only [pow_succ'] using
      ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (r T)).mul_left 2
  have hnorm_sum : Summable fun k : ℕ ↦ ‖F T (k + 1) + F T (-(k + 2))‖ :=
    hsum_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hT
  calc ‖∑' k : ℕ, (F T (k + 1) + F T (-(k + 2)))‖
      ≤ ∑' k : ℕ, ‖F T (k + 1) + F T (-(k + 2))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, 2 * r T ^ (k + 1) := hnorm_sum.tsum_le_tsum hT hsum_geom
    _ = 2 * r T / (1 - r T) := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt]; ring

private lemma tsum_int_split_pair {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = (f 0 + f (-1)) + ∑' k : ℕ, (f (k + 1) + f (-(k + 2))) := by
  have hnat : HasSum (fun n : ℕ ↦ f n + f (-(n + 1))) (∑' n : ℤ, f n) :=
    hf.hasSum.nat_add_neg_add_one
  rw [← hnat.tsum_eq, hnat.summable.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, neg_add_rev]
  congr 1; refine tsum_congr fun k ↦ ?_; congr 1; push_cast; ring_nf

private lemma cexp_imag_linear_re (x y : ℂ) (hx : x.im = 0) :
    (2 * π * Complex.I * x * y).re = -2 * π * x.re * y.im := by
  set r : ℝ := x.re
  have hx' : x = (r : ℂ) := Complex.ext rfl hx
  have hreal : (2 * π * Complex.I * x : ℂ) = ((2 * π * r : ℝ) : ℂ) * Complex.I := by
    rw [hx', Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [hreal, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]; ring

private lemma norm_exp_imag_quad (x : ℂ) (T : ℝ) (y : ℂ) (hx : x.im = 0) :
    ‖cexp (π * Complex.I * x ^ 2 * (Complex.I * (T : ℂ)) + 2 * π * Complex.I * x * y)‖ =
      Real.exp (-π * x.re ^ 2 * T - 2 * π * x.re * y.im) := by
  rw [Complex.norm_exp, Complex.add_re]
  set r : ℝ := x.re
  have hx' : x = (r : ℂ) := Complex.ext rfl hx
  have hre1 : (π * Complex.I * x ^ 2 * (Complex.I * (T : ℂ))).re = -π * r ^ 2 * T := by
    have h : π * Complex.I * x ^ 2 * (Complex.I * (T : ℂ)) = ((-π * r ^ 2 * T : ℝ) : ℂ) := by
      rw [hx']; push_cast; linear_combination (π * (r : ℂ) ^ 2 * (T : ℂ)) * Complex.I_sq
    rw [h, Complex.ofReal_re]
  dsimp only [r] at hre1 ⊢; rw [hre1, cexp_imag_linear_re x y hx]; ring_nf

private lemma tendsto_theta0_tail (a : ℂ) (b : ℝ) :
    Tendsto (fun t : ℝ ↦
      ∑' n : ℤ, cexp (π * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((t⁻¹ : ℝ) : ℂ)) +
        2 * π * Complex.I * (n : ℂ) * (-a + (b : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let F : ℝ → ℤ → ℂ := fun T n ↦
    cexp (π * Complex.I * (n : ℂ) ^ 2 * (Complex.I * (T : ℂ)) +
      2 * π * Complex.I * (n : ℂ) * (-a + (b : ℂ)))
  suffices hT : Tendsto (fun T : ℝ ↦ ∑' n : ℤ, F T n) atTop (𝓝 1) from
    hT.comp tendsto_inv_nhdsGT_zero
  have hnormF : ∀ (T : ℝ) (n : ℤ),
      ‖F T n‖ = Real.exp (-π * (n : ℝ) ^ 2 * T + 2 * π * (n : ℝ) * a.im) := fun T n ↦ by
    simpa [F, Complex.ofReal_im, sub_eq_add_neg] using
      norm_exp_imag_quad (n : ℂ) T (-a + (b : ℂ)) (Complex.intCast_im n)
  have hsplit : ∀ᶠ T : ℝ in atTop,
      ∑' n : ℤ, F T n = (F T 0 + F T (-1)) + ∑' k : ℕ, (F T (k + 1) + F T (-(k + 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hs : Summable (F T) := by
      simpa [F] using summable_jacobiThetaChar 0 (b : ℂ) ⟨Complex.I * (T : ℂ), by simpa using hT⟩
        (-a)
    exact tsum_int_split_pair hs
  have hm1 : Tendsto (fun T : ℝ ↦ F T (-1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [hnormF _ (-1)]
    exact Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg
      (by norm_num [Real.pi_pos] : -π * ((-1 : ℤ) : ℝ) ^ 2 < 0)).atBot_add tendsto_const_nhds)
  have htail : Tendsto (fun T : ℝ ↦ ∑' k : ℕ, (F T (k + 1) + F T (-(k + 2)))) atTop (𝓝 0) := by
    refine tendsto_tsum_pair_zero (by positivity : 0 < π / 2) ?_
    filter_upwards [eventually_ge_atTop (4 * |a.im| + 1)] with T hT k
    have hT0 : 0 < T := by linarith [abs_nonneg a.im]
    have hk1_sq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by exact_mod_cast Nat.succ_pos k]
    have hk2 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
    have hk2_sq : (k : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [hk1_sq]
    have h_aim : ∀ m : ℝ, 0 ≤ m → 2 * π * m * |a.im| ≤ π / 2 * m * T := fun m hm ↦ by
      have h := mul_le_mul_of_nonneg_left (by linarith : 4 * |a.im| ≤ T)
        (by positivity : 0 ≤ π / 2 * m); linarith
    have h1 : ‖F T (k + 1)‖ ≤ Real.exp (-(π / 2 * T)) ^ (k + 1) := by
      rw [hnormF T (k + 1 : ℤ), ← Real.exp_natCast_mul, Real.exp_le_exp]
      have hsq := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk1_sq Real.pi_pos.le) hT0.le
      have him := mul_le_mul_of_nonneg_left (le_abs_self a.im) (by positivity : 0 ≤ 2 * π * (k + 1))
      have hb := h_aim ((k : ℝ) + 1) (by linarith); push_cast; linarith
    have h2 : ‖F T (-(k + 2))‖ ≤ Real.exp (-(π / 2 * T)) ^ (k + 1) := by
      rw [hnormF T (-(k + 2 : ℤ)), ← Real.exp_natCast_mul, Real.exp_le_exp]
      have hsq := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk2_sq Real.pi_pos.le) hT0.le
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk2 (by positivity : 0 ≤ π / 2)) hT0.le
      have him : -(2 * π * ((k : ℝ) + 2) * a.im) ≤ 2 * π * ((k : ℝ) + 2) * |a.im| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs a.im) (by positivity)
      have hb := h_aim ((k : ℝ) + 2) (by linarith); push_cast; linarith
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hlim : Tendsto (fun T : ℝ ↦ (F T 0 + F T (-1)) +
      ∑' k : ℕ, (F T (k + 1) + F T (-(k + 2)))) atTop (𝓝 1) := by
    simpa [show ∀ T : ℝ, F T 0 = 1 from fun T ↦ by simp [F]] using
      (tendsto_const_nhds.add hm1).add htail
  exact hlim.congr' (hsplit.mono fun T h ↦ h.symm)

private lemma tendsto_theta1_tail (a : ℂ) (b : ℝ) :
    Tendsto (fun t : ℝ ↦
      ∑' n : ℤ, cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * ((t⁻¹ : ℝ) : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + (b : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (cexp (π * Complex.I * (-a + (b : ℂ))) + cexp (-π * Complex.I * (-a + (b : ℂ))))) := by
  let F : ℝ → ℤ → ℂ := fun T n ↦
    cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * (T : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + (b : ℂ)))
  suffices hT : Tendsto (fun T : ℝ ↦ ∑' n : ℤ, F T n) atTop
      (𝓝 (cexp (π * Complex.I * (-a + (b : ℂ))) + cexp (-π * Complex.I * (-a + (b : ℂ))))) from
    hT.comp tendsto_inv_nhdsGT_zero
  have hnormF : ∀ (T : ℝ) (n : ℤ),
      ‖F T n‖ = Real.exp (-π * (n : ℝ) * ((n : ℝ) + 1) * T +
        2 * π * ((n : ℝ) + 1 / 2) * a.im) := fun T n ↦ by
    rw [Complex.norm_exp, Complex.add_re]
    have hre1 : (-π * (n : ℂ) * ((n : ℂ) + 1) * (T : ℂ)).re = -π * (n : ℝ) * ((n : ℝ) + 1) * T := by
      have h : (-π * (n : ℂ) * ((n : ℂ) + 1) * (T : ℂ)) =
          ((-π * (n : ℝ) * ((n : ℝ) + 1) * T : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    have hre2 := cexp_imag_linear_re ((n : ℂ) + 1 / 2) (-a + (b : ℂ)) (by simp)
    simp only [Complex.add_re, Complex.intCast_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.add_im, Complex.neg_im, Complex.ofReal_im, add_zero] at hre2
    rw [hre1, hre2]; ring_nf
  have hsplit : ∀ᶠ T : ℝ in atTop,
      ∑' n : ℤ, F T n = (F T 0 + F T (-1)) + ∑' k : ℕ, (F T (k + 1) + F T (-(k + 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine tsum_int_split_pair ?_
    have h0 := (summable_jacobiThetaChar (1 / 2) (b : ℂ)
      ⟨Complex.I * (T : ℂ), by simpa using hT⟩ (-a)).mul_left (cexp (π * (T : ℂ) / 4))
    refine h0.congr fun n ↦ ?_; rw [← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have htail : Tendsto (fun T : ℝ ↦ ∑' k : ℕ, (F T (k + 1) + F T (-(k + 2)))) atTop (𝓝 0) := by
    refine tendsto_tsum_pair_zero Real.pi_pos ?_
    filter_upwards [eventually_ge_atTop (4 * |a.im| + 1)] with T hT k
    have hT0 : 0 < T := by linarith [abs_nonneg a.im]
    have hquad1 : 2 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hquad2 : ((k : ℝ) + 1) + 1 / 2 ≤ 2 * ((k : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hq_bound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hquad1 Real.pi_pos.le) hT0.le
    have him_bound : 2 * π * (((k : ℝ) + 1) + 1 / 2) * |a.im| ≤ π * ((k : ℝ) + 1) * T := by
      have ha1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquad2 (by positivity : 0 ≤ 2 * π)) (abs_nonneg a.im)
      have ha2 := mul_le_mul_of_nonneg_left (by linarith : 4 * |a.im| ≤ T)
        (by positivity : 0 ≤ π * ((k : ℝ) + 1)); linarith
    have h1 : ‖F T (k + 1)‖ ≤ Real.exp (-(π * T)) ^ (k + 1) := by
      rw [hnormF T (k + 1 : ℤ), ← Real.exp_natCast_mul, Real.exp_le_exp]
      have him := mul_le_mul_of_nonneg_left (le_abs_self a.im)
        (by positivity : 0 ≤ 2 * π * (((k : ℝ) + 1) + 1 / 2)); push_cast; linarith
    have h2 : ‖F T (-(k + 2))‖ ≤ Real.exp (-(π * T)) ^ (k + 1) := by
      rw [hnormF T (-(k + 2 : ℤ)), ← Real.exp_natCast_mul, Real.exp_le_exp]
      have him : -(2 * π * (((k : ℝ) + 1) + 1 / 2) * a.im) ≤
          2 * π * (((k : ℝ) + 1) + 1 / 2) * |a.im| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs a.im) (by positivity)
      push_cast; linarith
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hlim : Tendsto (fun T : ℝ ↦ (F T 0 + F T (-1)) +
      ∑' k : ℕ, (F T (k + 1) + F T (-(k + 2)))) atTop
      (𝓝 (cexp (π * Complex.I * (-a + (b : ℂ))) + cexp (-π * Complex.I * (-a + (b : ℂ))))) := by
    simpa [show ∀ T : ℝ, F T 0 = cexp (π * Complex.I * (-a + (b : ℂ))) from fun T ↦ by
      simp only [F, Int.cast_zero, mul_zero, zero_mul, zero_add]; ring_nf,
      show ∀ T : ℝ, F T (-1) = cexp (-π * Complex.I * (-a + (b : ℂ))) from fun T ↦ by
        simp only [F, Int.cast_neg, Int.cast_one]; congr 1; ring]
      using tendsto_const_nhds.add htail
  exact hlim.congr' (hsplit.mono fun T h ↦ h.symm)

private lemma tendsto_cexp_pi_sq_mul_ofReal (a : ℂ) :
    Tendsto (fun t : ℝ ↦ cexp (π * a ^ 2 * (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ π * a ^ 2 * (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp h0

private lemma isEquivalent_resToImagAxis_of_div_eq {F G : ℍ → ℂ} {g : ℝ → ℂ} (a : ℂ)
    (heq : ∀ {t : ℝ} (ht : 0 < t),
      F ⟨Complex.I * t, by simpa using ht⟩ / G ⟨Complex.I * t, by simpa using ht⟩ =
        cexp (π * a ^ 2 * (t : ℂ)) * g t)
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    resToImagAxis F ~[𝓝[>] (0 : ℝ)] resToImagAxis G := by
  refine isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun t : ℝ ↦ cexp (π * a ^ 2 * (t : ℂ)) * g t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_cexp_pi_sq_mul_ofReal a).mul hg
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Pi.div_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht, heq ht]

private lemma imag_inv_S_rewrites {t : ℝ} (ht : 0 < t) (a : ℂ) :
    (-a) / ((⟨Complex.I * (t⁻¹ : ℝ), by simpa using inv_pos.mpr ht⟩ : ℍ) : ℂ) =
        a * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ) ∧
      cexp (π * Complex.I * (-a) ^ 2 /
          ((⟨Complex.I * (t⁻¹ : ℝ), by simpa using inv_pos.mpr ht⟩ : ℍ) : ℂ)) =
        cexp (π * a ^ 2 * (t : ℂ)) ∧
      cexp (-π * Complex.I / (4 * (Complex.I * (t : ℂ)))) =
        cexp (-(π : ℂ) / (4 * (t : ℂ))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.ofReal_inv]; field_simp [Complex.I_ne_zero, ht0]; rw [Complex.I_sq]; ring
  · congr 1; simp only [Complex.ofReal_inv]; field_simp [Complex.I_ne_zero, ht0]
  · congr 1; field_simp [Complex.I_ne_zero, ht0]

private lemma resToImagAxis_eq_zero_of_forall {F : ℍ → ℂ} (hF : ∀ τ : ℍ, F τ = 0) :
    resToImagAxis F = 0 := by
  ext t; rcases le_or_gt t 0 with ht | ht <;>
    simp [*, resToImagAxis_of_nonpos, resToImagAxis_of_pos]

private lemma theta1_char_imag_inv_eq {t : ℝ} (ht : 0 < t) (a b : ℂ) :
    jacobiThetaChar (1 / 2) b ⟨Complex.I * (t⁻¹ : ℝ), by simpa using inv_pos.mpr ht⟩ (-a) =
      cexp (-(π : ℂ) / (4 * (t : ℂ))) *
        ∑' n : ℤ, cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * ((t⁻¹ : ℝ) : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + b)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [(hasSum_jacobiThetaChar (1 / 2) b _ (-a)).tsum_eq.symm, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_; rw [← Complex.exp_add]; congr 1
  have h1 : π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (Complex.I * ((t⁻¹ : ℝ) : ℂ)) =
      -(π : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 * (t : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv]
    linear_combination (π * ((n : ℂ) + 1 / 2) ^ 2 * (t : ℂ)⁻¹) * Complex.I_sq
  have h2 : -(π : ℂ) / (4 * (t : ℂ)) = -(π : ℂ) * (1 / 4 : ℂ) * (t : ℂ)⁻¹ := by field_simp [ht0]
  rw [h1, h2, Complex.ofReal_inv]; ring

/-- Small-$\tau$ asymptotic equivalence along the positive imaginary axis for
$\theta_{00}(\tau, a\tau)$:
$\theta_{00}(it, iat) \sim (-i\tau)^{-1/2} = t^{-1/2}$ as $t \to 0^+$. -/
theorem isEquivalent_theta00_resToImagAxis (a : ℂ) :
    resToImagAxis (fun τ ↦ theta00 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
  refine isEquivalent_resToImagAxis_of_div_eq a (fun {t} ht ↦ ?_) (tendsto_theta0_tail a 0)
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let τ' : ℍ := ⟨Complex.I * (t⁻¹ : ℝ), by simpa using inv_pos.mpr ht⟩
  obtain ⟨harg, hexp, -⟩ := imag_inv_S_rewrites ht a
  have htr := theta00_S τ' (-a)
  rw [modular_S_smul_imag_inv ht, harg, neg_I_mul_imag_inv_cpow_half ht, hexp] at htr
  have hhts := (hasSum_theta00 τ' (-a)).tsum_eq.symm
  have hts : theta00 τ' (-a) =
      ∑' n : ℤ, cexp (π * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((t⁻¹ : ℝ) : ℂ)) +
        2 * π * Complex.I * (n : ℂ) * (-a + ((0 : ℝ) : ℂ))) := by
    rw [hhts]; refine tsum_congr fun n ↦ ?_; simp only [τ', Complex.ofReal_zero, add_zero]
  dsimp only; rw [htr, hts, neg_I_mul_imag_cpow_neg_half t, mul_assoc,
    mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl ht0))]

/-- Small-$\tau$ asymptotic equivalence along the positive imaginary axis for
$\theta_{10}(\tau, a\tau)$:
$\theta_{10}(it, iat) \sim (-i\tau)^{-1/2} = t^{-1/2}$ as $t \to 0^+$. -/
theorem isEquivalent_theta10_resToImagAxis (a : ℂ) :
    resToImagAxis (fun τ ↦ theta10 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
  refine isEquivalent_resToImagAxis_of_div_eq a (fun {t} ht ↦ ?_) (tendsto_theta0_tail a (1 / 2))
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let τ' : ℍ := ⟨Complex.I * (t⁻¹ : ℝ), by simpa using inv_pos.mpr ht⟩
  obtain ⟨harg, hexp, -⟩ := imag_inv_S_rewrites ht a
  have htr := theta10_S τ' (-a)
  rw [modular_S_smul_imag_inv ht, harg, neg_I_mul_imag_inv_cpow_half ht, hexp] at htr
  have hts : theta01 τ' (-a) =
      ∑' n : ℤ, cexp (π * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((t⁻¹ : ℝ) : ℂ)) +
        2 * π * Complex.I * (n : ℂ) * (-a + ((1 / 2 : ℝ) : ℂ))) := by
    rw [(hasSum_theta01 τ' (-a)).tsum_eq.symm]
    refine tsum_congr fun n ↦ ?_; simp only [τ']; push_cast; rfl
  dsimp only; rw [htr, hts, neg_I_mul_imag_cpow_neg_half t, mul_assoc,
    mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl ht0))]

/-- Small-$\tau$ asymptotic equivalence along the positive imaginary axis for
$\theta_{01}(\tau, a\tau)$:
$\theta_{01}(it, iat) \sim 2\cos(\pi a)\,(-i\tau)^{-1/2}\,e^{-\pi i/(4\tau)}$ as $t \to 0^+$. -/
theorem isEquivalent_theta01_resToImagAxis (a : ℂ) :
    resToImagAxis (fun τ ↦ theta01 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        2 * Complex.cos (a * π) * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
          cexp (-π * Complex.I / (4 * (τ : ℂ)))) := by
  by_cases hcos : Complex.cos (a * π) = 0
  · obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have ha : a = (k : ℂ) + 1 / 2 :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring)
    rw [resToImagAxis_eq_zero_of_forall fun τ ↦ (theta01_eq_zero_iff τ _).mpr
        (PeriodPair.mem_lattice.mpr ⟨k + 1, 0, by
          simp only [periodPair_ω₁, periodPair_ω₂, Int.cast_zero, zero_mul, add_zero, ha]
          push_cast; ring⟩),
      resToImagAxis_eq_zero_of_forall fun τ ↦ by simp [hcos]]
  · have hcos_eq : cexp (π * Complex.I * (-a + ((0 : ℝ) : ℂ))) +
        cexp (-π * Complex.I * (-a + ((0 : ℝ) : ℂ))) = 2 * Complex.cos (a * π) := by
      rw [Complex.ofReal_zero, add_zero, Complex.cos,
        show a * π * Complex.I = π * Complex.I * a by ring,
        show -(a * π) * Complex.I = -π * Complex.I * a by ring]; field_simp; ring
    have hg : Tendsto (fun t : ℝ ↦
        (∑' n : ℤ, cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * ((t⁻¹ : ℝ) : ℂ) +
            2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + ((0 : ℝ) : ℂ)))) /
          (2 * Complex.cos (a * π))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have ht := (tendsto_theta1_tail a 0).div_const (2 * Complex.cos (a * π))
      rwa [hcos_eq, div_self (mul_ne_zero two_ne_zero hcos)] at ht
    refine isEquivalent_resToImagAxis_of_div_eq a (fun {t} ht ↦ ?_) hg
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    let τ' : ℍ := ⟨Complex.I * (t⁻¹ : ℝ), by simpa using inv_pos.mpr ht⟩
    obtain ⟨harg, hexp, h4⟩ := imag_inv_S_rewrites ht a
    have htr := theta01_S τ' (-a)
    rw [modular_S_smul_imag_inv ht, harg, neg_I_mul_imag_inv_cpow_half ht, hexp] at htr
    have hts : theta10 τ' (-a) = cexp (-(π : ℂ) / (4 * (t : ℂ))) *
        ∑' n : ℤ, cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * ((t⁻¹ : ℝ) : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + ((0 : ℝ) : ℂ))) := by
      rw [theta10_def]; simpa only [Complex.ofReal_zero] using theta1_char_imag_inv_eq ht a 0
    dsimp only; rw [htr, hts, neg_I_mul_imag_cpow_neg_half t, h4]
    generalize (∑' n : ℤ, cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * ((t⁻¹ : ℝ) : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + ((0 : ℝ) : ℂ)))) = S
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl ht0), Complex.exp_ne_zero _, hcos]

/-- Small-$\tau$ asymptotic equivalence along the positive imaginary axis for
$\theta_{11}(\tau, a\tau)$:
$\theta_{11}(it, iat) \sim -2i\sin(\pi a)\,(-i\tau)^{-1/2}\,e^{-\pi i/(4\tau)}$ as
$t \to 0^+$. -/
theorem isEquivalent_theta11_resToImagAxis (a : ℂ) :
    resToImagAxis (fun τ ↦ theta11 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        -2 * Complex.I * Complex.sin (a * π) * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
          cexp (-π * Complex.I / (4 * (τ : ℂ)))) := by
  by_cases hsin : Complex.sin (a * π) = 0
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    have ha : a = (k : ℂ) := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hk
    rw [resToImagAxis_eq_zero_of_forall fun τ ↦ (theta11_eq_zero_iff τ _).mpr
        (PeriodPair.mem_lattice.mpr ⟨k, 0, by
          simp only [periodPair_ω₁, periodPair_ω₂, Int.cast_zero, zero_mul, add_zero, ha]⟩),
      resToImagAxis_eq_zero_of_forall fun τ ↦ by simp [hsin]]
  · have hsin_eq : cexp (π * Complex.I * (-a + ((1 / 2 : ℝ) : ℂ))) +
        cexp (-π * Complex.I * (-a + ((1 / 2 : ℝ) : ℂ))) = 2 * Complex.sin (a * π) := by
      rw [show π * Complex.I * (-a + ((1 / 2 : ℝ) : ℂ)) = π / 2 * Complex.I + (-π * Complex.I * a)
          by push_cast; ring,
        show -π * Complex.I * (-a + ((1 / 2 : ℝ) : ℂ)) = -(π / 2 * Complex.I) + π * Complex.I * a
          by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, inv_I, Complex.sin,
        show a * π * Complex.I = π * Complex.I * a by ring,
        show -(a * π) * Complex.I = -π * Complex.I * a by ring]
      field_simp [Complex.I_ne_zero]; ring
    have hg : Tendsto (fun t : ℝ ↦
        (∑' n : ℤ, cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * ((t⁻¹ : ℝ) : ℂ) +
            2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + ((1 / 2 : ℝ) : ℂ)))) /
          (2 * Complex.sin (a * π))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have ht := (tendsto_theta1_tail a (1 / 2)).div_const (2 * Complex.sin (a * π))
      rwa [hsin_eq, div_self (mul_ne_zero two_ne_zero hsin)] at ht
    refine isEquivalent_resToImagAxis_of_div_eq a (fun {t} ht ↦ ?_) hg
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    let τ' : ℍ := ⟨Complex.I * (t⁻¹ : ℝ), by simpa using inv_pos.mpr ht⟩
    obtain ⟨harg, hexp, h4⟩ := imag_inv_S_rewrites ht a
    have htr := theta11_S τ' (-a)
    rw [modular_S_smul_imag_inv ht, harg, neg_I_mul_imag_inv_cpow_half ht, hexp] at htr
    have hts : theta11 τ' (-a) = cexp (-(π : ℂ) / (4 * (t : ℂ))) *
        ∑' n : ℤ, cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * ((t⁻¹ : ℝ) : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + ((1 / 2 : ℝ) : ℂ))) := by
      rw [theta11_def]; simpa only [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] using
        theta1_char_imag_inv_eq ht a (1 / 2)
    dsimp only; rw [htr, hts, neg_I_mul_imag_cpow_neg_half t, h4]
    generalize (∑' n : ℤ, cexp (-π * (n : ℂ) * ((n : ℂ) + 1) * ((t⁻¹ : ℝ) : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (-a + ((1 / 2 : ℝ) : ℂ)))) = S
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl ht0), Complex.exp_ne_zero _, hsin,
      Complex.I_ne_zero]

/-! ### Concrete Non-Vacuity Witnesses at $\tau = i$ -/

/-- Concrete duplication witness at $\tau = i$, $z = 0$:
$\theta_{00}(i, 0)^2 + \theta_{01}(i, 0)^2 = 2\,\theta_{00}(2i, 0)^2 \neq 0$. -/
theorem theta00_sq_add_theta01_sq_I_zero :
    theta00 _root_.UpperHalfPlane.I 0 ^ 2 + theta01 _root_.UpperHalfPlane.I 0 ^ 2 =
      2 * theta00 (scalePos 2 two_pos _root_.UpperHalfPlane.I) 0 ^ 2 ∧
    theta00 _root_.UpperHalfPlane.I 0 ^ 2 + theta01 _root_.UpperHalfPlane.I 0 ^ 2 ≠ 0 := by
  have heq : theta00 _root_.UpperHalfPlane.I 0 ^ 2 + theta01 _root_.UpperHalfPlane.I 0 ^ 2 =
      2 * theta00 (scalePos 2 two_pos _root_.UpperHalfPlane.I) 0 ^ 2 := by
    simpa [sq, mul_assoc] using theta00_sq_add_theta01_sq_eq _root_.UpperHalfPlane.I 0
  exact ⟨heq, heq ▸ mul_ne_zero two_ne_zero
    (pow_ne_zero 2 (theta00_zero_ne_zero (scalePos 2 two_pos _root_.UpperHalfPlane.I)))⟩

/-- Concrete half-tau witness at $\tau = i$, $w = 1/2$:
$\theta_{11}(i/2, 1/2)\,\theta_{10}(i/2, 0) =
2\,\theta_{01}(i, 1/2)\,\theta_{11}(i, 1/2) \neq 0$. -/
theorem theta11_half_mul_theta10_zero_I :
    theta11 (scalePos (1 / 2) (by norm_num) _root_.UpperHalfPlane.I) (1 / 2) *
        theta10 (scalePos (1 / 2) (by norm_num) _root_.UpperHalfPlane.I) 0 =
      2 * theta01 _root_.UpperHalfPlane.I (1 / 2) * theta11 _root_.UpperHalfPlane.I (1 / 2) ∧
    2 * theta01 _root_.UpperHalfPlane.I (1 / 2) * theta11 _root_.UpperHalfPlane.I (1 / 2) ≠ 0 := by
  refine ⟨theta11_half_mul_theta10_zero _root_.UpperHalfPlane.I (1 / 2), ?_⟩
  have h01 : theta01 _root_.UpperHalfPlane.I (1 / 2) ≠ 0 := by
    have h := theta01_add_half _root_.UpperHalfPlane.I 0; rw [zero_add] at h
    exact h ▸ theta00_I_zero_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero h01) theta11_I_add_half_ne_zero

end PaperLib.UpperHalfPlane

end
