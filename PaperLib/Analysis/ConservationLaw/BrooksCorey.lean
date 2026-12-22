/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ConservationLaw.BuckleyLeverett
public import PaperLib.Analysis.ConservationLaw.ChordTangency
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Cubic Buckley–Leverett and Brooks–Corey Fractional Flows

This module constructs concrete two-phase porous-media fractional flow models on the normalized
saturation interval $[0, 1]$ and verifies their S-shaped geometry, smoothness, monotonicity, and
chord-tangency sharpness properties under standard Lean axioms:

1. The symmetric cubic Buckley–Leverett flow $f(s) = 3 s^2 - 2 s^3$, providing a canonical
   S-shaped fractional flow with inflection point $s^* = 1 / 2$, non-vacuity and non-tautology
   witnesses for `ConservationLaw.IsSShapedFlow`, and an interior sharpness witness at
   $\Lambda = 1 / 2 \in [0, 1]$ where no interior chord-tangency state exists in
   $(0, 1 / 2) \cup (1 / 2, 1)$.
2. The quadratic Brooks–Corey fractional flow
   $f(s) = \frac{s^2 / \mu_w}{s^2 / \mu_w + (1 - s)^2 / \mu_o}$ for positive phase viscosities
   $\mu_w, \mu_o > 0$, establishing global $C^n$ (including $C^\infty$ and analytic) regularity on
   $\mathbb{R}$ and existence and uniqueness of the interior inflection point $s^* \in (0, 1)$
   (equal to $1 / 2$ when $\mu_w = \mu_o$).
3. The general real-exponent Brooks–Corey water and oil relative permeabilities
   $k_{rw}(s) = s^{2 / \lambda + 3}$ and $k_{ro}(s) = (1 - s)^2 (1 - s^{2 / \lambda + 1})$ for
   pore-size distribution index $\lambda > 0$, together with continuity, strict monotonicity, and
   $[0, 1]$ range bounds of the resulting fractional flow $f_{\mathrm{BC}}$.

## Main declarations

* `ConservationLaw.cubicBuckleyLeverett`,
  `ConservationLaw.isSShapedFlow_cubicBuckleyLeverett`,
  `ConservationLaw.not_isSShapedFlow_id`,
  `ConservationLaw.chordResidual_cubicBuckleyLeverett_half`,
  `ConservationLaw.not_exists_chordTangent_cubicBuckleyLeverett_half_left`,
  `ConservationLaw.not_exists_chordTangent_cubicBuckleyLeverett_half_right`: symmetric cubic
  Buckley–Leverett model, verification of `ConservationLaw.IsSShapedFlow` at $s^* = 1 / 2$,
  non-S-shapedness of the identity map, and failure of interior chord tangency at
  $\Lambda = 1 / 2 \in [0, 1]$.
* `ConservationLaw.quadraticBrooksCoreyFlow`,
  `ConservationLaw.contDiff_quadraticBrooksCoreyFlow`,
  `ConservationLaw.existsUnique_isSShapedFlow_quadraticBrooksCoreyFlow`,
  `ConservationLaw.isSShapedFlow_quadraticBrooksCoreyFlow_same`: quadratic Brooks–Corey fractional
  flow, global $C^n$ smoothness, unique interior inflection point $s^* \in (0, 1)$ for
  $\mu_w, \mu_o > 0$, and symmetry $s^* = 1 / 2$ when $\mu_w = \mu_o$.
* `ConservationLaw.brooksCoreyRelPermWater`, `ConservationLaw.brooksCoreyRelPermOil`,
  `ConservationLaw.brooksCoreyFlow`, `ConservationLaw.continuousOn_brooksCoreyFlow`,
  `ConservationLaw.strictMonoOn_brooksCoreyFlow`: general real-exponent Brooks–Corey relative
  permeabilities and fractional flow, continuity, strict monotonicity, and range bounds on
  $[0, 1]$.

## References

* A. C. Alvarez, J. Bruining, D. Marchesin, *Nonlinear wave interactions in geochemical
  modeling*, arXiv:2207.05625 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set

namespace ConservationLaw

/-! ### Concrete cubic and Brooks–Corey fractional flows and witnesses -/

section ConcreteModels

/-- Canonical symmetric cubic Buckley–Leverett fractional flow $f(s) = 3 s^2 - 2 s^3$. -/
def cubicBuckleyLeverett (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3

/-- Defining polynomial formula $f(s) = 3 s^2 - 2 s^3$ for `cubicBuckleyLeverett`. -/
theorem cubicBuckleyLeverett_def (s : ℝ) : cubicBuckleyLeverett s = 3 * s ^ 2 - 2 * s ^ 3 := rfl

/-- Left boundary value $f(0) = 0$ for `cubicBuckleyLeverett`. -/
@[simp, grind =]
theorem cubicBuckleyLeverett_zero : cubicBuckleyLeverett 0 = 0 := by
  norm_num [cubicBuckleyLeverett_def]

/-- Right boundary value $f(1) = 1$ for `cubicBuckleyLeverett`. -/
@[simp, grind =]
theorem cubicBuckleyLeverett_one : cubicBuckleyLeverett 1 = 1 := by
  norm_num [cubicBuckleyLeverett_def]

/-- Midpoint value $f(2^{-1}) = 2^{-1}$ for `cubicBuckleyLeverett`. -/
@[simp, grind =]
theorem cubicBuckleyLeverett_inv_two : cubicBuckleyLeverett 2⁻¹ = 2⁻¹ := by
  norm_num [cubicBuckleyLeverett_def]

/-- Midpoint fixed-point value $f(1 / 2) = 1 / 2$ for `cubicBuckleyLeverett`. -/
theorem cubicBuckleyLeverett_half : cubicBuckleyLeverett (1 / 2) = 1 / 2 := by
  norm_num [cubicBuckleyLeverett_def]

private lemma hasDerivAt_cubicBuckleyLeverett (s : ℝ) :
    HasDerivAt cubicBuckleyLeverett (6 * s * (1 - s)) s :=
  (((hasDerivAt_pow 2 s).const_mul 3).fun_sub
    ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv (by ring)

/-- First derivative formula $f'(s) = 6 s (1 - s)$ for `cubicBuckleyLeverett`. -/
theorem deriv_cubicBuckleyLeverett (s : ℝ) :
    deriv cubicBuckleyLeverett s = 6 * s * (1 - s) :=
  (hasDerivAt_cubicBuckleyLeverett s).deriv

private lemma hasDerivAt_deriv_cubicBuckleyLeverett (s : ℝ) :
    HasDerivAt (deriv cubicBuckleyLeverett) (6 - 12 * s) s := by
  have heq : deriv cubicBuckleyLeverett = fun x ↦ 6 * x - 6 * x ^ 2 := by
    ext x; rw [deriv_cubicBuckleyLeverett]; ring
  rw [heq]
  exact (((hasDerivAt_id' s).const_mul 6).fun_sub
    ((hasDerivAt_pow 2 s).const_mul 6)).congr_deriv (by ring)

/-- Second derivative formula $f''(s) = 6 - 12 s$ for `cubicBuckleyLeverett`. -/
theorem deriv2_cubicBuckleyLeverett (s : ℝ) :
    deriv (deriv cubicBuckleyLeverett) s = 6 - 12 * s :=
  (hasDerivAt_deriv_cubicBuckleyLeverett s).deriv

/-- The symmetric cubic fractional flow $f(s) = 3 s^2 - 2 s^3$ is an S-shaped fractional flow with
inflection point $s^* = 1 / 2$. -/
theorem isSShapedFlow_cubicBuckleyLeverett : IsSShapedFlow cubicBuckleyLeverett (1 / 2) :=
  IsSShapedFlow.of_differentiable ⟨by norm_num, by norm_num⟩
    cubicBuckleyLeverett_zero cubicBuckleyLeverett_one
    (fun s ↦ (hasDerivAt_cubicBuckleyLeverett s).differentiableAt)
    (continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_deriv_cubicBuckleyLeverett s).continuousAt)
    (fun s _ ↦ (hasDerivAt_deriv_cubicBuckleyLeverett s).differentiableAt)
    (by rw [deriv_cubicBuckleyLeverett]; norm_num)
    (by rw [deriv_cubicBuckleyLeverett]; norm_num)
    (fun s hs ↦ by rw [deriv2_cubicBuckleyLeverett]; linarith [hs.2])
    (fun s hs ↦ by rw [deriv2_cubicBuckleyLeverett]; linarith [hs.1])

/-- Positive non-vacuity witness for `IsSShapedFlow` on $\mathbb{R}$. -/
theorem exists_isSShapedFlow : ∃ (f : ℝ → ℝ) (sStar : ℝ), IsSShapedFlow f sStar :=
  ⟨cubicBuckleyLeverett, 1 / 2, isSShapedFlow_cubicBuckleyLeverett⟩

/-- The identity map $s \mapsto s$ is not an S-shaped fractional flow for any
$s^* \in \mathbb{R}$. -/
theorem not_isSShapedFlow_id (sStar : ℝ) : ¬ IsSShapedFlow id sStar := by
  intro h
  have hlt := h.lt_mul_deriv_inflection
  rw [id_eq, deriv_id] at hlt
  linarith

/-- Negative non-tautology witness for `IsSShapedFlow` on $\mathbb{R}$. -/
theorem exists_not_isSShapedFlow : ∃ (f : ℝ → ℝ) (sStar : ℝ), ¬ IsSShapedFlow f sStar :=
  ⟨id, 1 / 2, not_isSShapedFlow_id (1 / 2)⟩

/-- At the interior state $\Lambda = 1 / 2 \in [0, 1]$, the cubic Buckley–Leverett chord-tangency
residual factors as $-4 (s - 1 / 2)^3$. -/
theorem chordResidual_cubicBuckleyLeverett_half (s : ℝ) :
    chordResidual cubicBuckleyLeverett (1 / 2) s = -4 * (s - 1 / 2) ^ 3 := by
  rw [chordResidual_def, deriv_cubicBuckleyLeverett, cubicBuckleyLeverett_def]; ring

/-- Sharpness witness for $\Lambda \notin [0, 1]$: at $\Lambda = 1 / 2 \in [0, 1]$,
`cubicBuckleyLeverett` admits no chord-tangency state in $(0, 1 / 2)$. -/
theorem not_exists_chordTangent_cubicBuckleyLeverett_half_left :
    ¬ ∃ s ∈ Ioo (0 : ℝ) (1 / 2),
      (s - 1 / 2) * deriv cubicBuckleyLeverett s = cubicBuckleyLeverett s - 1 / 2 := by
  rintro ⟨s, hs, heq⟩
  have h0 := (chordResidual_eq_zero_iff _ _ _).2 heq
  rw [chordResidual_cubicBuckleyLeverett_half] at h0
  exact pow_ne_zero 3 (sub_neg.2 hs.2).ne (by linarith)

/-- Sharpness witness for $\Lambda \notin [0, 1]$: at $\Lambda = 1 / 2 \in [0, 1]$,
`cubicBuckleyLeverett` admits no chord-tangency state in $(1 / 2, 1)$. -/
theorem not_exists_chordTangent_cubicBuckleyLeverett_half_right :
    ¬ ∃ s ∈ Ioo (1 / 2 : ℝ) 1,
      (s - 1 / 2) * deriv cubicBuckleyLeverett s = cubicBuckleyLeverett s - 1 / 2 := by
  rintro ⟨s, hs, heq⟩
  have h0 := (chordResidual_eq_zero_iff _ _ _).2 heq
  rw [chordResidual_cubicBuckleyLeverett_half] at h0
  exact pow_ne_zero 3 (sub_pos.2 hs.1).ne' (by linarith)

/-- Quadratic Brooks–Corey water fractional flow
$f(s) = \frac{s^2 / \mu_w}{s^2 / \mu_w + (1 - s)^2 / \mu_o}$ with phase viscosities
$\mu_w, \mu_o$. -/
def quadraticBrooksCoreyFlow (μw μo s : ℝ) : ℝ :=
  (s ^ 2 / μw) / (s ^ 2 / μw + (1 - s) ^ 2 / μo)

/-- Defining rational formula for `quadraticBrooksCoreyFlow`. -/
theorem quadraticBrooksCoreyFlow_def (μw μo s : ℝ) :
    quadraticBrooksCoreyFlow μw μo s =
      (s ^ 2 / μw) / (s ^ 2 / μw + (1 - s) ^ 2 / μo) := rfl

/-- Left boundary value $f(0) = 0$ for `quadraticBrooksCoreyFlow`. -/
@[simp, grind =]
theorem quadraticBrooksCoreyFlow_zero (μw μo : ℝ) :
    quadraticBrooksCoreyFlow μw μo 0 = 0 := by simp [quadraticBrooksCoreyFlow_def]

/-- Right boundary value $f(1) = 1$ for `quadraticBrooksCoreyFlow` when $\mu_w \neq 0$. -/
theorem quadraticBrooksCoreyFlow_one {μw : ℝ} (hμw : μw ≠ 0) (μo : ℝ) :
    quadraticBrooksCoreyFlow μw μo 1 = 1 := by
  rw [quadraticBrooksCoreyFlow_def]; field_simp; ring

private lemma quadraticDenom_pos {M : ℝ} (hM : 0 < M) (s : ℝ) :
    0 < s ^ 2 + M * (1 - s) ^ 2 := by
  by_cases hs : s = 0
  · subst hs; positivity
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (mul_nonneg hM.le (sq_nonneg _))

private lemma quadraticBrooksCoreyFlow_eq_ratio {μw μo : ℝ} (hμw : 0 < μw) (hμo : 0 < μo)
    (s : ℝ) :
    quadraticBrooksCoreyFlow μw μo s = s ^ 2 / (s ^ 2 + (μw / μo) * (1 - s) ^ 2) := by
  rw [quadraticBrooksCoreyFlow_def]
  have hD : s ^ 2 + (μw / μo) * (1 - s) ^ 2 ≠ 0 := (quadraticDenom_pos (div_pos hμw hμo) s).ne'
  have hD' : s ^ 2 / μw + (1 - s) ^ 2 / μo ≠ 0 := by
    have hsum : s ^ 2 / μw + (1 - s) ^ 2 / μo = (s ^ 2 + (μw / μo) * (1 - s) ^ 2) / μw := by
      field_simp
    rw [hsum]
    exact div_ne_zero hD hμw.ne'
  field_simp

/-- Global $C^n$ smoothness (including $C^\infty$ and analyticity) of `quadraticBrooksCoreyFlow`
on $\mathbb{R}$ for positive phase viscosities $\mu_w > 0$ and $\mu_o > 0$. -/
theorem contDiff_quadraticBrooksCoreyFlow {μw μo : ℝ} (hμw : 0 < μw) (hμo : 0 < μo)
    {n : WithTop ℕ∞} : ContDiff ℝ n (quadraticBrooksCoreyFlow μw μo) := by
  have heq : quadraticBrooksCoreyFlow μw μo =
      fun s ↦ s ^ 2 / (s ^ 2 + (μw / μo) * (1 - s) ^ 2) :=
    funext (quadraticBrooksCoreyFlow_eq_ratio hμw hμo)
  rw [heq]
  have hnum : ContDiff ℝ n (fun s : ℝ ↦ s ^ 2) := contDiff_id.pow 2
  have h1ms : ContDiff ℝ n (fun s : ℝ ↦ (1 - s) ^ 2) := (contDiff_const.sub contDiff_id).pow 2
  have hden : ContDiff ℝ n (fun s : ℝ ↦ s ^ 2 + (μw / μo) * (1 - s) ^ 2) :=
    hnum.add (contDiff_const.mul h1ms)
  exact hnum.fun_div hden fun s ↦ (quadraticDenom_pos (div_pos hμw hμo) s).ne'

private lemma hasDerivAt_quadraticDenom (M s : ℝ) :
    HasDerivAt (fun x ↦ x ^ 2 + M * (1 - x) ^ 2) (2 * s - 2 * M * (1 - s)) s := by
  have h1ms : HasDerivAt (fun x ↦ (1 - x) ^ 2) (2 * (1 - s) * (-1)) s := by
    simpa using (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_pow 2)
  exact ((hasDerivAt_pow 2 s).fun_add (h1ms.const_mul M)).congr_deriv (by ring)

private lemma hasDerivAt_quadraticRatio {M : ℝ} (hM : 0 < M) (s : ℝ) :
    HasDerivAt (fun x ↦ x ^ 2 / (x ^ 2 + M * (1 - x) ^ 2))
      (2 * M * s * (1 - s) / (s ^ 2 + M * (1 - s) ^ 2) ^ 2) s := by
  have hne : s ^ 2 + M * (1 - s) ^ 2 ≠ 0 := (quadraticDenom_pos hM s).ne'
  refine ((hasDerivAt_pow 2 s).fun_div (hasDerivAt_quadraticDenom M s) hne).congr_deriv ?_
  field_simp; ring

private lemma hasDerivAt_deriv_quadraticRatio {M : ℝ} (hM : 0 < M) (s : ℝ) :
    HasDerivAt (fun x ↦ 2 * M * x * (1 - x) / (x ^ 2 + M * (1 - x) ^ 2) ^ 2)
      (2 * M * ((1 + M) * s ^ 2 * (2 * s - 3) + M) / (s ^ 2 + M * (1 - s) ^ 2) ^ 3) s := by
  have hne : s ^ 2 + M * (1 - s) ^ 2 ≠ 0 := (quadraticDenom_pos hM s).ne'
  have hD2 : HasDerivAt (fun x ↦ (x ^ 2 + M * (1 - x) ^ 2) ^ 2)
      (2 * (s ^ 2 + M * (1 - s) ^ 2) * (2 * s - 2 * M * (1 - s))) s := by
    simpa using (hasDerivAt_quadraticDenom M s).fun_pow 2
  have hnum : HasDerivAt (fun x ↦ 2 * M * x * (1 - x)) (2 * M * (1 - 2 * s)) s := by
    rw [show (fun x ↦ 2 * M * x * (1 - x)) = fun x ↦ 2 * M * x - 2 * M * x ^ 2 by ext x; ring]
    exact (((hasDerivAt_id' s).const_mul (2 * M)).fun_sub
      ((hasDerivAt_pow 2 s).const_mul (2 * M))).congr_deriv (by ring)
  refine (hnum.fun_div hD2 (pow_ne_zero 2 hne)).congr_deriv ?_
  field_simp; ring

private lemma strictAntiOn_quadraticInflectionPoly {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (fun s ↦ (1 + M) * s ^ 2 * (2 * s - 3) + M) (Icc 0 1) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ (1 + M) * x ^ 2 * (2 * x - 3) + M)
      (-6 * (1 + M) * s * (1 - s)) s := fun s ↦ by
    rw [show (fun x ↦ (1 + M) * x ^ 2 * (2 * x - 3) + M) =
      fun x ↦ 2 * (1 + M) * x ^ 3 - 3 * (1 + M) * x ^ 2 + M by ext x; ring]
    exact ((((hasDerivAt_pow 3 s).const_mul (2 * (1 + M))).fun_sub
      ((hasDerivAt_pow 2 s).const_mul (3 * (1 + M)))).add_const M).congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Icc] at hs; rw [(hd s).deriv]
  nlinarith [mul_pos (mul_pos (show 0 < 1 + M by linarith) hs.1) (sub_pos.2 hs.2)]

/-- For any positive viscosities $\mu_w > 0$ and $\mu_o > 0$, `quadraticBrooksCoreyFlow` is an
S-shaped fractional flow for a unique interior inflection point $s^* \in (0, 1)$. -/
theorem existsUnique_isSShapedFlow_quadraticBrooksCoreyFlow {μw μo : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) :
    ∃! sStar, IsSShapedFlow (quadraticBrooksCoreyFlow μw μo) sStar := by
  set M := μw / μo
  have hM : 0 < M := div_pos hμw hμo
  set N : ℝ → ℝ := fun s ↦ (1 + M) * s ^ 2 * (2 * s - 3) + M
  have hanti : StrictAntiOn N (Icc 0 1) := strictAntiOn_quadraticInflectionPoly hM
  have hN0 : 0 < N 0 := by dsimp [N]; linarith
  have hN1 : N 1 < 0 := by dsimp [N]; linarith
  obtain ⟨sStar, hs_mem, hs0⟩ := intermediate_value_Icc' zero_le_one
    (by fun_prop : ContinuousOn N (Icc 0 1)) ⟨hN1.le, hN0.le⟩
  have hs_pos : 0 < sStar := lt_of_le_of_ne hs_mem.1 fun h ↦ by subst h; linarith
  have hs_lt : sStar < 1 := lt_of_le_of_ne hs_mem.2 fun h ↦ by subst h; linarith
  have hf_eq : quadraticBrooksCoreyFlow μw μo = fun x ↦ x ^ 2 / (x ^ 2 + M * (1 - x) ^ 2) :=
    funext (quadraticBrooksCoreyFlow_eq_ratio hμw hμo)
  have hd1 : ∀ s, HasDerivAt (quadraticBrooksCoreyFlow μw μo)
      (2 * M * s * (1 - s) / (s ^ 2 + M * (1 - s) ^ 2) ^ 2) s := fun s ↦
    hf_eq ▸ hasDerivAt_quadraticRatio hM s
  have hderiv_eq : deriv (quadraticBrooksCoreyFlow μw μo) =
      fun x ↦ 2 * M * x * (1 - x) / (x ^ 2 + M * (1 - x) ^ 2) ^ 2 :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ s, HasDerivAt (deriv (quadraticBrooksCoreyFlow μw μo))
      (2 * M * N s / (s ^ 2 + M * (1 - s) ^ 2) ^ 3) s := fun s ↦
    hderiv_eq ▸ hasDerivAt_deriv_quadraticRatio hM s
  have hS : IsSShapedFlow (quadraticBrooksCoreyFlow μw μo) sStar :=
    IsSShapedFlow.of_differentiable ⟨hs_pos, hs_lt⟩
      (quadraticBrooksCoreyFlow_zero μw μo) (quadraticBrooksCoreyFlow_one hμw.ne' μo)
      (fun s ↦ (hd1 s).differentiableAt)
      (continuous_iff_continuousAt.2 fun s ↦ (hd2 s).continuousAt)
      (fun s _ ↦ (hd2 s).differentiableAt)
      (by rw [hderiv_eq]; simp) (by rw [hderiv_eq]; simp)
      (fun s hs ↦ by
        rw [(hd2 s).deriv]
        have hNs : 0 < N s := hs0 ▸ hanti ⟨hs.1.le, (hs.2.trans hs_lt).le⟩ hs_mem hs.2
        exact div_pos (mul_pos (by positivity) hNs) (pow_pos (quadraticDenom_pos hM s) 3))
      (fun s hs ↦ by
        rw [(hd2 s).deriv]
        have hNs : N s < 0 := hs0 ▸ hanti hs_mem ⟨(hs_pos.trans hs.1).le, hs.2.le⟩ hs.1
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hNs)
          (pow_pos (quadraticDenom_pos hM s) 3))
  exact ⟨sStar, hS, fun _ hy ↦ hy.inflection_unique hS⟩

/-- Existence of an interior inflection point $s^* \in (0, 1)$ witnessing `IsSShapedFlow` for
`quadraticBrooksCoreyFlow` whenever $\mu_w > 0$ and $\mu_o > 0$. -/
theorem exists_isSShapedFlow_quadraticBrooksCoreyFlow {μw μo : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) :
    ∃ sStar ∈ Ioo 0 1, IsSShapedFlow (quadraticBrooksCoreyFlow μw μo) sStar :=
  let ⟨sStar, hS, _⟩ := existsUnique_isSShapedFlow_quadraticBrooksCoreyFlow hμw hμo
  ⟨sStar, hS.mem_Ioo, hS⟩

/-- For equal positive phase viscosities $\mu_w = \mu_o = \mu > 0$, `quadraticBrooksCoreyFlow` is
an S-shaped fractional flow with exact inflection point $s^* = 1 / 2$. -/
theorem isSShapedFlow_quadraticBrooksCoreyFlow_same {μ : ℝ} (hμ : 0 < μ) :
    IsSShapedFlow (quadraticBrooksCoreyFlow μ μ) (1 / 2) := by
  obtain ⟨sStar, hS, _⟩ := existsUnique_isSShapedFlow_quadraticBrooksCoreyFlow hμ hμ
  have hderiv_eq : deriv (quadraticBrooksCoreyFlow μ μ) =
      fun x ↦ 2 * 1 * x * (1 - x) / (x ^ 2 + 1 * (1 - x) ^ 2) ^ 2 := by
    ext x
    have hf_eq : quadraticBrooksCoreyFlow μ μ = fun t ↦ t ^ 2 / (t ^ 2 + 1 * (1 - t) ^ 2) := by
      ext t; simpa [div_self hμ.ne'] using quadraticBrooksCoreyFlow_eq_ratio hμ hμ t
    rw [hf_eq]; exact (hasDerivAt_quadraticRatio zero_lt_one x).deriv
  have hd2_half : deriv (deriv (quadraticBrooksCoreyFlow μ μ)) (1 / 2) = 0 := by
    rw [hderiv_eq, (hasDerivAt_deriv_quadraticRatio zero_lt_one (1 / 2)).deriv]; norm_num
  have h_eq : sStar = 1 / 2 := by
    rcases lt_trichotomy sStar (1 / 2) with hlt | rfl | hgt
    · linarith [hS.deriv2_neg ⟨hlt, by norm_num⟩]
    · rfl
    · linarith [hS.deriv2_pos ⟨by norm_num, hgt⟩]
  exact h_eq ▸ hS

/-- Brooks–Corey water relative permeability $k_{rw}(s) = s^{2 / \lambda + 3}$ with pore-size
distribution index $\lambda$. -/
def brooksCoreyRelPermWater (lam s : ℝ) : ℝ := s ^ (2 / lam + 3)

/-- Defining real-power formula for `brooksCoreyRelPermWater`. -/
theorem brooksCoreyRelPermWater_def (lam s : ℝ) :
    brooksCoreyRelPermWater lam s = s ^ (2 / lam + 3) := rfl

/-- Right boundary value $k_{rw}(1) = 1$ for `brooksCoreyRelPermWater`. -/
@[simp, grind =]
theorem brooksCoreyRelPermWater_one (lam : ℝ) : brooksCoreyRelPermWater lam 1 = 1 := by
  simp [brooksCoreyRelPermWater_def]

/-- Vanishing of `brooksCoreyRelPermWater` at $s = 0$ when $\lambda > 0$. -/
theorem brooksCoreyRelPermWater_zero {lam : ℝ} (hlam : 0 < lam) :
    brooksCoreyRelPermWater lam 0 = 0 := by
  rw [brooksCoreyRelPermWater_def]; exact Real.zero_rpow (by positivity)

/-- Nonnegativity of `brooksCoreyRelPermWater` for $s \ge 0$. -/
theorem brooksCoreyRelPermWater_nonneg (lam : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ brooksCoreyRelPermWater lam s := Real.rpow_nonneg hs _

/-- Strict positivity of `brooksCoreyRelPermWater` for $s > 0$. -/
theorem brooksCoreyRelPermWater_pos (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < brooksCoreyRelPermWater lam s := Real.rpow_pos_of_pos hs _

/-- Strict monotonicity of `brooksCoreyRelPermWater` on $[0, \infty)$ when $\lambda > 0$. -/
theorem strictMonoOn_brooksCoreyRelPermWater {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (brooksCoreyRelPermWater lam) (Ici 0) :=
  fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow hx hxy (by positivity)

/-- Brooks–Corey oil relative permeability $k_{ro}(s) = (1 - s)^2 (1 - s^{2 / \lambda + 1})$ as a
function of normalized water saturation $s \in [0, 1]$ with pore-size distribution index
$\lambda$. -/
def brooksCoreyRelPermOil (lam s : ℝ) : ℝ := (1 - s) ^ 2 * (1 - s ^ (2 / lam + 1))

/-- Defining formula for `brooksCoreyRelPermOil`. -/
theorem brooksCoreyRelPermOil_def (lam s : ℝ) :
    brooksCoreyRelPermOil lam s = (1 - s) ^ 2 * (1 - s ^ (2 / lam + 1)) := rfl

/-- Right boundary value $k_{ro}(1) = 0$ for `brooksCoreyRelPermOil`. -/
@[simp, grind =]
theorem brooksCoreyRelPermOil_one (lam : ℝ) : brooksCoreyRelPermOil lam 1 = 0 := by
  simp [brooksCoreyRelPermOil_def]

/-- Value $k_{ro}(0) = 1$ for `brooksCoreyRelPermOil` when $\lambda > 0$. -/
theorem brooksCoreyRelPermOil_zero {lam : ℝ} (hlam : 0 < lam) :
    brooksCoreyRelPermOil lam 0 = 1 := by
  rw [brooksCoreyRelPermOil_def, Real.zero_rpow (by positivity)]; norm_num

/-- Nonnegativity of `brooksCoreyRelPermOil` on $[0, 1]$ when $\lambda > 0$. -/
theorem brooksCoreyRelPermOil_nonneg {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ brooksCoreyRelPermOil lam s :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.rpow_le_one hs.1 hs.2 (by positivity)))

/-- Strict positivity of `brooksCoreyRelPermOil` on $[0, 1)$ when $\lambda > 0$. -/
theorem brooksCoreyRelPermOil_pos {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Ico 0 1) :
    0 < brooksCoreyRelPermOil lam s :=
  mul_pos (sq_pos_of_pos (sub_pos.2 hs.2))
    (sub_pos.2 (Real.rpow_lt_one hs.1 hs.2 (by positivity)))

/-- Strict antitonicity of `brooksCoreyRelPermOil` on $[0, 1]$ when $\lambda > 0$. -/
theorem strictAntiOn_brooksCoreyRelPermOil {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (brooksCoreyRelPermOil lam) (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [brooksCoreyRelPermOil_def, brooksCoreyRelPermOil_def]
  have hsq : (1 - s₂) ^ 2 < (1 - s₁) ^ 2 := by nlinarith [hs₁.2, hs₂.2]
  have hrpow : s₁ ^ (2 / lam + 1) < s₂ ^ (2 / lam + 1) :=
    Real.rpow_lt_rpow hs₁.1 hlt (by positivity)
  have hsub1 : 0 < 1 - s₁ ^ (2 / lam + 1) :=
    sub_pos.2 (Real.rpow_lt_one hs₁.1 (hlt.trans_le hs₂.2) (by positivity))
  calc (1 - s₂) ^ 2 * (1 - s₂ ^ (2 / lam + 1))
    _ ≤ (1 - s₂) ^ 2 * (1 - s₁ ^ (2 / lam + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ < (1 - s₁) ^ 2 * (1 - s₁ ^ (2 / lam + 1)) :=
      mul_lt_mul_of_pos_right hsq hsub1

/-- General real-exponent Brooks–Corey water fractional flow
$f(s) = \frac{k_{rw}(s) / \mu_w}{k_{rw}(s) / \mu_w + k_{ro}(s) / \mu_o}$ with pore-size
distribution index $\lambda$ and phase viscosities $\mu_w, \mu_o$. -/
def brooksCoreyFlow (lam μw μo s : ℝ) : ℝ :=
  (brooksCoreyRelPermWater lam s / μw) /
    (brooksCoreyRelPermWater lam s / μw + brooksCoreyRelPermOil lam s / μo)

/-- Defining mobility-ratio formula for `brooksCoreyFlow`. -/
theorem brooksCoreyFlow_def (lam μw μo s : ℝ) :
    brooksCoreyFlow lam μw μo s =
      (brooksCoreyRelPermWater lam s / μw) /
        (brooksCoreyRelPermWater lam s / μw + brooksCoreyRelPermOil lam s / μo) := rfl

private lemma brooksCoreyMobilitySum_pos {lam μw μo : ℝ} (hlam : 0 < lam) (hμw : 0 < μw)
    (hμo : 0 < μo) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 < brooksCoreyRelPermWater lam s / μw + brooksCoreyRelPermOil lam s / μo := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [brooksCoreyRelPermWater_zero hlam, brooksCoreyRelPermOil_zero hlam]; positivity
  · exact add_pos_of_pos_of_nonneg (div_pos (brooksCoreyRelPermWater_pos lam hs_pos) hμw)
      (div_nonneg (brooksCoreyRelPermOil_nonneg hlam hs) hμo.le)

/-- Left boundary value $f(0) = 0$ for `brooksCoreyFlow` when $\lambda > 0$. -/
theorem brooksCoreyFlow_zero {lam : ℝ} (hlam : 0 < lam) (μw μo : ℝ) :
    brooksCoreyFlow lam μw μo 0 = 0 := by
  rw [brooksCoreyFlow_def, brooksCoreyRelPermWater_zero hlam]; simp

/-- Right boundary value $f(1) = 1$ for `brooksCoreyFlow` when $\mu_w \neq 0$. -/
theorem brooksCoreyFlow_one (lam : ℝ) {μw : ℝ} (hμw : μw ≠ 0) (μo : ℝ) :
    brooksCoreyFlow lam μw μo 1 = 1 := by
  rw [brooksCoreyFlow_def, brooksCoreyRelPermWater_one, brooksCoreyRelPermOil_one]
  field_simp
  ring

/-- Nonnegativity of `brooksCoreyFlow` on $[0, 1]$ for $\lambda, \mu_w, \mu_o > 0$. -/
theorem brooksCoreyFlow_nonneg {lam μw μo : ℝ} (hlam : 0 < lam) (hμw : 0 < μw) (hμo : 0 < μo)
    {s : ℝ} (hs : s ∈ Icc 0 1) : 0 ≤ brooksCoreyFlow lam μw μo s :=
  div_nonneg (div_nonneg (brooksCoreyRelPermWater_nonneg lam hs.1) hμw.le)
    (brooksCoreyMobilitySum_pos hlam hμw hμo hs).le

/-- Unit upper bound $f(s) \le 1$ for `brooksCoreyFlow` on $[0, 1]$ when
$\lambda, \mu_w, \mu_o > 0$. -/
theorem brooksCoreyFlow_le_one {lam μw μo : ℝ} (hlam : 0 < lam) (hμw : 0 < μw) (hμo : 0 < μo)
    {s : ℝ} (hs : s ∈ Icc 0 1) : brooksCoreyFlow lam μw μo s ≤ 1 := by
  rw [brooksCoreyFlow_def, div_le_one (brooksCoreyMobilitySum_pos hlam hμw hμo hs)]
  linarith [div_nonneg (brooksCoreyRelPermOil_nonneg hlam hs) hμo.le]

/-- Continuity of the general real-exponent Brooks–Corey fractional flow on $[0, 1]$. -/
theorem continuousOn_brooksCoreyFlow {lam μw μo : ℝ} (hlam : 0 < lam) (hμw : 0 < μw)
    (hμo : 0 < μo) : ContinuousOn (brooksCoreyFlow lam μw μo) (Icc 0 1) := by
  have hcw : ContinuousOn (fun s ↦ brooksCoreyRelPermWater lam s / μw) (Icc 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).div_const μw
  have hco : ContinuousOn (fun s ↦ brooksCoreyRelPermOil lam s / μo) (Icc 0 1) :=
    (((continuousOn_const.sub continuousOn_id).pow 2).mul
      (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦
        Or.inr (by positivity)))).div_const μo
  exact hcw.div (hcw.add hco) fun _ hs ↦ (brooksCoreyMobilitySum_pos hlam hμw hμo hs).ne'

/-- Strict monotonicity of the general real-exponent Brooks–Corey fractional flow on $[0, 1]$. -/
theorem strictMonoOn_brooksCoreyFlow {lam μw μo : ℝ} (hlam : 0 < lam) (hμw : 0 < μw)
    (hμo : 0 < μo) : StrictMonoOn (brooksCoreyFlow lam μw μo) (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [brooksCoreyFlow_def, brooksCoreyFlow_def,
    div_lt_div_iff₀ (brooksCoreyMobilitySum_pos hlam hμw hμo hs₁)
      (brooksCoreyMobilitySum_pos hlam hμw hμo hs₂)]
  have hAw_nn : 0 ≤ brooksCoreyRelPermWater lam s₁ / μw :=
    div_nonneg (brooksCoreyRelPermWater_nonneg lam hs₁.1) hμw.le
  have hAw_lt : brooksCoreyRelPermWater lam s₁ / μw < brooksCoreyRelPermWater lam s₂ / μw :=
    div_lt_div_of_pos_right (strictMonoOn_brooksCoreyRelPermWater hlam hs₁.1 hs₂.1 hlt) hμw
  have hBo_pos : 0 < brooksCoreyRelPermOil lam s₁ / μo :=
    div_pos (brooksCoreyRelPermOil_pos hlam ⟨hs₁.1, hlt.trans_le hs₂.2⟩) hμo
  have hBo_lt : brooksCoreyRelPermOil lam s₂ / μo < brooksCoreyRelPermOil lam s₁ / μo :=
    div_lt_div_of_pos_right (strictAntiOn_brooksCoreyRelPermOil hlam hs₁ hs₂ hlt) hμo
  have hcross :=
    calc (brooksCoreyRelPermWater lam s₁ / μw) * (brooksCoreyRelPermOil lam s₂ / μo)
      _ ≤ (brooksCoreyRelPermWater lam s₁ / μw) * (brooksCoreyRelPermOil lam s₁ / μo) :=
        mul_le_mul_of_nonneg_left hBo_lt.le hAw_nn
      _ < (brooksCoreyRelPermWater lam s₂ / μw) * (brooksCoreyRelPermOil lam s₁ / μo) :=
        mul_lt_mul_of_pos_right hAw_lt hBo_pos
  linarith

/-- Strict interior range bound $f(s) \in (0, 1)$ for `brooksCoreyFlow` on $(0, 1)$ when
$\lambda, \mu_w, \mu_o > 0$. -/
theorem brooksCoreyFlow_mem_Ioo {lam μw μo : ℝ} (hlam : 0 < lam) (hμw : 0 < μw) (hμo : 0 < μo)
    {s : ℝ} (hs : s ∈ Ioo 0 1) : brooksCoreyFlow lam μw μo s ∈ Ioo 0 1 := by
  have hmono := strictMonoOn_brooksCoreyFlow hlam hμw hμo
  exact ⟨brooksCoreyFlow_zero hlam μw μo ▸
      hmono (left_mem_Icc.2 zero_le_one) ⟨hs.1.le, hs.2.le⟩ hs.1,
    brooksCoreyFlow_one lam hμw.ne' μo ▸
      hmono ⟨hs.1.le, hs.2.le⟩ (right_mem_Icc.2 zero_le_one) hs.2⟩

end ConcreteModels

end ConservationLaw
