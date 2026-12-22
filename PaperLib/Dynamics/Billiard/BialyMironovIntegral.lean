module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Bialy–Mironov Angular Billiard Generating Function and Integral Identities

This module formalizes the Bialy–Mironov angular billiard generating function in midpoint and
half-angle difference coordinates, its partial derivative bridges and second-order quadratic form
identity, the half-angle integration to the Bialy–Mironov integrand $U$, and the pointwise
symmetrized divergence identity and periodic integral identity for centrally symmetric planar
billiards, following.

## Main declarations

- `Dynamics.bmPsi`, `Dynamics.bmDelta`, `Dynamics.bialyMironovGenFunc`, `Dynamics.bmMomentumP`,
  `Dynamics.bmMomentumPPrime`, `Dynamics.bmS11`, `Dynamics.bmS22`, `Dynamics.bmS12`,
  `Dynamics.hasDerivAt_bialyMironovGenFunc_fst`, `Dynamics.hasDerivAt_bialyMironovGenFunc_snd`,
  `Dynamics.hasDerivAt_neg_bmMomentumP_fst`, `Dynamics.hasDerivAt_bmMomentumPPrime_snd`,
  `Dynamics.hasDerivAt_neg_bmMomentumP_snd`, `Dynamics.hasDerivAt_bmMomentumPPrime_fst`,
  `Dynamics.bm_quadratic_form_identity`: Bialy–Mironov generating function, first and second
  partial derivative bridges, and the second-order quadratic form identity.
- `Dynamics.bialyMironovIntegrandU`, `Dynamics.hasDerivAt_bialyMironovIntegrandU_delta`,
  `Dynamics.intervalIntegral_bm_quadratic_form_eq_bialyMironovIntegrandU`: the Bialy–Mironov
  integrand $U$ and its half-angle integral formula.
- `Dynamics.bmCentralH0`, `Dynamics.bmCentralDH0`, `Dynamics.bmCentralDDH0`, `Dynamics.bmMu0`,
  `Dynamics.bmDMu0`, `Dynamics.bmDDMu0`, `Dynamics.bmPotentialPhi`, `Dynamics.bmPotentialPhiDeriv`,
  `Dynamics.bmCentralIntegrandU`, `Dynamics.bialyMironov_symmetrized_pointwise_identity`,
  `Dynamics.bialyMironov_periodic_integral_identity`,
  `Dynamics.bialyMironov_periodic_integral_arccos_six`,
  `Dynamics.bialyMironov_periodic_integral_arccos_six_pos`: centrally symmetric support and
  double-angle jets, exact antiderivative potential, pointwise symmetrized divergence identity,
  periodic integral identity, and circular, harmonic, and non-elliptic strictly positive
  witnesses.

## References

* Qun Wang, Ke Zhang, *Gevrey regularity for the formally linearizable billiard of Treschev*,
  arXiv:2211.03182 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section GeneratingFunction

/-- Midpoint angle $\psi(\varphi, \varphi') = (\varphi + \varphi') / 2$ in Bialy–Mironov
coordinates. -/
noncomputable def bmPsi (φ φ' : ℝ) : ℝ :=
  (φ + φ') / 2

/-- Definitional formula for `Dynamics.bmPsi`. -/
@[simp, grind =]
lemma bmPsi_apply (φ φ' : ℝ) : bmPsi φ φ' = (φ + φ') / 2 := rfl

/-- Half-angle difference $\delta(\varphi, \varphi') = (\varphi' - \varphi) / 2$ in Bialy–Mironov
coordinates. -/
noncomputable def bmDelta (φ φ' : ℝ) : ℝ :=
  (φ' - φ) / 2

/-- Definitional formula for `Dynamics.bmDelta`. -/
@[simp, grind =]
lemma bmDelta_apply (φ φ' : ℝ) : bmDelta φ φ' = (φ' - φ) / 2 := rfl

/-- Bialy–Mironov non-standard generating function
$S(\varphi, \varphi') = 2 h(\psi(\varphi, \varphi')) \sin(\delta(\varphi, \varphi'))$ associated to
a support function $h : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def bialyMironovGenFunc (h : ℝ → ℝ) (φ φ' : ℝ) : ℝ :=
  2 * h (bmPsi φ φ') * Real.sin (bmDelta φ φ')

/-- Definitional formula for `Dynamics.bialyMironovGenFunc`. -/
@[simp, grind =]
lemma bialyMironovGenFunc_apply (h : ℝ → ℝ) (φ φ' : ℝ) :
    bialyMironovGenFunc h φ φ' = 2 * h (bmPsi φ φ') * Real.sin (bmDelta φ φ') :=
  rfl

/-- First Bialy–Mironov momentum expression $p(h, h', \delta) = h \cos \delta - h' \sin \delta$ at
real jet values $(h, h', \delta) \in \mathbb{R}^3$. -/
noncomputable def bmMomentumP (h dh d : ℝ) : ℝ :=
  h * Real.cos d - dh * Real.sin d

/-- Definitional formula for `Dynamics.bmMomentumP`. -/
@[simp, grind =]
lemma bmMomentumP_apply (h dh d : ℝ) :
    bmMomentumP h dh d = h * Real.cos d - dh * Real.sin d :=
  rfl

/-- Second Bialy–Mironov momentum expression $p'(h, h', \delta) = h \cos \delta + h' \sin \delta$
at real jet values $(h, h', \delta) \in \mathbb{R}^3$. -/
noncomputable def bmMomentumPPrime (h dh d : ℝ) : ℝ :=
  h * Real.cos d + dh * Real.sin d

/-- Definitional formula for `Dynamics.bmMomentumPPrime`. -/
@[simp, grind =]
lemma bmMomentumPPrime_apply (h dh d : ℝ) :
    bmMomentumPPrime h dh d = h * Real.cos d + dh * Real.sin d :=
  rfl

/-- Second partial derivative expression
$S_{11}(h, h', h'', \delta) = \frac{1}{2}(h'' - h) \sin \delta - h' \cos \delta$ at real jet values
$(h, h', h'', \delta) \in \mathbb{R}^4$. -/
noncomputable def bmS11 (h dh ddh d : ℝ) : ℝ :=
  1 / 2 * (ddh - h) * Real.sin d - dh * Real.cos d

/-- Definitional formula for `Dynamics.bmS11`. -/
@[simp, grind =]
lemma bmS11_apply (h dh ddh d : ℝ) :
    bmS11 h dh ddh d = 1 / 2 * (ddh - h) * Real.sin d - dh * Real.cos d :=
  rfl

/-- Second partial derivative expression
$S_{22}(h, h', h'', \delta) = \frac{1}{2}(h'' - h) \sin \delta + h' \cos \delta$ at real jet values
$(h, h', h'', \delta) \in \mathbb{R}^4$. -/
noncomputable def bmS22 (h dh ddh d : ℝ) : ℝ :=
  1 / 2 * (ddh - h) * Real.sin d + dh * Real.cos d

/-- Definitional formula for `Dynamics.bmS22`. -/
@[simp, grind =]
lemma bmS22_apply (h dh ddh d : ℝ) :
    bmS22 h dh ddh d = 1 / 2 * (ddh - h) * Real.sin d + dh * Real.cos d :=
  rfl

/-- Mixed second partial derivative expression
$S_{12}(h, h'', \delta) = \frac{1}{2}(h + h'') \sin \delta$ at real jet values
$(h, h'', \delta) \in \mathbb{R}^3$. -/
noncomputable def bmS12 (h ddh d : ℝ) : ℝ :=
  1 / 2 * (h + ddh) * Real.sin d

/-- Definitional formula for `Dynamics.bmS12`. -/
@[simp, grind =]
lemma bmS12_apply (h ddh d : ℝ) :
    bmS12 h ddh d = 1 / 2 * (h + ddh) * Real.sin d :=
  rfl

/-- Partial derivative of `Dynamics.bmPsi` with respect to its first angle argument. -/
lemma hasDerivAt_bmPsi_fst (φ φ' : ℝ) :
    HasDerivAt (fun u ↦ bmPsi u φ') (1 / 2) φ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u + φ') (1 + 0) φ :=
    (hasDerivAt_id φ).add (hasDerivAt_const φ φ')
  exact (h1.div_const 2).congr_deriv (by ring)

/-- Partial derivative of `Dynamics.bmPsi` with respect to its second angle argument. -/
lemma hasDerivAt_bmPsi_snd (φ φ' : ℝ) :
    HasDerivAt (fun u' ↦ bmPsi φ u') (1 / 2) φ' := by
  have h1 : HasDerivAt (fun u' : ℝ ↦ φ + u') (0 + 1) φ' :=
    (hasDerivAt_const φ' φ).add (hasDerivAt_id φ')
  exact (h1.div_const 2).congr_deriv (by ring)

/-- Partial derivative of `Dynamics.bmDelta` with respect to its first angle argument. -/
lemma hasDerivAt_bmDelta_fst (φ φ' : ℝ) :
    HasDerivAt (fun u ↦ bmDelta u φ') (-1 / 2) φ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ φ' - u) (0 - 1) φ :=
    (hasDerivAt_const φ φ').sub (hasDerivAt_id φ)
  exact (h1.div_const 2).congr_deriv (by ring)

/-- Partial derivative of `Dynamics.bmDelta` with respect to its second angle argument. -/
lemma hasDerivAt_bmDelta_snd (φ φ' : ℝ) :
    HasDerivAt (fun u' ↦ bmDelta φ u') (1 / 2) φ' := by
  have h1 : HasDerivAt (fun u' : ℝ ↦ u' - φ) (1 - 0) φ' :=
    (hasDerivAt_id φ').sub (hasDerivAt_const φ' φ)
  exact (h1.div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_comp_fst {h : ℝ → ℝ} {dh φ φ' : ℝ} (hh : HasDerivAt h dh (bmPsi φ φ')) :
    HasDerivAt (fun u ↦ h (bmPsi u φ')) (dh * (1 / 2)) φ :=
  HasDerivAt.comp φ hh (hasDerivAt_bmPsi_fst φ φ')

private lemma hasDerivAt_comp_snd {h : ℝ → ℝ} {dh φ φ' : ℝ} (hh : HasDerivAt h dh (bmPsi φ φ')) :
    HasDerivAt (fun u' ↦ h (bmPsi φ u')) (dh * (1 / 2)) φ' :=
  HasDerivAt.comp φ' hh (hasDerivAt_bmPsi_snd φ φ')

/-- First partial derivative $\partial_\varphi S(\varphi, \varphi') = -p$ of
`Dynamics.bialyMironovGenFunc` in terms of `Dynamics.bmMomentumP`. -/
theorem hasDerivAt_bialyMironovGenFunc_fst {h : ℝ → ℝ} {dh φ φ' : ℝ}
    (hh : HasDerivAt h dh (bmPsi φ φ')) :
    HasDerivAt (fun u ↦ bialyMironovGenFunc h u φ')
      (-bmMomentumP (h (bmPsi φ φ')) dh (bmDelta φ φ')) φ := by
  have h_prod := ((hasDerivAt_comp_fst hh).const_mul 2).mul (hasDerivAt_bmDelta_fst φ φ').sin
  exact h_prod.congr_deriv (by rw [bmMomentumP_apply]; ring)

/-- First partial derivative $\partial_{\varphi'} S(\varphi, \varphi') = p'$ of
`Dynamics.bialyMironovGenFunc` in terms of `Dynamics.bmMomentumPPrime`. -/
theorem hasDerivAt_bialyMironovGenFunc_snd {h : ℝ → ℝ} {dh φ φ' : ℝ}
    (hh : HasDerivAt h dh (bmPsi φ φ')) :
    HasDerivAt (fun u' ↦ bialyMironovGenFunc h φ u')
      (bmMomentumPPrime (h (bmPsi φ φ')) dh (bmDelta φ φ')) φ' := by
  have h_prod := ((hasDerivAt_comp_snd hh).const_mul 2).mul (hasDerivAt_bmDelta_snd φ φ').sin
  exact h_prod.congr_deriv (by rw [bmMomentumPPrime_apply]; ring)

/-- Second partial derivative $S_{11} = \partial_\varphi(-p)$ of the Bialy–Mironov generating
function along $h$ and $h'$. -/
theorem hasDerivAt_neg_bmMomentumP_fst {h dh : ℝ → ℝ} {ddh φ φ' : ℝ}
    (hh : HasDerivAt h (dh (bmPsi φ φ')) (bmPsi φ φ'))
    (hdh : HasDerivAt dh ddh (bmPsi φ φ')) :
    HasDerivAt (fun u ↦ -bmMomentumP (h (bmPsi u φ')) (dh (bmPsi u φ')) (bmDelta u φ'))
      (bmS11 (h (bmPsi φ φ')) (dh (bmPsi φ φ')) ddh (bmDelta φ φ')) φ := by
  have h_res := (((hasDerivAt_comp_fst hh).mul (hasDerivAt_bmDelta_fst φ φ').cos).sub
    ((hasDerivAt_comp_fst hdh).mul (hasDerivAt_bmDelta_fst φ φ').sin)).neg
  exact h_res.congr_deriv (by rw [bmS11_apply]; ring)

/-- Second partial derivative $S_{22} = \partial_{\varphi'}(p')$ of the Bialy–Mironov generating
function along $h$ and $h'$. -/
theorem hasDerivAt_bmMomentumPPrime_snd {h dh : ℝ → ℝ} {ddh φ φ' : ℝ}
    (hh : HasDerivAt h (dh (bmPsi φ φ')) (bmPsi φ φ'))
    (hdh : HasDerivAt dh ddh (bmPsi φ φ')) :
    HasDerivAt (fun u' ↦ bmMomentumPPrime (h (bmPsi φ u')) (dh (bmPsi φ u')) (bmDelta φ u'))
      (bmS22 (h (bmPsi φ φ')) (dh (bmPsi φ φ')) ddh (bmDelta φ φ')) φ' := by
  have h_res := ((hasDerivAt_comp_snd hh).mul (hasDerivAt_bmDelta_snd φ φ').cos).add
    ((hasDerivAt_comp_snd hdh).mul (hasDerivAt_bmDelta_snd φ φ').sin)
  exact h_res.congr_deriv (by rw [bmS22_apply]; ring)

/-- Mixed second partial derivative $S_{12} = \partial_{\varphi'}(-p)$ of the Bialy–Mironov
generating function along $h$ and $h'$. -/
theorem hasDerivAt_neg_bmMomentumP_snd {h dh : ℝ → ℝ} {ddh φ φ' : ℝ}
    (hh : HasDerivAt h (dh (bmPsi φ φ')) (bmPsi φ φ'))
    (hdh : HasDerivAt dh ddh (bmPsi φ φ')) :
    HasDerivAt (fun u' ↦ -bmMomentumP (h (bmPsi φ u')) (dh (bmPsi φ u')) (bmDelta φ u'))
      (bmS12 (h (bmPsi φ φ')) ddh (bmDelta φ φ')) φ' := by
  have h_res := (((hasDerivAt_comp_snd hh).mul (hasDerivAt_bmDelta_snd φ φ').cos).sub
    ((hasDerivAt_comp_snd hdh).mul (hasDerivAt_bmDelta_snd φ φ').sin)).neg
  exact h_res.congr_deriv (by rw [bmS12_apply]; ring)

/-- Mixed second partial derivative $S_{21} = \partial_\varphi(p') = S_{12}$ of the Bialy–Mironov
generating function along $h$ and $h'$. -/
theorem hasDerivAt_bmMomentumPPrime_fst {h dh : ℝ → ℝ} {ddh φ φ' : ℝ}
    (hh : HasDerivAt h (dh (bmPsi φ φ')) (bmPsi φ φ'))
    (hdh : HasDerivAt dh ddh (bmPsi φ φ')) :
    HasDerivAt (fun u ↦ bmMomentumPPrime (h (bmPsi u φ')) (dh (bmPsi u φ')) (bmDelta u φ'))
      (bmS12 (h (bmPsi φ φ')) ddh (bmDelta φ φ')) φ := by
  have h_res := ((hasDerivAt_comp_fst hh).mul (hasDerivAt_bmDelta_fst φ φ').cos).add
    ((hasDerivAt_comp_fst hdh).mul (hasDerivAt_bmDelta_fst φ φ').sin)
  exact h_res.congr_deriv (by rw [bmS12_apply]; ring)

/-- Exact Bialy–Mironov quadratic form identity:
$S_{11} p^2 + S_{22} (p')^2 + 2 S_{12} p p' =
2 \sin \delta (-h (h')^2 + (h'' h^2 + 3 h (h')^2) \cos^2 \delta)$. -/
theorem bm_quadratic_form_identity (h dh ddh d : ℝ) :
    bmS11 h dh ddh d * (bmMomentumP h dh d) ^ 2 +
        bmS22 h dh ddh d * (bmMomentumPPrime h dh d) ^ 2 +
        2 * bmS12 h ddh d * bmMomentumP h dh d * bmMomentumPPrime h dh d =
      2 * Real.sin d * (-h * dh ^ 2 + (ddh * h ^ 2 + 3 * h * dh ^ 2) * (Real.cos d) ^ 2) := by
  simp only [bmS11_apply, bmS22_apply, bmS12_apply, bmMomentumP_apply, bmMomentumPPrime_apply]
  have hsc : (Real.sin d) ^ 2 = 1 - (Real.cos d) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq d]
  calc (1 / 2 * (ddh - h) * Real.sin d - dh * Real.cos d) *
          (h * Real.cos d - dh * Real.sin d) ^ 2 +
        (1 / 2 * (ddh - h) * Real.sin d + dh * Real.cos d) *
          (h * Real.cos d + dh * Real.sin d) ^ 2 +
        2 * (1 / 2 * (h + ddh) * Real.sin d) *
          (h * Real.cos d - dh * Real.sin d) * (h * Real.cos d + dh * Real.sin d)
      = 2 * Real.sin d * (ddh * h ^ 2 * (Real.cos d) ^ 2 -
          h * dh ^ 2 * (Real.sin d) ^ 2 + 2 * h * dh ^ 2 * (Real.cos d) ^ 2) := by ring
    _ = 2 * Real.sin d * (-h * dh ^ 2 + (ddh * h ^ 2 + 3 * h * dh ^ 2) * (Real.cos d) ^ 2) := by
      rw [hsc]
      ring

/-- The Bialy–Mironov integrand $U(h, h', h'', d)$ defined at real jet values
$(h, h', h'', d) \in \mathbb{R}^4$ by
$-h(h')^2(h + h'')(d / 2 - \sin(2d) / 4) +
(h'' h^2 + 3 h (h')^2)(h + h'')(d / 8 - \sin(4d) / 32)$. -/
noncomputable def bialyMironovIntegrandU (h dh ddh d : ℝ) : ℝ :=
  -h * dh ^ 2 * (h + ddh) * (1 / 2 * d - 1 / 4 * Real.sin (2 * d)) +
    (ddh * h ^ 2 + 3 * h * dh ^ 2) * (h + ddh) * (1 / 8 * d - 1 / 32 * Real.sin (4 * d))

/-- Definitional formula for `Dynamics.bialyMironovIntegrandU`. -/
@[simp, grind =]
lemma bialyMironovIntegrandU_apply (h dh ddh d : ℝ) :
    bialyMironovIntegrandU h dh ddh d =
      -h * dh ^ 2 * (h + ddh) * (1 / 2 * d - 1 / 4 * Real.sin (2 * d)) +
        (ddh * h ^ 2 + 3 * h * dh ^ 2) * (h + ddh) * (1 / 8 * d - 1 / 32 * Real.sin (4 * d)) :=
  rfl

private lemma hasDerivAt_sin_sq_primitive (δ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 / 2 * u - 1 / 4 * Real.sin (2 * u)) ((Real.sin δ) ^ 2) δ := by
  have h1 := (hasDerivAt_id δ).const_mul (1 / 2 : ℝ)
  have h2 := ((hasDerivAt_id δ).const_mul (2 : ℝ)).sin.const_mul (1 / 4 : ℝ)
  have h3 := h1.sub h2
  have hcos : Real.cos (2 * δ) = 1 - 2 * (Real.sin δ) ^ 2 := by
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq δ]
  exact h3.congr_deriv (by
    dsimp only [id_eq]
    rw [hcos]
    ring)

private lemma hasDerivAt_sin_sq_cos_sq_primitive (δ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 / 8 * u - 1 / 32 * Real.sin (4 * u))
      ((Real.sin δ) ^ 2 * (Real.cos δ) ^ 2) δ := by
  have h1 := (hasDerivAt_id δ).const_mul (1 / 8 : ℝ)
  have h2 := ((hasDerivAt_id δ).const_mul (4 : ℝ)).sin.const_mul (1 / 32 : ℝ)
  have h3 := h1.sub h2
  have h4 : (4 : ℝ) * δ = 2 * (2 * δ) := by ring
  have hcos2 : (Real.cos (2 * δ)) ^ 2 = 1 - (Real.sin (2 * δ)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * δ)]
  have hcos : Real.cos (4 * δ) = 1 - 8 * (Real.sin δ) ^ 2 * (Real.cos δ) ^ 2 := by
    rw [h4, Real.cos_two_mul', hcos2, Real.sin_two_mul]
    ring
  exact h3.congr_deriv (by
    dsimp only [id_eq]
    rw [hcos]
    ring)

/-- Derivative of `Dynamics.bialyMironovIntegrandU` with respect to the half-angle $\delta$:
$\partial_\delta U(h, h', h'', \delta) = \frac{1}{2}(h + h'') \sin \delta
(S_{11} p^2 + S_{22} (p')^2 + 2 S_{12} p p')$. -/
theorem hasDerivAt_bialyMironovIntegrandU_delta (h dh ddh δ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ bialyMironovIntegrandU h dh ddh u)
      (1 / 2 * (h + ddh) * Real.sin δ *
        (bmS11 h dh ddh δ * (bmMomentumP h dh δ) ^ 2 +
          bmS22 h dh ddh δ * (bmMomentumPPrime h dh δ) ^ 2 +
          2 * bmS12 h ddh δ * bmMomentumP h dh δ * bmMomentumPPrime h dh δ)) δ := by
  have h1 := (hasDerivAt_sin_sq_primitive δ).const_mul (-h * dh ^ 2 * (h + ddh))
  have h2 := (hasDerivAt_sin_sq_cos_sq_primitive δ).const_mul
    ((ddh * h ^ 2 + 3 * h * dh ^ 2) * (h + ddh))
  have h3 := h1.add h2
  rw [bm_quadratic_form_identity]
  exact h3.congr_deriv (by ring)

/-- Integral over $\delta \in [0, d]$ of the weighted Bialy–Mironov quadratic form equals
`Dynamics.bialyMironovIntegrandU` at $(h, h', h'', d)$. -/
theorem intervalIntegral_bm_quadratic_form_eq_bialyMironovIntegrandU (h dh ddh d : ℝ) :
    ∫ δ in (0 : ℝ)..d,
      1 / 2 * (h + ddh) * Real.sin δ *
        (bmS11 h dh ddh δ * (bmMomentumP h dh δ) ^ 2 +
          bmS22 h dh ddh δ * (bmMomentumPPrime h dh δ) ^ 2 +
          2 * bmS12 h ddh δ * bmMomentumP h dh δ * bmMomentumPPrime h dh δ) =
      bialyMironovIntegrandU h dh ddh d := by
  have hcont : Continuous (fun δ : ℝ ↦
      1 / 2 * (h + ddh) * Real.sin δ *
        (bmS11 h dh ddh δ * (bmMomentumP h dh δ) ^ 2 +
          bmS22 h dh ddh δ * (bmMomentumPPrime h dh δ) ^ 2 +
          2 * bmS12 h ddh δ * bmMomentumP h dh δ * bmMomentumPPrime h dh δ)) := by
    simp only [bmS11_apply, bmS22_apply, bmS12_apply, bmMomentumP_apply, bmMomentumPPrime_apply]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun δ _ ↦ hasDerivAt_bialyMironovIntegrandU_delta h dh ddh δ)
    (hcont.intervalIntegrable 0 d)]
  have h0 : bialyMironovIntegrandU h dh ddh 0 = 0 := by
    simp [bialyMironovIntegrandU_apply]
  linarith

/-- Continuity of the composed Bialy–Mironov integrand
$\psi \mapsto U(h(\psi), h'(\psi), h''(\psi), d(\psi))$ for continuous functions
$h, h', h'', d : \mathbb{R} \to \mathbb{R}$. -/
theorem continuous_bialyMironovIntegrandU_comp {h dh ddh d : ℝ → ℝ}
    (hh : Continuous h) (hdh : Continuous dh) (hddh : Continuous ddh) (hd : Continuous d) :
    Continuous (fun ψ : ℝ ↦ bialyMironovIntegrandU (h ψ) (dh ψ) (ddh ψ) (d ψ)) := by
  simp only [bialyMironovIntegrandU_apply]
  fun_prop

end GeneratingFunction

section CentrallySymmetricIdentity

/-- Centrally symmetric support value $h_0(R_0, d_0) = R_0 \sin d_0$. -/
noncomputable def bmCentralH0 (R0 d0 : ℝ) : ℝ :=
  R0 * Real.sin d0

/-- Definitional formula for `Dynamics.bmCentralH0`. -/
@[simp, grind =]
lemma bmCentralH0_apply (R0 d0 : ℝ) : bmCentralH0 R0 d0 = R0 * Real.sin d0 := rfl

/-- Centrally symmetric first support derivative $h_0'(R_0, d_0, d_0') = R_0 \cos d_0 \, d_0'$. -/
noncomputable def bmCentralDH0 (R0 d0 dd0 : ℝ) : ℝ :=
  R0 * Real.cos d0 * dd0

/-- Definitional formula for `Dynamics.bmCentralDH0`. -/
@[simp, grind =]
lemma bmCentralDH0_apply (R0 d0 dd0 : ℝ) :
    bmCentralDH0 R0 d0 dd0 = R0 * Real.cos d0 * dd0 :=
  rfl

/-- Centrally symmetric second support derivative
$h_0''(R_0, d_0, d_0', d_0'') = R_0 \cos d_0 \, d_0'' - R_0 \sin d_0 \, (d_0')^2$. -/
noncomputable def bmCentralDDH0 (R0 d0 dd0 ddd0 : ℝ) : ℝ :=
  R0 * Real.cos d0 * ddd0 - R0 * Real.sin d0 * dd0 ^ 2

/-- Definitional formula for `Dynamics.bmCentralDDH0`. -/
@[simp, grind =]
lemma bmCentralDDH0_apply (R0 d0 dd0 ddd0 : ℝ) :
    bmCentralDDH0 R0 d0 dd0 ddd0 = R0 * Real.cos d0 * ddd0 - R0 * Real.sin d0 * dd0 ^ 2 :=
  rfl

/-- Double-angle cosine $\mu_0(d_0) = \cos(2 d_0)$. -/
noncomputable def bmMu0 (d0 : ℝ) : ℝ :=
  Real.cos (2 * d0)

/-- Definitional formula for `Dynamics.bmMu0`. -/
@[simp, grind =]
lemma bmMu0_apply (d0 : ℝ) : bmMu0 d0 = Real.cos (2 * d0) := rfl

/-- Evaluation of `Dynamics.bmMu0` at $0$. -/
lemma bmMu0_zero : bmMu0 0 = 1 := by
  simp

/-- Even symmetry of `Dynamics.bmMu0`. -/
lemma bmMu0_neg (d0 : ℝ) : bmMu0 (-d0) = bmMu0 d0 := by
  simp [mul_neg, Real.cos_neg]

/-- Formal first derivative $\mu_0'(d_0, d_0') = -2 \sin(2 d_0) d_0'$ of `Dynamics.bmMu0`. -/
noncomputable def bmDMu0 (d0 dd0 : ℝ) : ℝ :=
  -2 * Real.sin (2 * d0) * dd0

/-- Definitional formula for `Dynamics.bmDMu0`. -/
@[simp, grind =]
lemma bmDMu0_apply (d0 dd0 : ℝ) : bmDMu0 d0 dd0 = -2 * Real.sin (2 * d0) * dd0 := rfl

/-- Formal second derivative
$\mu_0''(d_0, d_0', d_0'') = -2 \sin(2 d_0) d_0'' - 4 \cos(2 d_0) (d_0')^2$ of `Dynamics.bmMu0`. -/
noncomputable def bmDDMu0 (d0 dd0 ddd0 : ℝ) : ℝ :=
  -2 * Real.sin (2 * d0) * ddd0 - 4 * Real.cos (2 * d0) * dd0 ^ 2

/-- Definitional formula for `Dynamics.bmDDMu0`. -/
@[simp, grind =]
lemma bmDDMu0_apply (d0 dd0 ddd0 : ℝ) :
    bmDDMu0 d0 dd0 ddd0 = -2 * Real.sin (2 * d0) * ddd0 - 4 * Real.cos (2 * d0) * dd0 ^ 2 :=
  rfl

/-- Exact antiderivative potential $\Phi(R_0, d_0, d_0')$ whose chain-rule derivative cancels the
non-quadratic terms in the symmetrized Bialy–Mironov integrand. -/
noncomputable def bmPotentialPhi (R0 d0 dd0 : ℝ) : ℝ :=
  R0 ^ 4 * (-Real.pi / 256 * Real.sin (4 * d0) * (dd0 + dd0 ^ 3) +
    1 / 32 * (d0 - Real.pi / 4) * Real.sin (2 * d0) * (dd0 - dd0 ^ 3) +
    1 / 64 * (Real.sin (2 * d0)) ^ 2 * Real.cos (2 * d0) * (dd0 ^ 3 - dd0))

/-- Definitional formula for `Dynamics.bmPotentialPhi`. -/
@[simp, grind =]
lemma bmPotentialPhi_apply (R0 d0 dd0 : ℝ) :
    bmPotentialPhi R0 d0 dd0 =
      R0 ^ 4 * (-Real.pi / 256 * Real.sin (4 * d0) * (dd0 + dd0 ^ 3) +
        1 / 32 * (d0 - Real.pi / 4) * Real.sin (2 * d0) * (dd0 - dd0 ^ 3) +
        1 / 64 * (Real.sin (2 * d0)) ^ 2 * Real.cos (2 * d0) * (dd0 ^ 3 - dd0)) :=
  rfl

/-- Evaluation of `Dynamics.bmPotentialPhi` when $R_0 = 0$. -/
lemma bmPotentialPhi_zero_left (d0 dd0 : ℝ) : bmPotentialPhi 0 d0 dd0 = 0 := by
  simp

/-- Evaluation of `Dynamics.bmPotentialPhi` when $d_0' = 0$. -/
lemma bmPotentialPhi_zero_right (R0 d0 : ℝ) : bmPotentialPhi R0 d0 0 = 0 := by
  simp

/-- Even symmetry of `Dynamics.bmPotentialPhi` in the radial scale $R_0$. -/
lemma bmPotentialPhi_neg_left (R0 d0 dd0 : ℝ) :
    bmPotentialPhi (-R0) d0 dd0 = bmPotentialPhi R0 d0 dd0 := by
  rw [bmPotentialPhi_apply, bmPotentialPhi_apply]
  ring

/-- Formal chain-rule derivative $\Phi'(R_0, d_0, d_0', d_0'')$ of `Dynamics.bmPotentialPhi`. -/
noncomputable def bmPotentialPhiDeriv (R0 d0 dd0 ddd0 : ℝ) : ℝ :=
  R0 ^ 4 * (-Real.pi / 256 * (4 * Real.cos (4 * d0) * dd0 * (dd0 + dd0 ^ 3) +
      Real.sin (4 * d0) * (1 + 3 * dd0 ^ 2) * ddd0) +
    1 / 32 * (dd0 * Real.sin (2 * d0) * (dd0 - dd0 ^ 3) +
      (d0 - Real.pi / 4) * 2 * Real.cos (2 * d0) * dd0 * (dd0 - dd0 ^ 3) +
      (d0 - Real.pi / 4) * Real.sin (2 * d0) * (1 - 3 * dd0 ^ 2) * ddd0) +
    1 / 64 * ((4 * Real.sin (2 * d0) * (Real.cos (2 * d0)) ^ 2 -
        2 * (Real.sin (2 * d0)) ^ 3) * dd0 * (dd0 ^ 3 - dd0) +
      (Real.sin (2 * d0)) ^ 2 * Real.cos (2 * d0) * (3 * dd0 ^ 2 - 1) * ddd0))

/-- Definitional formula for `Dynamics.bmPotentialPhiDeriv`. -/
@[simp, grind =]
lemma bmPotentialPhiDeriv_apply (R0 d0 dd0 ddd0 : ℝ) :
    bmPotentialPhiDeriv R0 d0 dd0 ddd0 =
      R0 ^ 4 * (-Real.pi / 256 * (4 * Real.cos (4 * d0) * dd0 * (dd0 + dd0 ^ 3) +
          Real.sin (4 * d0) * (1 + 3 * dd0 ^ 2) * ddd0) +
        1 / 32 * (dd0 * Real.sin (2 * d0) * (dd0 - dd0 ^ 3) +
          (d0 - Real.pi / 4) * 2 * Real.cos (2 * d0) * dd0 * (dd0 - dd0 ^ 3) +
          (d0 - Real.pi / 4) * Real.sin (2 * d0) * (1 - 3 * dd0 ^ 2) * ddd0) +
        1 / 64 * ((4 * Real.sin (2 * d0) * (Real.cos (2 * d0)) ^ 2 -
            2 * (Real.sin (2 * d0)) ^ 3) * dd0 * (dd0 ^ 3 - dd0) +
          (Real.sin (2 * d0)) ^ 2 * Real.cos (2 * d0) * (3 * dd0 ^ 2 - 1) * ddd0)) :=
  rfl

/-- Chain-rule derivative bridge from `Dynamics.bmCentralH0` to `Dynamics.bmCentralDH0`. -/
theorem hasDerivAt_bmCentralH0 {d0 : ℝ → ℝ} {R0 dd0 ψ : ℝ}
    (hd0 : HasDerivAt d0 dd0 ψ) :
    HasDerivAt (fun u ↦ bmCentralH0 R0 (d0 u)) (bmCentralDH0 R0 (d0 ψ) dd0) ψ := by
  have h := hd0.sin.const_mul R0
  exact h.congr_deriv (by rw [bmCentralDH0_apply]; ring)

/-- Chain-rule derivative bridge from `Dynamics.bmCentralDH0` to `Dynamics.bmCentralDDH0`. -/
theorem hasDerivAt_bmCentralDH0 {d0 dd0 : ℝ → ℝ} {R0 ddd0 ψ : ℝ}
    (hd0 : HasDerivAt d0 (dd0 ψ) ψ) (hdd0 : HasDerivAt dd0 ddd0 ψ) :
    HasDerivAt (fun u ↦ bmCentralDH0 R0 (d0 u) (dd0 u))
      (bmCentralDDH0 R0 (d0 ψ) (dd0 ψ) ddd0) ψ := by
  have h := (hd0.cos.const_mul R0).mul hdd0
  exact h.congr_deriv (by rw [bmCentralDDH0_apply]; ring)

/-- Chain-rule derivative bridge from `Dynamics.bmMu0` to `Dynamics.bmDMu0`. -/
theorem hasDerivAt_bmMu0 {d0 : ℝ → ℝ} {dd0 ψ : ℝ}
    (hd0 : HasDerivAt d0 dd0 ψ) :
    HasDerivAt (fun u ↦ bmMu0 (d0 u)) (bmDMu0 (d0 ψ) dd0) ψ := by
  have h := (hd0.const_mul 2).cos
  exact h.congr_deriv (by rw [bmDMu0_apply]; ring)

/-- Chain-rule derivative bridge from `Dynamics.bmDMu0` to `Dynamics.bmDDMu0`. -/
theorem hasDerivAt_bmDMu0 {d0 dd0 : ℝ → ℝ} {ddd0 ψ : ℝ}
    (hd0 : HasDerivAt d0 (dd0 ψ) ψ) (hdd0 : HasDerivAt dd0 ddd0 ψ) :
    HasDerivAt (fun u ↦ bmDMu0 (d0 u) (dd0 u))
      (bmDDMu0 (d0 ψ) (dd0 ψ) ddd0) ψ := by
  have h := ((hd0.const_mul 2).sin.const_mul (-2)).mul hdd0
  exact h.congr_deriv (by rw [bmDDMu0_apply]; ring)

/-- Chain-rule derivative bridge from `Dynamics.bmPotentialPhi` to
`Dynamics.bmPotentialPhiDeriv`. -/
theorem hasDerivAt_bmPotentialPhi {d0 dd0 : ℝ → ℝ} {R0 ddd0 ψ : ℝ}
    (hd0 : HasDerivAt d0 (dd0 ψ) ψ) (hdd0 : HasDerivAt dd0 ddd0 ψ) :
    HasDerivAt (fun u ↦ bmPotentialPhi R0 (d0 u) (dd0 u))
      (bmPotentialPhiDeriv R0 (d0 ψ) (dd0 ψ) ddd0) ψ := by
  have h2d := hd0.const_mul 2
  have h4d := hd0.const_mul 4
  have hsin2 := h2d.sin
  have hcos2 := h2d.cos
  have hsin4 := h4d.sin
  have hdd3 : HasDerivAt (fun u ↦ (dd0 u) ^ 3) (↑3 * dd0 ψ ^ (3 - 1) * ddd0) ψ := hdd0.pow 3
  have ht1 := (hsin4.const_mul (-Real.pi / 256)).mul (hdd0.add hdd3)
  have ht2 := (((hd0.sub_const (Real.pi / 4)).const_mul (1 / 32)).mul hsin2).mul (hdd0.sub hdd3)
  have hsin2_sq : HasDerivAt (fun u ↦ (Real.sin (2 * d0 u)) ^ 2)
      (↑2 * Real.sin (2 * d0 ψ) ^ (2 - 1) * (Real.cos (2 * d0 ψ) * (2 * dd0 ψ))) ψ :=
    hsin2.pow 2
  have ht3 := ((hsin2_sq.const_mul (1 / 64)).mul hcos2).mul (hdd3.sub hdd0)
  have htot := ((ht1.add ht2).add ht3).const_mul (R0 ^ 4)
  exact htot.congr_deriv (by
    rw [bmPotentialPhiDeriv_apply]
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring)

private lemma sin_four_mul_eq (d0 : ℝ) :
    Real.sin (4 * d0) =
      4 * Real.sin d0 * Real.cos d0 * ((Real.cos d0) ^ 2 - (Real.sin d0) ^ 2) := by
  have h4 : (4 : ℝ) * d0 = 2 * (2 * d0) := by ring
  rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul']
  ring

private lemma cos_four_mul_eq (d0 : ℝ) :
    Real.cos (4 * d0) =
      ((Real.cos d0) ^ 2 - (Real.sin d0) ^ 2) ^ 2 - 4 * (Real.sin d0) ^ 2 * (Real.cos d0) ^ 2 := by
  have h4 : (4 : ℝ) * d0 = 2 * (2 * d0) := by ring
  rw [h4, Real.cos_two_mul', Real.sin_two_mul, Real.cos_two_mul']
  ring

private lemma sin_two_mul_pi_div_two_sub (d0 : ℝ) :
    Real.sin (2 * (Real.pi / 2 - d0)) = Real.sin (2 * d0) := by
  have h : 2 * (Real.pi / 2 - d0) = Real.pi - 2 * d0 := by ring
  rw [h, Real.sin_pi_sub]

private lemma sin_four_mul_pi_div_two_sub (d0 : ℝ) :
    Real.sin (4 * (Real.pi / 2 - d0)) = -Real.sin (4 * d0) := by
  have h : 4 * (Real.pi / 2 - d0) = 2 * Real.pi - 4 * d0 := by ring
  rw [h, Real.sin_two_pi_sub]

private lemma bialyMironov_symmetrized_alg_identity (R0 d0 dd0 ddd0 p s c : ℝ)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    1 / 2 * (-(R0 * s) * (R0 * c * dd0) ^ 2 *
          (R0 * s + (R0 * c * ddd0 - R0 * s * dd0 ^ 2)) *
          (1 / 2 * d0 - 1 / 4 * (2 * s * c)) +
        ((R0 * c * ddd0 - R0 * s * dd0 ^ 2) * (R0 * s) ^ 2 +
            3 * (R0 * s) * (R0 * c * dd0) ^ 2) *
          (R0 * s + (R0 * c * ddd0 - R0 * s * dd0 ^ 2)) *
          (1 / 8 * d0 - 1 / 32 * (4 * s * c * (c ^ 2 - s ^ 2))) +
        (-(R0 * c) * (R0 * s * -dd0) ^ 2 *
          (R0 * c + (R0 * s * -ddd0 - R0 * c * (-dd0) ^ 2)) *
          (1 / 2 * (p / 2 - d0) - 1 / 4 * (2 * s * c)) +
        ((R0 * s * -ddd0 - R0 * c * (-dd0) ^ 2) * (R0 * c) ^ 2 +
            3 * (R0 * c) * (R0 * s * -dd0) ^ 2) *
          (R0 * c + (R0 * s * -ddd0 - R0 * c * (-dd0) ^ 2)) *
          (1 / 8 * (p / 2 - d0) - 1 / 32 * -(4 * s * c * (c ^ 2 - s ^ 2))))) =
      p * R0 ^ 4 / 512 *
          ((-2 * (2 * s * c) * ddd0 - 4 * (c ^ 2 - s ^ 2) * dd0 ^ 2) ^ 2 -
            4 * (-2 * (2 * s * c) * dd0) ^ 2) +
        R0 ^ 4 * (-p / 256 *
            (4 * ((c ^ 2 - s ^ 2) ^ 2 - 4 * s ^ 2 * c ^ 2) * dd0 * (dd0 + dd0 ^ 3) +
              4 * s * c * (c ^ 2 - s ^ 2) * (1 + 3 * dd0 ^ 2) * ddd0) +
          1 / 32 * (dd0 * (2 * s * c) * (dd0 - dd0 ^ 3) +
            (d0 - p / 4) * 2 * (c ^ 2 - s ^ 2) * dd0 * (dd0 - dd0 ^ 3) +
            (d0 - p / 4) * (2 * s * c) * (1 - 3 * dd0 ^ 2) * ddd0) +
          1 / 64 * ((4 * (2 * s * c) * (c ^ 2 - s ^ 2) ^ 2 -
              2 * (2 * s * c) ^ 3) * dd0 * (dd0 ^ 3 - dd0) +
            (2 * s * c) ^ 2 * (c ^ 2 - s ^ 2) * (3 * dd0 ^ 2 - 1) * ddd0)) := by
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs3 : s ^ 3 = s * (1 - c ^ 2) := by linear_combination s * hs2
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by linear_combination (s ^ 2 + 1 - c ^ 2) * hs2
  have hs5 : s ^ 5 = s * (1 - c ^ 2) ^ 2 := by linear_combination s * hs4
  have hs6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by linear_combination (1 - c ^ 2) ^ 2 * hs2 + s ^ 2 * hs4
  have hs7 : s ^ 7 = s * (1 - c ^ 2) ^ 3 := by linear_combination s * hs6
  ring_nf
  rw [hs7, hs6, hs5, hs4, hs3, hs2]
  ring

/-- Exact pointwise divergence identity for the centrally symmetric Bialy–Mironov integrand: for
all $R_0, d_0, d_0', d_0'' \in \mathbb{R}$, the average of `Dynamics.bialyMironovIntegrandU` at
$(d_0, d_0', d_0'')$ and $(\pi / 2 - d_0, -d_0', -d_0'')$ equals
$\frac{\pi R_0^4}{512} ((\mu_0'')^2 - 4(\mu_0')^2) + \Phi'(R_0, d_0, d_0', d_0'')$. -/
theorem bialyMironov_symmetrized_pointwise_identity (R0 d0 dd0 ddd0 : ℝ) :
    1 / 2 * (bialyMironovIntegrandU
          (bmCentralH0 R0 d0) (bmCentralDH0 R0 d0 dd0) (bmCentralDDH0 R0 d0 dd0 ddd0) d0 +
        bialyMironovIntegrandU
          (bmCentralH0 R0 (Real.pi / 2 - d0))
          (bmCentralDH0 R0 (Real.pi / 2 - d0) (-dd0))
          (bmCentralDDH0 R0 (Real.pi / 2 - d0) (-dd0) (-ddd0))
          (Real.pi / 2 - d0)) =
      Real.pi * R0 ^ 4 / 512 * ((bmDDMu0 d0 dd0 ddd0) ^ 2 - 4 * (bmDMu0 d0 dd0) ^ 2) +
        bmPotentialPhiDeriv R0 d0 dd0 ddd0 := by
  simp only [bialyMironovIntegrandU_apply, bmCentralH0_apply, bmCentralDH0_apply,
    bmCentralDDH0_apply, bmDMu0_apply, bmDDMu0_apply, bmPotentialPhiDeriv_apply]
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    sin_two_mul_pi_div_two_sub, sin_four_mul_pi_div_two_sub,
    sin_four_mul_eq, cos_four_mul_eq, Real.sin_two_mul, Real.cos_two_mul']
  exact bialyMironov_symmetrized_alg_identity R0 d0 dd0 ddd0 Real.pi
    (Real.sin d0) (Real.cos d0) (Real.sin_sq_add_cos_sq d0)

/-- The centrally symmetric Bialy–Mironov integrand $U_{R_0, d_0}(\psi)$ associated to angle-jet
profiles $d_0, d_0', d_0'' : \mathbb{R} \to \mathbb{R}$ at $\psi \in \mathbb{R}$. -/
noncomputable def bmCentralIntegrandU (R0 : ℝ) (d0 dd0 ddd0 : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  bialyMironovIntegrandU
    (bmCentralH0 R0 (d0 ψ)) (bmCentralDH0 R0 (d0 ψ) (dd0 ψ))
    (bmCentralDDH0 R0 (d0 ψ) (dd0 ψ) (ddd0 ψ)) (d0 ψ)

/-- Definitional pointwise formula for `Dynamics.bmCentralIntegrandU`. -/
@[simp, grind =]
lemma bmCentralIntegrandU_apply (R0 : ℝ) (d0 dd0 ddd0 : ℝ → ℝ) (ψ : ℝ) :
    bmCentralIntegrandU R0 d0 dd0 ddd0 ψ =
      bialyMironovIntegrandU
        (bmCentralH0 R0 (d0 ψ)) (bmCentralDH0 R0 (d0 ψ) (dd0 ψ))
        (bmCentralDDH0 R0 (d0 ψ) (dd0 ψ) (ddd0 ψ)) (d0 ψ) :=
  rfl

/-- Continuity of `Dynamics.bmCentralIntegrandU` for continuous functions
$d_0, d_0', d_0'' : \mathbb{R} \to \mathbb{R}$. -/
theorem continuous_bmCentralIntegrandU (R0 : ℝ) {d0 dd0 ddd0 : ℝ → ℝ}
    (hd0 : Continuous d0) (hdd0 : Continuous dd0) (hddd0 : Continuous ddd0) :
    Continuous (bmCentralIntegrandU R0 d0 dd0 ddd0) := by
  change Continuous (fun ψ ↦ bmCentralIntegrandU R0 d0 dd0 ddd0 ψ)
  simp only [bmCentralIntegrandU_apply, bmCentralH0_apply, bmCentralDH0_apply,
    bmCentralDDH0_apply, bialyMironovIntegrandU_apply]
  fun_prop

private lemma periodic_deriv_of_hasDerivAt {f f' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hper : Function.Periodic f T) :
    Function.Periodic f' T := by
  intro x
  have hd : HasDerivAt (fun u : ℝ ↦ f (u + T)) (f' (x + T)) x :=
    (hf (x + T)).comp_add_const x T
  have hfun : (fun u : ℝ ↦ f (u + T)) = f := funext fun u ↦ hper u
  rw [hfun] at hd
  exact hd.unique (hf x)

private lemma deriv_add_pi_div_two_eq_neg_of_sub {d0 dd0 : ℝ → ℝ}
    (hd0 : ∀ x : ℝ, HasDerivAt d0 (dd0 x) x)
    (hsym : ∀ x : ℝ, d0 (x + Real.pi / 2) = Real.pi / 2 - d0 x) (x : ℝ) :
    dd0 (x + Real.pi / 2) = -dd0 x := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ d0 (u + Real.pi / 2)) (dd0 (x + Real.pi / 2)) x :=
    (hd0 (x + Real.pi / 2)).comp_add_const x (Real.pi / 2)
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.pi / 2 - d0 u) (-dd0 x) x :=
    ((hasDerivAt_const x (Real.pi / 2)).sub (hd0 x)).congr_deriv (by ring)
  have hfun : (fun u : ℝ ↦ d0 (u + Real.pi / 2)) = fun u ↦ Real.pi / 2 - d0 u :=
    funext hsym
  rw [hfun] at hd1
  exact hd1.unique hd2

private lemma deriv_add_pi_div_two_eq_neg_of_neg {dd0 ddd0 : ℝ → ℝ}
    (hdd0 : ∀ x : ℝ, HasDerivAt dd0 (ddd0 x) x)
    (hsym : ∀ x : ℝ, dd0 (x + Real.pi / 2) = -dd0 x) (x : ℝ) :
    ddd0 (x + Real.pi / 2) = -ddd0 x := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ dd0 (u + Real.pi / 2)) (ddd0 (x + Real.pi / 2)) x :=
    (hdd0 (x + Real.pi / 2)).comp_add_const x (Real.pi / 2)
  have hd2 : HasDerivAt (fun u : ℝ ↦ -dd0 u) (-ddd0 x) x := (hdd0 x).neg
  have hfun : (fun u : ℝ ↦ dd0 (u + Real.pi / 2)) = fun u ↦ -dd0 u :=
    funext hsym
  rw [hfun] at hd1
  exact hd1.unique hd2

/-- Quarter-period reflection symmetry $d_0(\psi + \pi / 2) = \pi / 2 - d_0(\psi)$ implies
$2\pi$-periodicity of $d_0$. -/
lemma periodic_two_pi_of_quarter_sym {d0 : ℝ → ℝ}
    (hsym : ∀ x : ℝ, d0 (x + Real.pi / 2) = Real.pi / 2 - d0 x) :
    Function.Periodic d0 (2 * Real.pi) := by
  intro x
  have h1 := hsym x
  have h2 := hsym (x + Real.pi / 2)
  have h3 := hsym (x + Real.pi / 2 + Real.pi / 2)
  have h4 := hsym (x + Real.pi / 2 + Real.pi / 2 + Real.pi / 2)
  have heq : x + 2 * Real.pi = x + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 := by
    ring
  rw [heq]
  linarith

/-- Quarter-period reflection symmetry $d_0(\psi + \pi / 2) = \pi / 2 - d_0(\psi)$ implies
$2\pi$-periodicity of `Dynamics.bmCentralIntegrandU`. -/
lemma periodic_bmCentralIntegrandU {R0 : ℝ} {d0 dd0 ddd0 : ℝ → ℝ}
    (hd0 : ∀ x : ℝ, HasDerivAt d0 (dd0 x) x)
    (hdd0 : ∀ x : ℝ, HasDerivAt dd0 (ddd0 x) x)
    (hsym : ∀ x : ℝ, d0 (x + Real.pi / 2) = Real.pi / 2 - d0 x) :
    Function.Periodic (bmCentralIntegrandU R0 d0 dd0 ddd0) (2 * Real.pi) := by
  have hper0 : Function.Periodic d0 (2 * Real.pi) := periodic_two_pi_of_quarter_sym hsym
  have hper1 : Function.Periodic dd0 (2 * Real.pi) := periodic_deriv_of_hasDerivAt hd0 hper0
  have hper2 : Function.Periodic ddd0 (2 * Real.pi) := periodic_deriv_of_hasDerivAt hdd0 hper1
  intro x
  simp only [bmCentralIntegrandU_apply, hper0 x, hper1 x, hper2 x]

private lemma intervalIntegral_half_add_shift_eq_of_periodic {f : ℝ → ℝ} {T a : ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, f x =
      ∫ x in (0 : ℝ)..T, 1 / 2 * (f x + f (x + a)) := by
  have hshift : ∫ x in (0 : ℝ)..T, f (x + a) = ∫ x in (0 : ℝ)..T, f x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    simpa [add_comm] using hper.intervalIntegral_add_eq a 0
  have hint1 : IntervalIntegrable f MeasureTheory.volume 0 T := hcont.intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun x ↦ f (x + a)) MeasureTheory.volume 0 T :=
    (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2, hshift]
  ring

/-- Over one full $2\pi$-period of a twice differentiable $2\pi$-periodic profile $d_0$ with
continuous second derivative $d_0''$, the exact potential derivative `Dynamics.bmPotentialPhiDeriv`
integrates to zero. -/
lemma intervalIntegral_bmPotentialPhiDeriv_eq_zero {R0 : ℝ} {d0 dd0 ddd0 : ℝ → ℝ}
    (hcont_ddd0 : Continuous ddd0)
    (hd0 : ∀ ψ : ℝ, HasDerivAt d0 (dd0 ψ) ψ)
    (hdd0 : ∀ ψ : ℝ, HasDerivAt dd0 (ddd0 ψ) ψ)
    (hper_d0 : Function.Periodic d0 (2 * Real.pi)) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), bmPotentialPhiDeriv R0 (d0 ψ) (dd0 ψ) (ddd0 ψ) = 0 := by
  have hcont_d0 : Continuous d0 := continuous_iff_continuousAt.mpr fun ψ ↦ (hd0 ψ).continuousAt
  have hcont_dd0 : Continuous dd0 := continuous_iff_continuousAt.mpr fun ψ ↦ (hdd0 ψ).continuousAt
  have hper_dd0 : Function.Periodic dd0 (2 * Real.pi) := periodic_deriv_of_hasDerivAt hd0 hper_d0
  have hcont_deriv : Continuous (fun ψ : ℝ ↦ bmPotentialPhiDeriv R0 (d0 ψ) (dd0 ψ) (ddd0 ψ)) := by
    simp only [bmPotentialPhiDeriv_apply]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ψ _ ↦ hasDerivAt_bmPotentialPhi (hd0 ψ) (hdd0 ψ))
    (hcont_deriv.intervalIntegrable 0 (2 * Real.pi))]
  have hd0_2pi : d0 (2 * Real.pi) = d0 0 := by simpa using hper_d0 0
  have hdd0_2pi : dd0 (2 * Real.pi) = dd0 0 := by simpa using hper_dd0 0
  rw [hd0_2pi, hdd0_2pi, sub_self]

/-- Periodic integral identity for the centrally symmetric Bialy–Mironov integrand
`Dynamics.bmCentralIntegrandU`: for angle functions $d_0, d_0', d_0'' : \mathbb{R} \to \mathbb{R}$
with continuous $d_0''$, $\partial_\psi d_0 = d_0'$, $\partial_\psi d_0' = d_0''$, and
$d_0(\psi + \pi / 2) = \pi / 2 - d_0(\psi)$ for all $\psi \in \mathbb{R}$,
$\int_0^{2\pi} U_{R_0, d_0}(\psi)\, d\psi = \frac{\pi R_0^4}{512} \int_0^{2\pi}
((\mu_0''(\psi))^2 - 4(\mu_0'(\psi))^2)\, d\psi$. -/
theorem bialyMironov_periodic_integral_identity {R0 : ℝ} {d0 dd0 ddd0 : ℝ → ℝ}
    (hcont_ddd0 : Continuous ddd0)
    (hd0 : ∀ ψ : ℝ, HasDerivAt d0 (dd0 ψ) ψ)
    (hdd0 : ∀ ψ : ℝ, HasDerivAt dd0 (ddd0 ψ) ψ)
    (hsym : ∀ ψ : ℝ, d0 (ψ + Real.pi / 2) = Real.pi / 2 - d0 ψ) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), bmCentralIntegrandU R0 d0 dd0 ddd0 ψ =
      Real.pi * R0 ^ 4 / 512 *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((bmDDMu0 (d0 ψ) (dd0 ψ) (ddd0 ψ)) ^ 2 - 4 * (bmDMu0 (d0 ψ) (dd0 ψ)) ^ 2) := by
  have hcont_d0 : Continuous d0 := continuous_iff_continuousAt.mpr fun ψ ↦ (hd0 ψ).continuousAt
  have hcont_dd0 : Continuous dd0 := continuous_iff_continuousAt.mpr fun ψ ↦ (hdd0 ψ).continuousAt
  have hper_d0 : Function.Periodic d0 (2 * Real.pi) := periodic_two_pi_of_quarter_sym hsym
  have hper_U : Function.Periodic (bmCentralIntegrandU R0 d0 dd0 ddd0) (2 * Real.pi) :=
    periodic_bmCentralIntegrandU hd0 hdd0 hsym
  have hsym_dd0 : ∀ ψ : ℝ, dd0 (ψ + Real.pi / 2) = -dd0 ψ :=
    deriv_add_pi_div_two_eq_neg_of_sub hd0 hsym
  have hsym_ddd0 : ∀ ψ : ℝ, ddd0 (ψ + Real.pi / 2) = -ddd0 ψ :=
    deriv_add_pi_div_two_eq_neg_of_neg hdd0 hsym_dd0
  have hcont_U : Continuous (bmCentralIntegrandU R0 d0 dd0 ddd0) :=
    continuous_bmCentralIntegrandU R0 hcont_d0 hcont_dd0 hcont_ddd0
  have hcont_mu : Continuous (fun ψ : ℝ ↦
      Real.pi * R0 ^ 4 / 512 *
        ((bmDDMu0 (d0 ψ) (dd0 ψ) (ddd0 ψ)) ^ 2 - 4 * (bmDMu0 (d0 ψ) (dd0 ψ)) ^ 2)) := by
    simp only [bmDDMu0_apply, bmDMu0_apply]
    fun_prop
  have hcont_phi : Continuous (fun ψ : ℝ ↦
      bmPotentialPhiDeriv R0 (d0 ψ) (dd0 ψ) (ddd0 ψ)) := by
    simp only [bmPotentialPhiDeriv_apply]
    fun_prop
  rw [intervalIntegral_half_add_shift_eq_of_periodic hcont_U hper_U (a := Real.pi / 2)]
  have hfun : (fun x : ℝ ↦
      1 / 2 * (bmCentralIntegrandU R0 d0 dd0 ddd0 x +
        bmCentralIntegrandU R0 d0 dd0 ddd0 (x + Real.pi / 2))) =
      fun ψ : ℝ ↦
        Real.pi * R0 ^ 4 / 512 *
            ((bmDDMu0 (d0 ψ) (dd0 ψ) (ddd0 ψ)) ^ 2 - 4 * (bmDMu0 (d0 ψ) (dd0 ψ)) ^ 2) +
          bmPotentialPhiDeriv R0 (d0 ψ) (dd0 ψ) (ddd0 ψ) := by
    ext ψ
    simp only [bmCentralIntegrandU_apply, hsym ψ, hsym_dd0 ψ, hsym_ddd0 ψ]
    exact bialyMironov_symmetrized_pointwise_identity R0 (d0 ψ) (dd0 ψ) (ddd0 ψ)
  rw [hfun, intervalIntegral.integral_add
    (hcont_mu.intervalIntegrable 0 (2 * Real.pi))
    (hcont_phi.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral_bmPotentialPhiDeriv_eq_zero hcont_ddd0 hd0 hdd0 hper_d0,
    add_zero, intervalIntegral.integral_const_mul]

/-- Circular specialization: for the constant quarter-period angle profile $d_0(\psi) = \pi / 4$,
the periodic Bialy–Mironov integral vanishes identically. -/
theorem bialyMironov_periodic_integral_circle (R0 : ℝ) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      bmCentralIntegrandU R0 (fun _ ↦ Real.pi / 4) (fun _ ↦ 0) (fun _ ↦ 0) ψ = 0 := by
  rw [bialyMironov_periodic_integral_identity continuous_const
    (fun ψ ↦ hasDerivAt_const ψ (Real.pi / 4))
    (fun ψ ↦ hasDerivAt_const ψ (0 : ℝ))
    (fun _ ↦ by ring)]
  simp

/-- Non-circular harmonic witness for `Dynamics.bialyMironov_periodic_integral_identity`: for every
$R_0 \in \mathbb{R}$ and nonzero amplitude $\varepsilon \ne 0$, the smooth nonconstant profile
$d_0(\psi) = \pi / 4 + \varepsilon \cos(2\psi)$ satisfies the quarter-period reflection law, obeys
the periodic integral identity, and has strictly negative quadratic Fourier integrand
$(\mu_0'')^2 - 4(\mu_0')^2 < 0$ at $\psi = \pi / 4$. -/
theorem exists_harmonic_profile_bialyMironov_periodic_integral (R0 : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ d0 dd0 ddd0 : ℝ → ℝ,
      d0 0 ≠ d0 (Real.pi / 2) ∧
      Continuous ddd0 ∧
      (∀ ψ : ℝ, HasDerivAt d0 (dd0 ψ) ψ) ∧
      (∀ ψ : ℝ, HasDerivAt dd0 (ddd0 ψ) ψ) ∧
      (∀ ψ : ℝ, d0 (ψ + Real.pi / 2) = Real.pi / 2 - d0 ψ) ∧
      ((bmDDMu0 (d0 (Real.pi / 4)) (dd0 (Real.pi / 4)) (ddd0 (Real.pi / 4))) ^ 2 -
        4 * (bmDMu0 (d0 (Real.pi / 4)) (dd0 (Real.pi / 4))) ^ 2 < 0) ∧
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), bmCentralIntegrandU R0 d0 dd0 ddd0 ψ =
        Real.pi * R0 ^ 4 / 512 *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi),
            ((bmDDMu0 (d0 ψ) (dd0 ψ) (ddd0 ψ)) ^ 2 - 4 * (bmDMu0 (d0 ψ) (dd0 ψ)) ^ 2) := by
  let d0 : ℝ → ℝ := fun ψ ↦ Real.pi / 4 + ε * Real.cos (2 * ψ)
  let dd0 : ℝ → ℝ := fun ψ ↦ -2 * ε * Real.sin (2 * ψ)
  let ddd0 : ℝ → ℝ := fun ψ ↦ -4 * ε * Real.cos (2 * ψ)
  have hcont : Continuous ddd0 := by fun_prop
  have hd0 : ∀ ψ : ℝ, HasDerivAt d0 (dd0 ψ) ψ := fun ψ ↦ by
    have h1 := (((hasDerivAt_id ψ).const_mul (2 : ℝ)).cos.const_mul ε).const_add (Real.pi / 4)
    exact h1.congr_deriv (by dsimp only [id_eq, dd0]; ring)
  have hdd0 : ∀ ψ : ℝ, HasDerivAt dd0 (ddd0 ψ) ψ := fun ψ ↦ by
    have h2 := ((hasDerivAt_id ψ).const_mul (2 : ℝ)).sin.const_mul (-2 * ε)
    exact h2.congr_deriv (by dsimp only [id_eq, ddd0]; ring)
  have hsym : ∀ ψ : ℝ, d0 (ψ + Real.pi / 2) = Real.pi / 2 - d0 ψ := fun ψ ↦ by
    dsimp only [d0]
    have harg : 2 * (ψ + Real.pi / 2) = 2 * ψ + Real.pi := by ring
    rw [harg, Real.cos_add_pi]
    ring
  refine ⟨d0, dd0, ddd0, ?_, hcont, hd0, hdd0, hsym, ?_,
    bialyMironov_periodic_integral_identity hcont hd0 hdd0 hsym⟩
  · intro h0
    dsimp only [d0] at h0
    have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [mul_zero, Real.cos_zero, hpi, Real.cos_pi] at h0
    exact hε (by linarith)
  · dsimp only [d0, dd0, ddd0]
    have harg : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    simp only [bmDDMu0_apply, bmDMu0_apply, harg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, add_zero]
    have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    nlinarith

/-- Closed-form periodic Bialy–Mironov integral for the smooth non-elliptic perturbation
$d_0(\psi) = \frac{1}{2} \arccos(\varepsilon \cos(6\psi))$ ($|\varepsilon| < 1$): with
$d_0' = \partial_\psi d_0$ and $d_0'' = \partial_\psi d_0'$, one has
$\int_0^{2\pi} U_{R_0, d_0}(\psi)\, \mathrm{d}\psi = \frac{9}{4} \pi^2 R_0^4 \varepsilon^2$. -/
theorem bialyMironov_periodic_integral_arccos_six (R0 : ℝ) {ε : ℝ} (hε : |ε| < 1) :
    let d0 : ℝ → ℝ := fun ψ ↦ 1 / 2 * Real.arccos (ε * Real.cos (6 * ψ))
    ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      bmCentralIntegrandU R0 d0 (deriv d0) (deriv (deriv d0)) ψ =
        9 / 4 * Real.pi ^ 2 * R0 ^ 4 * ε ^ 2 := by
  intro d0
  have hbound : ∀ ψ : ℝ, |ε * Real.cos (6 * ψ)| < 1 := fun ψ ↦ by
    calc
      |ε * Real.cos (6 * ψ)| = |ε| * |Real.cos (6 * ψ)| := abs_mul ε _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg ε)
      _ = |ε| := mul_one |ε|
      _ < 1 := hε
  have hcd_inner : ContDiff ℝ 2 (fun ψ : ℝ ↦ ε * Real.cos (6 * ψ)) := by fun_prop
  have hcd2 : ContDiff ℝ 2 d0 := by
    rw [contDiff_iff_contDiffAt]
    intro ψ
    have hb := abs_lt.mp (hbound ψ)
    have hcd_ac : ContDiffAt ℝ 2 Real.arccos (ε * Real.cos (6 * ψ)) :=
      Real.contDiffAt_arccos (ne_of_gt hb.1) (ne_of_lt hb.2)
    have hcomp : ContDiffAt ℝ 2 (Real.arccos ∘ fun u : ℝ ↦ ε * Real.cos (6 * u)) ψ :=
      ContDiffAt.comp ψ hcd_ac hcd_inner.contDiffAt
    exact contDiffAt_const.mul hcomp
  have hcd1_dd : ContDiff ℝ 1 (deriv d0) :=
    ContDiff.deriv' (n := (1 : ℕ)) hcd2
  have hcont_ddd0 : Continuous (deriv (deriv d0)) := hcd1_dd.continuous_deriv_one
  have hdiff_d0 : Differentiable ℝ d0 := hcd2.differentiable (by decide)
  have hdiff_dd0 : Differentiable ℝ (deriv d0) := hcd2.differentiable_deriv_two
  have hd0 : ∀ ψ : ℝ, HasDerivAt d0 (deriv d0 ψ) ψ := fun ψ ↦ (hdiff_d0 ψ).hasDerivAt
  have hdd0 : ∀ ψ : ℝ, HasDerivAt (deriv d0) (deriv (deriv d0) ψ) ψ :=
    fun ψ ↦ (hdiff_dd0 ψ).hasDerivAt
  have hsym : ∀ ψ : ℝ, d0 (ψ + Real.pi / 2) = Real.pi / 2 - d0 ψ := fun ψ ↦ by
    dsimp only [d0]
    have harg : 6 * (ψ + Real.pi / 2) = 6 * ψ + 2 * Real.pi + Real.pi := by ring
    have hcos : Real.cos (6 * (ψ + Real.pi / 2)) = -Real.cos (6 * ψ) := by
      rw [harg, Real.cos_add_pi, Real.cos_add_two_pi]
    have hmul : ε * Real.cos (6 * (ψ + Real.pi / 2)) = -(ε * Real.cos (6 * ψ)) := by
      rw [hcos]; ring
    rw [hmul, Real.arccos_neg]
    ring
  have hmu0 : (fun ψ : ℝ ↦ bmMu0 (d0 ψ)) = fun ψ ↦ ε * Real.cos (6 * ψ) := by
    ext ψ
    dsimp only [d0]
    rw [bmMu0_apply]
    have htwo : 2 * (1 / 2 * Real.arccos (ε * Real.cos (6 * ψ))) =
        Real.arccos (ε * Real.cos (6 * ψ)) := by ring
    have hb := abs_lt.mp (hbound ψ)
    rw [htwo, Real.cos_arccos (le_of_lt hb.1) (le_of_lt hb.2)]
  have hdmu0 : ∀ ψ : ℝ, bmDMu0 (d0 ψ) (deriv d0 ψ) = -6 * ε * Real.sin (6 * ψ) := fun ψ ↦ by
    have h1 : HasDerivAt (fun u ↦ bmMu0 (d0 u)) (bmDMu0 (d0 ψ) (deriv d0 ψ)) ψ :=
      hasDerivAt_bmMu0 (hd0 ψ)
    rw [hmu0] at h1
    have h2 : HasDerivAt (fun u : ℝ ↦ ε * Real.cos (6 * u)) (-6 * ε * Real.sin (6 * ψ)) ψ := by
      have hc := (((hasDerivAt_id ψ).const_mul (6 : ℝ)).cos).const_mul ε
      exact hc.congr_deriv (by dsimp only [id_eq]; ring)
    exact h1.unique h2
  have hddmu0 : ∀ ψ : ℝ,
      bmDDMu0 (d0 ψ) (deriv d0 ψ) (deriv (deriv d0) ψ) = -36 * ε * Real.cos (6 * ψ) := fun ψ ↦ by
    have h1 : HasDerivAt (fun u ↦ bmDMu0 (d0 u) (deriv d0 u))
        (bmDDMu0 (d0 ψ) (deriv d0 ψ) (deriv (deriv d0) ψ)) ψ :=
      hasDerivAt_bmDMu0 (hd0 ψ) (hdd0 ψ)
    have hfun : (fun u ↦ bmDMu0 (d0 u) (deriv d0 u)) = fun u ↦ -6 * ε * Real.sin (6 * u) :=
      funext hdmu0
    rw [hfun] at h1
    have h2 : HasDerivAt (fun u : ℝ ↦ -6 * ε * Real.sin (6 * u))
        (-36 * ε * Real.cos (6 * ψ)) ψ := by
      have hs := (((hasDerivAt_id ψ).const_mul (6 : ℝ)).sin).const_mul (-6 * ε)
      exact hs.congr_deriv (by dsimp only [id_eq]; ring)
    exact h1.unique h2
  rw [bialyMironov_periodic_integral_identity hcont_ddd0 hd0 hdd0 hsym]
  have hint_eq : (fun ψ : ℝ ↦
      (bmDDMu0 (d0 ψ) (deriv d0 ψ) (deriv (deriv d0) ψ)) ^ 2 -
        4 * (bmDMu0 (d0 ψ) (deriv d0 ψ)) ^ 2) =
      fun ψ : ℝ ↦ 576 * ε ^ 2 + 720 * ε ^ 2 * Real.cos (12 * ψ) := by
    ext ψ
    rw [hddmu0 ψ, hdmu0 ψ]
    have h12 : (12 : ℝ) * ψ = 2 * (6 * ψ) := by ring
    have hsc := Real.sin_sq_add_cos_sq (6 * ψ)
    rw [h12, Real.cos_two_mul']
    linear_combination 576 * ε ^ 2 * hsc
  rw [hint_eq]
  have hprim : ∀ ψ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u : ℝ ↦ 576 * ε ^ 2 * u + 60 * ε ^ 2 * Real.sin (12 * u))
        (576 * ε ^ 2 + 720 * ε ^ 2 * Real.cos (12 * ψ)) ψ := fun ψ _ ↦ by
    have hp1 := (hasDerivAt_id ψ).const_mul (576 * ε ^ 2)
    have hp2 := (((hasDerivAt_id ψ).const_mul (12 : ℝ)).sin).const_mul (60 * ε ^ 2)
    exact (hp1.add hp2).congr_deriv (by dsimp only [id_eq]; ring)
  have hcont_int : Continuous (fun ψ : ℝ ↦ 576 * ε ^ 2 + 720 * ε ^ 2 * Real.cos (12 * ψ)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (hcont_int.intervalIntegrable 0 (2 * Real.pi))]
  have hsin24 : Real.sin (12 * (2 * Real.pi)) = 0 := by
    have h24 : (12 : ℝ) * (2 * Real.pi) = (24 : ℕ) * Real.pi := by push_cast; ring
    rw [h24, Real.sin_nat_mul_pi]
  simp only [hsin24, mul_zero, Real.sin_zero]
  ring

/-- Strict positivity of the periodic Bialy–Mironov integral for the smooth non-elliptic
perturbation $d_0(\psi) = \frac{1}{2} \arccos(\varepsilon \cos(6\psi))$ whenever $R_0 \ne 0$ and
$0 < |\varepsilon| < 1$. -/
theorem bialyMironov_periodic_integral_arccos_six_pos {R0 ε : ℝ} (hR0 : R0 ≠ 0) (hε0 : ε ≠ 0)
    (hε1 : |ε| < 1) :
    let d0 : ℝ → ℝ := fun ψ ↦ 1 / 2 * Real.arccos (ε * Real.cos (6 * ψ))
    0 < ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      bmCentralIntegrandU R0 d0 (deriv d0) (deriv (deriv d0)) ψ := by
  intro d0
  change 0 < ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    bmCentralIntegrandU R0 (fun ψ ↦ 1 / 2 * Real.arccos (ε * Real.cos (6 * ψ)))
      (deriv (fun ψ ↦ 1 / 2 * Real.arccos (ε * Real.cos (6 * ψ))))
      (deriv (deriv (fun ψ ↦ 1 / 2 * Real.arccos (ε * Real.cos (6 * ψ))))) ψ
  rw [bialyMironov_periodic_integral_arccos_six R0 hε1]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

end CentrallySymmetricIdentity

end Dynamics
