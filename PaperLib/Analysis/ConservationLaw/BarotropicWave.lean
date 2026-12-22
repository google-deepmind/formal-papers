/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Barotropic Conservation Law Elementary Waves

This module develops the general theory of elementary waves (shocks, rarefactions, and contact
discontinuities) for one-dimensional barotropic and Cargo–LeRoux-type conservation laws with an
arbitrary pressure law $P : \mathbb{R} \to \mathbb{R}$ and derivative
$P' : \mathbb{R} \to \mathbb{R}$ on $(0, \infty)$.

## Main declarations

* `ConservationLaw.soundSpeed`, `ConservationLaw.charSpeedOne`, `ConservationLaw.charSpeedThree`:
  barotropic sound speed $c(\rho) = \sqrt{P'(\rho)}$ and genuine-nonlinearity characteristic speeds
  $\lambda_1 = u - c(\rho)$ and $\lambda_3 = u + c(\rho)$.
* `ConservationLaw.shockJumpFactor`: the symmetric Hugoniot shock jump factor
  $(P(\rho_2) - P(\rho_1)) (\rho_1^{-1} - \rho_2^{-1})$, together with positivity, symmetry, and
  strict monotonicity on $[\rho_0, \infty)$.
* `ConservationLaw.backShockSpeed`, `ConservationLaw.backShockVelocity`,
  `ConservationLaw.frontShockSpeed`, `ConservationLaw.frontShockVelocity`: 1-shock and 3-shock
  speeds and post-shock velocities with dual pre-shock and post-shock identities.
* `ConservationLaw.IsCargoLeRouxRH`: three-equation Rankine–Hugoniot jump predicate for the
  multi-pressure Cargo–LeRoux system, with positive and negative witnesses on $\mathbb{R}$,
  verification for 1-shocks, contacts, and 3-shocks, and complete classification
  (`ConservationLaw.isCargoLeRouxRH_classification`).
* `ConservationLaw.strictConvexOn_comp_inv`,
  `ConservationLaw.sq_mul_deriv_lt_secant_lt_sq_mul_deriv`,
  `ConservationLaw.backShock_laxEntropy`, `ConservationLaw.frontShock_laxEntropy`: specific-volume
  convexity $\tau \mapsto P(\tau^{-1})$, secant-slope bounds, and strict Lax entropy inequalities
  for 1-shocks and 3-shocks.
* `ConservationLaw.rarefactionIntegral`, `ConservationLaw.backWaveCurve`,
  `ConservationLaw.frontWaveCurve`: combined 1-wave and 3-wave curves, monotonicity, continuity,
  characteristic monotonicity along rarefactions, boundary limits, and unique intersection
  (`ConservationLaw.existsUnique_waveCurve_inter`, `ConservationLaw.existsUnique_backWaveCurve_eq`,
  `ConservationLaw.existsUnique_frontWaveCurve_eq`).

## References

* Maren Hantke, Siegfried Müller, Aleksey Sikstel, Ferdinand Thein, *A survey on isothermal and
  isentropic Baer-Nunziato-type models*, arXiv:2407.06919 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ConservationLaw

/-! ### Characteristic speeds, shock jump factors, and Cargo-LeRoux RH relations -/

section SoundAndShock

/-- Barotropic sound speed $c(\rho) = \sqrt{P'(\rho)}$ associated to `P' : ℝ → ℝ`. -/
def soundSpeed (P' : ℝ → ℝ) (ρ : ℝ) : ℝ := Real.sqrt (P' ρ)

theorem soundSpeed_def (P' : ℝ → ℝ) (ρ : ℝ) :
    soundSpeed P' ρ = Real.sqrt (P' ρ) := rfl

theorem soundSpeed_nonneg (P' : ℝ → ℝ) (ρ : ℝ) :
    0 ≤ soundSpeed P' ρ := Real.sqrt_nonneg _

theorem soundSpeed_pos {P' : ℝ → ℝ} {ρ : ℝ} (hP' : 0 < P' ρ) : 0 < soundSpeed P' ρ :=
  Real.sqrt_pos.2 hP'

theorem sq_soundSpeed {P' : ℝ → ℝ} {ρ : ℝ} (hP' : 0 ≤ P' ρ) :
    soundSpeed P' ρ ^ 2 = P' ρ := Real.sq_sqrt hP'

/-- First characteristic speed $\lambda_1(\rho, u) = u - \sqrt{P'(\rho)}$. -/
def charSpeedOne (P' : ℝ → ℝ) (ρ u : ℝ) : ℝ := u - soundSpeed P' ρ

theorem charSpeedOne_def (P' : ℝ → ℝ) (ρ u : ℝ) :
    charSpeedOne P' ρ u = u - soundSpeed P' ρ := rfl

/-- Third characteristic speed $\lambda_3(\rho, u) = u + \sqrt{P'(\rho)}$. -/
def charSpeedThree (P' : ℝ → ℝ) (ρ u : ℝ) : ℝ := u + soundSpeed P' ρ

theorem charSpeedThree_def (P' : ℝ → ℝ) (ρ u : ℝ) :
    charSpeedThree P' ρ u = u + soundSpeed P' ρ := rfl

theorem charSpeedOne_le_charSpeedThree (P' : ℝ → ℝ) (ρ u : ℝ) :
    charSpeedOne P' ρ u ≤ charSpeedThree P' ρ u := by
  rw [charSpeedOne_def, charSpeedThree_def]; linarith [soundSpeed_nonneg P' ρ]

theorem charSpeedOne_lt_charSpeedThree {P' : ℝ → ℝ} {ρ u : ℝ} (hP' : 0 < P' ρ) :
    charSpeedOne P' ρ u < charSpeedThree P' ρ u := by
  rw [charSpeedOne_def, charSpeedThree_def]; linarith [soundSpeed_pos hP']

/-- Symmetric Hugoniot shock jump factor $(P(\rho_2) - P(\rho_1))(\rho_1^{-1} - \rho_2^{-1})$. -/
def shockJumpFactor (P : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (P ρ₂ - P ρ₁) * (1 / ρ₁ - 1 / ρ₂)

theorem shockJumpFactor_def (P : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) :
    shockJumpFactor P ρ₁ ρ₂ = (P ρ₂ - P ρ₁) * (1 / ρ₁ - 1 / ρ₂) := rfl

@[simp, grind =]
theorem shockJumpFactor_self (P : ℝ → ℝ) (ρ : ℝ) : shockJumpFactor P ρ ρ = 0 := by
  simp [shockJumpFactor_def]

theorem shockJumpFactor_symm (P : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) :
    shockJumpFactor P ρ₁ ρ₂ = shockJumpFactor P ρ₂ ρ₁ := by
  rw [shockJumpFactor_def, shockJumpFactor_def]; ring

theorem shockJumpFactor_eq_div (P : ℝ → ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) :
    shockJumpFactor P ρ₁ ρ₂ = (P ρ₂ - P ρ₁) * (ρ₂ - ρ₁) / (ρ₁ * ρ₂) := by
  rw [shockJumpFactor_def]; field_simp

theorem shockJumpFactor_nonneg {P : ℝ → ℝ} (hP : MonotoneOn P (Ioi 0)) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) : 0 ≤ shockJumpFactor P ρ₁ ρ₂ := by
  rw [shockJumpFactor_eq_div P hρ₁.ne' hρ₂.ne']
  rcases le_total ρ₁ ρ₂ with h | h
  · exact div_nonneg (mul_nonneg (sub_nonneg.2 (hP hρ₁ hρ₂ h)) (sub_nonneg.2 h))
      (mul_pos hρ₁ hρ₂).le
  · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (hP hρ₂ hρ₁ h)) (sub_nonpos.2 h)) (mul_pos hρ₁ hρ₂).le

theorem shockJumpFactor_pos {P : ℝ → ℝ} (hP : StrictMonoOn P (Ioi 0)) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hne : ρ₁ ≠ ρ₂) :
    0 < shockJumpFactor P ρ₁ ρ₂ := by
  rw [shockJumpFactor_eq_div P hρ₁.ne' hρ₂.ne']
  rcases lt_or_gt_of_ne hne with h | h
  · exact div_pos (mul_pos (sub_pos.2 (hP hρ₁ hρ₂ h)) (sub_pos.2 h)) (mul_pos hρ₁ hρ₂)
  · exact div_pos (mul_pos_of_neg_of_neg (sub_neg.2 (hP hρ₂ hρ₁ h)) (sub_neg.2 h))
      (mul_pos hρ₁ hρ₂)

/-- For a strictly increasing pressure law on $(0, \infty)$ and any reference density $\rho_0 > 0$,
the shock jump factor $\rho \mapsto \mathrm{shockJumpFactor}\ P\ \rho_0\ \rho$ is strictly
increasing on $[\rho_0, \infty)$. -/
theorem strictMonoOn_shockJumpFactor_right {P : ℝ → ℝ} (hP : StrictMonoOn P (Ioi 0))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : StrictMonoOn (shockJumpFactor P ρ₀) (Ici ρ₀) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hρ₁_pos : 0 < ρ₁ := hρ₀.trans_le hρ₁
  have hρ₂_pos : 0 < ρ₂ := hρ₁_pos.trans hlt
  rcases eq_or_lt_of_le hρ₁ with rfl | h₀₁
  · rw [shockJumpFactor_self]; exact shockJumpFactor_pos hP hρ₀ hρ₂_pos hlt.ne
  · rw [shockJumpFactor_def, shockJumpFactor_def]
    have hP₁ : 0 < P ρ₁ - P ρ₀ := sub_pos.2 (hP hρ₀ hρ₁_pos h₀₁)
    have hP₁₂ := sub_lt_sub_right (hP hρ₁_pos hρ₂_pos hlt) (P ρ₀)
    have hinv₁ : 0 < 1 / ρ₀ - 1 / ρ₁ := sub_pos.2 (one_div_lt_one_div_of_lt hρ₀ h₀₁)
    have hinv₁₂ := sub_lt_sub_left (one_div_lt_one_div_of_lt hρ₁_pos hlt) (1 / ρ₀)
    exact mul_lt_mul'' hP₁₂ hinv₁₂ hP₁.le hinv₁.le

/-- Propagation speed of a 1-shock (back shock) connecting left state $(\rho_l, u_l)$ to right
density $\rho$. -/
def backShockSpeed (P : ℝ → ℝ) (ρₗ uₗ ρ : ℝ) : ℝ :=
  uₗ - Real.sqrt (ρ * (P ρ - P ρₗ) / (ρₗ * (ρ - ρₗ)))

theorem backShockSpeed_def (P : ℝ → ℝ) (ρₗ uₗ ρ : ℝ) :
    backShockSpeed P ρₗ uₗ ρ =
      uₗ - Real.sqrt (ρ * (P ρ - P ρₗ) / (ρₗ * (ρ - ρₗ))) := rfl

/-- Post-shock velocity along the 1-shock Hugoniot locus from $(\rho_l, u_l)$ to density $\rho$. -/
def backShockVelocity (P : ℝ → ℝ) (ρₗ uₗ ρ : ℝ) : ℝ :=
  uₗ - Real.sqrt (shockJumpFactor P ρₗ ρ)

theorem backShockVelocity_def (P : ℝ → ℝ) (ρₗ uₗ ρ : ℝ) :
    backShockVelocity P ρₗ uₗ ρ = uₗ - Real.sqrt (shockJumpFactor P ρₗ ρ) := rfl

@[simp, grind =]
theorem backShockVelocity_self (P : ℝ → ℝ) (ρₗ uₗ : ℝ) :
    backShockVelocity P ρₗ uₗ ρₗ = uₗ := by simp [backShockVelocity_def]

/-- Propagation speed of a 3-shock (front shock) connecting right state $(\rho_r, u_r)$ to left
density $\rho$. -/
def frontShockSpeed (P : ℝ → ℝ) (ρᵣ uᵣ ρ : ℝ) : ℝ :=
  uᵣ + Real.sqrt (ρ * (P ρᵣ - P ρ) / (ρᵣ * (ρᵣ - ρ)))

theorem frontShockSpeed_def (P : ℝ → ℝ) (ρᵣ uᵣ ρ : ℝ) :
    frontShockSpeed P ρᵣ uᵣ ρ =
      uᵣ + Real.sqrt (ρ * (P ρᵣ - P ρ) / (ρᵣ * (ρᵣ - ρ))) := rfl

/-- Post-shock velocity along the 3-shock Hugoniot locus from $(\rho_r, u_r)$ to density $\rho$. -/
def frontShockVelocity (P : ℝ → ℝ) (ρᵣ uᵣ ρ : ℝ) : ℝ :=
  uᵣ + Real.sqrt (shockJumpFactor P ρ ρᵣ)

theorem frontShockVelocity_def (P : ℝ → ℝ) (ρᵣ uᵣ ρ : ℝ) :
    frontShockVelocity P ρᵣ uᵣ ρ = uᵣ + Real.sqrt (shockJumpFactor P ρ ρᵣ) := rfl

@[simp, grind =]
theorem frontShockVelocity_self (P : ℝ → ℝ) (ρᵣ uᵣ : ℝ) :
    frontShockVelocity P ρᵣ uᵣ ρᵣ = uᵣ := by simp [frontShockVelocity_def]

private lemma sqrt_mul_ratio_eq_mul_sqrt {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) :
    Real.sqrt (a * d / (b * c)) = a * Real.sqrt (d / (a * b * c)) := by
  have h1 : a * d / (b * c) = d / (a * b * c) * a ^ 2 := by field_simp
  rw [h1, Real.sqrt_mul (div_nonneg hd (by positivity)), Real.sqrt_sq ha.le, mul_comm]

/-- Post-shock velocity written as a multiple of the normalized Hugoniot slope square root for a
1-shock with $0 < \rho_l < \rho$ and $P(\rho_l) \le P(\rho)$. -/
theorem backShockVelocity_eq_sub_mul_sqrt {P : ℝ → ℝ} {ρₗ uₗ ρ : ℝ}
    (hρₗ : 0 < ρₗ) (hρ : ρₗ < ρ) (hP : P ρₗ ≤ P ρ) :
    backShockVelocity P ρₗ uₗ ρ =
      uₗ + (ρₗ - ρ) * Real.sqrt ((P ρ - P ρₗ) / (ρₗ * ρ * (ρ - ρₗ))) := by
  have hρ_pos : 0 < ρ := hρₗ.trans hρ
  have hsub : 0 < ρ - ρₗ := sub_pos.2 hρ
  rw [backShockVelocity_def, shockJumpFactor_eq_div P hρₗ.ne' hρ_pos.ne',
    show (P ρ - P ρₗ) * (ρ - ρₗ) / (ρₗ * ρ) = (ρ - ρₗ) * (P ρ - P ρₗ) / (ρₗ * ρ) by ring,
    show (P ρ - P ρₗ) / (ρₗ * ρ * (ρ - ρₗ)) = (P ρ - P ρₗ) / ((ρ - ρₗ) * ρₗ * ρ) by ring,
    sqrt_mul_ratio_eq_mul_sqrt hsub hρₗ hρ_pos (sub_nonneg.2 hP)]
  ring

/-- Dual post-shock expression for the 1-shock propagation speed when $0 < \rho_l < \rho$ and
$P(\rho_l) \le P(\rho)$. -/
theorem backShockSpeed_eq_post {P : ℝ → ℝ} {ρₗ uₗ ρ : ℝ}
    (hρₗ : 0 < ρₗ) (hρ : ρₗ < ρ) (hP : P ρₗ ≤ P ρ) :
    backShockSpeed P ρₗ uₗ ρ =
      backShockVelocity P ρₗ uₗ ρ -
        Real.sqrt (ρₗ * (P ρ - P ρₗ) / (ρ * (ρ - ρₗ))) := by
  have hρ_pos : 0 < ρ := hρₗ.trans hρ
  have hsub : 0 < ρ - ρₗ := sub_pos.2 hρ
  rw [backShockSpeed_def, backShockVelocity_eq_sub_mul_sqrt hρₗ hρ hP]
  have h1 := sqrt_mul_ratio_eq_mul_sqrt hρ_pos hρₗ hsub (sub_nonneg.2 hP)
  rw [show ρ * ρₗ * (ρ - ρₗ) = ρₗ * ρ * (ρ - ρₗ) by ring] at h1
  have h2 := sqrt_mul_ratio_eq_mul_sqrt hρₗ hρ_pos hsub (sub_nonneg.2 hP)
  rw [h1, h2]; ring

/-- Post-shock velocity written as a multiple of the normalized Hugoniot slope square root for a
3-shock with $0 < \rho_r < \rho$ and $P(\rho_r) \le P(\rho)$. -/
theorem frontShockVelocity_eq_add_mul_sqrt {P : ℝ → ℝ} {ρᵣ uᵣ ρ : ℝ}
    (hρᵣ : 0 < ρᵣ) (hρ : ρᵣ < ρ) (hP : P ρᵣ ≤ P ρ) :
    frontShockVelocity P ρᵣ uᵣ ρ =
      uᵣ + (ρ - ρᵣ) * Real.sqrt ((P ρᵣ - P ρ) / (ρ * ρᵣ * (ρᵣ - ρ))) := by
  have hρ_pos : 0 < ρ := hρᵣ.trans hρ
  have hsub : 0 < ρ - ρᵣ := sub_pos.2 hρ
  have hne : ρᵣ - ρ ≠ 0 := (sub_neg.2 hρ).ne
  rw [frontShockVelocity_def, shockJumpFactor_symm, shockJumpFactor_eq_div P hρᵣ.ne' hρ_pos.ne',
    show (P ρ - P ρᵣ) * (ρ - ρᵣ) / (ρᵣ * ρ) = (ρ - ρᵣ) * (P ρ - P ρᵣ) / (ρᵣ * ρ) by ring,
    show (P ρᵣ - P ρ) / (ρ * ρᵣ * (ρᵣ - ρ)) =
      (P ρ - P ρᵣ) / ((ρ - ρᵣ) * ρᵣ * ρ) by field_simp; ring,
    sqrt_mul_ratio_eq_mul_sqrt hsub hρᵣ hρ_pos (sub_nonneg.2 hP)]

/-- Dual post-shock expression for the 3-shock propagation speed when $0 < \rho_r < \rho$ and
$P(\rho_r) \le P(\rho)$. -/
theorem frontShockSpeed_eq_post {P : ℝ → ℝ} {ρᵣ uᵣ ρ : ℝ}
    (hρᵣ : 0 < ρᵣ) (hρ : ρᵣ < ρ) (hP : P ρᵣ ≤ P ρ) :
    frontShockSpeed P ρᵣ uᵣ ρ =
      frontShockVelocity P ρᵣ uᵣ ρ +
        Real.sqrt (ρᵣ * (P ρᵣ - P ρ) / (ρ * (ρᵣ - ρ))) := by
  have hρ_pos : 0 < ρ := hρᵣ.trans hρ
  have hsub : 0 < ρ - ρᵣ := sub_pos.2 hρ
  have hne : ρᵣ - ρ ≠ 0 := (sub_neg.2 hρ).ne
  rw [frontShockSpeed_def, frontShockVelocity_eq_add_mul_sqrt hρᵣ hρ hP]
  have h1 : Real.sqrt (ρ * (P ρᵣ - P ρ) / (ρᵣ * (ρᵣ - ρ))) =
      ρ * Real.sqrt ((P ρᵣ - P ρ) / (ρ * ρᵣ * (ρᵣ - ρ))) := by
    rw [show ρ * (P ρᵣ - P ρ) / (ρᵣ * (ρᵣ - ρ)) =
        ρ * (P ρ - P ρᵣ) / (ρᵣ * (ρ - ρᵣ)) by field_simp; ring,
      show (P ρᵣ - P ρ) / (ρ * ρᵣ * (ρᵣ - ρ)) =
        (P ρ - P ρᵣ) / (ρ * ρᵣ * (ρ - ρᵣ)) by field_simp; ring]
    exact sqrt_mul_ratio_eq_mul_sqrt hρ_pos hρᵣ hsub (sub_nonneg.2 hP)
  have h2 : Real.sqrt (ρᵣ * (P ρᵣ - P ρ) / (ρ * (ρᵣ - ρ))) =
      ρᵣ * Real.sqrt ((P ρᵣ - P ρ) / (ρ * ρᵣ * (ρᵣ - ρ))) := by
    rw [show ρᵣ * (P ρᵣ - P ρ) / (ρ * (ρᵣ - ρ)) =
        ρᵣ * (P ρ - P ρᵣ) / (ρ * (ρ - ρᵣ)) by field_simp; ring,
      show (P ρᵣ - P ρ) / (ρ * ρᵣ * (ρᵣ - ρ)) =
        (P ρ - P ρᵣ) / (ρᵣ * ρ * (ρ - ρᵣ)) by field_simp; ring]
    exact sqrt_mul_ratio_eq_mul_sqrt hρᵣ hρ_pos hsub (sub_nonneg.2 hP)
  rw [h1, h2]; ring

/-- Three-equation Rankine–Hugoniot jump condition for the multi-pressure Cargo–LeRoux system
connecting left state $(\rho_l, q_l, u_l)$ and right state $(\rho_r, q_r, u_r)$ across a
discontinuity of speed $\sigma$. -/
def IsCargoLeRouxRH (P : ℝ → ℝ) (σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ : ℝ) : Prop :=
  -σ * (ρᵣ - ρₗ) + (ρᵣ * uᵣ - ρₗ * uₗ) = 0 ∧
  -σ * (ρᵣ * qᵣ - ρₗ * qₗ) + (ρᵣ * qᵣ * uᵣ - ρₗ * qₗ * uₗ) = 0 ∧
  -σ * (ρᵣ * uᵣ - ρₗ * uₗ) +
    (ρᵣ * uᵣ ^ 2 + P ρᵣ + qᵣ - (ρₗ * uₗ ^ 2 + P ρₗ + qₗ)) = 0

@[simp, grind =]
theorem isCargoLeRouxRH_iff (P : ℝ → ℝ) (σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ : ℝ) :
    IsCargoLeRouxRH P σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ↔
      -σ * (ρᵣ - ρₗ) + (ρᵣ * uᵣ - ρₗ * uₗ) = 0 ∧
      -σ * (ρᵣ * qᵣ - ρₗ * qₗ) + (ρᵣ * qᵣ * uᵣ - ρₗ * qₗ * uₗ) = 0 ∧
      -σ * (ρᵣ * uᵣ - ρₗ * uₗ) +
        (ρᵣ * uᵣ ^ 2 + P ρᵣ + qᵣ - (ρₗ * uₗ ^ 2 + P ρₗ + qₗ)) = 0 := Iff.rfl

/-- Positive non-vacuity witness for `IsCargoLeRouxRH` on $\mathbb{R}$ via a nontrivial contact
discontinuity with linear pressure $P(\rho) = \rho$. -/
theorem exists_isCargoLeRouxRH :
    ∃ (P : ℝ → ℝ) (σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ : ℝ),
      0 < ρₗ ∧ 0 < ρᵣ ∧ ρₗ ≠ ρᵣ ∧ IsCargoLeRouxRH P σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ := by
  refine ⟨id, 1, 1, 2, 1, 2, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [isCargoLeRouxRH_iff]; norm_num

/-- Negative non-tautology witness for `IsCargoLeRouxRH` on $\mathbb{R}$. -/
theorem exists_not_isCargoLeRouxRH :
    ∃ (P : ℝ → ℝ) (σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ : ℝ),
      0 < ρₗ ∧ 0 < ρᵣ ∧ ¬ IsCargoLeRouxRH P σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ := by
  refine ⟨id, 0, 1, 0, 0, 2, 0, 1, by norm_num, by norm_num, ?_⟩
  rw [isCargoLeRouxRH_iff]; norm_num

/-- A contact discontinuity with shared velocity $\sigma = u$ and equal total pressure
$P(\rho_l) + q_l = P(\rho_r) + q_r$ satisfies the Cargo–LeRoux Rankine–Hugoniot relations. -/
theorem isCargoLeRouxRH_contact {P : ℝ → ℝ} {ρₗ qₗ ρᵣ qᵣ u : ℝ}
    (hP : P ρₗ + qₗ = P ρᵣ + qᵣ) : IsCargoLeRouxRH P u ρₗ qₗ u ρᵣ qᵣ u := by
  rw [isCargoLeRouxRH_iff]; refine ⟨by ring, by ring, by linarith⟩

/-- A 1-shock (back shock) with constant auxiliary pressure $q$ satisfies the Cargo–LeRoux
Rankine–Hugoniot relations whenever $0 < \rho_l < \rho$ and $P(\rho_l) \le P(\rho)$. -/
theorem isCargoLeRouxRH_backShock {P : ℝ → ℝ} {ρₗ q uₗ ρ : ℝ}
    (hρₗ : 0 < ρₗ) (hρ : ρₗ < ρ) (hP : P ρₗ ≤ P ρ) :
    IsCargoLeRouxRH P (backShockSpeed P ρₗ uₗ ρ)
      ρₗ q uₗ ρ q (backShockVelocity P ρₗ uₗ ρ) := by
  have hρ_pos : 0 < ρ := hρₗ.trans hρ
  have hsub : 0 < ρ - ρₗ := sub_pos.2 hρ
  set s := Real.sqrt ((P ρ - P ρₗ) / (ρₗ * ρ * (ρ - ρₗ)))
  have hs_sq : s ^ 2 = (P ρ - P ρₗ) / (ρₗ * ρ * (ρ - ρₗ)) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.2 hP) (by positivity))
  have hσ : backShockSpeed P ρₗ uₗ ρ = uₗ - ρ * s := by
    rw [backShockSpeed_def]
    have h1 := sqrt_mul_ratio_eq_mul_sqrt hρ_pos hρₗ hsub (sub_nonneg.2 hP)
    rw [show ρ * ρₗ * (ρ - ρₗ) = ρₗ * ρ * (ρ - ρₗ) by ring] at h1
    rw [h1]
  rw [isCargoLeRouxRH_iff, backShockVelocity_eq_sub_mul_sqrt hρₗ hρ hP, hσ]
  refine ⟨by ring, by ring, ?_⟩
  have hmul : ρₗ * ρ * (ρ - ρₗ) * s ^ 2 = P ρ - P ρₗ := by rw [hs_sq]; field_simp
  linarith [show -(uₗ - ρ * s) * (ρ * (uₗ + (ρₗ - ρ) * s) - ρₗ * uₗ) +
    (ρ * (uₗ + (ρₗ - ρ) * s) ^ 2 + P ρ + q - (ρₗ * uₗ ^ 2 + P ρₗ + q)) =
      -(ρₗ * ρ * (ρ - ρₗ) * s ^ 2) + (P ρ - P ρₗ) by ring]

/-- A 3-shock (front shock) with constant auxiliary pressure $q$ connecting post-shock left state
$(\rho, q, \mathrm{frontShockVelocity})$ to pre-shock right state $(\rho_r, q, u_r)$ satisfies
the Cargo–LeRoux Rankine–Hugoniot relations whenever $0 < \rho_r < \rho$ and
$P(\rho_r) \le P(\rho)$. -/
theorem isCargoLeRouxRH_frontShock {P : ℝ → ℝ} {ρᵣ q uᵣ ρ : ℝ}
    (hρᵣ : 0 < ρᵣ) (hρ : ρᵣ < ρ) (hP : P ρᵣ ≤ P ρ) :
    IsCargoLeRouxRH P (frontShockSpeed P ρᵣ uᵣ ρ)
      ρ q (frontShockVelocity P ρᵣ uᵣ ρ) ρᵣ q uᵣ := by
  have hρ_pos : 0 < ρ := hρᵣ.trans hρ
  have hsub : 0 < ρ - ρᵣ := sub_pos.2 hρ
  have hne : ρᵣ - ρ ≠ 0 := (sub_neg.2 hρ).ne
  set s := Real.sqrt ((P ρᵣ - P ρ) / (ρ * ρᵣ * (ρᵣ - ρ)))
  have harg : (P ρᵣ - P ρ) / (ρ * ρᵣ * (ρᵣ - ρ)) =
      (P ρ - P ρᵣ) / (ρ * ρᵣ * (ρ - ρᵣ)) := by field_simp; ring
  have hs_sq : s ^ 2 = (P ρ - P ρᵣ) / (ρ * ρᵣ * (ρ - ρᵣ)) := by
    rw [← harg]
    exact Real.sq_sqrt (by rw [harg]; exact div_nonneg (sub_nonneg.2 hP) (by positivity))
  have hσ : frontShockSpeed P ρᵣ uᵣ ρ = uᵣ + ρ * s := by
    rw [frontShockSpeed_def, show ρ * (P ρᵣ - P ρ) / (ρᵣ * (ρᵣ - ρ)) =
        ρ * (P ρ - P ρᵣ) / (ρᵣ * (ρ - ρᵣ)) by field_simp; ring,
      sqrt_mul_ratio_eq_mul_sqrt hρ_pos hρᵣ hsub (sub_nonneg.2 hP), ← harg]
  rw [isCargoLeRouxRH_iff, frontShockVelocity_eq_add_mul_sqrt hρᵣ hρ hP, hσ]
  refine ⟨by ring, by ring, ?_⟩
  have hmul : ρ * ρᵣ * (ρ - ρᵣ) * s ^ 2 = P ρ - P ρᵣ := by rw [hs_sq]; field_simp
  linarith [show -(uᵣ + ρ * s) * (ρᵣ * uᵣ - ρ * (uᵣ + (ρ - ρᵣ) * s)) +
    (ρᵣ * uᵣ ^ 2 + P ρᵣ + q - (ρ * (uᵣ + (ρ - ρᵣ) * s) ^ 2 + P ρ + q)) =
      ρ * ρᵣ * (ρ - ρᵣ) * s ^ 2 - (P ρ - P ρᵣ) by ring]

/-- Complete algebraic classification of Cargo–LeRoux Rankine–Hugoniot discontinuities with
positive densities: every solution is either a contact discontinuity with $\sigma = u_l = u_r$ and
continuous total pressure $P(\rho_l) + q_l = P(\rho_r) + q_r$, or a genuine shock with constant
auxiliary pressure $q_l = q_r$ and mass-flux identity
$(\rho_r (u_r - \sigma))^2 (\rho_r - \rho_l) = \rho_l \rho_r (P(\rho_r) - P(\rho_l))$. -/
theorem isCargoLeRouxRH_classification {P : ℝ → ℝ} {σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ)
    (hRH : IsCargoLeRouxRH P σ ρₗ qₗ uₗ ρᵣ qᵣ uᵣ) :
    (σ = uₗ ∧ σ = uᵣ ∧ P ρₗ + qₗ = P ρᵣ + qᵣ) ∨
      (qₗ = qᵣ ∧
        (ρᵣ * (uᵣ - σ)) ^ 2 * (ρᵣ - ρₗ) = ρₗ * ρᵣ * (P ρᵣ - P ρₗ)) := by
  rw [isCargoLeRouxRH_iff] at hRH
  rcases hRH with ⟨h1, h2, h3⟩
  have hflux : ρᵣ * (uᵣ - σ) = ρₗ * (uₗ - σ) := by linarith
  by_cases hm : ρᵣ * (uᵣ - σ) = 0
  · left
    have hmₗ : ρₗ * (uₗ - σ) = 0 := hflux.symm.trans hm
    have huᵣ : σ = uᵣ := by linarith [(mul_eq_zero.1 hm).resolve_left hρᵣ.ne']
    have huₗ : σ = uₗ := by linarith [(mul_eq_zero.1 hmₗ).resolve_left hρₗ.ne']
    refine ⟨huₗ, huᵣ, ?_⟩
    subst huₗ; rw [← huᵣ] at h3; linarith
  · right
    have hq_mul : ρᵣ * (uᵣ - σ) * (qᵣ - qₗ) = 0 := by
      calc ρᵣ * (uᵣ - σ) * (qᵣ - qₗ)
        _ = ρᵣ * (uᵣ - σ) * qᵣ - ρₗ * (uₗ - σ) * qₗ := by rw [← hflux]; ring
        _ = -σ * (ρᵣ * qᵣ - ρₗ * qₗ) +
            (ρᵣ * qᵣ * uᵣ - ρₗ * qₗ * uₗ) := by ring
        _ = 0 := h2
    have hq : qₗ = qᵣ := by linarith [(mul_eq_zero.1 hq_mul).resolve_left hm]
    refine ⟨hq, ?_⟩
    have hmom : ρᵣ * (uᵣ - σ) ^ 2 - ρₗ * (uₗ - σ) ^ 2 + (P ρᵣ - P ρₗ) = 0 := by
      have hid : ρᵣ * (uᵣ - σ) ^ 2 - ρₗ * (uₗ - σ) ^ 2 + (P ρᵣ - P ρₗ) =
          (-σ * (ρᵣ * uᵣ - ρₗ * uₗ) +
            (ρᵣ * uᵣ ^ 2 + P ρᵣ + qᵣ - (ρₗ * uₗ ^ 2 + P ρₗ + qₗ))) -
          σ * (-σ * (ρᵣ - ρₗ) + (ρᵣ * uᵣ - ρₗ * uₗ)) + (qₗ - qᵣ) := by ring
      rw [hid, h3, h1, hq]; ring
    have hsq : ρₗ * (ρᵣ * (uᵣ - σ)) ^ 2 - ρᵣ * (ρₗ * (uₗ - σ)) ^ 2 +
        ρₗ * ρᵣ * (P ρᵣ - P ρₗ) = 0 := by
      rw [show ρₗ * (ρᵣ * (uᵣ - σ)) ^ 2 - ρᵣ * (ρₗ * (uₗ - σ)) ^ 2 +
          ρₗ * ρᵣ * (P ρᵣ - P ρₗ) =
          ρₗ * ρᵣ * (ρᵣ * (uᵣ - σ) ^ 2 - ρₗ * (uₗ - σ) ^ 2 + (P ρᵣ - P ρₗ)) by ring,
        hmom, mul_zero]
    rw [← hflux] at hsq; linarith

end SoundAndShock

/-! ### Specific-volume convexity and Lax entropy conditions -/

section ConvexityAndLaxEntropy

private lemma hasDerivAt_comp_inv {P P' : ℝ → ℝ} (hP : ∀ ρ > 0, HasDerivAt P (P' ρ) ρ)
    {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (fun t ↦ P t⁻¹) (-(τ⁻¹ ^ 2 * P' τ⁻¹)) τ := by
  have hc := (hP τ⁻¹ (inv_pos.2 hτ)).comp τ (hasDerivAt_inv hτ.ne')
  refine hc.congr_deriv ?_
  field_simp

/-- If $P$ is twice differentiable on $(0, \infty)$ with genuine-nonlinearity condition
$\rho P''(\rho) + 2 P'(\rho) > 0$, then the specific-volume pressure map $\tau \mapsto P(\tau^{-1})$
is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_comp_inv {P P' P'' : ℝ → ℝ}
    (hP : ∀ ρ > 0, HasDerivAt P (P' ρ) ρ) (hP' : ∀ ρ > 0, HasDerivAt P' (P'' ρ) ρ)
    (hconv : ∀ ρ > 0, 0 < ρ * P'' ρ + 2 * P' ρ) :
    StrictConvexOn ℝ (Ioi 0) (fun τ ↦ P τ⁻¹) := by
  have hcont : ContinuousOn (fun τ ↦ P τ⁻¹) (Ioi 0) := fun τ hτ ↦
    (hasDerivAt_comp_inv hP hτ).continuousAt.continuousWithinAt
  have hderiv_eq : EqOn (deriv (fun τ ↦ P τ⁻¹)) (fun τ ↦ -(τ⁻¹ ^ 2 * P' τ⁻¹)) (Ioi 0) :=
    fun τ hτ ↦ (hasDerivAt_comp_inv hP hτ).deriv
  have hd2 : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ -(t⁻¹ ^ 2 * P' t⁻¹))
        (τ⁻¹ ^ 3 * (τ⁻¹ * P'' τ⁻¹ + 2 * P' τ⁻¹)) τ := by
    intro τ hτ
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(τ ^ 2)⁻¹) τ := hasDerivAt_inv hτ.ne'
    have hmul := ((hinv.pow 2).mul ((hP' τ⁻¹ (inv_pos.2 hτ)).comp τ hinv)).neg
    refine hmul.congr_deriv ?_
    have hτ0 : τ ≠ 0 := hτ.ne'
    simp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hτ0]
    ring
  have hf'_mono : StrictMonoOn (fun t ↦ -(t⁻¹ ^ 2 * P' t⁻¹)) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun τ hτ ↦ (hd2 τ hτ).continuousAt.continuousWithinAt) fun τ hτ ↦ ?_
    rw [interior_Ioi] at hτ; rw [(hd2 τ hτ).deriv]
    exact mul_pos (pow_pos (inv_pos.2 hτ) 3) (hconv τ⁻¹ (inv_pos.2 hτ))
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]; exact hf'_mono.congr hderiv_eq.symm

/-- Secant-slope bounds implied by strict convexity of the specific-volume pressure law
$\tau \mapsto P(\tau^{-1})$: for $0 < \rho_1 < \rho_2$,
$\rho_1^2 P'(\rho_1) < \rho_1 \rho_2 \frac{P(\rho_2) - P(\rho_1)}{\rho_2 - \rho_1} <
\rho_2^2 P'(\rho_2)$. -/
theorem sq_mul_deriv_lt_secant_lt_sq_mul_deriv {P P' : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) (fun τ ↦ P τ⁻¹))
    (hP : ∀ ρ > 0, HasDerivAt P (P' ρ) ρ)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    ρ₁ ^ 2 * P' ρ₁ < ρ₁ * ρ₂ * (P ρ₂ - P ρ₁) / (ρ₂ - ρ₁) ∧
      ρ₁ * ρ₂ * (P ρ₂ - P ρ₁) / (ρ₂ - ρ₁) < ρ₂ ^ 2 * P' ρ₂ := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ
  have hτ : ρ₂⁻¹ < ρ₁⁻¹ := inv_strictAnti₀ hρ₁ hρ
  have hd₂ : HasDerivAt (fun τ ↦ P τ⁻¹) (-(ρ₂ ^ 2 * P' ρ₂)) ρ₂⁻¹ := by
    simpa [inv_inv] using hasDerivAt_comp_inv hP (inv_pos.2 hρ₂)
  have hd₁ : HasDerivAt (fun τ ↦ P τ⁻¹) (-(ρ₁ ^ 2 * P' ρ₁)) ρ₁⁻¹ := by
    simpa [inv_inv] using hasDerivAt_comp_inv hP (inv_pos.2 hρ₁)
  have hlo := hconv.lt_slope_of_hasDerivAt (inv_pos.2 hρ₂) (inv_pos.2 hρ₁) hτ hd₂
  have hhi := hconv.slope_lt_of_hasDerivAt (inv_pos.2 hρ₂) (inv_pos.2 hρ₁) hτ hd₁
  have hslope : slope (fun τ ↦ P τ⁻¹) ρ₂⁻¹ ρ₁⁻¹ =
      -(ρ₁ * ρ₂ * (P ρ₂ - P ρ₁) / (ρ₂ - ρ₁)) := by
    rw [slope_def_field, inv_inv, inv_inv]
    have hsub : ρ₂ - ρ₁ ≠ 0 := (sub_pos.2 hρ).ne'
    have hinv_sub : ρ₁⁻¹ - ρ₂⁻¹ ≠ 0 := (sub_pos.2 hτ).ne'
    field_simp; ring
  rw [hslope] at hlo hhi; exact ⟨by linarith, by linarith⟩

/-- Strict Lax entropy inequality for a 1-shock (back shock) with $0 < \rho_l < \rho$:
$\lambda_1(\rho, u_{\mathrm{post}}) < \sigma_1(\rho_l, u_l, \rho) < \lambda_1(\rho_l, u_l)$. -/
theorem backShock_laxEntropy {P P' : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) (fun τ ↦ P τ⁻¹))
    (hP : ∀ r > 0, HasDerivAt P (P' r) r)
    {ρₗ uₗ ρ : ℝ} (hρₗ : 0 < ρₗ) (hρ : ρₗ < ρ) (hP'ₗ : 0 ≤ P' ρₗ) :
    charSpeedOne P' ρ (backShockVelocity P ρₗ uₗ ρ) < backShockSpeed P ρₗ uₗ ρ ∧
      backShockSpeed P ρₗ uₗ ρ < charSpeedOne P' ρₗ uₗ := by
  have hρ_pos : 0 < ρ := hρₗ.trans hρ
  have hsub : 0 < ρ - ρₗ := sub_pos.2 hρ
  obtain ⟨h1, h2⟩ := sq_mul_deriv_lt_secant_lt_sq_mul_deriv hconv hP hρₗ hρ
  have hsec_pos : 0 < ρₗ * ρ * (P ρ - P ρₗ) / (ρ - ρₗ) :=
    lt_of_le_of_lt (mul_nonneg (sq_nonneg ρₗ) hP'ₗ) h1
  have hP_le : P ρₗ ≤ P ρ := by
    have hnum : 0 < ρₗ * ρ * (P ρ - P ρₗ) := (div_pos_iff_of_pos_right hsub).1 hsec_pos
    linarith [pos_of_mul_pos_right hnum (mul_pos hρₗ hρ_pos).le]
  have hlt1 : P' ρₗ < ρ * (P ρ - P ρₗ) / (ρₗ * (ρ - ρₗ)) := by
    convert div_lt_div_of_pos_right h1 (sq_pos_of_pos hρₗ) using 1 <;> field_simp
  have hlt2 : ρₗ * (P ρ - P ρₗ) / (ρ * (ρ - ρₗ)) < P' ρ := by
    convert div_lt_div_of_pos_right h2 (sq_pos_of_pos hρ_pos) using 1 <;> field_simp
  have hsqrt1 : soundSpeed P' ρₗ < Real.sqrt (ρ * (P ρ - P ρₗ) / (ρₗ * (ρ - ρₗ))) :=
    Real.sqrt_lt_sqrt hP'ₗ hlt1
  have hsqrt2 : Real.sqrt (ρₗ * (P ρ - P ρₗ) / (ρ * (ρ - ρₗ))) < soundSpeed P' ρ :=
    Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg hρₗ.le (sub_nonneg.2 hP_le))
      (mul_pos hρ_pos hsub).le) hlt2
  constructor
  · rw [charSpeedOne_def, backShockSpeed_eq_post hρₗ hρ hP_le]; linarith
  · rw [backShockSpeed_def, charSpeedOne_def]; linarith

/-- Strict Lax entropy inequality for a 3-shock (front shock) with $0 < \rho_r < \rho$:
$\lambda_3(\rho_r, u_r) < \sigma_3(\rho_r, u_r, \rho) < \lambda_3(\rho, u_{\mathrm{post}})$. -/
theorem frontShock_laxEntropy {P P' : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) (fun τ ↦ P τ⁻¹))
    (hP : ∀ r > 0, HasDerivAt P (P' r) r)
    {ρᵣ uᵣ ρ : ℝ} (hρᵣ : 0 < ρᵣ) (hρ : ρᵣ < ρ) (hP'ᵣ : 0 ≤ P' ρᵣ) :
    charSpeedThree P' ρᵣ uᵣ < frontShockSpeed P ρᵣ uᵣ ρ ∧
      frontShockSpeed P ρᵣ uᵣ ρ < charSpeedThree P' ρ (frontShockVelocity P ρᵣ uᵣ ρ) := by
  have hρ_pos : 0 < ρ := hρᵣ.trans hρ
  have hsub : 0 < ρ - ρᵣ := sub_pos.2 hρ
  have hne : ρᵣ - ρ ≠ 0 := (sub_neg.2 hρ).ne
  obtain ⟨h1, h2⟩ := sq_mul_deriv_lt_secant_lt_sq_mul_deriv hconv hP hρᵣ hρ
  have hsec_pos : 0 < ρᵣ * ρ * (P ρ - P ρᵣ) / (ρ - ρᵣ) :=
    lt_of_le_of_lt (mul_nonneg (sq_nonneg ρᵣ) hP'ᵣ) h1
  have hP_le : P ρᵣ ≤ P ρ := by
    have hnum : 0 < ρᵣ * ρ * (P ρ - P ρᵣ) := (div_pos_iff_of_pos_right hsub).1 hsec_pos
    linarith [pos_of_mul_pos_right hnum (mul_pos hρᵣ hρ_pos).le]
  have hlt1 : P' ρᵣ < ρ * (P ρᵣ - P ρ) / (ρᵣ * (ρᵣ - ρ)) := by
    convert div_lt_div_of_pos_right h1 (sq_pos_of_pos hρᵣ) using 1
    · field_simp
    · field_simp; ring
  have hlt2 : ρᵣ * (P ρᵣ - P ρ) / (ρ * (ρᵣ - ρ)) < P' ρ := by
    convert div_lt_div_of_pos_right h2 (sq_pos_of_pos hρ_pos) using 1
    · field_simp; ring
    · field_simp
  have hsqrt1 : soundSpeed P' ρᵣ < Real.sqrt (ρ * (P ρᵣ - P ρ) / (ρᵣ * (ρᵣ - ρ))) :=
    Real.sqrt_lt_sqrt hP'ᵣ hlt1
  have hnn2 : 0 ≤ ρᵣ * (P ρᵣ - P ρ) / (ρ * (ρᵣ - ρ)) := by
    rw [show ρᵣ * (P ρᵣ - P ρ) / (ρ * (ρᵣ - ρ)) =
      ρᵣ * (P ρ - P ρᵣ) / (ρ * (ρ - ρᵣ)) by field_simp; ring]
    exact div_nonneg (mul_nonneg hρᵣ.le (sub_nonneg.2 hP_le)) (mul_pos hρ_pos hsub).le
  have hsqrt2 : Real.sqrt (ρᵣ * (P ρᵣ - P ρ) / (ρ * (ρᵣ - ρ))) < soundSpeed P' ρ :=
    Real.sqrt_lt_sqrt hnn2 hlt2
  constructor
  · rw [charSpeedThree_def, frontShockSpeed_def]; linarith
  · rw [frontShockSpeed_eq_post hρᵣ hρ hP_le, charSpeedThree_def]; linarith

end ConvexityAndLaxEntropy

/-! ### Rarefaction integrals, combined 1-wave and 3-wave curves, and wave-curve inverses -/

section WaveCurves

/-- Barotropic rarefaction integral $\int_{\rho_1}^{\rho_2} \frac{\sqrt{P'(s)}}{s}\,ds$. -/
def rarefactionIntegral (P' : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  ∫ s in ρ₁..ρ₂, Real.sqrt (P' s) / s

theorem rarefactionIntegral_def (P' : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) :
    rarefactionIntegral P' ρ₁ ρ₂ = ∫ s in ρ₁..ρ₂, Real.sqrt (P' s) / s := rfl

@[simp, grind =]
theorem rarefactionIntegral_self (P' : ℝ → ℝ) (ρ : ℝ) :
    rarefactionIntegral P' ρ ρ = 0 := by simp [rarefactionIntegral_def]

theorem rarefactionIntegral_symm (P' : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) :
    rarefactionIntegral P' ρ₁ ρ₂ = -rarefactionIntegral P' ρ₂ ρ₁ :=
  intervalIntegral.integral_symm ρ₂ ρ₁

private lemma continuousOn_rarefactionIntegrand {P' : ℝ → ℝ}
    (hP'_cont : ContinuousOn P' (Ioi 0)) :
    ContinuousOn (fun s ↦ Real.sqrt (P' s) / s) (Ioi 0) :=
  hP'_cont.sqrt.div continuousOn_id fun _ hx ↦ (Set.mem_Ioi.1 hx).ne'

private lemma intervalIntegrable_rarefactionIntegrand {P' : ℝ → ℝ}
    (hP'_cont : ContinuousOn P' (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s ↦ Real.sqrt (P' s) / s) MeasureTheory.volume a b := by
  refine (continuousOn_rarefactionIntegrand hP'_cont).mono ?_ |>.intervalIntegrable
  intro s hs
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hs; exact ha.trans_le hs.1
  · rw [uIcc_of_ge h] at hs; exact hb.trans_le hs.1

theorem rarefactionIntegral_add_adjacent {P' : ℝ → ℝ} (hP'_cont : ContinuousOn P' (Ioi 0))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    rarefactionIntegral P' a b + rarefactionIntegral P' b c = rarefactionIntegral P' a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rarefactionIntegrand hP'_cont ha hb)
    (intervalIntegrable_rarefactionIntegrand hP'_cont hb hc)

theorem rarefactionIntegral_pos {P' : ℝ → ℝ} (hP'_cont : ContinuousOn P' (Ioi 0))
    (hP'_pos : ∀ ρ > 0, 0 < P' ρ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < rarefactionIntegral P' a b := by
  have hb : 0 < b := ha.trans hab
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_rarefactionIntegrand hP'_cont ha hb) (fun s hs ↦ ?_) hab
  have hs_pos : 0 < s := ha.trans hs.1
  exact div_pos (Real.sqrt_pos.2 (hP'_pos s hs_pos)) hs_pos

private lemma hasDerivAt_rarefactionIntegral_right {P' : ℝ → ℝ}
    (hP'_cont : ContinuousOn P' (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun ρ ↦ rarefactionIntegral P' a ρ) (Real.sqrt (P' b) / b) b := by
  have hcont_at : ContinuousAt (fun s ↦ Real.sqrt (P' s) / s) b :=
    (continuousOn_rarefactionIntegrand hP'_cont).continuousAt (Ioi_mem_nhds hb)
  have hmeas := (continuousOn_rarefactionIntegrand hP'_cont).stronglyMeasurableAtFilter
    isOpen_Ioi (μ := MeasureTheory.volume) b hb
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_rarefactionIntegrand hP'_cont ha hb) hmeas hcont_at

private lemma hasDerivAt_rarefactionIntegral_left {P' : ℝ → ℝ}
    (hP'_cont : ContinuousOn P' (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun ρ ↦ rarefactionIntegral P' ρ b) (-(Real.sqrt (P' a) / a)) a := by
  have hcont_at : ContinuousAt (fun s ↦ Real.sqrt (P' s) / s) a :=
    (continuousOn_rarefactionIntegrand hP'_cont).continuousAt (Ioi_mem_nhds ha)
  have hmeas := (continuousOn_rarefactionIntegrand hP'_cont).stronglyMeasurableAtFilter
    isOpen_Ioi (μ := MeasureTheory.volume) a ha
  exact intervalIntegral.integral_hasDerivAt_left
    (intervalIntegrable_rarefactionIntegrand hP'_cont ha hb) hmeas hcont_at

theorem continuousOn_rarefactionIntegral_right {P' : ℝ → ℝ}
    (hP'_cont : ContinuousOn P' (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun ρ ↦ rarefactionIntegral P' a ρ) (Ioi 0) :=
  fun _ hb ↦ (hasDerivAt_rarefactionIntegral_right hP'_cont ha hb).continuousAt.continuousWithinAt

theorem continuousOn_rarefactionIntegral_left {P' : ℝ → ℝ}
    (hP'_cont : ContinuousOn P' (Ioi 0)) {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun ρ ↦ rarefactionIntegral P' ρ b) (Ioi 0) :=
  fun _ ha ↦ (hasDerivAt_rarefactionIntegral_left hP'_cont ha hb).continuousAt.continuousWithinAt

/-- Combined 1-wave (back wave) curve through $(\rho_l, u_l)$: 1-rarefaction for $\rho \le \rho_l$
and 1-shock Hugoniot curve for $\rho > \rho_l$. -/
def backWaveCurve (P P' : ℝ → ℝ) (ρₗ uₗ ρ : ℝ) : ℝ :=
  if ρ ≤ ρₗ then uₗ - rarefactionIntegral P' ρₗ ρ else backShockVelocity P ρₗ uₗ ρ

theorem backWaveCurve_def (P P' : ℝ → ℝ) (ρₗ uₗ ρ : ℝ) :
    backWaveCurve P P' ρₗ uₗ ρ =
      if ρ ≤ ρₗ then uₗ - rarefactionIntegral P' ρₗ ρ
      else backShockVelocity P ρₗ uₗ ρ := rfl

@[simp, grind =]
theorem backWaveCurve_self (P P' : ℝ → ℝ) (ρₗ uₗ : ℝ) :
    backWaveCurve P P' ρₗ uₗ ρₗ = uₗ := by simp [backWaveCurve_def]

theorem backWaveCurve_of_le (P P' : ℝ → ℝ) {ρₗ uₗ ρ : ℝ} (h : ρ ≤ ρₗ) :
    backWaveCurve P P' ρₗ uₗ ρ = uₗ - rarefactionIntegral P' ρₗ ρ := by
  simp [backWaveCurve_def, h]

theorem backWaveCurve_of_gt (P P' : ℝ → ℝ) {ρₗ uₗ ρ : ℝ} (h : ρₗ < ρ) :
    backWaveCurve P P' ρₗ uₗ ρ = backShockVelocity P ρₗ uₗ ρ := by
  simp [backWaveCurve_def, not_le.2 h]

/-- Combined 3-wave (front wave) curve through $(\rho_r, u_r)$: 3-rarefaction for $\rho \le \rho_r$
and 3-shock Hugoniot curve for $\rho > \rho_r$. -/
def frontWaveCurve (P P' : ℝ → ℝ) (ρᵣ uᵣ ρ : ℝ) : ℝ :=
  if ρ ≤ ρᵣ then uᵣ - rarefactionIntegral P' ρ ρᵣ else frontShockVelocity P ρᵣ uᵣ ρ

theorem frontWaveCurve_def (P P' : ℝ → ℝ) (ρᵣ uᵣ ρ : ℝ) :
    frontWaveCurve P P' ρᵣ uᵣ ρ =
      if ρ ≤ ρᵣ then uᵣ - rarefactionIntegral P' ρ ρᵣ
      else frontShockVelocity P ρᵣ uᵣ ρ := rfl

@[simp, grind =]
theorem frontWaveCurve_self (P P' : ℝ → ℝ) (ρᵣ uᵣ : ℝ) :
    frontWaveCurve P P' ρᵣ uᵣ ρᵣ = uᵣ := by simp [frontWaveCurve_def]

theorem frontWaveCurve_of_le (P P' : ℝ → ℝ) {ρᵣ uᵣ ρ : ℝ} (h : ρ ≤ ρᵣ) :
    frontWaveCurve P P' ρᵣ uᵣ ρ = uᵣ - rarefactionIntegral P' ρ ρᵣ := by
  simp [frontWaveCurve_def, h]

theorem frontWaveCurve_of_gt (P P' : ℝ → ℝ) {ρᵣ uᵣ ρ : ℝ} (h : ρᵣ < ρ) :
    frontWaveCurve P P' ρᵣ uᵣ ρ = frontShockVelocity P ρᵣ uᵣ ρ := by
  simp [frontWaveCurve_def, not_le.2 h]

/-- The combined 1-wave curve $\rho \mapsto \mathrm{backWaveCurve}\ P\ P'\ \rho_l\ u_l\ \rho$ is
strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_backWaveCurve {P P' : ℝ → ℝ} (hP_mono : StrictMonoOn P (Ioi 0))
    (hP'_cont : ContinuousOn P' (Ioi 0)) (hP'_pos : ∀ ρ > 0, 0 < P' ρ)
    {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) : StrictAntiOn (backWaveCurve P P' ρₗ uₗ) (Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  by_cases h2 : ρ₂ ≤ ρₗ
  · rw [backWaveCurve_of_le P P' (hlt.le.trans h2), backWaveCurve_of_le P P' h2]
    linarith [rarefactionIntegral_add_adjacent hP'_cont hρₗ hρ₁ hρ₂,
      rarefactionIntegral_pos hP'_cont hP'_pos hρ₁ hlt]
  · push Not at h2
    rw [backWaveCurve_of_gt P P' h2]
    by_cases h1 : ρ₁ ≤ ρₗ
    · rw [backWaveCurve_of_le P P' h1, backShockVelocity_def]
      have hshock_pos := Real.sqrt_pos.2 (shockJumpFactor_pos hP_mono hρₗ hρ₂ h2.ne)
      rcases eq_or_lt_of_le h1 with rfl | h1lt
      · simp only [rarefactionIntegral_self, sub_zero]; linarith
      · rw [rarefactionIntegral_symm]
        linarith [rarefactionIntegral_pos hP'_cont hP'_pos hρ₁ h1lt]
    · push Not at h1
      rw [backWaveCurve_of_gt P P' h1, backShockVelocity_def, backShockVelocity_def]
      linarith [Real.sqrt_lt_sqrt (shockJumpFactor_nonneg hP_mono.monotoneOn hρₗ hρ₁)
        (strictMonoOn_shockJumpFactor_right hP_mono hρₗ h1.le h2.le hlt)]

/-- The combined 3-wave curve $\rho \mapsto \mathrm{frontWaveCurve}\ P\ P'\ \rho_r\ u_r\ \rho$ is
strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_frontWaveCurve {P P' : ℝ → ℝ} (hP_mono : StrictMonoOn P (Ioi 0))
    (hP'_cont : ContinuousOn P' (Ioi 0)) (hP'_pos : ∀ ρ > 0, 0 < P' ρ)
    {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) : StrictMonoOn (frontWaveCurve P P' ρᵣ uᵣ) (Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  by_cases h2 : ρ₂ ≤ ρᵣ
  · rw [frontWaveCurve_of_le P P' (hlt.le.trans h2), frontWaveCurve_of_le P P' h2]
    linarith [rarefactionIntegral_add_adjacent hP'_cont hρ₁ hρ₂ hρᵣ,
      rarefactionIntegral_pos hP'_cont hP'_pos hρ₁ hlt]
  · push Not at h2
    rw [frontWaveCurve_of_gt P P' h2]
    by_cases h1 : ρ₁ ≤ ρᵣ
    · rw [frontWaveCurve_of_le P P' h1, frontShockVelocity_def]
      have hshock_pos := Real.sqrt_pos.2 (shockJumpFactor_pos hP_mono hρ₂ hρᵣ h2.ne')
      rcases eq_or_lt_of_le h1 with rfl | h1lt
      · simp only [rarefactionIntegral_self, sub_zero]; linarith
      · linarith [rarefactionIntegral_pos hP'_cont hP'_pos hρ₁ h1lt]
    · push Not at h1
      rw [frontWaveCurve_of_gt P P' h1, frontShockVelocity_def, frontShockVelocity_def,
        shockJumpFactor_symm P ρ₁ ρᵣ, shockJumpFactor_symm P ρ₂ ρᵣ]
      linarith [Real.sqrt_lt_sqrt (shockJumpFactor_nonneg hP_mono.monotoneOn hρᵣ hρ₁)
        (strictMonoOn_shockJumpFactor_right hP_mono hρᵣ h1.le h2.le hlt)]

private lemma continuousOn_ite_le {f g : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) (hfc : f c = g c) :
    ContinuousOn (fun x ↦ if x ≤ c then f x else g x) (Ioi 0) := by
  intro x hx
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · refine (hf x hx).congr_of_eventuallyEq ?_ (by simp [hlt.le])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy; simp [le_of_lt hy]
  · have hle : ContinuousWithinAt (fun y ↦ if y ≤ x then f y else g y) (Iic x) x :=
      ((hf x hx).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt.congr
        (fun y hy ↦ by simp [Set.mem_Iic.1 hy]) (by simp)
    have hge : ContinuousWithinAt (fun y ↦ if y ≤ x then f y else g y) (Ici x) x :=
      ((hg x hx).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt.congr
        (fun y hy ↦ by
          by_cases h : y ≤ x
          · simp [le_antisymm h (Set.mem_Ici.1 hy), hfc]
          · simp [h])
        (by simp [hfc])
    have hunion := hle.union hge; rw [Iic_union_Ici] at hunion; exact hunion.mono (subset_univ _)
  · refine (hg x hx).congr_of_eventuallyEq ?_ (by simp [not_le.2 hgt])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with y hy; simp [not_le.2 hy]

/-- The combined 1-wave curve is continuous on $(0, \infty)$. -/
theorem continuousOn_backWaveCurve {P P' : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Ioi 0)) (hP'_cont : ContinuousOn P' (Ioi 0))
    {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    ContinuousOn (backWaveCurve P P' ρₗ uₗ) (Ioi 0) :=
  continuousOn_ite_le
    (continuousOn_const.sub (continuousOn_rarefactionIntegral_right hP'_cont hρₗ))
    (continuousOn_const.sub ((hP_cont.sub continuousOn_const).mul
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun _ hx ↦
        (Set.mem_Ioi.1 hx).ne'))).sqrt)
    (by simp)

/-- The combined 3-wave curve is continuous on $(0, \infty)$. -/
theorem continuousOn_frontWaveCurve {P P' : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Ioi 0)) (hP'_cont : ContinuousOn P' (Ioi 0))
    {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    ContinuousOn (frontWaveCurve P P' ρᵣ uᵣ) (Ioi 0) :=
  continuousOn_ite_le
    (continuousOn_const.sub (continuousOn_rarefactionIntegral_left hP'_cont hρᵣ))
    (continuousOn_const.add ((continuousOn_const.sub hP_cont).mul
      ((continuousOn_const.div continuousOn_id fun _ hx ↦
        (Set.mem_Ioi.1 hx).ne').sub continuousOn_const)).sqrt)
    (by simp)

/-- Along a 1-rarefaction ($\rho \in (0, \rho_l]$), the first characteristic speed
$\rho \mapsto \lambda_1(\rho, \mathrm{backWaveCurve}\ P\ P'\ \rho_l\ u_l\ \rho)$ is strictly
decreasing under the genuine-nonlinearity condition $\rho P''(\rho) + 2 P'(\rho) > 0$. -/
theorem strictAntiOn_charSpeedOne_rarefaction {P P' P'' : ℝ → ℝ}
    (hP' : ∀ ρ > 0, HasDerivAt P' (P'' ρ) ρ) (hP'_pos : ∀ ρ > 0, 0 < P' ρ)
    (hconv : ∀ ρ > 0, 0 < ρ * P'' ρ + 2 * P' ρ) {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    StrictAntiOn (fun ρ ↦ charSpeedOne P' ρ (backWaveCurve P P' ρₗ uₗ ρ)) (Ioc 0 ρₗ) := by
  have hP'_cont : ContinuousOn P' (Ioi 0) :=
    fun ρ hρ ↦ (hP' ρ hρ).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun ρ ↦ uₗ - rarefactionIntegral P' ρₗ ρ - soundSpeed P' ρ
  have hg_deriv : ∀ ρ > 0,
      HasDerivAt g (-(ρ * P'' ρ + 2 * P' ρ) / (2 * ρ * Real.sqrt (P' ρ))) ρ := by
    intro ρ hρ
    have hsub := ((hasDerivAt_const ρ uₗ).sub
      (hasDerivAt_rarefactionIntegral_right hP'_cont hρₗ hρ)).sub
      ((Real.hasDerivAt_sqrt (hP'_pos ρ hρ).ne').comp ρ (hP' ρ hρ))
    refine hsub.congr_deriv ?_
    have hsq : Real.sqrt (P' ρ) ^ 2 = P' ρ := Real.sq_sqrt (hP'_pos ρ hρ).le
    have hrt : Real.sqrt (P' ρ) ≠ 0 := (Real.sqrt_pos.2 (hP'_pos ρ hρ)).ne'
    have hρ0 : ρ ≠ 0 := hρ.ne'
    calc 0 - Real.sqrt (P' ρ) / ρ - 1 / (2 * Real.sqrt (P' ρ)) * P'' ρ
      _ = -(ρ * P'' ρ + 2 * Real.sqrt (P' ρ) ^ 2) / (2 * ρ * Real.sqrt (P' ρ)) := by
          field_simp; ring
      _ = -(ρ * P'' ρ + 2 * P' ρ) / (2 * ρ * Real.sqrt (P' ρ)) := by rw [hsq]
  have hg_anti : StrictAntiOn g (Ioc 0 ρₗ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 ρₗ)
      (fun ρ hρ ↦ (hg_deriv ρ hρ.1).continuousAt.continuousWithinAt) fun ρ hρ ↦ ?_
    rw [interior_Ioc] at hρ; rw [(hg_deriv ρ hρ.1).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hconv ρ hρ.1))
      (mul_pos (mul_pos two_pos hρ.1) (Real.sqrt_pos.2 (hP'_pos ρ hρ.1)))
  exact hg_anti.congr fun ρ hρ ↦ by
    rw [charSpeedOne_def, backWaveCurve_of_le P P' hρ.2]

/-- Along a 3-rarefaction ($\rho \in (0, \rho_r]$), the third characteristic speed
$\rho \mapsto \lambda_3(\rho, \mathrm{frontWaveCurve}\ P\ P'\ \rho_r\ u_r\ \rho)$ is strictly
increasing under the genuine-nonlinearity condition $\rho P''(\rho) + 2 P'(\rho) > 0$. -/
theorem strictMonoOn_charSpeedThree_rarefaction {P P' P'' : ℝ → ℝ}
    (hP' : ∀ ρ > 0, HasDerivAt P' (P'' ρ) ρ) (hP'_pos : ∀ ρ > 0, 0 < P' ρ)
    (hconv : ∀ ρ > 0, 0 < ρ * P'' ρ + 2 * P' ρ) {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    StrictMonoOn (fun ρ ↦ charSpeedThree P' ρ (frontWaveCurve P P' ρᵣ uᵣ ρ)) (Ioc 0 ρᵣ) := by
  have hP'_cont : ContinuousOn P' (Ioi 0) :=
    fun ρ hρ ↦ (hP' ρ hρ).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun ρ ↦ uᵣ - rarefactionIntegral P' ρ ρᵣ + soundSpeed P' ρ
  have hg_deriv : ∀ ρ > 0,
      HasDerivAt g ((ρ * P'' ρ + 2 * P' ρ) / (2 * ρ * Real.sqrt (P' ρ))) ρ := by
    intro ρ hρ
    have hadd := ((hasDerivAt_const ρ uᵣ).sub
      (hasDerivAt_rarefactionIntegral_left hP'_cont hρ hρᵣ)).add
      ((Real.hasDerivAt_sqrt (hP'_pos ρ hρ).ne').comp ρ (hP' ρ hρ))
    refine hadd.congr_deriv ?_
    have hsq : Real.sqrt (P' ρ) ^ 2 = P' ρ := Real.sq_sqrt (hP'_pos ρ hρ).le
    have hrt : Real.sqrt (P' ρ) ≠ 0 := (Real.sqrt_pos.2 (hP'_pos ρ hρ)).ne'
    have hρ0 : ρ ≠ 0 := hρ.ne'
    calc 0 - -(Real.sqrt (P' ρ) / ρ) + 1 / (2 * Real.sqrt (P' ρ)) * P'' ρ
      _ = (ρ * P'' ρ + 2 * Real.sqrt (P' ρ) ^ 2) / (2 * ρ * Real.sqrt (P' ρ)) := by
          field_simp; ring
      _ = (ρ * P'' ρ + 2 * P' ρ) / (2 * ρ * Real.sqrt (P' ρ)) := by rw [hsq]
  have hg_mono : StrictMonoOn g (Ioc 0 ρᵣ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ρᵣ)
      (fun ρ hρ ↦ (hg_deriv ρ hρ.1).continuousAt.continuousWithinAt) fun ρ hρ ↦ ?_
    rw [interior_Ioc] at hρ; rw [(hg_deriv ρ hρ.1).deriv]
    exact div_pos (hconv ρ hρ.1)
      (mul_pos (mul_pos two_pos hρ.1) (Real.sqrt_pos.2 (hP'_pos ρ hρ.1)))
  exact hg_mono.congr fun ρ hρ ↦ by
    rw [charSpeedThree_def, frontWaveCurve_of_le P P' hρ.2]

private lemma tendsto_sqrt_shockJumpFactor_atTop {P : ℝ → ℝ}
    (hP_top : Tendsto P atTop atTop) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    Tendsto (fun ρ ↦ Real.sqrt (shockJumpFactor P ρ₀ ρ)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  set K := max M 0
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 hP_top (P ρ₀ + 2 * ρ₀ * K ^ 2)
  refine ⟨max R (2 * ρ₀), fun ρ hρ ↦ ?_⟩
  have hPρ := hR ρ ((le_max_left _ _).trans hρ)
  have hρ2 : 2 * ρ₀ ≤ ρ := (le_max_right _ _).trans hρ
  have hinv : 1 / (2 * ρ₀) ≤ 1 / ρ₀ - 1 / ρ := by
    have h1 := one_div_le_one_div_of_le (by positivity) hρ2
    have h2 : 1 / ρ₀ - 1 / (2 * ρ₀) = 1 / (2 * ρ₀) := by field_simp; ring
    linarith
  have hjump : K ^ 2 ≤ shockJumpFactor P ρ₀ ρ := by
    rw [shockJumpFactor_def]
    calc K ^ 2 = (2 * ρ₀ * K ^ 2) * (1 / (2 * ρ₀)) := by field_simp
      _ ≤ (P ρ - P ρ₀) * (1 / ρ₀ - 1 / ρ) :=
        mul_le_mul (by linarith) hinv (by positivity) (by nlinarith)
  have hsq : K ≤ Real.sqrt (shockJumpFactor P ρ₀ ρ) := by
    have hle := Real.sqrt_le_sqrt hjump
    rwa [Real.sqrt_sq (le_max_right M 0)] at hle
  exact (le_max_left M 0).trans hsq

/-- High-density limit of the 1-wave curve: $\lim_{\rho \to +\infty} g_1(\rho) = -\infty$. -/
theorem tendsto_backWaveCurve_atTop_atBot {P P' : ℝ → ℝ}
    (hP_top : Tendsto P atTop atTop) {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    Tendsto (backWaveCurve P P' ρₗ uₗ) atTop atBot := by
  refine (tendsto_atBot_add_const_left atTop uₗ
    (tendsto_neg_atTop_atBot.comp (tendsto_sqrt_shockJumpFactor_atTop hP_top hρₗ))).congr' ?_
  filter_upwards [eventually_gt_atTop ρₗ] with ρ hρ
  change uₗ + -Real.sqrt (shockJumpFactor P ρₗ ρ) = backWaveCurve P P' ρₗ uₗ ρ
  rw [backWaveCurve_of_gt P P' hρ, backShockVelocity_def, sub_eq_add_neg]

/-- Low-density limit of the 1-wave curve: $\lim_{\rho \to 0^+} g_1(\rho) = +\infty$. -/
theorem tendsto_backWaveCurve_zero_atTop {P P' : ℝ → ℝ}
    (hR_bot : ∀ ρ₀ > 0, Tendsto (fun ρ ↦ rarefactionIntegral P' ρ ρ₀) (𝓝[>] 0) atTop)
    {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    Tendsto (backWaveCurve P P' ρₗ uₗ) (𝓝[>] 0) atTop := by
  refine (tendsto_atTop_add_const_left (𝓝[>] 0) uₗ (hR_bot ρₗ hρₗ)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hρₗ)] with ρ hρ
  rw [backWaveCurve_of_le P P' hρ.le, rarefactionIntegral_symm P' ρₗ ρ, sub_neg_eq_add]

/-- High-density limit of the 3-wave curve: $\lim_{\rho \to +\infty} g_2(\rho) = +\infty$. -/
theorem tendsto_frontWaveCurve_atTop_atTop {P P' : ℝ → ℝ}
    (hP_top : Tendsto P atTop atTop) {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    Tendsto (frontWaveCurve P P' ρᵣ uᵣ) atTop atTop := by
  refine (tendsto_atTop_add_const_left atTop uᵣ
    (tendsto_sqrt_shockJumpFactor_atTop hP_top hρᵣ)).congr' ?_
  filter_upwards [eventually_gt_atTop ρᵣ] with ρ hρ
  rw [frontWaveCurve_of_gt P P' hρ, frontShockVelocity_def, shockJumpFactor_symm]

/-- Low-density limit of the 3-wave curve: $\lim_{\rho \to 0^+} g_2(\rho) = -\infty$. -/
theorem tendsto_frontWaveCurve_zero_atBot {P P' : ℝ → ℝ}
    (hR_bot : ∀ ρ₀ > 0, Tendsto (fun ρ ↦ rarefactionIntegral P' ρ ρ₀) (𝓝[>] 0) atTop)
    {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    Tendsto (frontWaveCurve P P' ρᵣ uᵣ) (𝓝[>] 0) atBot := by
  refine (tendsto_atBot_add_const_left (𝓝[>] 0) uᵣ
    (tendsto_neg_atTop_atBot.comp (hR_bot ρᵣ hρᵣ))).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hρᵣ)] with ρ hρ
  change uᵣ + -rarefactionIntegral P' ρ ρᵣ = frontWaveCurve P P' ρᵣ uᵣ ρ
  rw [frontWaveCurve_of_le P P' hρ.le, sub_eq_add_neg]

private lemma existsUnique_eq_zero_of_strictAntiOn_Ioi {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_anti : StrictAntiOn g (Ioi 0))
    (hg_zero : Tendsto g (𝓝[>] 0) atTop) (hg_top : Tendsto g atTop atBot) :
    ∃! ρ > 0, g ρ = 0 := by
  obtain ⟨a, ha_gt, ha_pos⟩ := ((hg_zero.eventually_gt_atTop 0).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hab⟩ := ((hg_top.eventually_lt_atBot 0).and (eventually_gt_atTop a)).exists
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc' hab.le
    (hg_cont.mono fun _ hx ↦ ha_pos.trans_le hx.1) ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨ρ, ⟨ha_pos.trans_le hρ_mem.1, hρ_eq⟩, fun _ hρ' ↦
    hg_anti.injOn hρ'.1 (ha_pos.trans_le hρ_mem.1) (hρ'.2.trans hρ_eq.symm)⟩

private lemma tendsto_add_atTop {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) : Tendsto (fun x ↦ f x + g x) l atTop := by
  rw [tendsto_atTop] at hf hg ⊢; intro b
  filter_upwards [hf (b / 2), hg (b / 2)] with x hx hy; linarith

private lemma tendsto_add_atBot {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atBot) (hg : Tendsto g l atBot) : Tendsto (fun x ↦ f x + g x) l atBot := by
  rw [tendsto_atBot] at hf hg ⊢; intro b
  filter_upwards [hf (b / 2), hg (b / 2)] with x hx hy; linarith

section WaveCurveLimits

variable {P P' : ℝ → ℝ}
  (hP_mono : StrictMonoOn P (Ioi 0)) (hP_cont : ContinuousOn P (Ioi 0))
  (hP'_cont : ContinuousOn P' (Ioi 0)) (hP'_pos : ∀ ρ > 0, 0 < P' ρ)
  (hP_top : Tendsto P atTop atTop)
  (hR_bot : ∀ ρ₀ > 0, Tendsto (fun ρ ↦ rarefactionIntegral P' ρ ρ₀) (𝓝[>] 0) atTop)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Existence and uniqueness of the positive density $\rho_k > 0$ where the 1-wave curve from
$(\rho_l, u_l)$ intersects the 3-wave curve from $(\rho_r, u_r)$. -/
theorem existsUnique_waveCurve_inter {ρₗ uₗ ρᵣ uᵣ : ℝ} (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) :
    ∃! ρk > 0, backWaveCurve P P' ρₗ uₗ ρk = frontWaveCurve P P' ρᵣ uᵣ ρk := by
  have hg_anti : StrictAntiOn (fun ρ ↦ backWaveCurve P P' ρₗ uₗ ρ -
      frontWaveCurve P P' ρᵣ uᵣ ρ) (Ioi 0) := fun _ ha _ hb hlt ↦
    sub_lt_sub (strictAntiOn_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ ha hb hlt)
      (strictMonoOn_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ ha hb hlt)
  have hg_zero : Tendsto (fun ρ ↦ backWaveCurve P P' ρₗ uₗ ρ -
      frontWaveCurve P P' ρᵣ uᵣ ρ) (𝓝[>] 0) atTop := by
    have h2 : Tendsto (fun ρ ↦ -frontWaveCurve P P' ρᵣ uᵣ ρ) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_frontWaveCurve_zero_atBot (P := P) hR_bot hρᵣ)
    simpa only [sub_eq_add_neg] using
      tendsto_add_atTop (tendsto_backWaveCurve_zero_atTop (P := P) hR_bot hρₗ (uₗ := uₗ)) h2
  have hg_top : Tendsto (fun ρ ↦ backWaveCurve P P' ρₗ uₗ ρ -
      frontWaveCurve P P' ρᵣ uᵣ ρ) atTop atBot := by
    have h2 : Tendsto (fun ρ ↦ -frontWaveCurve P P' ρᵣ uᵣ ρ) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_frontWaveCurve_atTop_atTop (P' := P') hP_top hρᵣ)
    simpa only [sub_eq_add_neg] using
      tendsto_add_atBot (tendsto_backWaveCurve_atTop_atBot (P' := P') hP_top hρₗ (uₗ := uₗ)) h2
  simpa [sub_eq_zero] using existsUnique_eq_zero_of_strictAntiOn_Ioi
    ((continuousOn_backWaveCurve hP_cont hP'_cont hρₗ).sub
      (continuousOn_frontWaveCurve hP_cont hP'_cont hρᵣ))
    hg_anti hg_zero hg_top

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Every velocity $u \in \mathbb{R}$ is attained by a unique positive density $\rho > 0$ along
the 1-wave curve through $(\rho_l, u_l)$. -/
theorem existsUnique_backWaveCurve_eq {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) (u : ℝ) :
    ∃! ρ > 0, backWaveCurve P P' ρₗ uₗ ρ = u := by
  simpa [add_neg_eq_zero] using existsUnique_eq_zero_of_strictAntiOn_Ioi
    ((continuousOn_backWaveCurve hP_cont hP'_cont hρₗ).add continuousOn_const)
    (fun _ ha _ hb hlt ↦ add_lt_add_left
      (strictAntiOn_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ ha hb hlt) (-u))
    (tendsto_atTop_add_const_right (𝓝[>] 0) (-u)
      (tendsto_backWaveCurve_zero_atTop (P := P) hR_bot hρₗ))
    (tendsto_atBot_add_const_right atTop (-u)
      (tendsto_backWaveCurve_atTop_atBot (P' := P') hP_top hρₗ))

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Every velocity $u \in \mathbb{R}$ is attained by a unique positive density $\rho > 0$ along
the 3-wave curve through $(\rho_r, u_r)$. -/
theorem existsUnique_frontWaveCurve_eq {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) (u : ℝ) :
    ∃! ρ > 0, frontWaveCurve P P' ρᵣ uᵣ ρ = u := by
  simpa [add_neg_eq_zero, eq_comm] using existsUnique_eq_zero_of_strictAntiOn_Ioi
    (continuousOn_const.add (continuousOn_frontWaveCurve hP_cont hP'_cont hρᵣ).neg)
    (fun _ ha _ hb hlt ↦ add_lt_add_right
      (neg_lt_neg (strictMonoOn_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ ha hb hlt)) u)
    (tendsto_atTop_add_const_left (𝓝[>] 0) u
      (tendsto_neg_atBot_atTop.comp (tendsto_frontWaveCurve_zero_atBot (P := P) hR_bot hρᵣ)))
    (tendsto_atBot_add_const_left atTop u
      (tendsto_neg_atTop_atBot.comp (tendsto_frontWaveCurve_atTop_atTop (P' := P') hP_top hρᵣ)))

end WaveCurveLimits


end WaveCurves

end ConservationLaw

end
