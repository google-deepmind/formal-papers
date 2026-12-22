/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kato–Rammaha Second-Order Power-Weight Differential Inequalities

This module develops finite-time blow-up lifespan upper bounds for scalar second-order
singular power-weight ordinary differential inequalities of Kato–Rammaha type
(Kato, *Comm. Pure Appl. Math.* **33** (1980), 501–505; Rammaha, *Nonlinear Anal.* **25**
(1995), 639–654, Lemma 3):

1. **Subcriticality exponent gap and dyadic lifespan constant**: the exponent gap
   `ODE.katoExponentGap p q γ = (p - 1) * q + 2 - γ` and explicit dyadic-window lifespan
   constant `ODE.katoBlowUpConst p q γ K`, with unfolding lemmas, the wave-equation
   specialization `ODE.katoExponentGap_two_two_mul_sub_one`, and strict positivity
   `ODE.katoBlowUpConst_pos`.
2. **Convex doubling and autonomous dyadic energy-multiplier step**: integral-free convex
   doubling from zero `ODE.two_mul_le_of_convex_zero` (`2 * H L ≤ H (2 * L)`) and the
   autonomous dyadic-window multiplier inequality `ODE.kato_dyadic_multiplier_lt` on
   `[L, 4 * L]` for `H''(t) ≥ α * H(t) ^ p` (`p > 1`).
3. **General subcritical Kato–Rammaha lifespan bounds**: strict lifespan upper bound
   `ODE.kato_rammaha_lt_of_ge_four_mul` when `4 * T₀ ≤ T` and unconditional lifespan bound
   `ODE.kato_rammaha_lifespan_le` under `0 < katoExponentGap p q γ`, polynomial seed
   `B * t ^ q ≤ H t`, and `K * t ^ (-γ) * (H t) ^ p ≤ H'' t` on `[T₀, T]`.
4. **Rammaha wave specialization**: specialization to `q = 2`, `γ = 2 * p - 1`, and small-data
   seed `B = Cf * ε` (`ODE.rammaha_wave_lt_of_ge_four_mul`, `ODE.rammaha_wave_lifespan_le`,
   `ODE.exists_rammaha_wave_blowup_thresholds`).
5. **Active subcritical witness and critical-exponent sharpness**: concrete witness
   `H(t) = t ^ 2` on `[0, 1]` at `(p, q, γ) = (2, 2, 3)` (`ODE.exists_kato_rammaha_witness`)
   and global counterexample `H(t) = B * t ^ 2` at the critical triple `(p, q, γ) = (2, 2, 4)`
   where `katoExponentGap 2 2 4 = 0` (`ODE.exists_global_kato_critical_counterexample`).

## Main declarations

* `ODE.katoExponentGap`, `ODE.katoExponentGap_def`, `ODE.katoExponentGap_apply`,
  `ODE.katoExponentGap_two_two_mul_sub_one`
* `ODE.katoBlowUpConst`, `ODE.katoBlowUpConst_def`, `ODE.katoBlowUpConst_apply`,
  `ODE.katoBlowUpConst_pos`
* `ODE.two_mul_le_of_convex_zero`, `ODE.kato_dyadic_multiplier_lt`
* `ODE.kato_rammaha_lt_of_ge_four_mul`, `ODE.kato_rammaha_lifespan_le`
* `ODE.rammaha_wave_lt_of_ge_four_mul`, `ODE.rammaha_wave_lifespan_le`,
  `ODE.exists_rammaha_wave_blowup_thresholds`
* `ODE.exists_kato_rammaha_witness`, `ODE.exists_global_kato_critical_counterexample`

## References

* Takiko Sasaki, Shu Takamatsu, Hiroyuki Takamura, *The lifespan of classical solutions of one
  dimensional wave equations with semilinear terms of the spatial derivative*, arXiv:2306.07070
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Real Set

namespace ODE

/-! ### 0. Private monotonicity helpers on compact intervals -/

private lemma monotoneOn_Icc_of_derivWithin_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ∀ t ∈ Icc a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hf' t (interior_subset ht))

private lemma antitoneOn_Icc_of_derivWithin_nonpos {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ∀ t ∈ Icc a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hf' t (interior_subset ht))

/-! ### 1. Subcriticality exponent gap and dyadic lifespan constant -/

section Constants

/-- The Kato–Rammaha subcriticality exponent gap `(p - 1) * q + 2 - γ` governing finite-time
blow-up of `H''(t) ≥ K * t ^ (-γ) * H(t) ^ p` under a polynomial seed `H(t) ≥ B * t ^ q`. -/
def katoExponentGap (p q γ : ℝ) : ℝ := (p - 1) * q + 2 - γ

/-- Explicit defining formula for `ODE.katoExponentGap`. -/
theorem katoExponentGap_def (p q : ℝ) :
    katoExponentGap p q = fun γ ↦ (p - 1) * q + 2 - γ := rfl

/-- Pointwise evaluation formula for `ODE.katoExponentGap`. -/
@[simp, grind =]
theorem katoExponentGap_apply (p q γ : ℝ) :
    katoExponentGap p q γ = (p - 1) * q + 2 - γ := rfl

/-- On the Rammaha wave scaling `q = 2` and `γ = 2 * p - 1`, the Kato–Rammaha exponent gap
is identically equal to `1`. -/
@[simp high]
theorem katoExponentGap_two_two_mul_sub_one (p : ℝ) :
    katoExponentGap p 2 (2 * p - 1) = 1 := by
  rw [katoExponentGap_apply]
  ring

/-- Explicit lifespan constant
`4 * (((p + 1) * 4 ^ max γ 0 * 2 ^ (-q * (p - 1))) / (K * (p - 1) ^ 2)) ^
  (1 / katoExponentGap p q γ)`
arising from the `[L, 4 * L]` dyadic energy-multiplier blow-up estimate. -/
def katoBlowUpConst (p q γ K : ℝ) : ℝ :=
  4 * (((p + 1) * (4 : ℝ) ^ max γ 0 * (2 : ℝ) ^ (-q * (p - 1))) /
    (K * (p - 1) ^ 2)) ^ (1 / katoExponentGap p q γ)

/-- Explicit defining formula for `ODE.katoBlowUpConst`. -/
theorem katoBlowUpConst_def (p q γ : ℝ) :
    katoBlowUpConst p q γ = fun K ↦
      4 * (((p + 1) * (4 : ℝ) ^ max γ 0 * (2 : ℝ) ^ (-q * (p - 1))) /
        (K * (p - 1) ^ 2)) ^ (1 / katoExponentGap p q γ) := rfl

/-- Pointwise evaluation formula for `ODE.katoBlowUpConst`. -/
@[simp, grind =]
theorem katoBlowUpConst_apply (p q γ K : ℝ) :
    katoBlowUpConst p q γ K =
      4 * (((p + 1) * (4 : ℝ) ^ max γ 0 * (2 : ℝ) ^ (-q * (p - 1))) /
        (K * (p - 1) ^ 2)) ^ (1 / katoExponentGap p q γ) := rfl

/-- Strict positivity of `ODE.katoBlowUpConst` for `1 < p` and `0 < K`. -/
theorem katoBlowUpConst_pos {p q γ K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    0 < katoBlowUpConst p q γ K := by
  rw [katoBlowUpConst_apply]
  have hp1 : 0 < p + 1 := by linarith
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp
  have h4 : 0 < (4 : ℝ) ^ max γ 0 := rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < (2 : ℝ) ^ (-q * (p - 1)) := rpow_pos_of_pos (by norm_num) _
  have hbase : 0 < ((p + 1) * (4 : ℝ) ^ max γ 0 * (2 : ℝ) ^ (-q * (p - 1))) /
      (K * (p - 1) ^ 2) :=
    div_pos (mul_pos (mul_pos hp1 h4) h2) (mul_pos hK (sq_pos_of_pos hpm1))
  exact mul_pos (by norm_num) (rpow_pos_of_pos hbase _)

end Constants

/-! ### 2. Convex doubling and autonomous dyadic energy-multiplier step -/

section DyadicMultiplier

/-- Integral-free convex doubling from zero: if `H` has nondecreasing derivative `H'` on
`[0, T]` with `H 0 = 0`, then `2 * H L ≤ H (2 * L)` whenever `0 ≤ L` and `2 * L ≤ T`. -/
theorem two_mul_le_of_convex_zero {T L : ℝ} {H H' : ℝ → ℝ}
    (hL : 0 ≤ L) (h2L : 2 * L ≤ T)
    (hH_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H (H' t) (Set.Icc 0 T) t)
    (hH'_mono : MonotoneOn H' (Set.Icc 0 T)) (hH0 : H 0 = 0) :
    2 * H L ≤ H (2 * L) := by
  have hL_mem : L ∈ Icc 0 T := ⟨hL, by linarith⟩
  have hsub₁ : Icc 0 L ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
  have hsub₂ : Icc L (2 * L) ⊆ Icc 0 T := fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans h2L⟩
  have hanti : AntitoneOn (fun s ↦ H s - H' L * s) (Icc 0 L) := by
    refine antitoneOn_Icc_of_derivWithin_nonpos (f' := fun s ↦ H' s - H' L)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hd1 := (hH_deriv s (hsub₁ hs)).mono hsub₁
      have hd2 := ((hasDerivWithinAt_id s (Icc 0 L)).const_mul (H' L)).congr_deriv (mul_one _)
      exact hd1.sub hd2
    · exact sub_nonpos.mpr (hH'_mono (hsub₁ hs) hL_mem hs.2)
  have hmono : MonotoneOn (fun s ↦ H s - H' L * (s - L)) (Icc L (2 * L)) := by
    refine monotoneOn_Icc_of_derivWithin_nonneg (f' := fun s ↦ H' s - H' L)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hd1 := (hH_deriv s (hsub₂ hs)).mono hsub₂
      have hd_sub := (hasDerivWithinAt_id s (Icc L (2 * L))).sub_const L
      have hd2 := (hd_sub.const_mul (H' L)).congr_deriv (by ring)
      exact hd1.sub hd2
    · exact sub_nonneg.mpr (hH'_mono hL_mem (hsub₂ hs) hs.1)
  have h1 : H L - H' L * L ≤ H 0 - H' L * 0 :=
    hanti (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) hL
  have h2 : H L - H' L * (L - L) ≤ H (2 * L) - H' L * (2 * L - L) :=
    hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  rw [hH0] at h1
  linarith

/-- Autonomous dyadic-window energy-multiplier blow-up step on `[L, 4 * L]`: if `H` is
positive at `L`, doubles from `L` to `2 * L`, has nonnegative first derivative `H'`, and
satisfies `α * (H t) ^ p ≤ H'' t` (`p > 1`, `α > 0`) on `[L, 4 * L]`, then
`(α / (p + 1)) * (4 * L ^ 2) < (4 / (p - 1) ^ 2) * (H (2 * L)) ^ (-(p - 1))`. -/
theorem kato_dyadic_multiplier_lt {L p α : ℝ} {H H' H'' : ℝ → ℝ}
    (hL : 0 < L) (hp : 1 < p) (hα : 0 < α)
    (hHL : 0 < H L) (h2HL : 2 * H L ≤ H (2 * L))
    (hH'_nonneg : ∀ t ∈ Set.Icc L (4 * L), 0 ≤ H' t)
    (hH_deriv : ∀ t ∈ Set.Icc L (4 * L), HasDerivWithinAt H (H' t) (Set.Icc L (4 * L)) t)
    (hH'_deriv : ∀ t ∈ Set.Icc L (4 * L), HasDerivWithinAt H' (H'' t) (Set.Icc L (4 * L)) t)
    (hH''_ge : ∀ t ∈ Set.Icc L (4 * L), α * (H t) ^ p ≤ H'' t) :
    (α / (p + 1)) * (4 * L ^ 2) < (4 / (p - 1) ^ 2) * (H (2 * L)) ^ (-(p - 1)) := by
  have hp1_pos : 0 < p + 1 := by linarith
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hαp1_pos : 0 < α / (p + 1) := div_pos hα hp1_pos
  have hH_mono : MonotoneOn H (Icc L (4 * L)) :=
    monotoneOn_Icc_of_derivWithin_nonneg hH_deriv hH'_nonneg
  have hH_pos : ∀ t ∈ Icc L (4 * L), 0 < H t := fun t ht ↦
    hHL.trans_le (hH_mono ⟨le_rfl, by linarith⟩ ht ht.1)
  -- Step 1: Energy functional Φ(t) = (1 / 2) * (H' t)^2 - (α / (p + 1)) * (H t)^(p + 1)
  let Φ : ℝ → ℝ := fun s ↦ (1 / 2) * (H' s) ^ 2 - (α / (p + 1)) * (H s) ^ (p + 1)
  have hΦ_mono : MonotoneOn Φ (Icc L (4 * L)) := by
    refine monotoneOn_Icc_of_derivWithin_nonneg
      (f' := fun t ↦ H' t * H'' t - α * (H t) ^ p * H' t) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hd1 : HasDerivWithinAt (fun s ↦ (1 / 2) * (H' s) ^ 2)
          (H' t * H'' t) (Icc L (4 * L)) t := by
        refine ((HasDerivWithinAt.pow (hH'_deriv t ht) 2).const_mul (1 / 2)).congr_deriv ?_
        push_cast
        ring
      have hd2 : HasDerivWithinAt (fun s ↦ (α / (p + 1)) * (H s) ^ (p + 1))
          (α * (H t) ^ p * H' t) (Icc L (4 * L)) t := by
        refine (((hH_deriv t ht).rpow_const
          (Or.inl (hH_pos t ht).ne')).const_mul (α / (p + 1))).congr_deriv ?_
        have hexp : p + 1 - 1 = p := by ring
        rw [hexp]
        have hp1_ne : p + 1 ≠ 0 := hp1_pos.ne'
        field_simp
      exact hd1.sub hd2
    · have hmul : 0 ≤ H' t * (H'' t - α * (H t) ^ p) :=
        mul_nonneg (hH'_nonneg t ht) (sub_nonneg.mpr (hH''_ge t ht))
      linarith
  -- Step 2: Doubling absorption on [2 * L, 4 * L] yields first-order lower bound on H'
  have hsub24 : Icc (2 * L) (4 * L) ⊆ Icc L (4 * L) :=
    fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hH'_lower : ∀ t ∈ Icc (2 * L) (4 * L),
      Real.sqrt (α / (p + 1)) * (H t) ^ ((p + 1) / 2) ≤ H' t := by
    intro t ht
    have htL : t ∈ Icc L (4 * L) := hsub24 ht
    have h2L_mem : 2 * L ∈ Icc L (4 * L) := ⟨by linarith, by linarith⟩
    have hL_mem : L ∈ Icc L (4 * L) := ⟨le_rfl, by linarith⟩
    have hHt_pos : 0 < H t := hH_pos t htL
    have hHL_le_half : H L ≤ (1 / 2) * H t := by
      have h2L_le_t : H (2 * L) ≤ H t := hH_mono h2L_mem htL ht.1
      linarith
    have hhalf_pow : ((1 / 2 : ℝ) * H t) ^ (p + 1) ≤ (1 / 2) * (H t) ^ (p + 1) := by
      rw [mul_rpow (by norm_num) hHt_pos.le]
      have hhalf_le : (1 / 2 : ℝ) ^ (p + 1) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      rw [rpow_one] at hhalf_le
      exact mul_le_mul_of_nonneg_right hhalf_le (rpow_nonneg hHt_pos.le _)
    have hHL_pow : (H L) ^ (p + 1) ≤ (1 / 2) * (H t) ^ (p + 1) :=
      (rpow_le_rpow hHL.le hHL_le_half hp1_pos.le).trans hhalf_pow
    have hdiff : (1 / 2) * (H t) ^ (p + 1) ≤ (H t) ^ (p + 1) - (H L) ^ (p + 1) := by linarith
    have hΦ_ineq : Φ L ≤ Φ t := hΦ_mono hL_mem htL htL.1
    have hsq_nonneg : 0 ≤ (1 / 2) * (H' L) ^ 2 := by positivity
    have hH'sq : (α / (p + 1)) * (H t) ^ (p + 1) ≤ (H' t) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdiff hαp1_pos.le
      dsimp only [Φ] at hΦ_ineq
      linarith
    have hsqrt_le := Real.sqrt_le_sqrt hH'sq
    rw [Real.sqrt_sq (hH'_nonneg t htL), Real.sqrt_mul hαp1_pos.le] at hsqrt_le
    have hsqrt_rpow : Real.sqrt ((H t) ^ (p + 1)) = (H t) ^ ((p + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← rpow_mul hHt_pos.le]
      ring_nf
    rwa [hsqrt_rpow] at hsqrt_le
  -- Step 3: Fractional-power comparison functional Ψ on [2 * L, 4 * L]
  let cα : ℝ := Real.sqrt (α / (p + 1))
  let Ψ : ℝ → ℝ := fun s ↦ -(2 / (p - 1)) * (H s) ^ (-(p - 1) / 2) - cα * s
  have hΨ_mono : MonotoneOn Ψ (Icc (2 * L) (4 * L)) := by
    refine monotoneOn_Icc_of_derivWithin_nonneg
      (f' := fun t ↦ H' t * (H t) ^ (-(p + 1) / 2) - cα) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have htL : t ∈ Icc L (4 * L) := hsub24 ht
      have hd1 : HasDerivWithinAt (fun s ↦ -(2 / (p - 1)) * (H s) ^ (-(p - 1) / 2))
          (H' t * (H t) ^ (-(p + 1) / 2)) (Icc (2 * L) (4 * L)) t := by
        refine ((((hH_deriv t htL).mono hsub24).rpow_const
          (Or.inl (hH_pos t htL).ne')).const_mul (-(2 / (p - 1)))).congr_deriv ?_
        have hexp : -(p - 1) / 2 - 1 = -(p + 1) / 2 := by ring
        rw [hexp]
        have hpm1_ne : p - 1 ≠ 0 := hpm1_pos.ne'
        field_simp
      have hd2 : HasDerivWithinAt (fun s ↦ cα * s) cα (Icc (2 * L) (4 * L)) t :=
        ((hasDerivWithinAt_id t (Icc (2 * L) (4 * L))).const_mul cα).congr_deriv (mul_one _)
      exact hd1.sub hd2
    · have htL : t ∈ Icc L (4 * L) := hsub24 ht
      have hHt_pos : 0 < H t := hH_pos t htL
      have hmul := mul_le_mul_of_nonneg_right (hH'_lower t ht)
        (rpow_nonneg hHt_pos.le (-(p + 1) / 2))
      have hcancel : (H t) ^ ((p + 1) / 2) * (H t) ^ (-(p + 1) / 2) = 1 := by
        rw [← rpow_add hHt_pos]
        have hz : (p + 1) / 2 + -(p + 1) / 2 = 0 := by ring
        rw [hz, rpow_zero]
      rw [mul_assoc, hcancel, mul_one] at hmul
      exact sub_nonneg.mpr hmul
  have hΨ_ineq : Ψ (2 * L) ≤ Ψ (4 * L) :=
    hΨ_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hH4L_pos : 0 < (2 / (p - 1)) * (H (4 * L)) ^ (-(p - 1) / 2) :=
    mul_pos (div_pos (by norm_num) hpm1_pos)
      (rpow_pos_of_pos (hH_pos (4 * L) ⟨by linarith, le_rfl⟩) _)
  have hlt_unsquared : cα * (2 * L) < (2 / (p - 1)) * (H (2 * L)) ^ (-(p - 1) / 2) := by
    dsimp only [Ψ] at hΨ_ineq
    linarith
  have hcα_pos : 0 < cα * (2 * L) :=
    mul_pos (Real.sqrt_pos.mpr hαp1_pos) (by linarith)
  have hsq_lt : (cα * (2 * L)) ^ 2 < ((2 / (p - 1)) * (H (2 * L)) ^ (-(p - 1) / 2)) ^ 2 :=
    pow_lt_pow_left₀ hlt_unsquared hcα_pos.le (by norm_num)
  have hlhs : (cα * (2 * L)) ^ 2 = (α / (p + 1)) * (4 * L ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hαp1_pos.le]
    ring
  have hH2L_pos : 0 < H (2 * L) := hH_pos (2 * L) ⟨by linarith, by linarith⟩
  have hrhs : ((2 / (p - 1)) * (H (2 * L)) ^ (-(p - 1) / 2)) ^ 2 =
      (4 / (p - 1) ^ 2) * (H (2 * L)) ^ (-(p - 1)) := by
    rw [mul_pow, div_pow, ← rpow_natCast ((H (2 * L)) ^ (-(p - 1) / 2)) 2, ← rpow_mul hH2L_pos.le]
    push_cast
    have hexp : -(p - 1) / 2 * 2 = -(p - 1) := by ring
    rw [hexp]
    norm_num
  rwa [hlhs, hrhs] at hsq_lt

end DyadicMultiplier

/-! ### 3. General Kato–Rammaha subcritical lifespan upper bounds -/

section KatoRammahaLifespan

private lemma rpow_neg_gamma_lower_on_dyadic {L t : ℝ} (γ : ℝ) (hL : 0 < L)
    (ht : t ∈ Icc L (4 * L)) :
    (4 : ℝ) ^ (-max γ 0) * L ^ (-γ) ≤ t ^ (-γ) := by
  have ht_pos : 0 < t := hL.trans_le ht.1
  rcases le_or_gt 0 γ with hγ | hγ
  · rw [max_eq_left hγ, ← mul_rpow (by norm_num) hL.le]
    exact rpow_le_rpow_of_nonpos ht_pos ht.2 (neg_nonpos.mpr hγ)
  · rw [max_eq_right hγ.le, neg_zero, rpow_zero, one_mul]
    exact rpow_le_rpow hL.le ht.1 (neg_nonneg.mpr hγ.le)

/-- Strict Kato–Rammaha lifespan upper bound in the dyadic regime `4 * T₀ ≤ T`: if `p > 1`,
`0 < katoExponentGap p q γ`, and a convex nonnegative profile `H` starting at `H 0 = 0` with
`0 ≤ H' 0` satisfies `B * t ^ q ≤ H t` and `K * t ^ (-γ) * (H t) ^ p ≤ H'' t` on `[T₀, T]`,
then `T < katoBlowUpConst p q γ K * B ^ (-(p - 1) / katoExponentGap p q γ)`. -/
theorem kato_rammaha_lt_of_ge_four_mul {p q γ K B T₀ T : ℝ} {H H' H'' : ℝ → ℝ}
    (hp : 1 < p) (hK : 0 < K) (hB : 0 < B) (hT₀ : 0 < T₀)
    (hgap : 0 < katoExponentGap p q γ)
    (hH0 : H 0 = 0) (hH'0 : 0 ≤ H' 0)
    (hH_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H (H' t) (Set.Icc 0 T) t)
    (hH'_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H' (H'' t) (Set.Icc 0 T) t)
    (hH''_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ H'' t)
    (hH_seed : ∀ t ∈ Set.Icc T₀ T, B * t ^ q ≤ H t)
    (hH''_ode : ∀ t ∈ Set.Icc T₀ T, K * t ^ (-γ) * (H t) ^ p ≤ H'' t)
    (h4T₀ : 4 * T₀ ≤ T) :
    T < katoBlowUpConst p q γ K * B ^ (-(p - 1) / katoExponentGap p q γ) := by
  let L : ℝ := T / 4
  have hL : 0 < L := by dsimp [L]; linarith
  have hT_eq : 4 * L = T := by dsimp [L]; ring
  have hT₀_le_L : T₀ ≤ L := by dsimp [L]; linarith
  have hsub_dyadic_T₀ : Icc L (4 * L) ⊆ Icc T₀ T :=
    fun t ht ↦ ⟨hT₀_le_L.trans ht.1, ht.2.trans_eq hT_eq⟩
  have hsub_dyadic_0 : Icc L (4 * L) ⊆ Icc 0 T :=
    fun t ht ↦ ⟨hL.le.trans ht.1, ht.2.trans_eq hT_eq⟩
  have hH'_mono : MonotoneOn H' (Icc 0 T) :=
    monotoneOn_Icc_of_derivWithin_nonneg hH'_deriv hH''_nonneg
  have hH'_nonneg : ∀ t ∈ Icc L (4 * L), 0 ≤ H' t := fun t ht ↦
    hH'0.trans (hH'_mono ⟨le_rfl, by linarith⟩ (hsub_dyadic_0 ht) (hsub_dyadic_0 ht).1)
  have h2HL : 2 * H L ≤ H (2 * L) :=
    two_mul_le_of_convex_zero hL.le (by linarith) hH_deriv hH'_mono hH0
  have hHL_seed : B * L ^ q ≤ H L := hH_seed L ⟨hT₀_le_L, by linarith⟩
  have hHL_pos : 0 < H L := (mul_pos hB (rpow_pos_of_pos hL q)).trans_le hHL_seed
  let α : ℝ := K * (4 : ℝ) ^ (-max γ 0) * L ^ (-γ)
  have h4neg_pos : 0 < (4 : ℝ) ^ (-max γ 0) := rpow_pos_of_pos (by norm_num) _
  have hα_pos : 0 < α := mul_pos (mul_pos hK h4neg_pos) (rpow_pos_of_pos hL _)
  have hα_ode : ∀ t ∈ Icc L (4 * L), α * (H t) ^ p ≤ H'' t := by
    intro t ht
    have ht_T₀ : t ∈ Icc T₀ T := hsub_dyadic_T₀ ht
    have ht_pos : 0 < t := hL.trans_le ht.1
    have hHt_nonneg : 0 ≤ H t :=
      (mul_nonneg hB.le (rpow_nonneg ht_pos.le q)).trans (hH_seed t ht_T₀)
    have hw := rpow_neg_gamma_lower_on_dyadic γ hL ht
    have hmul : K * ((4 : ℝ) ^ (-max γ 0) * L ^ (-γ)) * (H t) ^ p ≤
        K * t ^ (-γ) * (H t) ^ p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hK.le)
        (rpow_nonneg hHt_nonneg p)
    have hα_eq : α * (H t) ^ p = K * ((4 : ℝ) ^ (-max γ 0) * L ^ (-γ)) * (H t) ^ p := by
      dsimp [α]
      ring
    exact (hα_eq ▸ hmul).trans (hH''_ode t ht_T₀)
  have hmult := kato_dyadic_multiplier_lt hL hp hα_pos hHL_pos h2HL hH'_nonneg
    (fun t ht ↦ (hH_deriv t (hsub_dyadic_0 ht)).mono hsub_dyadic_0)
    (fun t ht ↦ (hH'_deriv t (hsub_dyadic_0 ht)).mono hsub_dyadic_0)
    hα_ode
  -- Upper-bound (H (2 * L))^(-(p - 1)) via the polynomial seed at 2 * L
  have h2L_pos : 0 < 2 * L := by linarith
  have hseed_2L : B * (2 * L) ^ q ≤ H (2 * L) :=
    hH_seed (2 * L) ⟨by linarith, by linarith⟩
  have hseed_2L_pos : 0 < B * (2 * L) ^ q := mul_pos hB (rpow_pos_of_pos h2L_pos q)
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_pos : 0 < p + 1 := by linarith
  have hrhs_le : (H (2 * L)) ^ (-(p - 1)) ≤
      B ^ (-(p - 1)) * (2 : ℝ) ^ (-q * (p - 1)) * L ^ (-q * (p - 1)) := by
    have h1 : (H (2 * L)) ^ (-(p - 1)) ≤ (B * (2 * L) ^ q) ^ (-(p - 1)) :=
      rpow_le_rpow_of_nonpos hseed_2L_pos hseed_2L (neg_nonpos.mpr hpm1_pos.le)
    have h2 : (B * (2 * L) ^ q) ^ (-(p - 1)) =
        B ^ (-(p - 1)) * (2 : ℝ) ^ (-q * (p - 1)) * L ^ (-q * (p - 1)) := by
      rw [mul_rpow hB.le (rpow_nonneg h2L_pos.le q), ← rpow_mul h2L_pos.le]
      have hexp : q * -(p - 1) = -q * (p - 1) := by ring
      rw [hexp, mul_rpow (by norm_num) hL.le]
      ring
    exact h1.trans_eq h2
  have hstep : (α / (p + 1)) * (4 * L ^ 2) <
      (4 / (p - 1) ^ 2) * (B ^ (-(p - 1)) * (2 : ℝ) ^ (-q * (p - 1)) * L ^ (-q * (p - 1))) :=
    hmult.trans_le (mul_le_mul_of_nonneg_left hrhs_le (div_nonneg (by norm_num) (sq_nonneg _)))
  -- Combine powers of L into L ^ (katoExponentGap p q γ)
  have hlhs_L : (α / (p + 1)) * (4 * L ^ 2) =
      (4 * K * (4 : ℝ) ^ (-max γ 0) / (p + 1)) * L ^ (2 - γ) := by
    have hL2 : L ^ 2 = L ^ (2 : ℝ) := (rpow_two L).symm
    have hL_comb : L ^ (-γ) * L ^ 2 = L ^ (2 - γ) := by
      rw [hL2, ← rpow_add hL]
      ring_nf
    calc (α / (p + 1)) * (4 * L ^ 2)
        = (4 * K * (4 : ℝ) ^ (-max γ 0) / (p + 1)) * (L ^ (-γ) * L ^ 2) := by
          dsimp [α]; ring
      _ = (4 * K * (4 : ℝ) ^ (-max γ 0) / (p + 1)) * L ^ (2 - γ) := by rw [hL_comb]
  rw [hlhs_L] at hstep
  have hmul_Lq := mul_lt_mul_of_pos_right hstep (rpow_pos_of_pos hL ((p - 1) * q))
  have hlhs_gap : L ^ (2 - γ) * L ^ ((p - 1) * q) = L ^ katoExponentGap p q γ := by
    rw [← rpow_add hL, katoExponentGap_apply]
    ring_nf
  have hrhs_cancel : L ^ (-q * (p - 1)) * L ^ ((p - 1) * q) = 1 := by
    rw [← rpow_add hL]
    have hz : -q * (p - 1) + (p - 1) * q = 0 := by ring
    rw [hz, rpow_zero]
  rw [mul_assoc, hlhs_gap, mul_assoc, mul_assoc, mul_assoc, hrhs_cancel, mul_one] at hmul_Lq
  have h4inv : (4 : ℝ) ^ (-max γ 0) * (4 : ℝ) ^ max γ 0 = 1 := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel, rpow_zero]
  let M : ℝ := ((p + 1) * (4 : ℝ) ^ max γ 0 * (2 : ℝ) ^ (-q * (p - 1))) / (K * (p - 1) ^ 2)
  have hLgap_lt : L ^ katoExponentGap p q γ < M * B ^ (-(p - 1)) := by
    have hcoeff_pos : 0 < 4 * (K * (4 : ℝ) ^ (-max γ 0)) / (p + 1) :=
      div_pos (mul_pos (by norm_num) (mul_pos hK h4neg_pos)) hp1_pos
    rw [← lt_div_iff₀' hcoeff_pos] at hmul_Lq
    refine hmul_Lq.trans_eq ?_
    dsimp [M]
    have hK_ne : K ≠ 0 := hK.ne'
    have hp1_ne : p + 1 ≠ 0 := hp1_pos.ne'
    have hpm1_ne : p - 1 ≠ 0 := hpm1_pos.ne'
    have h4neg_ne : (4 : ℝ) ^ (-max γ 0) ≠ 0 := h4neg_pos.ne'
    field_simp
    exact h4inv.symm
  -- Raise both positive sides to 1 / katoExponentGap p q γ and multiply by 4
  have hM_pos : 0 < M := by
    dsimp [M]
    exact div_pos
      (mul_pos (mul_pos hp1_pos (rpow_pos_of_pos (by norm_num) _))
        (rpow_pos_of_pos (by norm_num) _))
      (mul_pos hK (sq_pos_of_pos hpm1_pos))
  have hinv_gap_pos : 0 < 1 / katoExponentGap p q γ := div_pos one_pos hgap
  have hL_lt := rpow_lt_rpow (rpow_nonneg hL.le _) hLgap_lt hinv_gap_pos
  have hlhs_rpow : (L ^ katoExponentGap p q γ) ^ (1 / katoExponentGap p q γ) = L := by
    rw [← rpow_mul hL.le, mul_one_div_cancel hgap.ne', rpow_one]
  have hrhs_rpow : (M * B ^ (-(p - 1))) ^ (1 / katoExponentGap p q γ) =
      M ^ (1 / katoExponentGap p q γ) * B ^ (-(p - 1) / katoExponentGap p q γ) := by
    rw [mul_rpow hM_pos.le (rpow_nonneg hB.le _), ← rpow_mul hB.le]
    have hexp : -(p - 1) * (1 / katoExponentGap p q γ) = -(p - 1) / katoExponentGap p q γ :=
      mul_one_div _ _
    rw [hexp]
  rw [hlhs_rpow, hrhs_rpow] at hL_lt
  have h4L_lt := mul_lt_mul_of_pos_left hL_lt (by norm_num : (0 : ℝ) < 4)
  rw [hT_eq, ← mul_assoc, ← katoBlowUpConst_apply] at h4L_lt
  exact h4L_lt

/-- Unconditional Kato–Rammaha subcritical lifespan upper bound: under `1 < p`, `0 < K`,
`0 < B`, `0 < T₀`, and `0 < katoExponentGap p q γ`, any convex profile `H` on `[0, T]` with
`H 0 = 0`, `0 ≤ H' 0`, `B * t ^ q ≤ H t`, and `K * t ^ (-γ) * (H t) ^ p ≤ H'' t` on `[T₀, T]`
satisfies `T ≤ max (4 * T₀) (katoBlowUpConst p q γ K * B ^ (-(p - 1) / katoExponentGap p q γ))`. -/
theorem kato_rammaha_lifespan_le {p q γ K B T₀ T : ℝ} {H H' H'' : ℝ → ℝ}
    (hp : 1 < p) (hK : 0 < K) (hB : 0 < B) (hT₀ : 0 < T₀)
    (hgap : 0 < katoExponentGap p q γ)
    (hH0 : H 0 = 0) (hH'0 : 0 ≤ H' 0)
    (hH_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H (H' t) (Set.Icc 0 T) t)
    (hH'_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H' (H'' t) (Set.Icc 0 T) t)
    (hH''_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ H'' t)
    (hH_seed : ∀ t ∈ Set.Icc T₀ T, B * t ^ q ≤ H t)
    (hH''_ode : ∀ t ∈ Set.Icc T₀ T, K * t ^ (-γ) * (H t) ^ p ≤ H'' t) :
    T ≤ max (4 * T₀) (katoBlowUpConst p q γ K * B ^ (-(p - 1) / katoExponentGap p q γ)) := by
  rcases le_or_gt T (4 * T₀) with hle | hgt
  · exact le_max_of_le_left hle
  · exact le_max_of_le_right
      (kato_rammaha_lt_of_ge_four_mul hp hK hB hT₀ hgap hH0 hH'0 hH_deriv hH'_deriv
        hH''_nonneg hH_seed hH''_ode hgt.le).le

end KatoRammahaLifespan

/-! ### 4. Rammaha wave specialization (`q = 2`, `γ = 2 * p - 1`, `B = Cf * ε`) -/

section RammahaWave

/-- Strict lifespan upper bound for the Rammaha wave specialization (`q = 2`,
`γ = 2 * p - 1`, `B = Cf * ε`) in the dyadic regime `4 * T₀ ≤ T`:
`T < katoBlowUpConst p 2 (2 * p - 1) K * Cf ^ (-(p - 1)) * ε ^ (-(p - 1))`. -/
theorem rammaha_wave_lt_of_ge_four_mul {p K Cf ε T₀ T : ℝ} {H H' H'' : ℝ → ℝ}
    (hp : 1 < p) (hK : 0 < K) (hCf : 0 < Cf) (hε : 0 < ε) (hT₀ : 0 < T₀)
    (hH0 : H 0 = 0) (hH'0 : 0 ≤ H' 0)
    (hH_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H (H' t) (Set.Icc 0 T) t)
    (hH'_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H' (H'' t) (Set.Icc 0 T) t)
    (hH''_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ H'' t)
    (hH_seed : ∀ t ∈ Set.Icc T₀ T, Cf * ε * t ^ 2 ≤ H t)
    (hH''_ode : ∀ t ∈ Set.Icc T₀ T, K * t ^ (1 - 2 * p) * (H t) ^ p ≤ H'' t)
    (h4T₀ : 4 * T₀ ≤ T) :
    T < katoBlowUpConst p 2 (2 * p - 1) K * Cf ^ (-(p - 1)) * ε ^ (-(p - 1)) := by
  have hgap : 0 < katoExponentGap p 2 (2 * p - 1) := by
    rw [katoExponentGap_two_two_mul_sub_one]
    exact one_pos
  have hseed' : ∀ t ∈ Icc T₀ T, (Cf * ε) * t ^ (2 : ℝ) ≤ H t := by
    intro t ht
    rw [rpow_two]
    exact hH_seed t ht
  have hode' : ∀ t ∈ Icc T₀ T, K * t ^ (-(2 * p - 1)) * (H t) ^ p ≤ H'' t := by
    intro t ht
    have hexp : -(2 * p - 1) = 1 - 2 * p := by ring
    rw [hexp]
    exact hH''_ode t ht
  have hlt := kato_rammaha_lt_of_ge_four_mul hp hK (mul_pos hCf hε) hT₀ hgap
    hH0 hH'0 hH_deriv hH'_deriv hH''_nonneg hseed' hode' h4T₀
  rw [katoExponentGap_two_two_mul_sub_one, div_one, mul_rpow hCf.le hε.le, ← mul_assoc] at hlt
  exact hlt

/-- Unconditional lifespan upper bound for the Rammaha wave specialization (`q = 2`,
`γ = 2 * p - 1`, `B = Cf * ε`). -/
theorem rammaha_wave_lifespan_le {p K Cf ε T₀ T : ℝ} {H H' H'' : ℝ → ℝ}
    (hp : 1 < p) (hK : 0 < K) (hCf : 0 < Cf) (hε : 0 < ε) (hT₀ : 0 < T₀)
    (hH0 : H 0 = 0) (hH'0 : 0 ≤ H' 0)
    (hH_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H (H' t) (Set.Icc 0 T) t)
    (hH'_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H' (H'' t) (Set.Icc 0 T) t)
    (hH''_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ H'' t)
    (hH_seed : ∀ t ∈ Set.Icc T₀ T, Cf * ε * t ^ 2 ≤ H t)
    (hH''_ode : ∀ t ∈ Set.Icc T₀ T, K * t ^ (1 - 2 * p) * (H t) ^ p ≤ H'' t) :
    T ≤ max (4 * T₀) (katoBlowUpConst p 2 (2 * p - 1) K * Cf ^ (-(p - 1)) * ε ^ (-(p - 1))) := by
  rcases le_or_gt T (4 * T₀) with hle | hgt
  · exact le_max_of_le_left hle
  · exact le_max_of_le_right
      (rammaha_wave_lt_of_ge_four_mul hp hK hCf hε hT₀ hH0 hH'0 hH_deriv hH'_deriv
        hH''_nonneg hH_seed hH''_ode hgt.le).le

/-- Small-data finite-time blow-up thresholds for the Rammaha wave differential inequality:
for `1 < p`, `0 < K`, `0 < Cf`, and `0 < T₀`, there exist thresholds `ε₂ > 0` and `C₂ > 0`
such that for every `0 < ε ≤ ε₂` and `T > C₂ * ε ^ (-(p - 1))`, no profile `(H, H', H'')`
can satisfy the Rammaha wave inequalities on `[0, T]`. -/
theorem exists_rammaha_wave_blowup_thresholds {p K Cf T₀ : ℝ}
    (hp : 1 < p) (hK : 0 < K) (hCf : 0 < Cf) (hT₀ : 0 < T₀) :
    ∃ ε₂ > 0, ∃ C₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₂ → ∀ T : ℝ, C₂ * ε ^ (-(p - 1)) < T →
      ¬ ∃ H H' H'' : ℝ → ℝ,
        H 0 = 0 ∧ 0 ≤ H' 0 ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H (H' t) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H' (H'' t) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ H'' t) ∧
        (∀ t ∈ Set.Icc T₀ T, Cf * ε * t ^ 2 ≤ H t) ∧
        (∀ t ∈ Set.Icc T₀ T, K * t ^ (1 - 2 * p) * (H t) ^ p ≤ H'' t) := by
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp
  let C₂ : ℝ := katoBlowUpConst p 2 (2 * p - 1) K * Cf ^ (-(p - 1))
  have hC₂_pos : 0 < C₂ :=
    mul_pos (katoBlowUpConst_pos hp hK) (rpow_pos_of_pos hCf _)
  let ε₂ : ℝ := (C₂ / (4 * T₀)) ^ (1 / (p - 1))
  have hdiv_pos : 0 < C₂ / (4 * T₀) := div_pos hC₂_pos (by linarith)
  have hε₂_pos : 0 < ε₂ := rpow_pos_of_pos hdiv_pos _
  refine ⟨ε₂, hε₂_pos, C₂, hC₂_pos, fun ε hε hε_le T hT_gt ⟨H, H', H'', h0, h'0, hd, hd',
    hnn, hseed, hode⟩ ↦ ?_⟩
  have hε₂_pow : C₂ * ε₂ ^ (-(p - 1)) = 4 * T₀ := by
    dsimp [ε₂]
    rw [← rpow_mul hdiv_pos.le]
    have hexp : 1 / (p - 1) * -(p - 1) = -1 := by
      have hne : p - 1 ≠ 0 := hpm1_pos.ne'
      field_simp
    rw [hexp, rpow_neg_one, inv_div]
    have hC₂_ne : C₂ ≠ 0 := hC₂_pos.ne'
    field_simp
  have h4T₀_le : 4 * T₀ ≤ T := by
    have hpow_le : ε₂ ^ (-(p - 1)) ≤ ε ^ (-(p - 1)) :=
      rpow_le_rpow_of_nonpos hε hε_le (neg_nonpos.mpr hpm1_pos.le)
    have hmul_le : C₂ * ε₂ ^ (-(p - 1)) ≤ C₂ * ε ^ (-(p - 1)) :=
      mul_le_mul_of_nonneg_left hpow_le hC₂_pos.le
    linarith
  have hT_lt := rammaha_wave_lt_of_ge_four_mul hp hK hCf hε hT₀ h0 h'0 hd hd' hnn hseed hode
    h4T₀_le
  exact not_lt_of_ge hT_lt.le hT_gt

end RammahaWave

/-! ### 5. Non-vacuity witness and critical-exponent sharpness counterexample -/

section Witnesses

/-- Concrete non-vacuity witness in the active dyadic regime `T = 4 * T₀ = 1`:
at `p = 2, q = 2, γ = 3, T₀ = 1 / 4, B = 1, K = 1`, the quadratic profile `H(t) = t ^ 2`,
`H'(t) = 2 * t`, `H''(t) = 2` satisfies all hypotheses of `ODE.kato_rammaha_lt_of_ge_four_mul`
on `[0, 1]`, with `0 < katoExponentGap 2 2 3` and strict lifespan bound
`1 < katoBlowUpConst 2 2 3 1`. -/
theorem exists_kato_rammaha_witness :
    0 < katoExponentGap 2 2 3 ∧
    ∃ H H' H'' : ℝ → ℝ,
      H 0 = 0 ∧ 0 ≤ H' 0 ∧
      (∀ t ∈ Set.Icc 0 1, HasDerivWithinAt H (H' t) (Set.Icc 0 1) t) ∧
      (∀ t ∈ Set.Icc 0 1, HasDerivWithinAt H' (H'' t) (Set.Icc 0 1) t) ∧
      (∀ t ∈ Set.Icc 0 1, 0 ≤ H'' t) ∧
      (∀ t ∈ Set.Icc (1 / 4) 1, 1 * t ^ (2 : ℝ) ≤ H t) ∧
      (∀ t ∈ Set.Icc (1 / 4) 1, 1 * t ^ (-(3 : ℝ)) * (H t) ^ (2 : ℝ) ≤ H'' t) ∧
      (1 : ℝ) < katoBlowUpConst 2 2 3 1 := by
  have hgap : 0 < katoExponentGap 2 2 3 := by
    rw [katoExponentGap_apply]
    norm_num
  refine ⟨hgap, fun t ↦ t ^ 2, fun t ↦ 2 * t, fun _ ↦ 2, by norm_num, by norm_num, ?_, ?_,
    fun _ _ ↦ by norm_num, ?_, ?_, ?_⟩
  · intro t _
    exact ((HasDerivWithinAt.pow (hasDerivWithinAt_id t (Icc 0 1)) 2).congr_deriv
      (by dsimp; ring))
  · intro t _
    exact (((hasDerivWithinAt_id t (Icc 0 1)).const_mul 2).congr_deriv (mul_one 2))
  · intro t _
    rw [one_mul, rpow_two]
  · intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hpow : t ^ (-(3 : ℝ)) * (t ^ 2) ^ (2 : ℝ) = t := by
      rw [rpow_two (t ^ 2), ← pow_mul, ← rpow_natCast t 4, ← rpow_add ht_pos]
      norm_num
    rw [one_mul, hpow]
    linarith [ht.2]
  · rw [katoBlowUpConst_apply, katoExponentGap_apply]
    norm_num

/-- Critical-exponent sharpness counterexample at `(p, q, γ) = (2, 2, 4)` where
`katoExponentGap 2 2 4 = 0`: for every `K > 0`, `0 < B ≤ 2 / K`, and `T₀ > 0`, the single
global profile `H(t) = B * t ^ 2`, `H'(t) = 2 * B * t`, `H''(t) = 2 * B` satisfies all convex,
polynomial-seed, and differential-inequality hypotheses on `[0, T]` for every `T : ℝ`
(in particular for arbitrarily large `T > 0`), refuting finite-time blow-up when
`0 < katoExponentGap p q γ` is omitted. -/
theorem exists_global_kato_critical_counterexample {K B T₀ : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hBK : B ≤ 2 / K) (hT₀ : 0 < T₀) :
    katoExponentGap 2 2 4 = 0 ∧
    ∃ H H' H'' : ℝ → ℝ,
      H 0 = 0 ∧ 0 ≤ H' 0 ∧
      ∀ T : ℝ,
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H (H' t) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt H' (H'' t) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ H'' t) ∧
        (∀ t ∈ Set.Icc T₀ T, B * t ^ (2 : ℝ) ≤ H t) ∧
        (∀ t ∈ Set.Icc T₀ T, K * t ^ (-(4 : ℝ)) * (H t) ^ (2 : ℝ) ≤ H'' t) := by
  have hgap : katoExponentGap 2 2 4 = 0 := by
    rw [katoExponentGap_apply]
    norm_num
  have hKB : K * B ≤ 2 := by
    have h := (le_div_iff₀ hK).mp hBK
    linarith
  refine ⟨hgap, fun t ↦ B * t ^ 2, fun t ↦ 2 * B * t, fun _ ↦ 2 * B, by ring, by linarith,
    fun T ↦ ⟨?_, ?_, fun _ _ ↦ by linarith, ?_, ?_⟩⟩
  · intro t _
    exact (((HasDerivWithinAt.pow (hasDerivWithinAt_id t (Icc 0 T)) 2).const_mul B).congr_deriv
      (by dsimp; ring))
  · intro t _
    exact (((hasDerivWithinAt_id t (Icc 0 T)).const_mul (2 * B)).congr_deriv
      (mul_one (2 * B)))
  · intro t _
    rw [rpow_two]
  · intro t ht
    have ht_pos : 0 < t := hT₀.trans_le ht.1
    have hpow : t ^ (-(4 : ℝ)) * (B * t ^ 2) ^ (2 : ℝ) = B ^ 2 := by
      rw [rpow_two (B * t ^ 2), mul_pow, ← pow_mul, ← rpow_natCast t 4,
        mul_left_comm, ← rpow_add ht_pos]
      norm_num
    calc K * t ^ (-(4 : ℝ)) * (B * t ^ 2) ^ (2 : ℝ)
        = K * (t ^ (-(4 : ℝ)) * (B * t ^ 2) ^ (2 : ℝ)) := by ring
      _ = K * B ^ 2 := by rw [hpow]
      _ = (K * B) * B := by ring
      _ ≤ 2 * B := mul_le_mul_of_nonneg_right hKB hB.le

end Witnesses

end ODE
