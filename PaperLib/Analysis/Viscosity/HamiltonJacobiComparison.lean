/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.NonautonomousHamiltonJacobi

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Finite-Speed Cone Comparison Principle for Hamilton–Jacobi Viscosity Solutions

Finite-speed cone comparison principles and global uniqueness theorems for non-autonomous
backward-in-time and forward evolutionary first-order Hamilton–Jacobi equations on
$[t_0, T] \times \Omega \subseteq \mathbb{R} \times E$:

1. Smooth cone weight and singular cone barrier estimates on normed and real Hilbert spaces
   (`coneWeight`, `coneBarrier`, with derivative, gradient, and Lipschitz controls).
2. Finite-speed cone comparison (`le_on_cone_of_isBackwardHJSubsolutionOn`) and cone uniqueness
   (`eq_on_cone_of_isBackwardHJSolutionOn`) on $[t_0, T] \times \overline{B}(x_1, C(T-t_1)+\rho)$
   via two-time, two-space variable doubling without growth hypotheses on $u, v$ or time-Lipschitz
   assumptions on $F$, together with global backward comparison and uniqueness
   (`le_of_isBackwardHJSubsolutionOn`, `eq_of_isBackwardHJSolutionOn`) and forward evolutionary
   counterparts via time reversal (`le_on_cone_of_isNonautEvolutiveHJSubsolutionOn`,
   `le_of_isNonautEvolutiveHJSubsolutionOn`, `eq_of_isNonautEvolutiveHJSolutionOn`).
3. Positive and negative/sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`
   (`exists_le_backwardHJSolutionOn_fin1`, `not_le_backwardHJSolutionOn_of_terminal_violation_fin1`,
   `not_le_backwardHJSolutionOn_of_speed_violation_fin1`).

## Main declarations

* `TauCeti.PDE.le_on_cone_of_isBackwardHJSubsolutionOn`,
  `TauCeti.PDE.le_of_isBackwardHJSubsolutionOn`, `TauCeti.PDE.eq_on_cone_of_isBackwardHJSolutionOn`,
  `TauCeti.PDE.eq_of_isBackwardHJSolutionOn`.
* `TauCeti.PDE.le_on_cone_of_isNonautEvolutiveHJSubsolutionOn`,
  `TauCeti.PDE.le_of_isNonautEvolutiveHJSubsolutionOn`,
  `TauCeti.PDE.eq_of_isNonautEvolutiveHJSolutionOn`.
* `TauCeti.PDE.exists_le_backwardHJSolutionOn_fin1`,
  `TauCeti.PDE.not_le_backwardHJSolutionOn_of_terminal_violation_fin1`,
  `TauCeti.PDE.not_le_backwardHJSolutionOn_of_speed_violation_fin1`.

## References

* Prashant Solanki, Nikolaus Vertovec, Yannik Schnitzer, Jasper Van Beers, Coen de Visser, et
  al., *Certified Approximate Reachability (CARe): Formal Error Bounds on Deep Learning of
  Reachable Sets*, arXiv:2503.23912 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Finite-Speed Cone Weight and Barrier Estimates -/

section ConeWeightNormed

variable {E : Type*} [NormedAddCommGroup E]

private def coneWeight (x₁ : E) (T C σ R : ℝ) (t : ℝ) (x : E) : ℝ :=
  R - Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2) - C * (T - t)

private lemma coneWeight_continuous (x₁ : E) (T C σ R : ℝ) :
    Continuous (Function.uncurry (coneWeight x₁ T C σ R)) := by
  change Continuous (fun q : ℝ × E ↦ R - Real.sqrt (σ ^ 2 + ‖q.2 - x₁‖ ^ 2) - C * (T - q.1))
  fun_prop

private lemma coneWeight_pos_imp_norm_lt {x₁ : E} {T C σ R t : ℝ} {x : E}
    (hσ : 0 < σ) (hC : 0 ≤ C) (ht : t ≤ T) (hw : 0 < coneWeight x₁ T C σ R t x) :
    ‖x - x₁‖ < R := by
  have hlt_sq : ‖x - x₁‖ < Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2) := by
    rw [Real.lt_sqrt (norm_nonneg _)]
    linarith [sq_pos_of_ne_zero hσ.ne']
  have hCt : 0 ≤ C * (T - t) := mul_nonneg hC (sub_nonneg.mpr ht)
  dsimp only [coneWeight] at hw
  linarith

private lemma coneWeight_lip_space (x₁ : E) (T C σ R : ℝ) (t : ℝ) (x y : E) :
    |coneWeight x₁ T C σ R t x - coneWeight x₁ T C σ R t y| ≤ ‖x - y‖ := by
  dsimp only [coneWeight]
  have heq : R - Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2) - C * (T - t) -
      (R - Real.sqrt (σ ^ 2 + ‖y - x₁‖ ^ 2) - C * (T - t)) =
      Real.sqrt (σ ^ 2 + ‖y - x₁‖ ^ 2) - Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2) := by ring
  rw [heq]
  set a := ‖y - x₁‖
  set b := ‖x - x₁‖
  set sx := Real.sqrt (σ ^ 2 + b ^ 2)
  set sy := Real.sqrt (σ ^ 2 + a ^ 2)
  have hsa : a ≤ sy := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg σ])
  have hsb : b ≤ sx := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg σ])
  have hsum_pos_or : sy + sx = 0 ∨ 0 < sy + sx := by
    rcases eq_or_lt_of_le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr hpos
  rcases hsum_pos_or with h0 | hpos
  · have hsy0 : sy = 0 := by
      linarith [Real.sqrt_nonneg (σ ^ 2 + a ^ 2), Real.sqrt_nonneg (σ ^ 2 + b ^ 2)]
    have hsx0 : sx = 0 := by
      linarith [Real.sqrt_nonneg (σ ^ 2 + a ^ 2), Real.sqrt_nonneg (σ ^ 2 + b ^ 2)]
    rw [hsy0, hsx0, sub_self, abs_zero]
    exact norm_nonneg _
  · have hmul : (sy - sx) * (sy + sx) = (a - b) * (a + b) := by
      have hsy2 : sy ^ 2 = σ ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
      have hsx2 : sx ^ 2 = σ ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hdiv : sy - sx = (a - b) * (a + b) / (sy + sx) := by
      rw [eq_div_iff hpos.ne']
      exact hmul
    rw [hdiv, abs_div, abs_mul, abs_of_pos hpos,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hratio : (a + b) / (sy + sx) ≤ 1 := (div_le_one hpos).mpr (add_le_add hsa hsb)
    calc |a - b| * (a + b) / (sy + sx) = |a - b| * ((a + b) / (sy + sx)) := by ring
      _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ = |a - b| := mul_one _
      _ ≤ ‖(y - x₁) - (x - x₁)‖ := abs_norm_sub_norm_le _ _
      _ = ‖x - y‖ := by
          have : (y - x₁) - (x - x₁) = -(x - y) := by abel
          rw [this, norm_neg]

private lemma coneWeight_sub_abs_le (x₁ : E) (T C σ R : ℝ) (t s : ℝ) (x y : E) :
    |coneWeight x₁ T C σ R t x - coneWeight x₁ T C σ R s y| ≤ ‖x - y‖ + |C| * |t - s| := by
  have h1 := coneWeight_lip_space x₁ T C σ R t x y
  have h2 : |coneWeight x₁ T C σ R t y - coneWeight x₁ T C σ R s y| = |C| * |t - s| := by
    dsimp only [coneWeight]
    have : R - Real.sqrt (σ ^ 2 + ‖y - x₁‖ ^ 2) - C * (T - t) -
        (R - Real.sqrt (σ ^ 2 + ‖y - x₁‖ ^ 2) - C * (T - s)) = C * (t - s) := by ring
    rw [this, abs_mul]
  calc |coneWeight x₁ T C σ R t x - coneWeight x₁ T C σ R s y|
      ≤ |coneWeight x₁ T C σ R t x - coneWeight x₁ T C σ R t y| +
          |coneWeight x₁ T C σ R t y - coneWeight x₁ T C σ R s y| := abs_sub_le _ _ _
    _ ≤ ‖x - y‖ + |C| * |t - s| := by linarith

private lemma hasDerivAt_coneWeight (x₁ : E) (T C σ R t₀ : ℝ) (x₀ : E) :
    HasDerivAt (fun t ↦ coneWeight x₁ T C σ R t x₀) C t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ C * (T - t)) (-C) t₀ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ T - t) (-1) t₀ := (hasDerivAt_id t₀).const_sub T
    simpa using hsub.const_mul C
  have h2 := h1.const_sub (R - Real.sqrt (σ ^ 2 + ‖x₀ - x₁‖ ^ 2))
  simpa [coneWeight] using h2

private def coneBarrier (x₁ : E) (t₀ T C σ R γ ν β : ℝ) (t : ℝ) (x : E) : ℝ :=
  γ * (T - t) + ν * (coneWeight x₁ T C σ R t x)⁻¹ + β * (t - t₀)⁻¹

private lemma hasDerivAt_coneBarrier {x₁ : E} {t₀ T C σ R γ ν β t : ℝ} {x : E}
    (ht : t ≠ t₀) (hw : coneWeight x₁ T C σ R t x ≠ 0) :
    HasDerivAt (fun τ ↦ coneBarrier x₁ t₀ T C σ R γ ν β τ x)
      (-γ - ν * C / (coneWeight x₁ T C σ R t x) ^ 2 - β / (t - t₀) ^ 2) t := by
  have h1 : HasDerivAt (fun τ ↦ γ * (T - τ)) (-γ) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul γ
  have h2 : HasDerivAt (fun τ ↦ ν * (coneWeight x₁ T C σ R τ x)⁻¹)
      (-(ν * C / (coneWeight x₁ T C σ R t x) ^ 2)) t := by
    have hinv := (hasDerivAt_coneWeight x₁ T C σ R t x).inv hw
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv.const_mul ν
  have h3 : HasDerivAt (fun τ ↦ β * (τ - t₀)⁻¹) (-(β / (t - t₀) ^ 2)) t := by
    have hinv := ((hasDerivAt_id t).sub_const t₀).inv (sub_ne_zero.mpr ht)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv.const_mul β
  exact ((h1.add h2).add h3).congr_deriv (by ring)

private lemma coneBarrier_sub_abs_le {x₁ : E} {t₀ T C σ R γ ν β c_w c_t t s : ℝ} {x y : E}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hcw : 0 < c_w) (hct : 0 < c_t)
    (hwx : c_w ≤ coneWeight x₁ T C σ R t x) (hwy : c_w ≤ coneWeight x₁ T C σ R s y)
    (ht : c_t ≤ t - t₀) (hs : c_t ≤ s - t₀) :
    |coneBarrier x₁ t₀ T C σ R γ ν β t x - coneBarrier x₁ t₀ T C σ R γ ν β s y| ≤
      γ * |t - s| + ν * (‖x - y‖ + |C| * |t - s|) / c_w ^ 2 + β * |t - s| / c_t ^ 2 := by
  have hwx_pos : 0 < coneWeight x₁ T C σ R t x := hcw.trans_le hwx
  have hwy_pos : 0 < coneWeight x₁ T C σ R s y := hcw.trans_le hwy
  have ht_pos : 0 < t - t₀ := hct.trans_le ht
  have hs_pos : 0 < s - t₀ := hct.trans_le hs
  have h1 : |γ * (T - t) - γ * (T - s)| = γ * |t - s| := by
    have : γ * (T - t) - γ * (T - s) = γ * (s - t) := by ring
    rw [this, abs_mul, abs_of_nonneg hγ, abs_sub_comm]
  have h2 : |ν * (coneWeight x₁ T C σ R t x)⁻¹ - ν * (coneWeight x₁ T C σ R s y)⁻¹| ≤
      ν * (‖x - y‖ + |C| * |t - s|) / c_w ^ 2 := by
    have heq : ν * (coneWeight x₁ T C σ R t x)⁻¹ - ν * (coneWeight x₁ T C σ R s y)⁻¹ =
        ν * (coneWeight x₁ T C σ R s y - coneWeight x₁ T C σ R t x) /
          (coneWeight x₁ T C σ R t x * coneWeight x₁ T C σ R s y) := by
      field_simp [hwx_pos.ne', hwy_pos.ne']
    rw [heq, abs_div, abs_mul, abs_of_nonneg hν, abs_of_pos (mul_pos hwx_pos hwy_pos), abs_sub_comm]
    have hnum := mul_le_mul_of_nonneg_left (coneWeight_sub_abs_le x₁ T C σ R t s x y) hν
    have hden : c_w ^ 2 ≤ coneWeight x₁ T C σ R t x * coneWeight x₁ T C σ R s y := by nlinarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have h3 : |β * (t - t₀)⁻¹ - β * (s - t₀)⁻¹| ≤ β * |t - s| / c_t ^ 2 := by
    have heq : β * (t - t₀)⁻¹ - β * (s - t₀)⁻¹ =
        β * (s - t) / ((t - t₀) * (s - t₀)) := by
      field_simp [ht_pos.ne', hs_pos.ne']; ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg hβ, abs_of_pos (mul_pos ht_pos hs_pos), abs_sub_comm]
    have hden : c_t ^ 2 ≤ (t - t₀) * (s - t₀) := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hsplit : coneBarrier x₁ t₀ T C σ R γ ν β t x - coneBarrier x₁ t₀ T C σ R γ ν β s y =
      (γ * (T - t) - γ * (T - s)) +
      (ν * (coneWeight x₁ T C σ R t x)⁻¹ - ν * (coneWeight x₁ T C σ R s y)⁻¹) +
      (β * (t - t₀)⁻¹ - β * (s - t₀)⁻¹) := by dsimp only [coneBarrier]; ring
  rw [hsplit]
  have htri1 := abs_add_le
    ((γ * (T - t) - γ * (T - s)) +
      (ν * (coneWeight x₁ T C σ R t x)⁻¹ - ν * (coneWeight x₁ T C σ R s y)⁻¹))
    (β * (t - t₀)⁻¹ - β * (s - t₀)⁻¹)
  have htri2 := abs_add_le (γ * (T - t) - γ * (T - s))
    (ν * (coneWeight x₁ T C σ R t x)⁻¹ - ν * (coneWeight x₁ T C σ R s y)⁻¹)
  linarith

private lemma coneBarrier_nonneg {x₁ : E} {t₀ T C σ R γ ν β t : ℝ} {x : E}
    (ht : t ∈ Icc t₀ T) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hw : 0 < coneWeight x₁ T C σ R t x) :
    0 ≤ coneBarrier x₁ t₀ T C σ R γ ν β t x := by
  have h1 : 0 ≤ γ * (T - t) := mul_nonneg hγ (sub_nonneg.mpr ht.2)
  have h2 : 0 ≤ ν * (coneWeight x₁ T C σ R t x)⁻¹ := mul_nonneg hν (inv_nonneg.mpr hw.le)
  have h3 : 0 ≤ β * (t - t₀)⁻¹ := mul_nonneg hβ (inv_nonneg.mpr (sub_nonneg.mpr ht.1))
  dsimp only [coneBarrier]
  linarith

private lemma coneBarrier_ge_of_time_eq {x₁ : E} {t₀ T C σ R γ ν β M₀ c_t t : ℝ} {x : E}
    (ht : t ∈ Icc t₀ T) (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hM₀ : 0 < M₀) (hct_pos : 0 < c_t)
    (hw : 0 < coneWeight x₁ T C σ R t x) (hct_le : c_t ≤ β / (2 * M₀ + 1)) (heq : t - t₀ = c_t) :
    2 * M₀ + 1 ≤ coneBarrier x₁ t₀ T C σ R γ ν β t x := by
  have hprod : c_t * (2 * M₀ + 1) ≤ β := (le_div_iff₀ (by linarith)).mp hct_le
  have hinv : 2 * M₀ + 1 ≤ β * (t - t₀)⁻¹ := by
    rw [heq, ← div_eq_mul_inv, le_div_iff₀ hct_pos]
    linarith
  have h1 : 0 ≤ γ * (T - t) := mul_nonneg hγ (sub_nonneg.mpr ht.2)
  have h2 : 0 ≤ ν * (coneWeight x₁ T C σ R t x)⁻¹ := mul_nonneg hν (inv_nonneg.mpr hw.le)
  dsimp only [coneBarrier]
  linarith

private lemma coneBarrier_ge_of_weight_eq {x₁ : E} {t₀ T C σ R γ ν β M₀ c_w t : ℝ} {x : E}
    (ht : t ∈ Icc t₀ T) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hM₀ : 0 < M₀) (hcw_pos : 0 < c_w)
    (hcw_le : c_w ≤ ν / (2 * M₀ + 1)) (heq : coneWeight x₁ T C σ R t x = c_w) :
    2 * M₀ + 1 ≤ coneBarrier x₁ t₀ T C σ R γ ν β t x := by
  have hprod : c_w * (2 * M₀ + 1) ≤ ν := (le_div_iff₀ (by linarith)).mp hcw_le
  have hinv : 2 * M₀ + 1 ≤ ν * (coneWeight x₁ T C σ R t x)⁻¹ := by
    rw [heq, ← div_eq_mul_inv, le_div_iff₀ hcw_pos]
    linarith
  have h1 : 0 ≤ γ * (T - t) := mul_nonneg hγ (sub_nonneg.mpr ht.2)
  have h3 : 0 ≤ β * (t - t₀)⁻¹ := mul_nonneg hβ (inv_nonneg.mpr (sub_nonneg.mpr ht.1))
  dsimp only [coneBarrier]
  linarith

private lemma hasDerivAt_quad_time (s₀ δ t : ℝ) (hδ : δ ≠ 0) :
    HasDerivAt (fun τ ↦ (τ - s₀) ^ 2 / (2 * δ)) ((t - s₀) / δ) t := by
  refine (((hasDerivAt_id t).sub_const s₀).pow 2 |>.div_const (2 * δ)).congr_deriv ?_
  simp only [id_eq]
  field_simp [hδ]
  ring

private lemma hasDerivAt_neg_quad_time (t₀ δ s : ℝ) (hδ : δ ≠ 0) :
    HasDerivAt (fun τ ↦ -((t₀ - τ) ^ 2 / (2 * δ))) ((t₀ - s) / δ) s := by
  refine ((((hasDerivAt_id s).const_sub t₀).pow 2).div_const (2 * δ)).neg.congr_deriv ?_
  simp only [id_eq]
  field_simp [hδ]
  ring

end ConeWeightNormed

section ConeWeightInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma coneWeight_contDiffAt {x₁ : E} {T C σ R t₀ : ℝ} {x₀ : E} (hσ : 0 < σ) :
    ContDiffAt ℝ 1 (Function.uncurry (coneWeight x₁ T C σ R)) (t₀, x₀) := by
  have hq_cd : ContDiff ℝ 1 (fun q : ℝ × E ↦ σ ^ 2 + ‖q.2 - x₁‖ ^ 2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))
  have hsqrt : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ Real.sqrt (σ ^ 2 + ‖q.2 - x₁‖ ^ 2)) (t₀, x₀) :=
    (Real.contDiffAt_sqrt (by positivity) (n := 1)).comp (t₀, x₀) hq_cd.contDiffAt
  exact (contDiffAt_const.sub hsqrt).sub
    (contDiffAt_const.mul (contDiffAt_const.sub contDiff_fst.contDiffAt))

private lemma hasFDerivAt_coneWeight {x₁ : E} {T C σ R t₀ : ℝ} {x₀ : E} (hσ : 0 < σ) :
    HasFDerivAt (fun x ↦ coneWeight x₁ T C σ R t₀ x)
      (-(Real.sqrt (σ ^ 2 + ‖x₀ - x₁‖ ^ 2))⁻¹ • innerSL ℝ (x₀ - x₁)) x₀ := by
  have hpos : 0 < σ ^ 2 + ‖x₀ - x₁‖ ^ 2 := by positivity
  have hsq : HasFDerivAt (fun x ↦ σ ^ 2 + ‖x - x₁‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x₀ - x₁)) x₀ := by
    have hnorm := ((hasFDerivAt_id x₀).sub_const x₁).norm_sq
    simpa [ContinuousLinearMap.comp_id, two_smul] using hnorm.const_add (σ ^ 2)
  have hsqrt : HasFDerivAt (fun x ↦ Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2))
      ((Real.sqrt (σ ^ 2 + ‖x₀ - x₁‖ ^ 2))⁻¹ • innerSL ℝ (x₀ - x₁)) x₀ := by
    have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x₀ hsq
    refine hcomp.congr_fderiv ?_
    ext v
    have hs_ne : Real.sqrt (σ ^ 2 + ‖x₀ - x₁‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp
  have hneg := ((hasFDerivAt_const (R : ℝ) x₀).sub hsqrt).sub (hasFDerivAt_const (C * (T - t₀)) x₀)
  refine hneg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp

private lemma coneBarrier_contDiffAt {x₁ : E} {t₀ T C σ R γ ν β t : ℝ} {x : E}
    (hσ : 0 < σ) (ht : t ≠ t₀) (hw : coneWeight x₁ T C σ R t x ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (coneBarrier x₁ t₀ T C σ R γ ν β)) (t, x) := by
  have hw_cd := coneWeight_contDiffAt (x₁ := x₁) (T := T) (C := C) (R := R) (t₀ := t) (x₀ := x) hσ
  have hw_inv : ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ (coneWeight x₁ T C σ R q.1 q.2)⁻¹) (t, x) := hw_cd.inv hw
  have ht_inv : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ (q.1 - t₀)⁻¹) (t, x) :=
    (contDiffAt_fst.sub contDiffAt_const).inv (sub_ne_zero.mpr ht)
  change ContDiffAt ℝ 1 (fun q : ℝ × E ↦ γ * (T - q.1) +
    ν * (coneWeight x₁ T C σ R q.1 q.2)⁻¹ + β * (q.1 - t₀)⁻¹) (t, x)
  exact ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)).add
    (contDiffAt_const.mul hw_inv)).add (contDiffAt_const.mul ht_inv)

private lemma hasGradientAt_coneBarrier [CompleteSpace E] {x₁ : E} {t₀ T C σ R γ ν β t : ℝ}
    {x : E} (hσ : 0 < σ) (hw : coneWeight x₁ T C σ R t x ≠ 0) :
    HasGradientAt (coneBarrier x₁ t₀ T C σ R γ ν β t)
      ((ν / ((coneWeight x₁ T C σ R t x) ^ 2 * Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2))) •
        (x - x₁)) x := by
  have hinv := (hasDerivAt_inv hw).comp_hasFDerivAt x
    (hasFDerivAt_coneWeight (x₁ := x₁) (T := T) (C := C) (R := R) (t₀ := t) (x₀ := x) hσ)
  have htot : HasFDerivAt (coneBarrier x₁ t₀ T C σ R γ ν β t)
      ((ν / ((coneWeight x₁ T C σ R t x) ^ 2 * Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2))) •
        innerSL ℝ (x - x₁)) x := by
    have hadd := ((hasFDerivAt_const (γ * (T - t)) x).add (hinv.const_smul ν)).add
      (hasFDerivAt_const (β * (t - t₀)⁻¹) x)
    refine hadd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hw_ne : coneWeight x₁ T C σ R t x ≠ 0 := hw
    have hs_ne : Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [zero_add, add_zero, smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [InnerProductSpace.toDual_apply_apply]

private lemma norm_gradient_coneBarrier_le [CompleteSpace E] {x₁ : E} {t₀ T C σ R γ ν β t : ℝ}
    {x : E} (hσ : 0 < σ) (hν : 0 ≤ ν) (hw : coneWeight x₁ T C σ R t x ≠ 0) :
    ‖gradient (coneBarrier x₁ t₀ T C σ R γ ν β t) x‖ ≤
      ν / (coneWeight x₁ T C σ R t x) ^ 2 := by
  rw [(hasGradientAt_coneBarrier hσ hw).gradient, norm_smul, Real.norm_eq_abs]
  set w0 := coneWeight x₁ T C σ R t x
  set s0 := Real.sqrt (σ ^ 2 + ‖x - x₁‖ ^ 2)
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hnorm_le : ‖x - x₁‖ ≤ s0 := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg σ])
  have hcoeff_nn : 0 ≤ ν / (w0 ^ 2 * s0) := by positivity
  rw [abs_of_nonneg hcoeff_nn]
  calc (ν / (w0 ^ 2 * s0)) * ‖x - x₁‖
      ≤ (ν / (w0 ^ 2 * s0)) * s0 := mul_le_mul_of_nonneg_left hnorm_le hcoeff_nn
    _ = ν / w0 ^ 2 := by field_simp [hs0_pos.ne']

private lemma hasGradientAt_quad_space [CompleteSpace E] (y₀ : E) (ε : ℝ) (x : E) (hε : ε ≠ 0) :
    HasGradientAt (fun z ↦ ‖z - y₀‖ ^ 2 / (2 * ε)) (ε⁻¹ • (x - y₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdiv : HasFDerivAt (fun z ↦ ‖z - y₀‖ ^ 2 / (2 * ε))
      ((2 * ε)⁻¹ • InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - y₀))) x := by
    simpa [div_eq_inv_mul] using
      (TauCeti.hasGradientAt_norm_sq_sub y₀ x).hasFDerivAt.const_mul (2 * ε)⁻¹
  refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  field_simp [hε]

private lemma hasGradientAt_neg_quad_space [CompleteSpace E] (x₀ : E) (ε : ℝ) (y : E) (hε : ε ≠ 0) :
    HasGradientAt (fun z ↦ -(‖x₀ - z‖ ^ 2 / (2 * ε))) (ε⁻¹ • (x₀ - y)) y := by
  have heq : (fun z ↦ -(‖x₀ - z‖ ^ 2 / (2 * ε))) = fun z ↦ -(‖z - x₀‖ ^ 2 / (2 * ε)) := by
    ext z; rw [norm_sub_rev]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine (hasGradientAt_quad_space x₀ ε y hε).hasFDerivAt.neg.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [neg_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  rw [← mul_neg, ← inner_neg_left, neg_sub]

end ConeWeightInner

section ConeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [ProperSpace E]

omit [ProperSpace E] in
private lemma coneTestAbove_spec {x₁ yMax xMax : E} {t₀ T C σ R γ ν β c_w c_t ε δ tMax sMax : ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hcw_pos : 0 < c_w)
    (hct_pos : 0 < c_t) (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (htMax_Ioo : tMax ∈ Ioo t₀ T) (hball_sub : closedBall x₁ R ⊆ Ω)
    (hxMax_ball : xMax ∈ closedBall x₁ R)
    (hct_lt : c_t < tMax - t₀) (hcw_lt : c_w < coneWeight x₁ T C σ R tMax xMax)
    (hmax : ∀ t x, t ∈ Icc t₀ T → x ∈ closedBall x₁ R →
      c_t ≤ t - t₀ → c_w ≤ coneWeight x₁ T C σ R t x →
      u t x - ‖x - yMax‖ ^ 2 / (2 * ε) - (t - sMax) ^ 2 / (2 * δ) -
          coneBarrier x₁ t₀ T C σ R γ ν β t x ≤
        u tMax xMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) - (tMax - sMax) ^ 2 / (2 * δ) -
          coneBarrier x₁ t₀ T C σ R γ ν β tMax xMax) :
    ∃ φ : ℝ → E → ℝ,
      ContDiffAt ℝ 1 (Function.uncurry φ) (tMax, xMax) ∧
      TouchesEvoFromAboveOn (Ioo t₀ T) Ω u φ tMax xMax ∧
      deriv (fun t ↦ φ t xMax) tMax =
        (tMax - sMax) / δ +
          (-γ - ν * C / coneWeight x₁ T C σ R tMax xMax ^ 2 - β / (tMax - t₀) ^ 2) ∧
      gradient (φ tMax) xMax =
        ε⁻¹ • (xMax - yMax) + gradient (coneBarrier x₁ t₀ T C σ R γ ν β tMax) xMax := by
  let w := coneWeight x₁ T C σ R
  let B := coneBarrier x₁ t₀ T C σ R γ ν β
  let φ : ℝ → E → ℝ := fun t x ↦ u tMax xMax +
    (‖x - yMax‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε)) +
    ((t - sMax) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ)) + (B t x - B tMax xMax)
  have hct_ne : tMax ≠ t₀ := sub_ne_zero.mp (hct_pos.trans hct_lt).ne'
  have hcw_ne : w tMax xMax ≠ 0 := (hcw_pos.trans hcw_lt).ne'
  have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (tMax, xMax) := by
    have h1 : ContDiffAt ℝ 1
        (fun q : ℝ × E ↦ ‖q.2 - yMax‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε))
        (tMax, xMax) :=
      ((((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).div_const _).contDiffAt).sub
        contDiffAt_const
    have h2 : ContDiffAt ℝ 1
        (fun q : ℝ × E ↦ (q.1 - sMax) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ))
        (tMax, xMax) :=
      ((((contDiff_fst.sub contDiff_const).pow 2).div_const _).contDiffAt).sub contDiffAt_const
    have hB_cd : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ B q.1 q.2 - B tMax xMax) (tMax, xMax) :=
      (coneBarrier_contDiffAt (t₀ := t₀) (T := T) (C := C) (σ := σ) (R := R)
        (γ := γ) (ν := ν) (β := β) hσ hct_ne hcw_ne).sub contDiffAt_const
    change ContDiffAt ℝ 1 (fun q : ℝ × E ↦ u tMax xMax +
      (‖q.2 - yMax‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε)) +
      ((q.1 - sMax) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ)) +
      (B q.1 q.2 - B tMax xMax)) (tMax, xMax)
    exact ((contDiffAt_const.add h1).add h2).add hB_cd
  have hφ_touch : TouchesEvoFromAboveOn (Ioo t₀ T) Ω u φ tMax xMax := by
    let U : Set (ℝ × E) := {q | t₀ + c_t < q.1 ∧ q.1 < T ∧ c_w < w q.1 q.2}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_const (coneWeight_continuous x₁ T C σ R)))
    have hmem : U ∈ 𝓝 (tMax, xMax) := hU.mem_nhds ⟨by linarith, htMax_Ioo.2, hcw_lt⟩
    rw [touchesEvoFromAboveOn_iff]
    refine ⟨htMax_Ioo, hball_sub hxMax_ball, by simp [φ],
      eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem hmem fun q hq ↦ ?_)⟩
    have hq_Icc : q.1 ∈ Icc t₀ T := ⟨by linarith [hq.1], hq.2.1.le⟩
    have hq_norm : ‖q.2 - x₁‖ < R :=
      coneWeight_pos_imp_norm_lt hσ hC hq.2.1.le (hcw_pos.trans hq.2.2)
    have hq_ball : q.2 ∈ closedBall x₁ R :=
      mem_closedBall.mpr (by simpa [dist_eq_norm] using hq_norm.le)
    have hle := hmax q.1 q.2 hq_Icc hq_ball (by linarith [hq.1]) hq.2.2.le
    dsimp only [φ]
    linarith
  have hdt_φ : deriv (fun t ↦ φ t xMax) tMax =
      (tMax - sMax) / δ + (-γ - ν * C / w tMax xMax ^ 2 - β / (tMax - t₀) ^ 2) := by
    have h1 := hasDerivAt_quad_time sMax δ tMax hδ_pos.ne'
    have h2 := hasDerivAt_coneBarrier (x₁ := x₁) (T := T) (C := C) (σ := σ) (R := R)
      (γ := γ) (ν := ν) (β := β) hct_ne hcw_ne
    let c := u tMax xMax - (tMax - sMax) ^ 2 / (2 * δ) - B tMax xMax
    have heq : (fun t ↦ φ t xMax) = fun t ↦ c + ((t - sMax) ^ 2 / (2 * δ) + B t xMax) := by
      ext t; dsimp only [φ, c]; ring
    rw [heq]
    exact (((hasDerivAt_const tMax c).add (h1.add h2)).congr_deriv (zero_add _)).deriv
  have hgrad_φ : gradient (φ tMax) xMax = ε⁻¹ • (xMax - yMax) + gradient (B tMax) xMax := by
    have h1 := hasGradientAt_quad_space yMax ε xMax hε_pos.ne'
    have h2 := hasGradientAt_coneBarrier (x₁ := x₁) (t₀ := t₀) (T := T) (C := C) (σ := σ)
      (R := R) (γ := γ) (ν := ν) (β := β) (t := tMax) (x := xMax) hσ hcw_ne
    let c := u tMax xMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) - B tMax xMax
    have heq : φ tMax = fun x ↦ c + (‖x - yMax‖ ^ 2 / (2 * ε) + B tMax x) := by
      ext x; dsimp only [φ, c]; ring
    rw [heq]
    have hadd_f : HasFDerivAt (fun x ↦ ‖x - yMax‖ ^ 2 / (2 * ε) + B tMax x)
        (InnerProductSpace.toDual ℝ E (ε⁻¹ • (xMax - yMax) + gradient (B tMax) xMax)) xMax := by
      rw [map_add, h2.gradient]
      exact h1.hasFDerivAt.add h2.hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (((hasFDerivAt_const c xMax).add hadd_f).congr_fderiv (by simp))).gradient
  exact ⟨φ, hφ_cd, hφ_touch, hdt_φ, hgrad_φ⟩

omit [ProperSpace E] in
private lemma coneTestBelow_spec {x₁ yMax xMax : E} {t₀ T C σ R γ ν β c_w c_t ε δ tMax sMax : ℝ}
    {Ω : Set E} {v : ℝ → E → ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hcw_pos : 0 < c_w)
    (hct_pos : 0 < c_t) (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hsMax_Ioo : sMax ∈ Ioo t₀ T) (hball_sub : closedBall x₁ R ⊆ Ω)
    (hyMax_ball : yMax ∈ closedBall x₁ R)
    (hct_lt : c_t < sMax - t₀) (hcw_lt : c_w < coneWeight x₁ T C σ R sMax yMax)
    (hmax : ∀ s y, s ∈ Icc t₀ T → y ∈ closedBall x₁ R →
      c_t ≤ s - t₀ → c_w ≤ coneWeight x₁ T C σ R s y →
      -v s y - ‖xMax - y‖ ^ 2 / (2 * ε) - (tMax - s) ^ 2 / (2 * δ) -
          coneBarrier x₁ t₀ T C σ R γ ν β s y ≤
        -v sMax yMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) - (tMax - sMax) ^ 2 / (2 * δ) -
          coneBarrier x₁ t₀ T C σ R γ ν β sMax yMax) :
    ∃ ψ : ℝ → E → ℝ,
      ContDiffAt ℝ 1 (Function.uncurry ψ) (sMax, yMax) ∧
      TouchesEvoFromBelowOn (Ioo t₀ T) Ω v ψ sMax yMax ∧
      deriv (fun s ↦ ψ s yMax) sMax =
        (tMax - sMax) / δ -
          (-γ - ν * C / coneWeight x₁ T C σ R sMax yMax ^ 2 - β / (sMax - t₀) ^ 2) ∧
      gradient (ψ sMax) yMax =
        ε⁻¹ • (xMax - yMax) - gradient (coneBarrier x₁ t₀ T C σ R γ ν β sMax) yMax := by
  let w := coneWeight x₁ T C σ R
  let B := coneBarrier x₁ t₀ T C σ R γ ν β
  let ψ : ℝ → E → ℝ := fun s y ↦ v sMax yMax -
    (‖xMax - y‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε)) -
    ((tMax - s) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ)) - (B s y - B sMax yMax)
  have hct_ne : sMax ≠ t₀ := sub_ne_zero.mp (hct_pos.trans hct_lt).ne'
  have hcw_ne : w sMax yMax ≠ 0 := (hcw_pos.trans hcw_lt).ne'
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (sMax, yMax) := by
    have h1 : ContDiffAt ℝ 1
        (fun q : ℝ × E ↦ ‖xMax - q.2‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε))
        (sMax, yMax) :=
      ((((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_snd)).div_const _).contDiffAt).sub
        contDiffAt_const
    have h2 : ContDiffAt ℝ 1
        (fun q : ℝ × E ↦ (tMax - q.1) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ))
        (sMax, yMax) :=
      ((((contDiff_const.sub contDiff_fst).pow 2).div_const _).contDiffAt).sub contDiffAt_const
    have hB_cd : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ B q.1 q.2 - B sMax yMax) (sMax, yMax) :=
      (coneBarrier_contDiffAt (t₀ := t₀) (T := T) (C := C) (σ := σ) (R := R)
        (γ := γ) (ν := ν) (β := β) hσ hct_ne hcw_ne).sub contDiffAt_const
    change ContDiffAt ℝ 1 (fun q : ℝ × E ↦ v sMax yMax -
      (‖xMax - q.2‖ ^ 2 / (2 * ε) - ‖xMax - yMax‖ ^ 2 / (2 * ε)) -
      ((tMax - q.1) ^ 2 / (2 * δ) - (tMax - sMax) ^ 2 / (2 * δ)) -
      (B q.1 q.2 - B sMax yMax)) (sMax, yMax)
    exact ((contDiffAt_const.sub h1).sub h2).sub hB_cd
  have hψ_touch : TouchesEvoFromBelowOn (Ioo t₀ T) Ω v ψ sMax yMax := by
    let U : Set (ℝ × E) := {q | t₀ + c_t < q.1 ∧ q.1 < T ∧ c_w < w q.1 q.2}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_const (coneWeight_continuous x₁ T C σ R)))
    have hmem : U ∈ 𝓝 (sMax, yMax) := hU.mem_nhds ⟨by linarith, hsMax_Ioo.2, hcw_lt⟩
    rw [touchesEvoFromBelowOn_iff]
    refine ⟨hsMax_Ioo, hball_sub hyMax_ball, by simp [ψ],
      eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem hmem fun q hq ↦ ?_)⟩
    have hq_Icc : q.1 ∈ Icc t₀ T := ⟨by linarith [hq.1], hq.2.1.le⟩
    have hq_norm : ‖q.2 - x₁‖ < R :=
      coneWeight_pos_imp_norm_lt hσ hC hq.2.1.le (hcw_pos.trans hq.2.2)
    have hq_ball : q.2 ∈ closedBall x₁ R :=
      mem_closedBall.mpr (by simpa [dist_eq_norm] using hq_norm.le)
    have hle := hmax q.1 q.2 hq_Icc hq_ball (by linarith [hq.1]) hq.2.2.le
    dsimp only [ψ]
    linarith
  have hdt_ψ : deriv (fun s ↦ ψ s yMax) sMax =
      (tMax - sMax) / δ - (-γ - ν * C / w sMax yMax ^ 2 - β / (sMax - t₀) ^ 2) := by
    have h1 := hasDerivAt_neg_quad_time tMax δ sMax hδ_pos.ne'
    have h2 := hasDerivAt_coneBarrier (x₁ := x₁) (T := T) (C := C) (σ := σ) (R := R)
      (γ := γ) (ν := ν) (β := β) hct_ne hcw_ne
    let c := v sMax yMax + (tMax - sMax) ^ 2 / (2 * δ) + B sMax yMax
    have heq : (fun s ↦ ψ s yMax) = fun s ↦ c + (-((tMax - s) ^ 2 / (2 * δ)) + -B s yMax) := by
      ext s; dsimp only [ψ, c]; ring
    rw [heq]
    exact (((hasDerivAt_const sMax c).add (h1.add h2.neg)).congr_deriv
      (by dsimp only [w]; rw [zero_add, ← sub_eq_add_neg])).deriv
  have hgrad_ψ : gradient (ψ sMax) yMax = ε⁻¹ • (xMax - yMax) - gradient (B sMax) yMax := by
    have h1 := hasGradientAt_neg_quad_space xMax ε yMax hε_pos.ne'
    have h2 := hasGradientAt_coneBarrier (x₁ := x₁) (t₀ := t₀) (T := T) (C := C) (σ := σ)
      (R := R) (γ := γ) (ν := ν) (β := β) (t := sMax) (x := yMax) hσ hcw_ne
    let c := v sMax yMax + ‖xMax - yMax‖ ^ 2 / (2 * ε) + B sMax yMax
    have heq : ψ sMax = fun y ↦ c + (-(‖xMax - y‖ ^ 2 / (2 * ε)) - B sMax y) := by
      ext y; dsimp only [ψ, c]; ring
    rw [heq]
    have hsub_f : HasFDerivAt (fun y ↦ -(‖xMax - y‖ ^ 2 / (2 * ε)) - B sMax y)
        (InnerProductSpace.toDual ℝ E (ε⁻¹ • (xMax - yMax) - gradient (B sMax) yMax)) yMax := by
      rw [map_sub, h2.gradient]
      exact h1.hasFDerivAt.sub h2.hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (((hasFDerivAt_const c yMax).add hsub_f).congr_fderiv (by simp))).gradient
  exact ⟨ψ, hψ_cd, hψ_touch, hdt_ψ, hgrad_ψ⟩

omit [ProperSpace E] in
private lemma le_on_cone_interior_finish {F : ℝ → E → ℝ → E → ℝ} {t₀ T : ℝ} {x₁ : E}
    {C R σ m M₀ γ ν β c_w c_t r_F r₀ r₁ ε r_x η_u η_v η_F c_B δ r_t : ℝ}
    {Ω : Set E} {u v : ℝ → E → ℝ} {ω : ℝ → ℝ}
    (ht₀T : t₀ < T) (hC : 0 ≤ C) (hσ : 0 < σ) (hm_pos : 0 < m) (hM₀_pos : 0 < M₀)
    (hγ_pos : 0 < γ) (hν_pos : 0 < ν) (hβ_pos : 0 < β)
    (hcw_pos : 0 < c_w) (hct_pos : 0 < c_t) (hcw_le : c_w ≤ ν / (2 * M₀ + 1))
    (hct_le : c_t ≤ β / (2 * M₀ + 1)) (hcB_pos : 0 < c_B)
    (hcB_eq : c_B = γ + ν * |C| / c_w ^ 2 + β / c_t ^ 2)
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hrx_lt : r_x < r₀) (hrt_lt : r_t < r₁)
    (hr₀_u : r₀ ≤ η_u) (hr₀_v : r₀ ≤ η_v) (hr₀_rf : r₀ ≤ r_F / 4)
    (hr₀_nu : r₀ ≤ r_F * c_w ^ 2 / (8 * ν + 1))
    (hr₁_u : r₁ ≤ η_u) (hr₁_v : r₁ ≤ η_v) (hr₁_F : r₁ ≤ η_F) (hr₁_cB : r₁ ≤ r_F / (8 * c_B))
    (hη_u_pos : 0 < η_u) (hη_v_pos : 0 < η_v) (hball_sub : closedBall x₁ R ⊆ Ω)
    (hu_bd : ∀ p ∈ Icc t₀ T ×ˢ closedBall x₁ R, |u p.1 p.2| ≤ M₀)
    (hv_bd : ∀ p ∈ Icc t₀ T ×ˢ closedBall x₁ R, |v p.1 p.2| ≤ M₀)
    (hη_u : ∀ p ∈ Icc t₀ T ×ˢ closedBall x₁ R, ∀ q ∈ Icc t₀ T ×ˢ closedBall x₁ R,
      dist p q < η_u → dist (u p.1 p.2) (u q.1 q.2) < m / 4)
    (hη_v : ∀ p ∈ Icc t₀ T ×ˢ closedBall x₁ R, ∀ q ∈ Icc t₀ T ×ˢ closedBall x₁ R,
      dist p q < η_v → dist (v p.1 p.2) (v q.1 q.2) < min (m / 4) (r_F / 8))
    (hη_F : ∀ p ∈ (Icc t₀ T ×ˢ closedBall x₁ R) ×ˢ
        (Icc (-M₀) M₀ ×ˢ closedBall (0 : E) (r_x / ε)),
      ∀ q ∈ (Icc t₀ T ×ˢ closedBall x₁ R) ×ˢ
        (Icc (-M₀) M₀ ×ˢ closedBall (0 : E) (r_x / ε)),
      dist p q < η_F → dist (F p.1.1 p.1.2 p.2.1 p.2.2) (F q.1.1 q.1.2 q.2.1 q.2.2) < γ / 2)
    (hr_F : ∀ ⦃a⦄, dist a 0 < r_F → dist (ω a) 0 < γ / 2)
    (hu_sub : IsBackwardHJSubsolutionOn F (Ioo t₀ T) Ω u)
    (hv_sup : IsBackwardHJSupersolutionOn F (Ioo t₀ T) Ω v)
    (hterm_R : ∀ x ∈ closedBall x₁ R, u T x ≤ v T x)
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r, |r| ≤ M₀ → ∀ α : ℝ, 0 ≤ α →
      F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖))
    {tMax sMax : ℝ} {xMax yMax : E}
    (htMax_Icc : tMax ∈ Icc t₀ T) (hxMax_ball : xMax ∈ closedBall x₁ R)
    (hsMax_Icc : sMax ∈ Icc t₀ T) (hyMax_ball : yMax ∈ closedBall x₁ R)
    (hct_x : c_t ≤ tMax - t₀) (hct_y : c_t ≤ sMax - t₀)
    (hcw_x : c_w ≤ coneWeight x₁ T C σ R tMax xMax)
    (hcw_y : c_w ≤ coneWeight x₁ T C σ R sMax yMax)
    (hmax : ∀ t s x y, t ∈ Icc t₀ T → x ∈ closedBall x₁ R →
      s ∈ Icc t₀ T → y ∈ closedBall x₁ R →
      c_t ≤ t - t₀ → c_t ≤ s - t₀ →
      c_w ≤ coneWeight x₁ T C σ R t x → c_w ≤ coneWeight x₁ T C σ R s y →
      u t x - v s y - ‖x - y‖ ^ 2 / (2 * ε) - (t - s) ^ 2 / (2 * δ) -
          coneBarrier x₁ t₀ T C σ R γ ν β t x - coneBarrier x₁ t₀ T C σ R γ ν β s y ≤
        u tMax xMax - v sMax yMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) -
          (tMax - sMax) ^ 2 / (2 * δ) - coneBarrier x₁ t₀ T C σ R γ ν β tMax xMax -
          coneBarrier x₁ t₀ T C σ R γ ν β sMax yMax)
    (hm_lt : m < u tMax xMax - v sMax yMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) -
      (tMax - sMax) ^ 2 / (2 * δ) - coneBarrier x₁ t₀ T C σ R γ ν β tMax xMax -
      coneBarrier x₁ t₀ T C σ R γ ν β sMax yMax)
    (hrx_def : r_x = Real.sqrt (4 * M₀ * ε)) (hrt_def : r_t = Real.sqrt (4 * M₀ * δ)) :
    False := by
  let w := coneWeight x₁ T C σ R
  let B := coneBarrier x₁ t₀ T C σ R γ ν β
  have hBx_nn : 0 ≤ B tMax xMax :=
    coneBarrier_nonneg htMax_Icc hγ_pos.le hν_pos.le hβ_pos.le (hcw_pos.trans_le hcw_x)
  have hBy_nn : 0 ≤ B sMax yMax :=
    coneBarrier_nonneg hsMax_Icc hγ_pos.le hν_pos.le hβ_pos.le (hcw_pos.trans_le hcw_y)
  have huv_bd : u tMax xMax - v sMax yMax ≤ 2 * M₀ := by
    have h1 := abs_le.mp (hu_bd (tMax, xMax) ⟨htMax_Icc, hxMax_ball⟩)
    have h2 := abs_le.mp (hv_bd (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩)
    linarith only [h1.2, h2.1]
  have hq1_nn : 0 ≤ ‖xMax - yMax‖ ^ 2 / (2 * ε) := by positivity
  have hq2_nn : 0 ≤ (tMax - sMax) ^ 2 / (2 * δ) := by positivity
  have hnorm_xy_le : ‖xMax - yMax‖ ≤ r_x := by
    have h1 : ‖xMax - yMax‖ ^ 2 ≤ 4 * M₀ * ε := by
      have : ‖xMax - yMax‖ ^ 2 / (2 * ε) ≤ 2 * M₀ := by
        linarith only [hm_lt, hm_pos, huv_bd, hq2_nn, hBx_nn, hBy_nn]
      exact (div_le_iff₀ (by positivity)).mp this |>.trans_eq (by ring)
    exact hrx_def ▸ Real.le_sqrt_of_sq_le h1
  have habs_ts_le : |tMax - sMax| ≤ r_t := by
    have h1 : (tMax - sMax) ^ 2 ≤ 4 * M₀ * δ := by
      have : (tMax - sMax) ^ 2 / (2 * δ) ≤ 2 * M₀ := by
        linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hBx_nn, hBy_nn]
      exact (div_le_iff₀ (by positivity)).mp this |>.trans_eq (by ring)
    simpa [hrt_def, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h1
  have hct_x_lt : c_t < tMax - t₀ := by
    by_contra hnot
    have hge := coneBarrier_ge_of_time_eq htMax_Icc hγ_pos.le hν_pos.le hM₀_pos hct_pos
      (hcw_pos.trans_le hcw_x) hct_le (le_antisymm (not_lt.mp hnot) hct_x)
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBy_nn, hge]
  have hct_y_lt : c_t < sMax - t₀ := by
    by_contra hnot
    have hge := coneBarrier_ge_of_time_eq hsMax_Icc hγ_pos.le hν_pos.le hM₀_pos hct_pos
      (hcw_pos.trans_le hcw_y) hct_le (le_antisymm (not_lt.mp hnot) hct_y)
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBx_nn, hge]
  have hcw_x_lt : c_w < w tMax xMax := by
    by_contra hnot
    have hge := coneBarrier_ge_of_weight_eq htMax_Icc hγ_pos.le hβ_pos.le hM₀_pos hcw_pos
      hcw_le (le_antisymm (not_lt.mp hnot) hcw_x)
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBy_nn, hge]
  have hcw_y_lt : c_w < w sMax yMax := by
    by_contra hnot
    have hge := coneBarrier_ge_of_weight_eq hsMax_Icc hγ_pos.le hβ_pos.le hM₀_pos hcw_pos
      hcw_le (le_antisymm (not_lt.mp hnot) hcw_y)
    linarith only [hm_lt, hm_pos, huv_bd, hq1_nn, hq2_nn, hBx_nn, hge]
  have htMax_lt_T : tMax < T := by
    by_contra hge
    have heq : tMax = T := le_antisymm htMax_Icc.2 (not_lt.mp hge)
    have hT_K₀ : (T, yMax) ∈ Icc t₀ T ×ˢ closedBall x₁ R := ⟨right_mem_Icc.mpr ht₀T.le, hyMax_ball⟩
    have hu_close : |u T xMax - u T yMax| < m / 4 := by
      have hd : dist (tMax, xMax) (T, yMax) < η_u := by
        rw [heq, Prod.dist_eq, dist_self, dist_eq_norm, max_lt_iff]
        exact ⟨hη_u_pos, hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_u)⟩
      simpa [heq, Real.dist_eq] using hη_u (tMax, xMax) ⟨htMax_Icc, hxMax_ball⟩ (T, yMax) hT_K₀ hd
    have hv_close : |v T yMax - v sMax yMax| < m / 4 := by
      have hd : dist (T, yMax) (sMax, yMax) < η_v := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
        exact ⟨by rw [← heq]; exact habs_ts_le.trans_lt (hrt_lt.trans_le hr₁_v), hη_v_pos⟩
      have hmin := hη_v (T, yMax) hT_K₀ (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩ hd
      exact (lt_min_iff.mp (by simpa [Real.dist_eq] using hmin)).1
    have hty_le := hterm_R yMax hyMax_ball
    have hu_eq : u tMax xMax = u T xMax := by rw [heq]
    linarith only [hm_lt, hm_pos, hq1_nn, hq2_nn, hBx_nn, hBy_nn,
      (abs_lt.mp hu_close).2, (abs_lt.mp hv_close).2, hty_le, hu_eq]
  have hsMax_lt_T : sMax < T := by
    by_contra hge
    have heq : sMax = T := le_antisymm hsMax_Icc.2 (not_lt.mp hge)
    have hT_K₀ : (T, xMax) ∈ Icc t₀ T ×ˢ closedBall x₁ R := ⟨right_mem_Icc.mpr ht₀T.le, hxMax_ball⟩
    have hu_close : |u tMax xMax - u T xMax| < m / 4 := by
      have hd : dist (tMax, xMax) (T, xMax) < η_u := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
        exact ⟨by rw [← heq]; exact habs_ts_le.trans_lt (hrt_lt.trans_le hr₁_u), hη_u_pos⟩
      simpa [Real.dist_eq] using hη_u (tMax, xMax) ⟨htMax_Icc, hxMax_ball⟩ (T, xMax) hT_K₀ hd
    have hv_close : |v T xMax - v T yMax| < m / 4 := by
      have hd : dist (T, xMax) (sMax, yMax) < η_v := by
        rw [heq, Prod.dist_eq, dist_self, dist_eq_norm, max_lt_iff]
        exact ⟨hη_v_pos, hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_v)⟩
      have hmin := hη_v (T, xMax) hT_K₀ (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩ hd
      exact (lt_min_iff.mp (by simpa [heq, Real.dist_eq] using hmin)).1
    have htx_le := hterm_R xMax hxMax_ball
    have hv_eq : v sMax yMax = v T yMax := by rw [heq]
    linarith only [hm_lt, hm_pos, hq1_nn, hq2_nn, hBx_nn, hBy_nn,
      (abs_lt.mp hu_close).2, (abs_lt.mp hv_close).2, htx_le, hv_eq]
  have htMax_Ioo : tMax ∈ Ioo t₀ T := ⟨by linarith only [hct_pos, hct_x_lt], htMax_lt_T⟩
  have hsMax_Ioo : sMax ∈ Ioo t₀ T := ⟨by linarith only [hct_pos, hct_y_lt], hsMax_lt_T⟩
  obtain ⟨φ, hφ_cd, hφ_touch, hdt_φ, hgrad_φ⟩ := coneTestAbove_spec
    (u := u) (yMax := yMax) (sMax := sMax) (γ := γ) (ν := ν) (β := β)
    hσ hC hcw_pos hct_pos hε_pos hδ_pos htMax_Ioo hball_sub hxMax_ball hct_x_lt hcw_x_lt
    (fun t x ht hx hct hcw ↦ by
      have hm := hmax t sMax x yMax ht hx hsMax_Icc hyMax_ball hct hct_y hcw hcw_y
      linarith only [hm])
  obtain ⟨ψ, hψ_cd, hψ_touch, hdt_ψ, hgrad_ψ⟩ := coneTestBelow_spec
    (v := v) (xMax := xMax) (tMax := tMax) (γ := γ) (ν := ν) (β := β)
    hσ hC hcw_pos hct_pos hε_pos hδ_pos hsMax_Ioo hball_sub hyMax_ball hct_y_lt hcw_y_lt
    (fun s y hs hy hct hcw ↦ by
      have hm := hmax tMax s xMax y htMax_Icc hxMax_ball hs hy hct_x hct hcw_x hcw
      linarith only [hm])
  have hsub_ineq := (isBackwardHJSubsolutionOn_iff.mp hu_sub) tMax xMax φ hφ_cd hφ_touch
  have hsup_ineq := (isBackwardHJSupersolutionOn_iff.mp hv_sup) sMax yMax ψ hψ_cd hψ_touch
  let p₀ : E := ε⁻¹ • (xMax - yMax)
  have hsp1 : |F tMax xMax (u tMax xMax) (gradient (φ tMax) xMax) - F tMax xMax (u tMax xMax) p₀| ≤
      C * (ν / w tMax xMax ^ 2) := by
    have h := hF_speed tMax htMax_Ioo xMax (hball_sub hxMax_ball) (u tMax xMax)
      (gradient (φ tMax) xMax) p₀
    have hg : ‖gradient (φ tMax) xMax - p₀‖ ≤ ν / w tMax xMax ^ 2 := by
      rw [hgrad_φ, add_sub_cancel_left]
      exact norm_gradient_coneBarrier_le hσ hν_pos.le (hcw_pos.trans_le hcw_x).ne'
    exact h.trans (mul_le_mul_of_nonneg_left hg hC)
  have hsp2 : |F sMax yMax (v sMax yMax) (gradient (ψ sMax) yMax) - F sMax yMax (v sMax yMax) p₀| ≤
      C * (ν / w sMax yMax ^ 2) := by
    have h := hF_speed sMax hsMax_Ioo yMax (hball_sub hyMax_ball) (v sMax yMax)
      (gradient (ψ sMax) yMax) p₀
    have hg : ‖gradient (ψ sMax) yMax - p₀‖ ≤ ν / w sMax yMax ^ 2 := by
      rw [hgrad_ψ, sub_sub_cancel_left, norm_neg]
      exact norm_gradient_coneBarrier_le hσ hν_pos.le (hcw_pos.trans_le hcw_y).ne'
    exact h.trans (mul_le_mul_of_nonneg_left hg hC)
  have hanti : F tMax xMax (u tMax xMax) p₀ ≤ F tMax xMax (v sMax yMax) p₀ :=
    hF_anti tMax htMax_Ioo xMax (hball_sub hxMax_ball) (v sMax yMax) (u tMax xMax) p₀
      (by linarith only [hm_lt, hm_pos, hq1_nn, hq2_nn, hBx_nn, hBy_nn])
  have hp₀_ball : p₀ ∈ closedBall (0 : E) (r_x / ε) := by
    rw [mem_closedBall, dist_zero_right]
    dsimp only [p₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hnorm_xy_le hε_pos.le
  have hF_time : |F tMax xMax (v sMax yMax) p₀ - F sMax xMax (v sMax yMax) p₀| < γ / 2 := by
    have h1 : ((tMax, xMax), (v sMax yMax, p₀)) ∈
        (Icc t₀ T ×ˢ closedBall x₁ R) ×ˢ (Icc (-M₀) M₀ ×ˢ closedBall (0 : E) (r_x / ε)) :=
      ⟨⟨htMax_Icc, hxMax_ball⟩, abs_le.mp (hv_bd (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩), hp₀_ball⟩
    have h2 : ((sMax, xMax), (v sMax yMax, p₀)) ∈
        (Icc t₀ T ×ˢ closedBall x₁ R) ×ˢ (Icc (-M₀) M₀ ×ˢ closedBall (0 : E) (r_x / ε)) :=
      ⟨⟨hsMax_Icc, hxMax_ball⟩, abs_le.mp (hv_bd (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩), hp₀_ball⟩
    have hd : dist ((tMax, xMax), (v sMax yMax, p₀)) ((sMax, xMax), (v sMax yMax, p₀)) < η_F := by
      have hmax0 : max |tMax - sMax| 0 = |tMax - sMax| := max_eq_left (abs_nonneg _)
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, dist_self,
        Real.dist_eq, max_self, hmax0, hmax0]
      exact habs_ts_le.trans_lt (hrt_lt.trans_le hr₁_F)
    simpa [Real.dist_eq] using
      hη_F ((tMax, xMax), (v sMax yMax, p₀)) h1 ((sMax, xMax), (v sMax yMax, p₀)) h2 hd
  have hself_max := hmax tMax tMax xMax xMax htMax_Icc hxMax_ball htMax_Icc hxMax_ball
    hct_x hct_x hcw_x hcw_x
  have hquad_B : ‖xMax - yMax‖ ^ 2 / (2 * ε) + (tMax - sMax) ^ 2 / (2 * δ) ≤
      (v tMax xMax - v sMax yMax) + (B tMax xMax - B sMax yMax) := by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at hself_max
    linarith only [hself_max]
  have hv_gap : |v tMax xMax - v sMax yMax| < r_F / 8 := by
    have hd : dist (tMax, xMax) (sMax, yMax) < η_v := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_lt_iff]
      exact ⟨habs_ts_le.trans_lt (hrt_lt.trans_le hr₁_v),
        hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_v)⟩
    have hmin := hη_v (tMax, xMax) ⟨htMax_Icc, hxMax_ball⟩ (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩ hd
    exact (lt_min_iff.mp (by simpa [Real.dist_eq] using hmin)).2
  have hB_gap : |B tMax xMax - B sMax yMax| < r_F / 4 := by
    have hB_le := coneBarrier_sub_abs_le (x₁ := x₁) (t₀ := t₀) (T := T) (C := C) (σ := σ) (R := R)
      hγ_pos.le hν_pos.le hβ_pos.le hcw_pos hct_pos hcw_x hcw_y hct_x hct_y
    have hB1 : ν * ‖xMax - yMax‖ / c_w ^ 2 < r_F / 8 := by
      have hr_x_nu : ‖xMax - yMax‖ * (8 * ν + 1) < r_F * c_w ^ 2 :=
        (lt_div_iff₀ (by positivity)).mp ((hnorm_xy_le.trans_lt hrx_lt).trans_le hr₀_nu)
      have h_mul : 8 * (ν * ‖xMax - yMax‖) < r_F * c_w ^ 2 := by
        calc 8 * (ν * ‖xMax - yMax‖) = ‖xMax - yMax‖ * (8 * ν) := by ring
          _ ≤ ‖xMax - yMax‖ * (8 * ν + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only) (norm_nonneg _)
          _ < r_F * c_w ^ 2 := hr_x_nu
      rw [div_lt_div_iff₀ (pow_pos hcw_pos 2) (by norm_num : (0 : ℝ) < 8)]
      linarith only [h_mul]
    have hB2 : c_B * |tMax - sMax| < r_F / 8 := by
      have hts_lt := (habs_ts_le.trans_lt hrt_lt).trans_le hr₁_cB
      calc c_B * |tMax - sMax| < c_B * (r_F / (8 * c_B)) := mul_lt_mul_of_pos_left hts_lt hcB_pos
        _ = r_F / 8 := by field_simp [hcB_pos.ne']
    have heq_rhs : γ * |tMax - sMax| + ν * (‖xMax - yMax‖ + |C| * |tMax - sMax|) / c_w ^ 2 +
        β * |tMax - sMax| / c_t ^ 2 = ν * ‖xMax - yMax‖ / c_w ^ 2 + c_B * |tMax - sMax| := by
      rw [hcB_eq]; ring
    linarith only [hB_le, heq_rhs, hB1, hB2]
  have harg_lt : |ε⁻¹ * ‖xMax - yMax‖ ^ 2 + ‖xMax - yMax‖| < r_F := by
    have hquad_eps : ε⁻¹ * ‖xMax - yMax‖ ^ 2 ≤
        2 * (|v tMax xMax - v sMax yMax| + |B tMax xMax - B sMax yMax|) := by
      have hle_abs : ‖xMax - yMax‖ ^ 2 / (2 * ε) ≤
          |v tMax xMax - v sMax yMax| + |B tMax xMax - B sMax yMax| :=
        by linarith only [hquad_B, hq2_nn, le_abs_self (v tMax xMax - v sMax yMax),
          le_abs_self (B tMax xMax - B sMax yMax)]
      have h2 := mul_le_mul_of_nonneg_left hle_abs (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [← div_eq_inv_mul] using h2.trans_eq' (by field_simp [hε_pos.ne'])
    have hrx_rf : ‖xMax - yMax‖ < r_F / 4 := hnorm_xy_le.trans_lt (hrx_lt.trans_le hr₀_rf)
    have hpos : 0 ≤ ε⁻¹ * ‖xMax - yMax‖ ^ 2 + ‖xMax - yMax‖ := by positivity
    rw [abs_of_nonneg hpos]
    linarith only [hquad_eps, hrx_rf, hv_gap, hB_gap]
  have hF_space : F sMax xMax (v sMax yMax) p₀ - F sMax yMax (v sMax yMax) p₀ < γ / 2 := by
    have hω_eval := hF_mod sMax hsMax_Ioo xMax (hball_sub hxMax_ball) yMax (hball_sub hyMax_ball)
      (v sMax yMax) (hv_bd (sMax, yMax) ⟨hsMax_Icc, hyMax_ball⟩) ε⁻¹ (inv_nonneg.mpr hε_pos.le)
    have hω_lt : ω (ε⁻¹ * ‖xMax - yMax‖ ^ 2 + ‖xMax - yMax‖) < γ / 2 := by
      have hd := hr_F (by simpa [Real.dist_eq] using harg_lt)
      exact (abs_lt.mp (by simpa [Real.dist_eq] using hd)).2
    simpa [p₀] using hω_eval.trans_lt hω_lt
  have hβ1_nn : 0 ≤ β / (tMax - t₀) ^ 2 := by positivity
  have hβ2_nn : 0 ≤ β / (sMax - t₀) ^ 2 := by positivity
  have hC1_eq : ν * C / w tMax xMax ^ 2 = C * (ν / w tMax xMax ^ 2) := by ring
  have hC2_eq : ν * C / w sMax yMax ^ 2 = C * (ν / w sMax yMax ^ 2) := by ring
  rw [hdt_φ] at hsub_ineq
  rw [hdt_ψ] at hsup_ineq
  linarith only [hsub_ineq, hsup_ineq, (abs_le.mp hsp1).2, (abs_le.mp hsp2).1, hanti,
    (abs_lt.mp hF_time).2, hF_space, hγ_pos, hβ1_nn, hβ2_nn, hC1_eq, hC2_eq]

private lemma le_on_cone_interior {F : ℝ → E → ℝ → E → ℝ} {t₀ T t₁ : ℝ} {x₁ : E} {C ρ : ℝ}
    {Ω : Set E} {u v : ℝ → E → ℝ} (ht₁ : t₁ ∈ Ioo t₀ T) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hΩ : closedBall x₁ (C * (T - t₁) + ρ) ⊆ Ω)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Ω))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Ω))
    (hu_sub : IsBackwardHJSubsolutionOn F (Ioo t₀ T) Ω u)
    (hv_sup : IsBackwardHJSupersolutionOn F (Ioo t₀ T) Ω v)
    (hterm : ∀ x ∈ closedBall x₁ (C * (T - t₁) + ρ), u T x ≤ v T x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ))
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    u t₁ x₁ ≤ v t₁ x₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = (u t₁ x₁ - v t₁ x₁) / 2 := ⟨_, rfl⟩
  have hm_pos : 0 < m := by rw [hm_def]; linarith only [hlt]
  obtain ⟨σ, hσ_def⟩ : ∃ σ : ℝ, σ = ρ / 4 := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσ_def]; positivity
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = C * (T - t₁) + ρ / 2 := ⟨_, rfl⟩
  have hR_lt : R < C * (T - t₁) + ρ := by rw [hR_def]; linarith only [hρ]
  let w : ℝ → E → ℝ := coneWeight x₁ T C σ R
  have hw₁_eq : w t₁ x₁ = σ := by
    simp only [w, coneWeight, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_sq hσ.le]
    rw [hR_def, hσ_def]; ring
  let K₀ : Set (ℝ × E) := Icc t₀ T ×ˢ closedBall x₁ R
  have hK₀_compact : IsCompact K₀ := isCompact_Icc.prod (isCompact_closedBall x₁ R)
  have hball_sub : closedBall x₁ R ⊆ Ω := (closedBall_subset_closedBall hR_lt.le).trans hΩ
  have hK₀_sub : K₀ ⊆ Icc t₀ T ×ˢ Ω := prod_mono Subset.rfl hball_sub
  have ht₁_K₀ : (t₁, x₁) ∈ K₀ :=
    ⟨⟨ht₁.1.le, ht₁.2.le⟩,
      mem_closedBall_self (by rw [hR_def]; positivity [sub_nonneg.mpr ht₁.2.le])⟩
  have hu_K₀ : ContinuousOn (fun p : ℝ × E ↦ u p.1 p.2) K₀ := hu_cont.mono hK₀_sub
  have hv_K₀ : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) K₀ := hv_cont.mono hK₀_sub
  obtain ⟨Mu, hMu⟩ := hK₀_compact.exists_bound_of_continuousOn hu_K₀
  obtain ⟨Mv, hMv⟩ := hK₀_compact.exists_bound_of_continuousOn hv_K₀
  obtain ⟨M₀, hM₀_def⟩ : ∃ M₀ : ℝ, M₀ = max (max Mu Mv) 1 := ⟨_, rfl⟩
  have hM₀_left : max Mu Mv ≤ M₀ := hM₀_def ▸ le_max_left _ 1
  have hM₀_one : 1 ≤ M₀ := hM₀_def ▸ le_max_right _ _
  have hM₀_pos : 0 < M₀ := by linarith only [hM₀_one]
  have hu_bd : ∀ p ∈ K₀, |u p.1 p.2| ≤ M₀ := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hMu p hp).trans ((le_max_left Mu Mv).trans hM₀_left)
  have hv_bd : ∀ p ∈ K₀, |v p.1 p.2| ≤ M₀ := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hMv p hp).trans ((le_max_right Mu Mv).trans hM₀_left)
  obtain ⟨γ, hγ_def⟩ : ∃ γ : ℝ, γ = m / (8 * (T - t₁)) := ⟨_, rfl⟩
  obtain ⟨ν, hν_def⟩ : ∃ ν : ℝ, ν = m * σ / 8 := ⟨_, rfl⟩
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = m * (t₁ - t₀) / 8 := ⟨_, rfl⟩
  have hγ_pos : 0 < γ := hγ_def ▸ div_pos hm_pos (mul_pos (by norm_num) (sub_pos.mpr ht₁.2))
  have hν_pos : 0 < ν := by rw [hν_def]; positivity
  have hβ_pos : 0 < β := hβ_def ▸ div_pos (mul_pos hm_pos (sub_pos.mpr ht₁.1)) (by norm_num)
  obtain ⟨c_w, hcw_def⟩ : ∃ c_w : ℝ, c_w = min σ (ν / (2 * M₀ + 1)) := ⟨_, rfl⟩
  obtain ⟨c_t, hct_def⟩ : ∃ c_t : ℝ, c_t = min (t₁ - t₀) (β / (2 * M₀ + 1)) := ⟨_, rfl⟩
  have hcw_pos : 0 < c_w := hcw_def ▸ lt_min hσ (div_pos hν_pos (by linarith only [hM₀_pos]))
  have hct_pos : 0 < c_t :=
    hct_def ▸ lt_min (sub_pos.mpr ht₁.1) (div_pos hβ_pos (by linarith only [hM₀_pos]))
  let B : ℝ → E → ℝ := coneBarrier x₁ t₀ T C σ R γ ν β
  let S : Set ((ℝ × E) × (ℝ × E)) :=
    {z | z.1 ∈ K₀ ∧ z.2 ∈ K₀ ∧ c_t ≤ z.1.1 - t₀ ∧ c_t ≤ z.2.1 - t₀ ∧
      c_w ≤ w z.1.1 z.1.2 ∧ c_w ≤ w z.2.1 z.2.2}
  have hS_compact : IsCompact S := by
    have hcl : IsClosed {z : (ℝ × E) × (ℝ × E) |
        c_t ≤ z.1.1 - t₀ ∧ c_t ≤ z.2.1 - t₀ ∧ c_w ≤ w z.1.1 z.1.2 ∧ c_w ≤ w z.2.1 z.2.2} := by
      have hc1 : Continuous (fun z : (ℝ × E) × (ℝ × E) ↦ z.1.1 - t₀) :=
        continuous_fst.fst.sub continuous_const
      have hc2 : Continuous (fun z : (ℝ × E) × (ℝ × E) ↦ z.2.1 - t₀) :=
        continuous_snd.fst.sub continuous_const
      have hw1 : Continuous (fun z : (ℝ × E) × (ℝ × E) ↦ w z.1.1 z.1.2) :=
        (coneWeight_continuous x₁ T C σ R).comp continuous_fst
      have hw2 : Continuous (fun z : (ℝ × E) × (ℝ × E) ↦ w z.2.1 z.2.2) :=
        (coneWeight_continuous x₁ T C σ R).comp continuous_snd
      exact (isClosed_le continuous_const hc1).inter ((isClosed_le continuous_const hc2).inter
        ((isClosed_le continuous_const hw1).inter (isClosed_le continuous_const hw2)))
    have hS_eq : S = (K₀ ×ˢ K₀) ∩ {z : (ℝ × E) × (ℝ × E) |
        c_t ≤ z.1.1 - t₀ ∧ c_t ≤ z.2.1 - t₀ ∧
        c_w ≤ w z.1.1 z.1.2 ∧ c_w ≤ w z.2.1 z.2.2} := by
      ext z; simp [S, and_assoc]
    rw [hS_eq]
    exact (hK₀_compact.prod hK₀_compact).inter_right hcl
  let z₁ : (ℝ × E) × (ℝ × E) := ((t₁, x₁), (t₁, x₁))
  have hz₁_mem : z₁ ∈ S :=
    ⟨ht₁_K₀, ht₁_K₀, hct_def ▸ min_le_left _ _, hct_def ▸ min_le_left _ _,
      hcw_def ▸ hw₁_eq ▸ min_le_left _ _, hcw_def ▸ hw₁_eq ▸ min_le_left _ _⟩
  obtain ⟨ω, hω_lim, hω_bd⟩ := hF_mod M₀ hM₀_pos.le
  obtain ⟨r_F, hr_F_pos, hr_F⟩ :=
    (Metric.tendsto_nhds_nhds.mp hω_lim) (γ / 2) (by linarith only [hγ_pos])
  have hu_uc := hK₀_compact.uniformContinuousOn_of_continuous hu_K₀
  have hv_uc := hK₀_compact.uniformContinuousOn_of_continuous hv_K₀
  obtain ⟨η_u, hη_u_pos, hη_u⟩ :=
    Metric.uniformContinuousOn_iff.mp hu_uc (m / 4) (by linarith only [hm_pos])
  obtain ⟨η_v, hη_v_pos, hη_v⟩ :=
    Metric.uniformContinuousOn_iff.mp hv_uc (min (m / 4) (r_F / 8))
      (lt_min (by linarith only [hm_pos]) (by positivity))
  obtain ⟨r₀, hr₀_def⟩ :
      ∃ r₀ : ℝ, r₀ = min η_u (min η_v (min (r_F / 4) (r_F * c_w ^ 2 / (8 * ν + 1)))) := ⟨_, rfl⟩
  have hr₀_pos : 0 < r₀ :=
    hr₀_def ▸ lt_min hη_u_pos
      (lt_min hη_v_pos (lt_min (by positivity) (div_pos (by positivity) (by positivity))))
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = r₀ ^ 2 / (8 * M₀) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  obtain ⟨r_x, hrx_def⟩ : ∃ r_x : ℝ, r_x = Real.sqrt (4 * M₀ * ε) := ⟨_, rfl⟩
  have hrx_lt : r_x < r₀ := by
    have h4 : 4 * M₀ * ε = r₀ ^ 2 / 2 := by rw [hε_def]; field_simp; ring
    rw [hrx_def, h4, Real.sqrt_lt' hr₀_pos]
    exact div_lt_self (sq_pos_of_pos hr₀_pos) one_lt_two
  let K_F : Set ((ℝ × E) × (ℝ × E)) := K₀ ×ˢ (Icc (-M₀) M₀ ×ˢ closedBall (0 : E) (r_x / ε))
  have hKF_compact : IsCompact K_F :=
    hK₀_compact.prod (isCompact_Icc.prod (isCompact_closedBall (0 : E) (r_x / ε)))
  have hF_uc := hKF_compact.uniformContinuousOn_of_continuous
    (hF_cont.mono (prod_mono hK₀_sub (subset_univ _)))
  obtain ⟨η_F, hη_F_pos, hη_F⟩ :=
    Metric.uniformContinuousOn_iff.mp hF_uc (γ / 2) (by linarith only [hγ_pos])
  obtain ⟨c_B, hcB_def⟩ : ∃ c_B : ℝ, c_B = γ + ν * |C| / c_w ^ 2 + β / c_t ^ 2 := ⟨_, rfl⟩
  have hcB_pos : 0 < c_B := by rw [hcB_def]; positivity
  obtain ⟨r₁, hr₁_def⟩ : ∃ r₁ : ℝ, r₁ = min η_u (min η_v (min η_F (r_F / (8 * c_B)))) :=
    ⟨_, rfl⟩
  have hr₁_pos : 0 < r₁ :=
    hr₁_def ▸ lt_min hη_u_pos (lt_min hη_v_pos (lt_min hη_F_pos (div_pos hr_F_pos (by positivity))))
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = r₁ ^ 2 / (8 * M₀) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  obtain ⟨r_t, hrt_def⟩ : ∃ r_t : ℝ, r_t = Real.sqrt (4 * M₀ * δ) := ⟨_, rfl⟩
  have hrt_lt : r_t < r₁ := by
    have h4 : 4 * M₀ * δ = r₁ ^ 2 / 2 := by rw [hδ_def]; field_simp; ring
    rw [hrt_def, h4, Real.sqrt_lt' hr₁_pos]
    exact div_lt_self (sq_pos_of_pos hr₁_pos) one_lt_two
  let Φ : (ℝ × E) × (ℝ × E) → ℝ := fun z ↦
    u z.1.1 z.1.2 - v z.2.1 z.2.2 - ‖z.1.2 - z.2.2‖ ^ 2 / (2 * ε) -
      (z.1.1 - z.2.1) ^ 2 / (2 * δ) - B z.1.1 z.1.2 - B z.2.1 z.2.2
  have hΦ_cont : ContinuousOn Φ S := by
    have hu_s : ContinuousOn (fun z : (ℝ × E) × (ℝ × E) ↦ u z.1.1 z.1.2) S :=
      hu_K₀.comp continuous_fst.continuousOn fun z hz ↦ hz.1
    have hv_s : ContinuousOn (fun z : (ℝ × E) × (ℝ × E) ↦ v z.2.1 z.2.2) S :=
      hv_K₀.comp continuous_snd.continuousOn fun z hz ↦ hz.2.1
    have hq1 : Continuous (fun z : (ℝ × E) × (ℝ × E) ↦ ‖z.1.2 - z.2.2‖ ^ 2 / (2 * ε)) :=
      ((continuous_fst.snd.sub continuous_snd.snd).norm.pow 2).div_const _
    have hq2 : Continuous (fun z : (ℝ × E) × (ℝ × E) ↦ (z.1.1 - z.2.1) ^ 2 / (2 * δ)) :=
      ((continuous_fst.fst.sub continuous_snd.fst).pow 2).div_const _
    have hB_aux (proj : (ℝ × E) × (ℝ × E) → ℝ × E) (hproj : Continuous proj)
        (hw_ne : ∀ z ∈ S, w (proj z).1 (proj z).2 ≠ 0)
        (ht_ne : ∀ z ∈ S, (proj z).1 - t₀ ≠ 0) :
        ContinuousOn (fun z ↦ B (proj z).1 (proj z).2) S :=
      (((continuous_const.mul (continuous_const.sub (continuous_fst.comp hproj))).continuousOn).add
        (continuousOn_const.mul
          (((coneWeight_continuous x₁ T C σ R).comp hproj).continuousOn.inv₀ hw_ne))).add
        (continuousOn_const.mul
          ((((continuous_fst.comp hproj).sub continuous_const)).continuousOn.inv₀ ht_ne))
    exact ((((hu_s.sub hv_s).sub hq1.continuousOn).sub hq2.continuousOn).sub
      (hB_aux Prod.fst continuous_fst (fun z hz ↦ (hcw_pos.trans_le hz.2.2.2.2.1).ne')
        (fun z hz ↦ (hct_pos.trans_le hz.2.2.1).ne'))).sub
      (hB_aux Prod.snd continuous_snd (fun z hz ↦ (hcw_pos.trans_le hz.2.2.2.2.2).ne')
        (fun z hz ↦ (hct_pos.trans_le hz.2.2.2.1).ne'))
  obtain ⟨zMax, hzMax_S, hzMax_max⟩ := hS_compact.exists_isMaxOn ⟨z₁, hz₁_mem⟩ hΦ_cont
  rcases zMax with ⟨⟨tMax, xMax⟩, ⟨sMax, yMax⟩⟩
  have hΦz₁ : m < Φ z₁ := by
    have h2B : 2 * B t₁ x₁ = 3 * m / 4 := by
      have hw' : coneWeight x₁ T C σ R t₁ x₁ = σ := hw₁_eq
      have hB1_eq : B t₁ x₁ = γ * (T - t₁) + ν / σ + β / (t₁ - t₀) := by
        dsimp only [B, coneBarrier]
        rw [hw', ← div_eq_mul_inv, ← div_eq_mul_inv]
      rw [hB1_eq]
      have hT : γ * (T - t₁) = m / 8 := by
        rw [hγ_def]; field_simp [(sub_pos.mpr ht₁.2).ne']
      have hw : ν / σ = m / 8 := by rw [hν_def]; field_simp [hσ.ne']
      have ht : β / (t₁ - t₀) = m / 8 := by
        rw [hβ_def]; field_simp [(sub_pos.mpr ht₁.1).ne']
      linarith only [hT, hw, ht]
    have hΦ_eq : Φ z₁ = u t₁ x₁ - v t₁ x₁ - 2 * B t₁ x₁ := by
      simp only [Φ, z₁, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sub_zero]; ring
    have huv_m : u t₁ x₁ - v t₁ x₁ = 2 * m := by rw [hm_def]; ring
    linarith only [h2B, hΦ_eq, huv_m, hm_pos]
  rcases hzMax_S with ⟨⟨htMax_Icc, hxMax_ball⟩, ⟨hsMax_Icc, hyMax_ball⟩,
    hct_x, hct_y, hcw_x, hcw_y⟩
  have hmax_pt : ∀ t s x y, t ∈ Icc t₀ T → x ∈ closedBall x₁ R →
      s ∈ Icc t₀ T → y ∈ closedBall x₁ R →
      c_t ≤ t - t₀ → c_t ≤ s - t₀ →
      c_w ≤ coneWeight x₁ T C σ R t x → c_w ≤ coneWeight x₁ T C σ R s y →
      u t x - v s y - ‖x - y‖ ^ 2 / (2 * ε) - (t - s) ^ 2 / (2 * δ) -
          coneBarrier x₁ t₀ T C σ R γ ν β t x - coneBarrier x₁ t₀ T C σ R γ ν β s y ≤
        u tMax xMax - v sMax yMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) -
          (tMax - sMax) ^ 2 / (2 * δ) - coneBarrier x₁ t₀ T C σ R γ ν β tMax xMax -
          coneBarrier x₁ t₀ T C σ R γ ν β sMax yMax := by
    intro t s x y ht hx hs hy hct1 hct2 hcw1 hcw2
    have hmem : ((t, x), (s, y)) ∈ S := ⟨⟨ht, hx⟩, ⟨hs, hy⟩, hct1, hct2, hcw1, hcw2⟩
    exact hzMax_max hmem
  have hm_lt_pt : m < u tMax xMax - v sMax yMax - ‖xMax - yMax‖ ^ 2 / (2 * ε) -
      (tMax - sMax) ^ 2 / (2 * δ) - coneBarrier x₁ t₀ T C σ R γ ν β tMax xMax -
      coneBarrier x₁ t₀ T C σ R γ ν β sMax yMax :=
    hΦz₁.trans_le (hzMax_max hz₁_mem)
  exact le_on_cone_interior_finish (ht₁.1.trans ht₁.2) hC hσ hm_pos hM₀_pos hγ_pos hν_pos hβ_pos
    hcw_pos hct_pos (hcw_def ▸ min_le_right _ _) (hct_def ▸ min_le_right _ _) hcB_pos hcB_def
    hε_pos hδ_pos hrx_lt hrt_lt
    (hr₀_def ▸ min_le_left _ _) (hr₀_def ▸ (min_le_right _ _).trans (min_le_left _ _))
    (hr₀_def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hr₀_def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hr₁_def ▸ min_le_left _ _) (hr₁_def ▸ (min_le_right _ _).trans (min_le_left _ _))
    (hr₁_def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hr₁_def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hη_u_pos hη_v_pos hball_sub hu_bd hv_bd hη_u hη_v hη_F hr_F hu_sub hv_sup
    (fun x hx ↦ hterm x (closedBall_subset_closedBall hR_lt.le hx)) hF_anti hF_speed hω_bd
    htMax_Icc hxMax_ball hsMax_Icc hyMax_ball hct_x hct_y hcw_x hcw_y hmax_pt hm_lt_pt
    hrx_def hrt_def

/-- **Finite-speed cone comparison principle (backward form)**: if `u` is a backward viscosity
subsolution and `v` is a backward viscosity supersolution of
$\partial_t w + F(t, x, w, \nabla_x w) = 0$ on `(t₀, T) ×ˢ Ω`, continuous on `[t₀, T] ×ˢ Ω`, with
`u T x ≤ v T x` on `closedBall x₁ (C * (T - t₁) + ρ) ⊆ Ω`, and `F` is continuous, antitone in `r`,
`C`-Lipschitz in `p`, and satisfies the spatial modulus bound, then `u t₁ x₁ ≤ v t₁ x₁`. -/
theorem le_on_cone_of_isBackwardHJSubsolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {t₀ T t₁ : ℝ} {x₁ : E} {C ρ : ℝ} {Ω : Set E} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (ht₁ : t₁ ∈ Icc t₀ T) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hΩ : closedBall x₁ (C * (T - t₁) + ρ) ⊆ Ω)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Ω))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Ω))
    (hu_sub : IsBackwardHJSubsolutionOn F (Ioo t₀ T) Ω u)
    (hv_sup : IsBackwardHJSupersolutionOn F (Ioo t₀ T) Ω v)
    (hterm : ∀ x ∈ closedBall x₁ (C * (T - t₁) + ρ), u T x ≤ v T x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ))
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    u t₁ x₁ ≤ v t₁ x₁ := by
  by_cases ht₁T : t₁ = T
  · subst ht₁T
    exact hterm x₁ (mem_closedBall_self (by rw [sub_self, mul_zero, zero_add]; exact hρ.le))
  by_cases ht₁₀ : t₁ = t₀
  · have hΩ₀ : closedBall x₁ (C * (T - t₀) + ρ) ⊆ Ω := ht₁₀ ▸ hΩ
    have hterm₀ : ∀ x ∈ closedBall x₁ (C * (T - t₀) + ρ), u T x ≤ v T x := ht₁₀ ▸ hterm
    rw [ht₁₀]
    let s : ℕ → ℝ := fun n ↦ t₀ + (T - t₀) / ((n : ℝ) + 2)
    have hs_Ioo : ∀ n, s n ∈ Ioo t₀ T := fun n ↦ by
      have hpos : 0 < (T - t₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₀T) (by positivity)
      have hle : (T - t₀) / ((n : ℝ) + 2) < T - t₀ :=
        div_lt_self (sub_pos.mpr ht₀T) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hs_le : ∀ n, u (s n) x₁ ≤ v (s n) x₁ := fun n ↦ by
      have hr_le : C * (T - s n) + ρ ≤ C * (T - t₀) + ρ := by
        gcongr; linarith [(hs_Ioo n).1]
      exact le_on_cone_interior (hs_Ioo n) hC hρ ((closedBall_subset_closedBall hr_le).trans hΩ₀)
        hu_cont hv_cont hu_sub hv_sup (fun x hx ↦ hterm₀ x (closedBall_subset_closedBall hr_le hx))
        hF_cont hF_anti hF_speed hF_mod
    have hs_lim : Tendsto (fun n ↦ (s n, x₁)) atTop (𝓝 (t₀, x₁)) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      have h0 : Tendsto s atTop (𝓝 t₀) := by
        simpa [s] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
      exact h0.prodMk_nhds tendsto_const_nhds
    have hrad_nn : 0 ≤ C * (T - t₀) + ρ := by
      have : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T.le
      positivity
    have hx₁_Ω : x₁ ∈ Ω := hΩ₀ (mem_closedBall_self hrad_nn)
    have hs_mem : ∀ n, (s n, x₁) ∈ Icc t₀ T ×ˢ Ω := fun n ↦
      ⟨Ioo_subset_Icc_self (hs_Ioo n), hx₁_Ω⟩
    have hu_t : Tendsto (fun n ↦ u (s n) x₁) atTop (𝓝 (u t₀ x₁)) :=
      (hu_cont (t₀, x₁) ⟨left_mem_Icc.mpr ht₀T.le, hx₁_Ω⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim (.of_forall hs_mem))
    have hv_t : Tendsto (fun n ↦ v (s n) x₁) atTop (𝓝 (v t₀ x₁)) :=
      (hv_cont (t₀, x₁) ⟨left_mem_Icc.mpr ht₀T.le, hx₁_Ω⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim (.of_forall hs_mem))
    exact le_of_tendsto_of_tendsto hu_t hv_t (.of_forall hs_le)
  · exact le_on_cone_interior ⟨lt_of_le_of_ne ht₁.1 (Ne.symm ht₁₀), lt_of_le_of_ne ht₁.2 ht₁T⟩
      hC hρ hΩ hu_cont hv_cont hu_sub hv_sup hterm hF_cont hF_anti hF_speed hF_mod

/-- **Finite-speed cone uniqueness (backward form)**: two backward viscosity solutions agreeing
on the terminal cone base `closedBall x₁ (C * (T - t₁) + ρ)` agree at `(t₁, x₁)`. -/
theorem eq_on_cone_of_isBackwardHJSolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {t₀ T t₁ : ℝ} {x₁ : E} {C ρ : ℝ} {Ω : Set E} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (ht₁ : t₁ ∈ Icc t₀ T) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hΩ : closedBall x₁ (C * (T - t₁) + ρ) ⊆ Ω)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Ω))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Ω))
    (hu_sol : IsBackwardHJSolutionOn F (Ioo t₀ T) Ω u)
    (hv_sol : IsBackwardHJSolutionOn F (Ioo t₀ T) Ω v)
    (hterm : ∀ x ∈ closedBall x₁ (C * (T - t₁) + ρ), u T x = v T x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ))
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    u t₁ x₁ = v t₁ x₁ :=
  le_antisymm
    (le_on_cone_of_isBackwardHJSubsolutionOn ht₀T ht₁ hC hρ hΩ hu_cont hv_cont
      (isBackwardHJSolutionOn_iff.mp hu_sol).1 (isBackwardHJSolutionOn_iff.mp hv_sol).2
      (fun x hx ↦ (hterm x hx).le) hF_cont hF_anti hF_speed hF_mod)
    (le_on_cone_of_isBackwardHJSubsolutionOn ht₀T ht₁ hC hρ hΩ hv_cont hu_cont
      (isBackwardHJSolutionOn_iff.mp hv_sol).1 (isBackwardHJSolutionOn_iff.mp hu_sol).2
      (fun x hx ↦ (hterm x hx).symm.le) hF_cont hF_anti hF_speed hF_mod)

/-- **Global comparison principle (backward form)** on `[t₀, T] × E`. -/
theorem le_of_isBackwardHJSubsolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {t₀ T : ℝ} {C : ℝ} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (hC : 0 ≤ C)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Set.univ))
    (hu_sub : IsBackwardHJSubsolutionOn F (Ioo t₀ T) Set.univ u)
    (hv_sup : IsBackwardHJSupersolutionOn F (Ioo t₀ T) Set.univ v)
    (hterm : ∀ x, u T x ≤ v T x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ))
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x y r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ≤ v t x := fun t ht x ↦
  le_on_cone_of_isBackwardHJSubsolutionOn ht₀T ht hC zero_lt_one (subset_univ _) hu_cont hv_cont
    hu_sub hv_sup (fun y _ ↦ hterm y) hF_cont (fun t ht x _ ↦ hF_anti t ht x)
    (fun t ht x _ ↦ hF_speed t ht x) (fun M hM ↦ by
      obtain ⟨ω, hω1, hω2⟩ := hF_mod M hM
      exact ⟨ω, hω1, fun t ht x _ y _ r hr α hα ↦ hω2 t ht x y r hr α hα⟩)

/-- **Global uniqueness (backward form)** on `[t₀, T] × E`. -/
theorem eq_of_isBackwardHJSolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {t₀ T : ℝ} {C : ℝ} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (hC : 0 ≤ C)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Set.univ))
    (hu_sol : IsBackwardHJSolutionOn F (Ioo t₀ T) Set.univ u)
    (hv_sol : IsBackwardHJSolutionOn F (Ioo t₀ T) Set.univ v)
    (hterm : ∀ x, u T x = v T x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ))
    (hF_anti : ∀ t ∈ Ioo t₀ T, ∀ x, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₂ p ≤ F t x r₁ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x y r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t x r (α • (x - y)) - F t y r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x = v t x := fun t ht x ↦
  le_antisymm
    (le_of_isBackwardHJSubsolutionOn ht₀T hC hu_cont hv_cont
      (isBackwardHJSolutionOn_iff.mp hu_sol).1 (isBackwardHJSolutionOn_iff.mp hv_sol).2
      (fun y ↦ (hterm y).le) hF_cont hF_anti hF_speed hF_mod t ht x)
    (le_of_isBackwardHJSubsolutionOn ht₀T hC hv_cont hu_cont
      (isBackwardHJSolutionOn_iff.mp hv_sol).1 (isBackwardHJSolutionOn_iff.mp hu_sol).2
      (fun y ↦ (hterm y).symm.le) hF_cont hF_anti hF_speed hF_mod t ht x)

private lemma image_sub_Ioo (t₀ T : ℝ) : (fun t ↦ t₀ + T - t) '' Ioo t₀ T = Ioo t₀ T := by
  ext s; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨by linarith, by linarith⟩,
    fun hs ↦ ⟨t₀ + T - s, ⟨by linarith, by linarith⟩, by ring⟩⟩

/-- **Finite-speed cone comparison principle (forward evolutionary form)** deduced via time
reversal. -/
theorem le_on_cone_of_isNonautEvolutiveHJSubsolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {t₀ T t₁ : ℝ} {x₁ : E} {C ρ : ℝ} {Ω : Set E} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (ht₁ : t₁ ∈ Icc t₀ T) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hΩ : closedBall x₁ (C * (t₁ - t₀) + ρ) ⊆ Ω)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Ω))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Ω))
    (hu_sub : IsNonautEvolutiveHJSubsolutionOn F (Ioo t₀ T) Ω u)
    (hv_sup : IsNonautEvolutiveHJSupersolutionOn F (Ioo t₀ T) Ω v)
    (hinit : ∀ x ∈ closedBall x₁ (C * (t₁ - t₀) + ρ), u t₀ x ≤ v t₀ x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ))
    (hF_mono : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₁ p ≤ F t x r₂ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t y r (α • (x - y)) - F t x r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    u t₁ x₁ ≤ v t₁ x₁ := by
  let T' : ℝ := t₀ + T
  let uRev : ℝ → E → ℝ := fun s x ↦ u (T' - s) x
  let vRev : ℝ → E → ℝ := fun s x ↦ v (T' - s) x
  let FRev : ℝ → E → ℝ → E → ℝ := fun s x r p ↦ -F (T' - s) x r p
  have hmaps_Icc : MapsTo (fun p : ℝ × E ↦ (T' - p.1, p.2)) (Icc t₀ T ×ˢ Ω) (Icc t₀ T ×ˢ Ω) :=
    fun p hp ↦
      ⟨⟨by dsimp only [T']; linarith [hp.1.2], by dsimp only [T']; linarith [hp.1.1]⟩, hp.2⟩
  have hcont_rev : Continuous (fun p : ℝ × E ↦ (T' - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have huRev_cont : ContinuousOn (Function.uncurry uRev) (Icc t₀ T ×ˢ Ω) :=
    hu_cont.comp hcont_rev.continuousOn hmaps_Icc
  have hvRev_cont : ContinuousOn (Function.uncurry vRev) (Icc t₀ T ×ˢ Ω) :=
    hv_cont.comp hcont_rev.continuousOn hmaps_Icc
  have huRev_sub : IsBackwardHJSubsolutionOn FRev (Ioo t₀ T) Ω uRev := by
    rw [isBackwardHJSubsolutionOn_iff_timeRev T', image_sub_Ioo]
    simpa [uRev, FRev] using hu_sub
  have hvRev_sup : IsBackwardHJSupersolutionOn FRev (Ioo t₀ T) Ω vRev := by
    rw [isBackwardHJSupersolutionOn_iff_timeRev T', image_sub_Ioo]
    simpa [vRev, FRev] using hv_sup
  have hFRev_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ FRev q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ) := by
    have hcomp : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F (T' - q.1.1) q.1.2 q.2.1 q.2.2)
        ((Icc t₀ T ×ˢ Ω) ×ˢ Set.univ) :=
      hF_cont.comp (hcont_rev.continuousOn.prodMap continuousOn_id)
        fun q hq ↦ ⟨hmaps_Icc hq.1, trivial⟩
    exact hcomp.neg
  have hs₁ : T' - t₁ ∈ Icc t₀ T :=
    ⟨by dsimp only [T']; linarith [ht₁.2], by dsimp only [T']; linarith [ht₁.1]⟩
  have hrad : T - (T' - t₁) = t₁ - t₀ := by dsimp only [T']; ring
  have hΩRev : closedBall x₁ (C * (T - (T' - t₁)) + ρ) ⊆ Ω := by rwa [hrad]
  have htermRev : ∀ x ∈ closedBall x₁ (C * (T - (T' - t₁)) + ρ), uRev T x ≤ vRev T x :=
    fun x hx ↦ by
      rw [hrad] at hx
      simpa [uRev, vRev, T'] using hinit x hx
  have hres := le_on_cone_of_isBackwardHJSubsolutionOn (F := FRev) (t₁ := T' - t₁) (x₁ := x₁)
    ht₀T hs₁ hC hρ hΩRev huRev_cont hvRev_cont huRev_sub hvRev_sup htermRev hFRev_cont
    (fun s hs x hx r₁ r₂ p hr ↦ neg_le_neg (hF_mono (T' - s)
      ⟨by dsimp only [T']; linarith [hs.2], by dsimp only [T']; linarith [hs.1]⟩ x hx r₁ r₂ p hr))
    (fun s hs x hx r p₁ p₂ ↦ by
      dsimp only [FRev]
      rw [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
      exact hF_speed (T' - s)
        ⟨by dsimp only [T']; linarith [hs.2], by dsimp only [T']; linarith [hs.1]⟩ x hx r p₁ p₂)
    (fun M hM ↦ by
      obtain ⟨ω, hω1, hω2⟩ := hF_mod M hM
      exact ⟨ω, hω1, fun s hs x hx y hy r hr α hα ↦ by
        have h' := hω2 (T' - s)
          ⟨by dsimp only [T']; linarith [hs.2], by dsimp only [T']; linarith [hs.1]⟩
          x hx y hy r hr α hα
        dsimp only [FRev]; linarith⟩)
  simpa [uRev, vRev, T'] using hres

/-- **Global comparison principle (forward evolutionary form)** on `[t₀, T] × E`. -/
theorem le_of_isNonautEvolutiveHJSubsolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {t₀ T : ℝ} {C : ℝ} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (hC : 0 ≤ C)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Set.univ))
    (hu_sub : IsNonautEvolutiveHJSubsolutionOn F (Ioo t₀ T) Set.univ u)
    (hv_sup : IsNonautEvolutiveHJSupersolutionOn F (Ioo t₀ T) Set.univ v)
    (hinit : ∀ x, u t₀ x ≤ v t₀ x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ))
    (hF_mono : ∀ t ∈ Ioo t₀ T, ∀ x, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₁ p ≤ F t x r₂ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x y r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t y r (α • (x - y)) - F t x r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ≤ v t x := fun t ht x ↦
  le_on_cone_of_isNonautEvolutiveHJSubsolutionOn ht₀T ht hC zero_lt_one (subset_univ _) hu_cont
    hv_cont hu_sub hv_sup (fun y _ ↦ hinit y) hF_cont (fun t ht x _ ↦ hF_mono t ht x)
    (fun t ht x _ ↦ hF_speed t ht x) (fun M hM ↦ by
      obtain ⟨ω, hω1, hω2⟩ := hF_mod M hM
      exact ⟨ω, hω1, fun t ht x _ y _ r hr α hα ↦ hω2 t ht x y r hr α hα⟩)

/-- **Global uniqueness (forward evolutionary form)** on `[t₀, T] × E`. -/
theorem eq_of_isNonautEvolutiveHJSolutionOn
    {F : ℝ → E → ℝ → E → ℝ} {t₀ T : ℝ} {C : ℝ} {u v : ℝ → E → ℝ}
    (ht₀T : t₀ < T) (hC : 0 ≤ C)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ Set.univ))
    (hu_sol : IsNonautEvolutiveHJSolutionOn F (Ioo t₀ T) Set.univ u)
    (hv_sol : IsNonautEvolutiveHJSolutionOn F (Ioo t₀ T) Set.univ v)
    (hinit : ∀ x, u t₀ x = v t₀ x)
    (hF_cont : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦ F q.1.1 q.1.2 q.2.1 q.2.2)
      ((Icc t₀ T ×ˢ Set.univ) ×ˢ Set.univ))
    (hF_mono : ∀ t ∈ Ioo t₀ T, ∀ x, ∀ r₁ r₂ p, r₁ ≤ r₂ → F t x r₁ p ≤ F t x r₂ p)
    (hF_speed : ∀ t ∈ Ioo t₀ T, ∀ x r p₁ p₂, |F t x r p₁ - F t x r p₂| ≤ C * ‖p₁ - p₂‖)
    (hF_mod : ∀ M : ℝ, 0 ≤ M → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t ∈ Ioo t₀ T, ∀ x y r, |r| ≤ M → ∀ α : ℝ, 0 ≤ α →
        F t y r (α • (x - y)) - F t x r (α • (x - y)) ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x = v t x := fun t ht x ↦
  le_antisymm
    (le_of_isNonautEvolutiveHJSubsolutionOn ht₀T hC hu_cont hv_cont
      (isNonautEvolutiveHJSolutionOn_iff.mp hu_sol).1
      (isNonautEvolutiveHJSolutionOn_iff.mp hv_sol).2
      (fun y ↦ (hinit y).le) hF_cont hF_mono hF_speed hF_mod t ht x)
    (le_of_isNonautEvolutiveHJSubsolutionOn ht₀T hC hv_cont hu_cont
      (isNonautEvolutiveHJSolutionOn_iff.mp hv_sol).1
      (isNonautEvolutiveHJSolutionOn_iff.mp hu_sol).2
      (fun y ↦ (hinit y).symm.le) hF_cont hF_mono hF_speed hF_mod t ht x)

end ConeComparison

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section ComparisonWitnesses

private noncomputable def fin1Unit : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)

private lemma norm_fin1Unit : ‖fin1Unit‖ = 1 := by
  have hsq : ‖fin1Unit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [fin1Unit]
  nlinarith [norm_nonneg fin1Unit]

/-- Positive comparison witness on `EuclideanSpace ℝ (Fin 1)`: distinct smooth transport solutions
of $\partial_t w - \langle e_0, \nabla_x w \rangle = 0$ satisfy `u 0 0 ≤ v 0 0` and
`IsBackwardHJSolutionOn`. -/
theorem exists_le_backwardHJSolutionOn_fin1 :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (u v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ u ∧
      IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ v ∧
      (∀ x, u 1 x ≤ v 1 x) ∧ u ≠ v ∧ u 0 0 ≤ v 0 0 := by
  let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ _ _ p ↦ -⟪fin1Unit, p⟫_ℝ
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ ⟪fin1Unit, x⟫_ℝ - (1 - t)
  let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ ⟪fin1Unit, x⟫_ℝ - (1 - t) + 1
  have hsol : ∀ c : ℝ, IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ
      (fun t x ↦ ⟪fin1Unit, x⟫_ℝ - (1 - t) + c) := fun c ↦ by
    have hcd : ContDiffOn ℝ 1
        (Function.uncurry fun t x ↦ ⟪fin1Unit, x⟫_ℝ - (1 - t) + c) (Ioo 0 1 ×ˢ Set.univ) :=
      ((((innerSL ℝ fin1Unit).contDiff.comp contDiff_snd).sub
        (contDiff_const.sub contDiff_fst)).add contDiff_const).contDiffOn
    rw [isBackwardHJSolutionOn_iff_classical (isOpen_Ioo.prod isOpen_univ) hcd]
    intro t _ x _
    have hd : deriv (fun τ ↦ ⟪fin1Unit, x⟫_ℝ - (1 - τ) + c) t = 1 := by
      have h1 : HasDerivAt (fun τ ↦ ⟪fin1Unit, x⟫_ℝ - (1 - τ) + c) 1 t := by
        simpa using ((hasDerivAt_const t ⟪fin1Unit, x⟫_ℝ).sub
          ((hasDerivAt_id t).const_sub 1)).add_const c
      exact h1.deriv
    have hg : gradient (fun y ↦ ⟪fin1Unit, y⟫_ℝ - (1 - t) + c) x = fin1Unit := by
      have h1 : HasFDerivAt (fun y ↦ ⟪fin1Unit, y⟫_ℝ - (1 - t) + c)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) fin1Unit) x := by
        refine (((innerSL ℝ fin1Unit).hasFDerivAt (x := x)).sub_const (1 - t)).add_const c
          |>.congr_fderiv ?_
        ext w; simp [InnerProductSpace.toDual_apply_apply]
      exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient
    simp [F, hd, hg, norm_fin1Unit]
  refine ⟨F, u, v, ?_, ?_, fun x ↦ by dsimp only [u, v]; linarith, ?_, ?_⟩
  · simpa [u] using hsol 0
  · exact hsol 1
  · intro h; have := congrFun (congrFun h 0) 0; simp [u, v] at this
  · dsimp only [u, v]; linarith

/-- Sharpness witness for terminal ordering: for `F ≡ 0`, constant solutions `u ≡ 1` and `v ≡ 0`
violate `u 1 ≤ v 1` and satisfy `¬ u 0 0 ≤ v 0 0`. -/
theorem not_le_backwardHJSolutionOn_of_terminal_violation_fin1 :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (u v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ u ∧
      IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ v ∧
      ¬ u 0 0 ≤ v 0 0 := by
  refine ⟨fun _ _ _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 0, ?_, ?_, by norm_num⟩
  · rw [isBackwardHJSolutionOn_iff_classical (isOpen_Ioo.prod isOpen_univ) contDiffOn_const]
    intro _ _ _ _; simp
  · rw [isBackwardHJSolutionOn_iff_classical (isOpen_Ioo.prod isOpen_univ) contDiffOn_const]
    intro _ _ _ _; simp

/-- Sharpness witness for cone radius: for `F(t, x, r, p) = ⟪fin1Unit, p⟫` (speed `C = 1`),
`u(t, x) = max 0 (⟪fin1Unit, x⟫ - t + 1 / 2)` is a backward viscosity solution on `(0, 1) × ℝ`
agreeing with `v ≡ 0` at `t = 1` on `closedBall 0 (1 / 2)` yet satisfying `¬ u 0 0 ≤ v 0 0`. -/
theorem not_le_backwardHJSolutionOn_of_speed_violation_fin1 :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (u v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ u ∧
      IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ v ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2), u 1 x ≤ v 1 x) ∧
      ¬ u 0 0 ≤ v 0 0 := by
  let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ _ _ p ↦ ⟪fin1Unit, p⟫_ℝ
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ max 0 (⟪fin1Unit, x⟫_ℝ - t + 1 / 2)
  have hu_char : ∀ t₀ x₀ τ, u (t₀ + τ) (x₀ + τ • fin1Unit) = u t₀ x₀ := fun t₀ x₀ τ ↦ by
    have hinner : ⟪fin1Unit, x₀ + τ • fin1Unit⟫_ℝ = ⟪fin1Unit, x₀⟫_ℝ + τ := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_fin1Unit]
      ring
    simp [u, hinner]
  have hchain : ∀ (φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
      deriv (fun τ ↦ φ (t₀ + τ) (x₀ + τ • fin1Unit)) 0 =
        deriv (fun t ↦ φ t x₀) t₀ + ⟪fin1Unit, gradient (φ t₀) x₀⟫_ℝ := fun φ t₀ x₀ hφ ↦ by
    have hdiff := hφ.differentiableAt one_ne_zero
    have hpath : HasDerivAt (fun τ : ℝ ↦ (t₀ + τ, x₀ + τ • fin1Unit)) (1, fin1Unit) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add t₀).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const fin1Unit).const_add x₀ |>.congr_deriv (by simp))
    have hlin_t : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    have hlin_x : HasFDerivAt (fun x ↦ (t₀, x)) (ContinuousLinearMap.inr ℝ ℝ _) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hdt : deriv (fun t ↦ φ t x₀) t₀ = fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, 0) := by
      simpa [Function.comp_def] using (hdiff.hasFDerivAt.comp_hasDerivAt t₀ hlin_t).deriv
    have hgx : ⟪fin1Unit, gradient (φ t₀) x₀⟫_ℝ =
        fderiv ℝ (Function.uncurry φ) (t₀, x₀) (0, fin1Unit) := by
      have hcomp : HasFDerivAt (φ t₀)
          ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 1)))) x₀ :=
        hdiff.hasFDerivAt.comp x₀ hlin_x
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
      simpa using ContinuousLinearMap.ext_iff.mp hcomp.fderiv fin1Unit
    have hdiff0 : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (t₀, x₀))
        (t₀ + (0 : ℝ), x₀ + (0 : ℝ) • fin1Unit) := by
      simpa using hdiff.hasFDerivAt
    have htot : deriv (fun τ ↦ φ (t₀ + τ) (x₀ + τ • fin1Unit)) 0 =
        fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, fin1Unit) := by
      simpa [Function.comp_def] using (hdiff0.comp_hasDerivAt 0 hpath).deriv
    rw [htot, hdt, hgx, ← map_add]
    simp
  have hu_sol : IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ u := by
    rw [isBackwardHJSolutionOn_iff]
    refine ⟨?_, ?_⟩
    · rw [isBackwardHJSubsolutionOn_iff]
      intro t₀ x₀ φ hφ ht
      rw [touchesEvoFromAboveOn_iff] at ht
      have hle0 := ht.2.2.2
      have ht_nhds : ∀ᶠ q in 𝓝 (t₀, x₀), u q.1 q.2 ≤ φ q.1 q.2 := by
        rwa [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht.1, ht.2.1⟩)]
          at hle0
      have hmin : IsLocalMin (fun τ ↦ φ (t₀ + τ) (x₀ + τ • fin1Unit)) 0 := by
        have hp_cont : Continuous (fun τ : ℝ ↦ (t₀ + τ, x₀ + τ • fin1Unit)) :=
          (continuous_const.add continuous_id).prodMk
            (continuous_const.add (continuous_id.smul continuous_const))
        have h0 : (t₀ + (0 : ℝ), x₀ + (0 : ℝ) • fin1Unit) = (t₀, x₀) := by simp
        filter_upwards [(hp_cont.continuousAt.tendsto.mono_right (by rw [h0])).eventually ht_nhds]
          with τ hτ
        have hle := (hu_char t₀ x₀ τ).symm.trans_le hτ
        simpa [ht.2.2.1] using hle
      have h0 : deriv (fun τ ↦ φ (t₀ + τ) (x₀ + τ • fin1Unit)) 0 = 0 := hmin.deriv_eq_zero
      rw [hchain φ t₀ x₀ hφ] at h0
      dsimp only [F]
      linarith
    · rw [isBackwardHJSupersolutionOn_iff]
      intro t₀ x₀ φ hφ ht
      rw [touchesEvoFromBelowOn_iff] at ht
      have hle0 := ht.2.2.2
      have ht_nhds : ∀ᶠ q in 𝓝 (t₀, x₀), φ q.1 q.2 ≤ u q.1 q.2 := by
        rwa [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht.1, ht.2.1⟩)]
          at hle0
      have hmax : IsLocalMax (fun τ ↦ φ (t₀ + τ) (x₀ + τ • fin1Unit)) 0 := by
        have hp_cont : Continuous (fun τ : ℝ ↦ (t₀ + τ, x₀ + τ • fin1Unit)) :=
          (continuous_const.add continuous_id).prodMk
            (continuous_const.add (continuous_id.smul continuous_const))
        have h0 : (t₀ + (0 : ℝ), x₀ + (0 : ℝ) • fin1Unit) = (t₀, x₀) := by simp
        filter_upwards [(hp_cont.continuousAt.tendsto.mono_right (by rw [h0])).eventually ht_nhds]
          with τ hτ
        have hle := hτ.trans_eq (hu_char t₀ x₀ τ)
        simpa [ht.2.2.1] using hle
      have h0 : deriv (fun τ ↦ φ (t₀ + τ) (x₀ + τ • fin1Unit)) 0 = 0 := hmax.deriv_eq_zero
      rw [hchain φ t₀ x₀ hφ] at h0
      dsimp only [F]
      linarith
  have hv_sol : IsBackwardHJSolutionOn F (Ioo 0 1) Set.univ (fun _ _ ↦ 0) := by
    rw [isBackwardHJSolutionOn_iff_classical (isOpen_Ioo.prod isOpen_univ) contDiffOn_const]
    intro _ _ _ _; simp [F]
  refine ⟨F, u, fun _ _ ↦ 0, hu_sol, hv_sol, fun x hx ↦ ?_, ?_⟩
  · have hnorm : ‖x‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hx
    have hinner : ⟪fin1Unit, x⟫_ℝ ≤ 1 / 2 :=
      (real_inner_le_norm fin1Unit x).trans (by rw [norm_fin1Unit, one_mul]; exact hnorm)
    exact max_le le_rfl (by linarith)
  · simp [u]

end ComparisonWitnesses

end TauCeti.PDE
