/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Radial Power Integrals, Ikehata–Onodera Oscillatory Lower Bounds, and 2D Cone Measure

This module develops Euclidean radial/shell power integrals, the Ikehata–Onodera oscillatory lower
bound for $\int_0^\infty e^{-r^2} \sin^2(t r^2) r^{-p}\,dr$, and a 2D directional cone measure
lower bound on $\mathbb{S}^1$:

1. **Radial, ball, and annulus power integrals on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`)**:
   - `MeasureTheory.integrableOn_ball_norm_rpow`,
     `MeasureTheory.integrableOn_closedBall_norm_rpow`, `MeasureTheory.integral_ball_norm_rpow`,
     `MeasureTheory.integral_closedBall_norm_rpow`: for $0 < R$ and $-n < \alpha$,
     `∫ x in Metric.closedBall 0 R, ‖x‖ ^ α = volume.toSphere.real univ * R ^ (n + α) / (n + α)`.
   - `MeasureTheory.integrableOn_annulus_radial`, `MeasureTheory.integral_annulus_radial`,
     `MeasureTheory.integrableOn_annulus_norm_rpow`, `MeasureTheory.integral_annulus_norm_rpow`,
     `MeasureTheory.integral_annulus_norm_rpow_of_add_eq_zero`: continuous radial shell integration
     and exact power integrals on `{x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` for both $n + \alpha \ne 0$ and
     $n + \alpha = 0$.
2. **Ikehata–Onodera oscillatory lower-bound integrals**:
   - `MeasureTheory.integrableOn_Ioi_exp_neg_sq_mul_sin_sq_div_rpow` for $0 \le p < 5$.
   - `MeasureTheory.integral_exp_neg_sq_mul_sin_sq_div_rpow_ge`: for $0 \le p < 5$ and
     $t \ge e$,
     `∫ r in Ioi 0, Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ p` is bounded below by
     `(Real.exp (-1) / 4) * ∫ r in Ioo (Real.sqrt (Real.pi / (4 * t))) 1, r ^ (-p)`.
   - Explicit lower bounds `≥ c * Real.log t` at $p = 1$ and `≥ c * t` at $p = 3$.
3. **2D unit-circle directional cone measure lower bound**:
   - `MeasureTheory.exists_pos_le_toSphere_abs_inner_ge_half_finTwo`: uniform positive lower
     bound on `volume.toSphere {ω : sphere 0 1 | 1 / 2 ≤ |⟪ω, u⟫_ℝ|}` for all unit vectors
     $u \in \mathbb{R}^2$.

## Main declarations

* `MeasureTheory.integrableOn_ball_norm_rpow`,
  `MeasureTheory.integrableOn_closedBall_norm_rpow`, `MeasureTheory.integral_ball_norm_rpow`,
  `MeasureTheory.integral_closedBall_norm_rpow`, `MeasureTheory.integrableOn_annulus_radial`,
  `MeasureTheory.integral_annulus_radial`, `MeasureTheory.integrableOn_annulus_norm_rpow`,
  `MeasureTheory.integral_annulus_norm_rpow`,
  `MeasureTheory.integral_annulus_norm_rpow_of_add_eq_zero`.
* `MeasureTheory.integrableOn_Ioi_exp_neg_sq_mul_sin_sq_div_rpow`,
  `MeasureTheory.integral_exp_neg_sq_mul_sin_sq_div_rpow_ge`,
  `MeasureTheory.integral_exp_neg_sq_mul_sin_sq_div_ge_log`,
  `MeasureTheory.exists_const_integral_exp_neg_sq_mul_sin_sq_div_ge_log`,
  `MeasureTheory.integral_exp_neg_sq_mul_sin_sq_div_cube_ge_mul`,
  `MeasureTheory.exists_const_integral_exp_neg_sq_mul_sin_sq_div_cube_ge`.
* `MeasureTheory.toSphere_abs_inner_ge_half_finTwo_ge`,
  `MeasureTheory.exists_pos_le_toSphere_abs_inner_ge_half_finTwo`.

## References

* Ryo Ikehata, *L^{2}-blowup estimates of the plate equation*, arXiv:2112.07142 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set Filter
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 4A: Radial, Ball, and Annulus Power Integrals -/

section RadialIntegrals

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩

private lemma volume_restrict_closedBall_eq_ball {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (closedBall 0 R) =
      volume.restrict (ball 0 R) := by
  have hnt := nontrivial_euclideanSpace_of_one_le hn
  refine Measure.restrict_congr_set ?_
  have hs : volume (sphere (0 : EuclideanSpace ℝ (Fin n)) R) = 0 :=
    Measure.addHaar_sphere volume 0 R
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 R ⊆ sphere 0 R := by
    intro x hx
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hx
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm hx.1 hx.2
  exact ae_eq_set.mpr ⟨measure_mono_null hsub hs,
    measure_mono_null (fun _ hx ↦ hx.2 (ball_subset_closedBall hx.1)) measure_empty⟩

private lemma integrableOn_Ioo_rpow_mul_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : -(n : ℝ) < α)
    (R : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (n - 1) * s ^ α) (Ioo 0 R) volume := by
  have hpow : -1 < ((n : ℝ) - 1 + α) := by linarith
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ ((n : ℝ) - 1 + α)) (Ioo 0 R) volume := by
    rcases le_or_gt R 0 with hR | hR
    · rw [Ioo_eq_empty_of_le hR]
      exact integrableOn_empty
    · have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) hpow
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le] at h
      exact h
  refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  have hs0 : 0 < s := hs.1
  rw [← Real.rpow_natCast s (n - 1), Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hs0]

/-- Integrability of `x ↦ ‖x‖ ^ α` on `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R` for
`1 ≤ n` and `-(n : ℝ) < α`. -/
theorem integrableOn_ball_norm_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : -(n : ℝ) < α) (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) (ball 0 R) volume := by
  have hnt := nontrivial_euclideanSpace_of_one_le hn
  have hbridge := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
    (f := fun s : ℝ ↦ s ^ α) (c := (0 : EuclideanSpace ℝ (Fin n))) (r := R)
  simp only [sub_zero, finrank_euclideanSpace_fin, smul_eq_mul] at hbridge
  exact hbridge.mpr (integrableOn_Ioo_rpow_mul_rpow hn hα R)

/-- Integrability of `x ↦ ‖x‖ ^ α` on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R` for
`1 ≤ n` and `-(n : ℝ) < α`. -/
theorem integrableOn_closedBall_norm_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : -(n : ℝ) < α)
    (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) (closedBall 0 R) volume := by
  rw [IntegrableOn, volume_restrict_closedBall_eq_ball hn R]
  exact integrableOn_ball_norm_rpow hn hα R

/-- Exact integral of `x ↦ ‖x‖ ^ α` over the open ball `Metric.ball 0 R` in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) for `0 < R` and `-(n : ℝ) < α`. -/
theorem integral_ball_norm_rpow {n : ℕ} (hn : 1 ≤ n) {R α : ℝ} (hR : 0 < R)
    (hα : -(n : ℝ) < α) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖x‖ ^ α =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        R ^ ((n : ℝ) + α) / ((n : ℝ) + α) := by
  have hnt := nontrivial_euclideanSpace_of_one_le hn
  have hint := integrableOn_ball_norm_rpow hn hα R
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin]
  have hinner : ∀ s ∈ Ioo (0 : ℝ) R,
      s ^ (n - 1) • ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ ^ α
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
          s ^ ((n : ℝ) - 1 + α) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ ^ α = s ^ α := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
    simp_rw [hnorm, integral_const, smul_eq_mul, ← Real.rpow_natCast s (n - 1),
      Nat.cast_sub hn, Nat.cast_one]
    rw [← mul_assoc, mul_comm (s ^ ((n : ℝ) - 1)), mul_assoc, ← Real.rpow_add hs0]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  have hexp : (n : ℝ) - 1 + α + 1 = (n : ℝ) + α := by ring
  rw [hexp, mul_div_assoc]

/-- Exact integral of `x ↦ ‖x‖ ^ α` over `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R`
(`1 ≤ n`) for `0 < R` and `-(n : ℝ) < α`. -/
theorem integral_closedBall_norm_rpow {n : ℕ} (hn : 1 ≤ n) {R α : ℝ} (hR : 0 < R)
    (hα : -(n : ℝ) < α) :
    ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖x‖ ^ α =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        R ^ ((n : ℝ) + α) / ((n : ℝ) + α) := by
  rw [volume_restrict_closedBall_eq_ball hn R]
  exact integral_ball_norm_rpow hn hR hα

/-- A continuous radial function `x ↦ g ‖x‖` is integrable on the closed shell
`{x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}`. -/
theorem integrableOn_annulus_radial {n : ℕ} {r₁ r₂ : ℝ} (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc r₁ r₂)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} volume := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hclosed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hcompact : IsCompact A :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r₂ 0)).of_isClosed_subset hclosed
      fun x hx ↦ mem_closedBall_zero_iff.mpr (hx.2.trans (le_max_left _ _))
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) A :=
    hg.comp continuous_norm.continuousOn fun _ hx ↦ hx
  exact hcont.integrableOn_compact hcompact

/-- Exact radial integration formula on a closed shell `{x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) for `0 < r₁ ≤ r₂`. -/
theorem integral_annulus_radial {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc r₁ r₂)) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, g ‖x‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        ∫ r in r₁..r₂, r ^ (n - 1) * g r := by
  have hnt := nontrivial_euclideanSpace_of_one_le hn
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hint_ind : Integrable (A.indicator (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖)) volume :=
    (integrableOn_annulus_radial g hg).integrable_indicator hA_meas
  rw [← integral_indicator hA_meas, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_ind,
    finrank_euclideanSpace_fin]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (n - 1) • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          A.indicator (fun x ↦ g ‖x‖) (r • (u : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
          (Icc r₁ r₂).indicator (fun r ↦ r ^ (n - 1) * g r) r := by
    intro r (hr : 0 < r)
    have hnorm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := fun u ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
    by_cases hmem : r ∈ Icc r₁ r₂
    · have hA_mem : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          r • (u : EuclideanSpace ℝ (Fin n)) ∈ A := fun u ↦ by
        simp only [A, mem_ofPred_eq, hnorm u]
        exact hmem
      simp_rw [indicator_of_mem (hA_mem _), hnorm _, indicator_of_mem hmem, integral_const,
        smul_eq_mul]
      ring
    · have hA_not : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          r • (u : EuclideanSpace ℝ (Fin n)) ∉ A := fun u hu ↦ by
        simp only [A, mem_ofPred_eq, hnorm u] at hu
        exact hmem hu
      simp_rw [indicator_of_notMem (hA_not _), indicator_of_notMem hmem]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    setIntegral_indicator measurableSet_Icc,
    show Ioi (0 : ℝ) ∩ Icc r₁ r₂ = Icc r₁ r₂ from
      Set.inter_eq_right.mpr (fun _ hr ↦ hr₁.trans_le hr.1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr₁₂]

/-- Power functions `x ↦ ‖x‖ ^ α` are integrable on any closed shell `{x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}`
with `0 < r₁` for every exponent `α : ℝ`. -/
theorem integrableOn_annulus_norm_rpow {n : ℕ} {r₁ r₂ α : ℝ} (hr₁ : 0 < r₁) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α)
      {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} volume :=
  integrableOn_annulus_radial (fun r ↦ r ^ α)
    (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (hr₁.trans_le hr.1).ne')

/-- Exact integral of `x ↦ ‖x‖ ^ α` over the shell `{x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` (`0 < r₁ ≤ r₂`)
in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) when `(n : ℝ) + α ≠ 0`. -/
theorem integral_annulus_norm_rpow {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ α : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ ≤ r₂) (hα : (n : ℝ) + α ≠ 0) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, ‖x‖ ^ α =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        (r₂ ^ ((n : ℝ) + α) - r₁ ^ ((n : ℝ) + α)) / ((n : ℝ) + α) := by
  have hg : ContinuousOn (fun r : ℝ ↦ r ^ α) (Icc r₁ r₂) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (hr₁.trans_le hr.1).ne'
  rw [integral_annulus_radial hn hr₁ hr₁₂ hg]
  have hcongr : ∫ r in r₁..r₂, r ^ (n - 1) * r ^ α = ∫ r in r₁..r₂, r ^ ((n : ℝ) - 1 + α) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hr₁₂] at hr
    have hr0 : 0 < r := hr₁.trans_le hr.1
    rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hr0]
  have hzero : (0 : ℝ) ∉ uIcc r₁ r₂ := by
    rw [uIcc_of_le hr₁₂]
    exact fun h ↦ not_le.mpr hr₁ h.1
  rw [hcongr, integral_rpow (Or.inr ⟨fun h ↦ hα (by linarith), hzero⟩)]
  have hexp : (n : ℝ) - 1 + α + 1 = (n : ℝ) + α := by ring
  rw [hexp, mul_div_assoc]

/-- Critical logarithmic shell integral: when `(n : ℝ) + α = 0`,
`∫ x in {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, ‖x‖ ^ α = volume.toSphere.real univ * Real.log (r₂ / r₁)`. -/
theorem integral_annulus_norm_rpow_of_add_eq_zero {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ α : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hα : (n : ℝ) + α = 0) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, ‖x‖ ^ α =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        Real.log (r₂ / r₁) := by
  have hg : ContinuousOn (fun r : ℝ ↦ r ^ α) (Icc r₁ r₂) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (hr₁.trans_le hr.1).ne'
  rw [integral_annulus_radial hn hr₁ hr₁₂ hg]
  have hcongr : ∫ r in r₁..r₂, r ^ (n - 1) * r ^ α = ∫ r in r₁..r₂, r⁻¹ := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hr₁₂] at hr
    have hr0 : 0 < r := hr₁.trans_le hr.1
    rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hr0,
      show (n : ℝ) - 1 + α = -1 by linarith, Real.rpow_neg_one]
  rw [hcongr, integral_inv_of_pos hr₁ (hr₁.trans_le hr₁₂)]

end RadialIntegrals

/-! ### Section 4B: Ikehata–Onodera Oscillatory Lower-Bound Integrals -/

section IkehataOnodera

/-- Integrability of `r ↦ exp (-r ^ 2) * (sin (t * r ^ 2)) ^ 2 / r ^ p` on `(0, ∞)` for
`0 ≤ p < 5`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_sin_sq_div_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp5 : p < 5)
    (t : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ p)
      (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hr ↦ lt_or_ge r 1 |>.imp (fun h ↦ ⟨hr, h⟩) id,
      fun h ↦ h.elim And.left (lt_of_lt_of_le zero_lt_one)⟩
  rw [hsplit]
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ p) volume :=
    (((Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
      ((Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.pow 2))).pow 2)).measurable.div
        (measurable_id.pow_const p)).aestronglyMeasurable
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun r : ℝ ↦ t ^ 2 * r ^ (4 - p)) (Ioo 0 1) volume := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := 4 - p) (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
      exact h.const_mul (t ^ 2)
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    have hnonneg : 0 ≤ Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ p := by positivity
    rw [Real.norm_of_nonneg hnonneg, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
    have hexp : Real.exp (-r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsin : (Real.sin (t * r ^ 2)) ^ 2 ≤ (t * r ^ 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t * r ^ 2)), ← sq_abs (t * r ^ 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    calc Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 * r ^ (-p)
        ≤ 1 * (t * r ^ 2) ^ 2 * r ^ (-p) := by gcongr
      _ = t ^ 2 * (r ^ (4 : ℝ) * r ^ (-p)) := by
          rw [one_mul, mul_pow, show (r ^ 2) ^ 2 = r ^ (4 : ℝ) by norm_cast; ring]
          ring
      _ = t ^ 2 * r ^ (4 - p) := by rw [← Real.rpow_add hr0, sub_eq_add_neg]
  · have hdom : IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2)) (Ici 1) volume :=
      (integrable_exp_neg_mul_sq zero_lt_one).congr (ae_of_all _ fun r ↦ by
        simp only [neg_one_mul]) |>.integrableOn
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r (hr : 1 ≤ r)
    have hnonneg : 0 ≤ Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ p := by positivity
    rw [Real.norm_of_nonneg hnonneg, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have hsin : (Real.sin (t * r ^ 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hrp : 1 ≤ r ^ p := Real.one_le_rpow hr hp0
    calc Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2
        ≤ Real.exp (-r ^ 2) * 1 := by gcongr
      _ ≤ Real.exp (-r ^ 2) * r ^ p := by gcongr

private lemma sin_sq_ge_half_of_mem_Ioo {k : ℕ} {u : ℝ}
    (hu1 : (k : ℝ) * π + π / 4 < u) (hu2 : u < (k : ℝ) * π + 3 * π / 4) :
    (1 / 2 : ℝ) ≤ (Real.sin u) ^ 2 := by
  let θ : ℝ := u - (k : ℝ) * π
  have hsin : (Real.sin u) ^ 2 = (Real.sin θ) ^ 2 := by
    have hu_eq : u = θ + (k : ℝ) * π := by dsimp [θ]; ring
    have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hu_eq, Real.sin_add_nat_mul_pi, mul_pow, hneg1, one_mul]
  rw [hsin, ← Real.cos_sub_pi_div_two]
  have hθ_abs : |θ - π / 2| ≤ π / 4 := abs_le.mpr ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hcos : Real.cos (π / 4) ≤ Real.cos (θ - π / 2) := by
    rw [← Real.cos_abs (θ - π / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ_abs
  have hcos_pos : 0 ≤ Real.cos (π / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsq : (Real.cos (π / 4)) ^ 2 ≤ (Real.cos (θ - π / 2)) ^ 2 :=
    pow_le_pow_left₀ hcos_pos hcos 2
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two] at hsq
  linarith

private lemma intervalIntegral_rpow_neg_eq_rescaled {p t α β : ℝ} (ht : 0 < t)
    (hα : 0 < α) (hαβ : α ≤ β) :
    ∫ r in Real.sqrt (α / t)..Real.sqrt (β / t), r ^ (-p) =
      (1 / 2 : ℝ) * t ^ ((p - 1) / 2) * ∫ u in α..β, u ^ (-(p + 1) / 2) := by
  let x := Real.sqrt (α / t)
  let y := Real.sqrt (β / t)
  have hx0 : 0 < x := Real.sqrt_pos.mpr (div_pos hα ht)
  have hy0 : 0 < y := Real.sqrt_pos.mpr (div_pos (hα.trans_le hαβ) ht)
  have hxy : x ≤ y := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hαβ ht.le)
  have hx_sq : x ^ 2 = α / t := Real.sq_sqrt (div_pos hα ht).le
  have hy_sq : y ^ 2 = β / t := Real.sq_sqrt (div_pos (hα.trans_le hαβ) ht).le
  have h0xy : (0 : ℝ) ∉ uIcc x y := by rw [uIcc_of_le hxy]; exact fun h ↦ not_le.mpr hx0 h.1
  have h0αβ : (0 : ℝ) ∉ uIcc α β := by rw [uIcc_of_le hαβ]; exact fun h ↦ not_le.mpr hα h.1
  by_cases hp1 : p = 1
  · subst hp1
    have hpow1 : -((1 : ℝ) + 1) / 2 = (-1 : ℝ) := by norm_num
    have hx_inv : ∫ r in x..y, r ^ (-1 : ℝ) = Real.log (y / x) := by
      simp_rw [Real.rpow_neg_one]
      exact integral_inv_of_pos hx0 hy0
    have hα_inv : ∫ u in α..β, u ^ (-((1 : ℝ) + 1) / 2) = Real.log (β / α) := by
      rw [hpow1]
      simp_rw [Real.rpow_neg_one]
      exact integral_inv_of_pos hα (hα.trans_le hαβ)
    rw [hx_inv, hα_inv, sub_self, zero_div, Real.rpow_zero, mul_one]
    have hlog : Real.log (β / α) = 2 * Real.log (y / x) := by
      have hsq : β / α = (y / x) ^ 2 := by
        rw [div_pow, hx_sq, hy_sq]
        field_simp [ht.ne', hα.ne']
      rw [hsq, Real.log_pow, Nat.cast_ofNat]
    linarith
  · have h1p : -p + 1 ≠ 0 := fun h ↦ hp1 (by linarith)
    have h2p : -(p + 1) / 2 + 1 ≠ 0 := fun h ↦ hp1 (by linarith)
    rw [integral_rpow (Or.inr ⟨fun h ↦ h1p (by linarith), h0xy⟩),
      integral_rpow (Or.inr ⟨fun h ↦ h2p (by linarith), h0αβ⟩)]
    have hx_pow : x ^ (-p + 1) = (α / t) ^ ((1 - p) / 2) := by
      rw [← Real.sqrt_sq hx0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg x), hx_sq]
      congr 1
      ring
    have hy_pow : y ^ (-p + 1) = (β / t) ^ ((1 - p) / 2) := by
      rw [← Real.sqrt_sq hy0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg y), hy_sq]
      congr 1
      ring
    have hdivα : (α / t) ^ ((1 - p) / 2) = t ^ ((p - 1) / 2) * α ^ (-(p + 1) / 2 + 1) := by
      rw [Real.div_rpow hα.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_comm]
      congr 1 <;> congr 1 <;> ring
    have hdivβ : (β / t) ^ ((1 - p) / 2) = t ^ ((p - 1) / 2) * β ^ (-(p + 1) / 2 + 1) := by
      rw [Real.div_rpow (hα.trans_le hαβ).le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_comm]
      congr 1 <;> congr 1 <;> ring
    rw [hx_pow, hy_pow, hdivα, hdivβ]
    have hden : -(p + 1) / 2 + 1 = (-p + 1) / 2 := by ring
    rw [hden]
    field_simp [h1p]

private lemma intervalIntegral_rpow_paired_ge {p t : ℝ} (hp0 : 0 ≤ p) (ht : Real.pi / 4 ≤ t) :
    let u : ℕ → ℝ := fun k ↦ (k : ℝ) * π + π / 4
    let v : ℕ → ℝ := fun k ↦ (k : ℝ) * π + 3 * π / 4
    let N : ℕ := Nat.floor (t / π) + 1
    (1 / 2 : ℝ) * ∫ u0 in (π / 4)..t, u0 ^ (-(p + 1) / 2) ≤
      ∑ k ∈ Finset.range N,
        ∫ u0 in (min (u k) t)..(min (v k) t), u0 ^ (-(p + 1) / 2) := by
  intro u v N
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  let w : ℝ → ℝ := fun x ↦ x ^ (-(p + 1) / 2)
  have hu_le_v (k : ℕ) : u k ≤ v k := by dsimp [u, v]; linarith [Real.pi_pos]
  have hv_le_u (k : ℕ) : v k ≤ u (k + 1) := by
    dsimp [u, v]; push_cast; linarith [Real.pi_pos]
  have hu0 : min (u 0) t = π / 4 := by
    dsimp [u]; simp [min_eq_left (by linarith : π / 4 ≤ t)]
  have huN : min (u N) t = t := by
    have hlt : t / π < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (t / π)
    have ht_lt : t < (N : ℝ) * π := (div_lt_iff₀ Real.pi_pos).mp hlt
    have hle : t ≤ u N := by dsimp [u]; linarith [Real.pi_pos]
    exact min_eq_right hle
  have hanti : AntitoneOn w (Ioi 0) := fun x (hx : 0 < x) y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have hw_cont : ContinuousOn w (Ioi 0) :=
    continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'
  have hint_range : ∀ a b : ℝ, π / 4 ≤ a → a ≤ b → b ≤ t →
      IntervalIntegrable w volume a b := fun a b ha hab _ ↦
    (hw_cont.mono fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      exact lt_of_lt_of_le (by positivity) (ha.trans hx.1)).intervalIntegrable
  have hpair (k : ℕ) :
      ∫ u0 in (min (v k) t)..(min (u (k + 1)) t), w u0 ≤
        ∫ u0 in (min (u k) t)..(min (v k) t), w u0 := by
    rcases le_or_gt t (v k) with htv | htv
    · rw [min_eq_right htv, min_eq_right (htv.trans (hv_le_u k)), intervalIntegral.integral_same]
      refine intervalIntegral.integral_nonneg (min_le_right _ _) fun x hx ↦ ?_
      have hx_pos : 0 ≤ x := le_trans (le_min (by
        dsimp [u]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by positivity)) ht_pos.le)
        hx.1
      exact Real.rpow_nonneg hx_pos _
    · have hmin_v : min (v k) t = v k := min_eq_left htv.le
      have hmin_u : min (u k) t = u k := min_eq_left ((hu_le_v k).trans htv.le)
      have hmin_u1_ge : v k ≤ min (u (k + 1)) t := le_min (hv_le_u k) htv.le
      have hmin_u1_le : min (u (k + 1)) t ≤ u (k + 1) := min_le_left _ _
      rw [hmin_v, hmin_u]
      have huk_pos : 0 < u k :=
        add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by positivity)
      have hvk_pos : 0 < v k := huk_pos.trans_le (hu_le_v k)
      have hle1 : ∫ u0 in (v k)..(min (u (k + 1)) t), w u0 ≤
          ∫ u0 in (v k)..(u (k + 1)), w u0 := by
        have hint : IntervalIntegrable w volume (v k) (u (k + 1)) :=
          (hw_cont.mono fun x hx ↦ by
            rw [uIcc_of_le (hv_le_u k)] at hx
            exact hvk_pos.trans_le hx.1).intervalIntegrable
        refine intervalIntegral.integral_mono_interval (le_refl _) hmin_u1_ge hmin_u1_le ?_ hint
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact Real.rpow_nonneg (hvk_pos.le.trans hx.1.le) _
      have hshift : ∫ u0 in (v k)..(u (k + 1)), w u0 =
          ∫ u0 in (u k)..(v k), w (u0 + π / 2) := by
        have hcomp := intervalIntegral.integral_comp_add_right (a := u k) (b := v k) w (π / 2)
        have h1 : u k + π / 2 = v k := by dsimp [u, v]; ring
        have h2 : v k + π / 2 = u (k + 1) := by dsimp [u, v]; push_cast; ring
        rw [h1, h2] at hcomp
        exact hcomp.symm
      have hle2 : ∫ u0 in (u k)..(v k), w (u0 + π / 2) ≤ ∫ u0 in (u k)..(v k), w u0 := by
        have hi1 : IntervalIntegrable (fun u0 ↦ w (u0 + π / 2)) volume (u k) (v k) :=
          (hw_cont.comp (continuous_id.add continuous_const).continuousOn
            fun x hx ↦ by
              rw [uIcc_of_le (hu_le_v k)] at hx
              have hx0 : 0 < x := huk_pos.trans_le hx.1
              change 0 < x + π / 2
              linarith [Real.pi_pos]).intervalIntegrable
        have hi2 : IntervalIntegrable w volume (u k) (v k) :=
          (hw_cont.mono fun x hx ↦ by
            rw [uIcc_of_le (hu_le_v k)] at hx
            exact huk_pos.trans_le hx.1).intervalIntegrable
        refine intervalIntegral.integral_mono_on (hu_le_v k) hi1 hi2 fun x hx ↦ ?_
        have hx0 : 0 < x := huk_pos.trans_le hx.1
        exact hanti hx0 (mem_Ioi.mpr (by linarith [Real.pi_pos])) (by linarith [Real.pi_pos])
      exact hle1.trans (hshift.trans_le hle2)
  have htel : ∀ m : ℕ, min (u m) t ≤ t →
      ∫ u0 in (π / 4)..(min (u m) t), w u0 =
        ∑ k ∈ Finset.range m,
          ((∫ u0 in (min (u k) t)..(min (v k) t), w u0) +
            (∫ u0 in (min (v k) t)..(min (u (k + 1)) t), w u0)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hu0, intervalIntegral.integral_same, Finset.range_zero, Finset.sum_empty]
    | succ m ih =>
      intro hm1
      have hum_pos : π / 4 ≤ min (u m) t := le_min (by
        dsimp [u]
        exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)) ht
      have hvm_pos : π / 4 ≤ min (v m) t := hum_pos.trans (min_le_min_right t (hu_le_v m))
      have hi_left := hint_range (π / 4) (min (u m) t) le_rfl hum_pos (min_le_right _ _)
      have hi_mid := hint_range (min (u m) t) (min (v m) t) hum_pos
        (min_le_min_right t (hu_le_v m)) (min_le_right _ _)
      have hi_right := hint_range (min (v m) t) (min (u (m + 1)) t) hvm_pos
        (min_le_min_right t (hv_le_u m)) hm1
      rw [Finset.sum_range_succ, ← ih (min_le_right _ _), ← add_assoc,
        intervalIntegral.integral_add_adjacent_intervals hi_left hi_mid,
        intervalIntegral.integral_add_adjacent_intervals (hi_left.trans hi_mid) hi_right]
  have htotal := htel N (min_le_right _ _)
  rw [huN, Finset.sum_add_distrib] at htotal
  have hsum_le : ∑ k ∈ Finset.range N, ∫ u0 in (min (v k) t)..(min (u (k + 1)) t), w u0 ≤
      ∑ k ∈ Finset.range N, ∫ u0 in (min (u k) t)..(min (v k) t), w u0 :=
    Finset.sum_le_sum fun k _ ↦ hpair k
  linarith

/-- **Ikehata–Onodera oscillatory lower-bound integral**: for `0 ≤ p < 5` and `t ≥ Real.exp 1`,
`∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ p` is bounded below by
`(Real.exp (-1) / 4) * ∫ r in Ioo (Real.sqrt (Real.pi / (4 * t))) 1, r ^ (-p)`. -/
theorem integral_exp_neg_sq_mul_sin_sq_div_rpow_ge {p : ℝ} (hp0 : 0 ≤ p) (hp5 : p < 5)
    {t : ℝ} (ht : Real.exp 1 ≤ t) :
    (Real.exp (-1) / 4) * ∫ r in Ioo (Real.sqrt (Real.pi / (4 * t))) 1, r ^ (-p) ≤
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ p := by
  have ht_pi : π / 4 ≤ t := by
    have h1 : π / 4 < 1 := by linarith [Real.pi_lt_four]
    have h2 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos Real.pi_pos (by norm_num)) ht_pi
  let F : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ p
  have hF_int : IntegrableOn F (Ioi 0) volume :=
    integrableOn_Ioi_exp_neg_sq_mul_sin_sq_div_rpow hp0 hp5 t
  have hF_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ F r := fun r (hr : 0 < r) ↦ by dsimp [F]; positivity
  have hF_cont : ContinuousOn F (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
      ((Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.pow 2))).pow 2)).continuousOn.div
        (continuousOn_id.rpow_const fun r (hr : 0 < r) ↦ Or.inl hr.ne')
        fun r (hr : 0 < r) ↦ (Real.rpow_pos_of_pos hr p).ne'
  let r₀ := Real.sqrt (π / (4 * t))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₀_le_one : r₀ ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one (by positivity)]
    linarith
  have hIoc_sub : Ioc r₀ 1 ⊆ Ioi (0 : ℝ) := fun r hr ↦ hr₀_pos.trans hr.1
  have hge_int : ∫ r in r₀..1, F r ≤ ∫ r in Ioi (0 : ℝ), F r := by
    rw [intervalIntegral.integral_of_le hr₀_le_one]
    exact setIntegral_mono_set hF_int (ae_restrict_of_forall_mem measurableSet_Ioi hF_nn)
      (ae_of_all _ fun r hr ↦ hIoc_sub hr)
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) * π + π / 4
  let v : ℕ → ℝ := fun k ↦ (k : ℝ) * π + 3 * π / 4
  let N : ℕ := Nat.floor (t / π) + 1
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (min (u k) t / t)
  let b : ℕ → ℝ := fun k ↦ Real.sqrt (min (v k) t / t)
  have ha0 : a 0 = r₀ := by
    dsimp [a, u, r₀]
    rw [Nat.cast_zero, zero_mul, zero_add, min_eq_left ht_pi]
    ring_nf
  have haN : a N = 1 := by
    have hlt : t / π < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (t / π)
    have ht_lt : t < (N : ℝ) * π := (div_lt_iff₀ Real.pi_pos).mp hlt
    dsimp [a, u]
    rw [min_eq_right (by linarith [Real.pi_pos]), div_self ht_pos.ne', Real.sqrt_one]
  have ha_le_b (k : ℕ) : a k ≤ b k := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (min_le_min_right t ?_) ht_pos.le)
    dsimp [u, v]
    linarith [Real.pi_pos]
  have hb_le_a (k : ℕ) : b k ≤ a (k + 1) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (min_le_min_right t ?_) ht_pos.le)
    dsimp [u, v]
    push_cast
    linarith [Real.pi_pos]
  have ha_pos (k : ℕ) : 0 < a k := by
    refine Real.sqrt_pos.mpr (div_pos (lt_min ?_ ht_pos) ht_pos)
    dsimp [u]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by positivity)
  have ha0_le (k : ℕ) : a 0 ≤ a k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans ((ha_le_b k).trans (hb_le_a k))
  have hb_le_one (k : ℕ) : b k ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one ht_pos]
    exact min_le_right _ _
  have hF_ii : ∀ x y : ℝ, 0 < x → x ≤ y → IntervalIntegrable F volume x y := fun x y hx hxy ↦
    (hF_cont.mono fun r hr ↦ by
      rw [uIcc_of_le hxy] at hr
      exact hx.trans_le hr.1).intervalIntegrable
  have hF_tel : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∫ r in (a k)..(b k), F r ≤
      ∫ r in (a 0)..(a m), F r := by
    intro m
    induction m with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, intervalIntegral.integral_same]
    | succ m ih =>
      have hi_left := hF_ii (a 0) (a m) (ha_pos 0) (ha0_le m)
      have hi_mid := hF_ii (a m) (b m) (ha_pos m) (ha_le_b m)
      have hi_right := hF_ii (b m) (a (m + 1)) ((ha_pos m).trans_le (ha_le_b m)) (hb_le_a m)
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (hi_left.trans hi_mid) hi_right).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals hi_left hi_mid).symm
      have hnonneg : 0 ≤ ∫ r in (b m)..(a (m + 1)), F r :=
        intervalIntegral.integral_nonneg (hb_le_a m) fun r hr ↦
          hF_nn r (((ha_pos m).trans_le (ha_le_b m)).trans_le hr.1)
      rw [Finset.sum_range_succ, hsplit1, hsplit2]
      linarith
  have hpiece (k : ℕ) :
      (Real.exp (-1) / 2) * ∫ r in (a k)..(b k), r ^ (-p) ≤ ∫ r in (a k)..(b k), F r := by
    rcases (ha_le_b k).eq_or_lt with hab | hab
    · rw [hab, intervalIntegral.integral_same, intervalIntegral.integral_same, mul_zero]
    · have hu_lt : u k < t := by
        by_contra hnot
        push Not at hnot
        have hmin1 : min (u k) t = t := min_eq_right hnot
        have hmin2 : min (v k) t = t :=
          min_eq_right (hnot.trans (by dsimp [u, v]; linarith [Real.pi_pos]))
        have heq : a k = b k := by dsimp [a, b]; rw [hmin1, hmin2]
        exact hab.ne heq
      have ha_sq : a k ^ 2 = u k / t := by
        dsimp [a]
        rw [min_eq_left hu_lt.le, Real.sq_sqrt]
        exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)
          (by positivity)) ht_pos.le
      have hb_sq : b k ^ 2 = min (v k) t / t := by
        dsimp [b]
        rw [Real.sq_sqrt (div_nonneg (le_min (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
          Real.pi_pos.le) (by positivity)) ht_pos.le) ht_pos.le)]
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      have hpow_int : IntegrableOn (fun r : ℝ ↦ (Real.exp (-1) / 2) * r ^ (-p))
          (Ioo (a k) (b k)) volume := by
        have hcont : ContinuousOn (fun r : ℝ ↦ (Real.exp (-1) / 2) * r ^ (-p))
            (Icc (a k) (b k)) :=
          continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
            Or.inl ((ha_pos k).trans_le hr.1).ne')
        exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hF_Ioo : IntegrableOn F (Ioo (a k) (b k)) volume :=
        (hF_ii (a k) (b k) (ha_pos k) hab.le).1.mono_set Ioo_subset_Ioc_self
      refine setIntegral_mono_on hpow_int hF_Ioo measurableSet_Ioo fun r hr ↦ ?_
      have hr_pos : 0 < r := (ha_pos k).trans hr.1
      have hr_le1 : r ≤ 1 := hr.2.le.trans (hb_le_one k)
      have hexp : Real.exp (-1) ≤ Real.exp (-r ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hr_pos])
      have hsq_lo : a k ^ 2 < r ^ 2 := by nlinarith [ha_pos k, hr.1]
      have hsq_hi : r ^ 2 < b k ^ 2 := by nlinarith [hr_pos, hr.2]
      have hu1 : u k < t * r ^ 2 := by
        calc u k = t * (a k ^ 2) := by rw [ha_sq]; field_simp [ht_pos.ne']
          _ < t * r ^ 2 := by gcongr
      have hu2 : t * r ^ 2 < v k := by
        calc t * r ^ 2 < t * (b k ^ 2) := by gcongr
          _ = min (v k) t := by rw [hb_sq]; field_simp [ht_pos.ne']
          _ ≤ v k := min_le_left _ _
      have hsin : (1 / 2 : ℝ) ≤ (Real.sin (t * r ^ 2)) ^ 2 := sin_sq_ge_half_of_mem_Ioo hu1 hu2
      have hrp : 0 ≤ r ^ (-p) := Real.rpow_nonneg hr_pos.le _
      have hF_eq : F r = Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 * r ^ (-p) := by
        dsimp [F]
        rw [div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
      rw [hF_eq]
      calc (Real.exp (-1) / 2) * r ^ (-p) = (Real.exp (-1) * (1 / 2)) * r ^ (-p) := by ring
        _ ≤ (Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2) * r ^ (-p) := by gcongr
  have hsum_F := hF_tel N
  rw [ha0, haN] at hsum_F
  have hsum_piece :
      (Real.exp (-1) / 2) * ∑ k ∈ Finset.range N, ∫ r in (a k)..(b k), r ^ (-p) ≤
        ∑ k ∈ Finset.range N, ∫ r in (a k)..(b k), F r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hpiece k
  have hsum_rescaled :
      ∑ k ∈ Finset.range N, ∫ r in (a k)..(b k), r ^ (-p) =
        (1 / 2 : ℝ) * t ^ ((p - 1) / 2) *
          ∑ k ∈ Finset.range N, ∫ u0 in (min (u k) t)..(min (v k) t), u0 ^ (-(p + 1) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : 0 < min (u k) t := lt_min (by dsimp [u]; positivity) ht_pos
    have h2 : min (u k) t ≤ min (v k) t :=
      min_le_min_right t (by dsimp [u, v]; linarith [Real.pi_pos])
    exact intervalIntegral_rpow_neg_eq_rescaled ht_pos h1 h2
  have hpaired := intervalIntegral_rpow_paired_ge hp0 ht_pi
  have hfull_rescaled :
      ∫ r in r₀..1, r ^ (-p) =
        (1 / 2 : ℝ) * t ^ ((p - 1) / 2) * ∫ u0 in (π / 4)..t, u0 ^ (-(p + 1) / 2) := by
    have h := intervalIntegral_rpow_neg_eq_rescaled (p := p) ht_pos (α := π / 4) (β := t)
      (by positivity) ht_pi
    have hr0_eq : Real.sqrt (π / 4 / t) = r₀ := by
      dsimp [r₀]; ring_nf
    have h1_eq : Real.sqrt (t / t) = 1 := by
      rw [div_self ht_pos.ne', Real.sqrt_one]
    rwa [hr0_eq, h1_eq] at h
  have hIoo_eq : ∫ r in Ioo r₀ 1, r ^ (-p) = ∫ r in r₀..1, r ^ (-p) := by
    rw [intervalIntegral.integral_of_le hr₀_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hIoo_eq]
  have htpow_nn : 0 ≤ (1 / 2 : ℝ) * t ^ ((p - 1) / 2) := by positivity
  calc (Real.exp (-1) / 4) * ∫ r in r₀..1, r ^ (-p)
      = (Real.exp (-1) / 2) *
          ((1 / 2 : ℝ) * t ^ ((p - 1) / 2) *
            ((1 / 2 : ℝ) * ∫ u0 in (π / 4)..t, u0 ^ (-(p + 1) / 2))) := by
        rw [hfull_rescaled]; ring
    _ ≤ (Real.exp (-1) / 2) *
          ((1 / 2 : ℝ) * t ^ ((p - 1) / 2) *
            ∑ k ∈ Finset.range N, ∫ u0 in (min (u k) t)..(min (v k) t), u0 ^ (-(p + 1) / 2)) := by
        gcongr
    _ = (Real.exp (-1) / 2) * ∑ k ∈ Finset.range N, ∫ r in (a k)..(b k), r ^ (-p) := by
        rw [hsum_rescaled]
    _ ≤ ∑ k ∈ Finset.range N, ∫ r in (a k)..(b k), F r := hsum_piece
    _ ≤ ∫ r in r₀..1, F r := hsum_F
    _ ≤ ∫ r in Ioi (0 : ℝ), F r := hge_int

/-- Explicit logarithmic lower bound at `p = 1`: for all `t ≥ Real.exp 1`,
`(Real.exp (-1) / 8) * Real.log t` is at most
`∫ r in Ioi 0, Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r`. -/
theorem integral_exp_neg_sq_mul_sin_sq_div_ge_log {t : ℝ} (ht : Real.exp 1 ≤ t) :
    (Real.exp (-1) / 8) * Real.log t ≤
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r := by
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hr₀_pos : 0 < Real.sqrt (π / (4 * t)) := Real.sqrt_pos.mpr (by positivity)
  have hr₀_le : Real.sqrt (π / (4 * t)) ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one (by positivity)]
    have : π / 4 < 1 := by linarith [Real.pi_lt_four]
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hbase := integral_exp_neg_sq_mul_sin_sq_div_rpow_ge (p := 1) zero_le_one (by norm_num) ht
  simp only [Real.rpow_one] at hbase
  have hlog_eval : ∫ r in Ioo (Real.sqrt (π / (4 * t))) 1, r ^ (-1 : ℝ) =
      (1 / 2 : ℝ) * Real.log (4 * t / π) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀_le]
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos hr₀_pos zero_lt_one, one_div, Real.log_inv]
    have hsq : 4 * t / π = (Real.sqrt (π / (4 * t)))⁻¹ ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, ht_pos.ne']
    rw [hsq, Real.log_pow, Real.log_inv, Nat.cast_ofNat]
    ring
  have hlog_ge : (1 / 2 : ℝ) * Real.log t ≤ (1 / 2 : ℝ) * Real.log (4 * t / π) := by
    have hle : t ≤ 4 * t / π := by
      rw [le_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_lt_four]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log ht_pos hle) (by norm_num)
  calc (Real.exp (-1) / 8) * Real.log t
      = (Real.exp (-1) / 4) * ((1 / 2 : ℝ) * Real.log t) := by ring
    _ ≤ (Real.exp (-1) / 4) * ((1 / 2 : ℝ) * Real.log (4 * t / π)) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    _ = (Real.exp (-1) / 4) * ∫ r in Ioo (Real.sqrt (π / (4 * t))) 1, r ^ (-1 : ℝ) := by
        rw [hlog_eval]
    _ ≤ _ := hbase

/-- Existential form of the `p = 1` logarithmic oscillatory lower bound. -/
theorem exists_const_integral_exp_neg_sq_mul_sin_sq_div_ge_log :
    ∃ c > 0, ∀ t : ℝ, Real.exp 1 ≤ t →
      c * Real.log t ≤
        ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r :=
  ⟨Real.exp (-1) / 8, by positivity, fun _ ht ↦ integral_exp_neg_sq_mul_sin_sq_div_ge_log ht⟩

/-- Explicit linear lower bound at `p = 3`: for all `t ≥ Real.exp 1`,
`(Real.exp (-1) / (4 * Real.pi)) * t` is at most
`∫ r in Ioi 0, Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ 3`. -/
theorem integral_exp_neg_sq_mul_sin_sq_div_cube_ge_mul {t : ℝ} (ht : Real.exp 1 ≤ t) :
    (Real.exp (-1) / (4 * π)) * t ≤
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ 3 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hr₀_pos : 0 < Real.sqrt (π / (4 * t)) := Real.sqrt_pos.mpr (by positivity)
  have hr₀_le : Real.sqrt (π / (4 * t)) ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one (by positivity)]
    have : π / 4 < 1 := by linarith [Real.pi_lt_four]
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hbase := integral_exp_neg_sq_mul_sin_sq_div_rpow_ge (p := 3) (by norm_num) (by norm_num) ht
  have hcube_congr :
      (fun r : ℝ ↦ Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ (3 : ℝ)) =
        fun r : ℝ ↦ Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ (3 : ℕ) := by
    ext r
    congr 1
    exact Real.rpow_natCast r 3
  rw [hcube_congr] at hbase
  have h0_not : (0 : ℝ) ∉ uIcc (Real.sqrt (π / (4 * t))) 1 := by
    rw [uIcc_of_le hr₀_le]
    exact fun h ↦ not_le.mpr hr₀_pos h.1
  have hpow_eval : ∫ r in Ioo (Real.sqrt (π / (4 * t))) 1, r ^ (-3 : ℝ) =
      2 * t / π - 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀_le,
      integral_rpow (Or.inr ⟨by norm_num, h0_not⟩)]
    have hr₀_m2 : (Real.sqrt (π / (4 * t))) ^ (-3 + 1 : ℝ) = 4 * t / π := by
      rw [show (-3 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hr₀_pos.le,
        show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast, Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, ht_pos.ne']
    rw [Real.one_rpow, hr₀_m2]
    ring
  have ht_ge : t / π ≤ 2 * t / π - 1 / 2 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpi2 : π / 2 < 2 := by linarith [Real.pi_lt_four]
    have htp : π / 2 ≤ t := by linarith
    rw [le_sub_iff_add_le, show t / π + 1 / 2 = (t + π / 2) / π by field_simp,
      show 2 * t / π = (2 * t) / π by ring]
    exact div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
  calc (Real.exp (-1) / (4 * π)) * t = (Real.exp (-1) / 4) * (t / π) := by ring
    _ ≤ (Real.exp (-1) / 4) * (2 * t / π - 1 / 2) :=
        mul_le_mul_of_nonneg_left ht_ge (by positivity)
    _ = (Real.exp (-1) / 4) * ∫ r in Ioo (Real.sqrt (π / (4 * t))) 1, r ^ (-3 : ℝ) := by
        rw [hpow_eval]
    _ ≤ _ := hbase

/-- Existential form of the `p = 3` linear oscillatory lower bound. -/
theorem exists_const_integral_exp_neg_sq_mul_sin_sq_div_cube_ge :
    ∃ c > 0, ∀ t : ℝ, Real.exp 1 ≤ t →
      c * t ≤
        ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r ^ 3 :=
  ⟨Real.exp (-1) / (4 * π), by positivity, fun _ ht ↦
    integral_exp_neg_sq_mul_sin_sq_div_cube_ge_mul ht⟩

end IkehataOnodera

/-! ### Section 4C: 2D Unit-Circle Directional Cone Measure Lower Bound -/

section ConeMeasure

private lemma map_circle_Ioc_eq_toSphere :
    ((volume : Measure ℝ).restrict (Ioc (-π) π)).map
        (fun θ : ℝ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * π))) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h1 : (volume : Measure (AddCircle (2 * π))).map TauCeti.circleSphereHomeomorph =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,
      Measure.map_smul _ TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable,
      TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      TauCeti.Probability.uniformSphereMeasure_def, TauCeti.toSphere_volume_apply_univ,
      finrank_euclideanSpace_fin]
    have hgamma : Real.Gamma (((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
    have hpow : 2 * π ^ (((2 : ℕ) : ℝ) / 2) / Real.Gamma (((2 : ℕ) : ℝ) / 2) = 2 * π := by
      rw [hgamma, div_one]
      norm_num
    rw [hpow, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have h2 : ((volume : Measure ℝ).restrict (Ioc (-π) π)).map
      (fun θ : ℝ ↦ (θ : AddCircle (2 * π))) = volume := by
    have hmp := AddCircle.measurePreserving_mk (2 * π) (-π)
    rw [show -π + 2 * π = π by ring] at hmp
    exact hmp.map_eq
  rw [← h1, ← h2, show (fun θ : ℝ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * π))) =
      TauCeti.circleSphereHomeomorph ∘ ((↑) : ℝ → AddCircle (2 * π)) from rfl,
    Measure.map_map TauCeti.circleSphereHomeomorph.continuous.measurable AddCircle.measurable_mk']

/-- Explicit `2 * π / 3` lower bound for the 2D unit-circle directional cone measure
`(volume.toSphere {ω | 1 / 2 ≤ |⟪ω, u⟫_ℝ|}).toReal` for any unit vector
`u : EuclideanSpace ℝ (Fin 2)`. -/
theorem toSphere_abs_inner_ge_half_finTwo_ge (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    2 * π / 3 ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
        {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          (1 / 2 : ℝ) ≤ |⟪(ω : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ|}).toReal := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Submodule.reflection (ℝ ∙ (u - e0))ᗮ
  have hRu : R u = e0 := Submodule.reflection_sub (hu.trans he0.symm)
  let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map R fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := R.continuous.measurable.subtype_map _
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map g =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
    have h1 := R.map_toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map R = volume :=
      R.measurePreserving.map_eq
    simpa only [g, hvol] using h1
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {ω | (1 / 2 : ℝ) ≤ |⟪(ω : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ|}
  let S0 : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {ω | (1 / 2 : ℝ) ≤ |(ω : EuclideanSpace ℝ (Fin 2)) 0|}
  have hS0_meas : MeasurableSet S0 :=
    measurableSet_le measurable_const
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        continuous_subtypeVal).abs.measurable)
  have hpre : g ⁻¹' S0 = S := by
    ext ω
    simp only [S, S0, mem_preimage, mem_ofPred_eq, g, Subtype.map]
    rw [← R.inner_map_map (ω : EuclideanSpace ℝ (Fin 2)) u, hRu]
    simp [e0, EuclideanSpace.inner_single_right]
  have heq : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere S =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere S0 := by
    rw [← hpre, ← Measure.map_apply hg_meas hS0_meas, hmap]
  have hmeas_circ : Measurable
      (fun θ : ℝ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * π))) :=
    TauCeti.circleSphereHomeomorph.continuous.measurable.comp AddCircle.measurable_mk'
  rw [heq, ← map_circle_Ioc_eq_toSphere, Measure.map_apply hmeas_circ hS0_meas]
  have hsub : Icc (-(π / 3)) (π / 3) ⊆
      Ioc (-π) π ∩
        ((fun θ : ℝ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * π))) ⁻¹' S0) := by
    intro θ hθ
    refine ⟨⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩, ?_⟩
    simp only [S0, mem_preimage, mem_ofPred_eq, TauCeti.circleSphereHomeomorph_coe]
    change (1 / 2 : ℝ) ≤ |Real.cos θ|
    have hcos : Real.cos (π / 3) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
        (abs_le.mpr hθ)
    rw [Real.cos_pi_div_three] at hcos
    exact hcos.trans (le_abs_self _)
  have hmeas_le : ENNReal.ofReal (2 * π / 3) ≤
      ((volume : Measure ℝ).restrict (Ioc (-π) π))
        ((fun θ : ℝ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * π))) ⁻¹' S0) := by
    rw [Measure.restrict_apply' measurableSet_Ioc, inter_comm]
    calc ENNReal.ofReal (2 * π / 3) = volume (Icc (-(π / 3)) (π / 3)) := by
          rw [Real.volume_Icc]; ring_nf
      _ ≤ _ := measure_mono hsub
  have hfin : ((volume : Measure ℝ).restrict (Ioc (-π) π))
      ((fun θ : ℝ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * π))) ⁻¹' S0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hmeas_le

/-- **2D unit-circle directional cone measure lower bound**: there exists `c_cone > 0` such that
for every unit vector `u : EuclideanSpace ℝ (Fin 2)`, `c_cone` is at most
`(volume.toSphere {ω | (1 / 2 : ℝ) ≤ |⟪(ω : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ|}).toReal`. -/
theorem exists_pos_le_toSphere_abs_inner_ge_half_finTwo :
    ∃ c_cone > 0, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      c_cone ≤
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
          {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
            (1 / 2 : ℝ) ≤ |⟪(ω : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ|}).toReal :=
  ⟨2 * π / 3, by positivity, toSphere_abs_inner_ge_half_finTwo_ge⟩

end ConeMeasure

end MeasureTheory
