/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.EpigraphDistance
public import PaperLib.Analysis.EllipticBoundarySystems.EuclideanKorn

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nitsche Strain-Preserving Extension and Smooth Epigraph Korn Inequality

Using the smooth regularized distance `epigraphDist L φ` (`EpigraphDistance.lean`) and the
whole-space Korn inequality (`EuclideanKorn.lean`), this module constructs Nitsche's
strain-preserving extension on the strict hypograph `{t < φ y}` and proves the smooth epigraph
Korn inequality `exists_epigraph_korn_bound`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProduct InnerProductSpace Interval NNReal
  RealInnerProductSpace

/-! ### Section 3: Nitsche Extension and Smooth Epigraph Korn Inequality -/

section NitscheEpigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Nitsche averaging weight `ψ(λ) = 76 - 30 λ` on `[2, 3]`, satisfying `∫_2^3 ψ = 1` and
`∫_2^3 λ ψ = 0`. -/
private def nitscheWeight (lam : ℝ) : ℝ := 76 - 30 * lam

/-- Antiderivative `Ψ(λ) = 38 λ² - 10 λ³ - 72` of `λ ↦ λ ψ(λ)`, vanishing at `2` and `3`. -/
private def nitschePrim (lam : ℝ) : ℝ := 38 * lam ^ 2 - 10 * lam ^ 3 - 72

private theorem hasDerivAt_nitschePrim (lam : ℝ) :
    HasDerivAt nitschePrim (lam * nitscheWeight lam) lam := by
  unfold nitschePrim nitscheWeight
  have h1 : HasDerivAt (fun t : ℝ ↦ 38 * t ^ 2 - 10 * t ^ 3 - 72)
      (38 * (2 * lam ^ 1) - 10 * (3 * lam ^ 2) - 0) lam :=
    (((hasDerivAt_pow 2 lam).const_mul 38).sub ((hasDerivAt_pow 3 lam).const_mul 10)).sub
      (hasDerivAt_const lam 72)
  convert h1 using 1; ring

private theorem nitschePrim_two : nitschePrim 2 = 0 := by unfold nitschePrim; norm_num

private theorem nitschePrim_three : nitschePrim 3 = 0 := by unfold nitschePrim; norm_num

private theorem integral_nitscheWeight : ∫ lam in (2 : ℝ)..3, nitscheWeight lam = 1 := by
  have hF : ∀ t ∈ [[(2 : ℝ), 3]],
      HasDerivAt (fun s : ℝ ↦ 76 * s - 15 * s ^ 2) (nitscheWeight t) t := fun t _ ↦ by
    unfold nitscheWeight
    have h : HasDerivAt (fun s : ℝ ↦ 76 * s - 15 * s ^ 2)
        (76 * 1 - 15 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      ((hasDerivAt_id t).const_mul 76).sub ((hasDerivAt_pow 2 t).const_mul 15)
    convert h using 1; ring
  have hint : IntervalIntegrable nitscheWeight volume 2 3 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 2 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; norm_num

private theorem integral_mul_nitscheWeight :
    ∫ lam in (2 : ℝ)..3, lam * nitscheWeight lam = 0 := by
  have hint : IntervalIntegrable (fun lam : ℝ ↦ lam * nitscheWeight lam) volume 2 3 :=
    (continuous_id.mul
      (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable 2 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_nitschePrim t) hint,
    nitschePrim_three, nitschePrim_two, sub_self]

private theorem abs_nitscheWeight_le {lam : ℝ} (hlam : lam ∈ Icc (2 : ℝ) 3) :
    |nitscheWeight lam| ≤ 16 := by
  unfold nitscheWeight; rw [abs_le]; constructor <;> linarith [hlam.1, hlam.2]

private theorem abs_mul_nitscheWeight_le {lam : ℝ} (hlam : lam ∈ Icc (2 : ℝ) 3) :
    |lam * nitscheWeight lam| ≤ 48 := by
  rw [abs_mul, abs_of_pos (by linarith [hlam.1])]
  have h1 := abs_nitscheWeight_le hlam
  nlinarith [hlam.1, hlam.2, abs_nonneg (nitscheWeight lam)]

private theorem abs_nitschePrim_le {lam : ℝ} (hlam : lam ∈ Icc (2 : ℝ) 3) :
    |nitschePrim lam| ≤ 10 := by
  unfold nitschePrim; rw [abs_le]
  have h2 : 4 ≤ lam ^ 2 := by nlinarith [hlam.1]
  have h2' : lam ^ 2 ≤ 9 := by nlinarith [hlam.1, hlam.2]
  have h3 : 8 ≤ lam ^ 3 := by nlinarith [hlam.1, h2]
  have h3' : lam ^ 3 ≤ 27 := by nlinarith [hlam.2, h2']
  have hlo : -10 ≤ 38 * lam ^ 2 - 10 * lam ^ 3 - 72 := by
    have hfac : 38 * lam ^ 2 - 10 * lam ^ 3 - 72 =
        (lam - 2) * (3 - lam) * (10 * lam + 12) := by ring
    rw [hfac]
    have : 0 ≤ (lam - 2) * (3 - lam) * (10 * lam + 12) := by
      have a : 0 ≤ lam - 2 := by linarith [hlam.1]
      have b : 0 ≤ 3 - lam := by linarith [hlam.2]
      have c : 0 ≤ 10 * lam + 12 := by linarith [hlam.1]
      positivity
    linarith
  have hhi : 38 * lam ^ 2 - 10 * lam ^ 3 - 72 ≤ 10 := by
    have hfac : 38 * lam ^ 2 - 10 * lam ^ 3 - 72 =
        (lam - 2) * (3 - lam) * (10 * lam + 12) := by ring
    rw [hfac]
    have hab : (lam - 2) * (3 - lam) ≤ 1 / 4 := by nlinarith [sq_nonneg (lam - 5 / 2)]
    have hc : 10 * lam + 12 ≤ 42 := by linarith [hlam.2]
    have hc0 : 0 ≤ 10 * lam + 12 := by linarith [hlam.1]
    have hab0 : 0 ≤ (lam - 2) * (3 - lam) :=
      mul_nonneg (by linarith [hlam.1]) (by linarith [hlam.2])
    nlinarith
  exact ⟨hlo, hhi⟩

/-- Vertical unit basis vector `e₀ = (1, 0)` in `WithLp 2 (ℝ × E)`. -/
private def vertVec : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_vertVec : ‖(vertVec : WithLp 2 (ℝ × E))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  simp [vertVec]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_vertVec (v : WithLp 2 (ℝ × E)) :
    ⟪(vertVec : WithLp 2 (ℝ × E)), v⟫_ℝ = v.fst := by
  simp [vertVec, WithLp.prod_inner_apply]

private theorem epigraphReflect_eq (L : ℝ≥0) (φ : E → ℝ) (lam : ℝ) (x : WithLp 2 (ℝ × E)) :
    epigraphReflect L φ lam x = WithLp.toLp 2 (x.fst + lam * epigraphDist L φ x, x.snd) := by
  apply WithLp.ofLp_injective 2
  ext1
  · exact epigraphReflect_fst L φ lam x
  · exact epigraphReflect_snd L φ lam x

private theorem continuous_epigraphReflect_lam (L : ℝ≥0) (φ : E → ℝ) (x : WithLp 2 (ℝ × E)) :
    Continuous (fun lam : ℝ ↦ epigraphReflect L φ lam x) := by
  simp_rw [epigraphReflect_eq]
  exact (WithLp.prod_continuous_toLp 2 ℝ E).comp
    ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_const)

/-- Nitsche's strain-preserving extension of `u` from `{φ y ≤ t}` to all of `WithLp 2 (ℝ × E)`. -/
private def nitscheExtend (L : ℝ≥0) (φ : E → ℝ) (u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
    (x : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) :=
  if x.fst < φ x.snd then
    (∫ lam in (2 : ℝ)..3, nitscheWeight lam • u (epigraphReflect L φ lam x)) +
      (∫ lam in (2 : ℝ)..3,
        (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
          u (epigraphReflect L φ lam x)⟫_ℝ) • ∇ (epigraphDist L φ) x
  else u x

private theorem hasCompactSupport_nitscheExtend {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hcpt : HasCompactSupport u) :
    HasCompactSupport (nitscheExtend L φ u) := by
  obtain ⟨R₀, hR₀⟩ := hcpt.isCompact.isBounded.subset_closedBall (0 : WithLp 2 (ℝ × E))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu_zero : ∀ z : WithLp 2 (ℝ × E), R < ‖z‖ → u z = 0 := fun z hz ↦ by
    by_contra hne
    have hmem : z ∈ closedBall (0 : WithLp 2 (ℝ × E)) R₀ := hR₀ (subset_tsupport u hne)
    rw [mem_closedBall_zero_iff] at hmem
    have : R₀ ≤ R := le_max_left _ _
    linarith
  let M₀ : ℝ := |φ 0| + (L : ℝ) * R
  let Rt : ℝ := max R (3 * R + 4 * M₀ + 1)
  have hRt_pos : 0 < Rt := lt_of_lt_of_le hR_pos (le_max_left _ _)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : WithLp 2 (ℝ × E)) (R + Rt + 1)) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  apply hx
  have hcoord : R < ‖x.snd‖ ∨ Rt < |x.fst| := by
    by_contra hboth
    push Not at hboth
    have hnorm : ‖x‖ ≤ |x.fst| + ‖x.snd‖ := by
      have hsq : ‖x‖ ^ 2 = |x.fst| ^ 2 + ‖x.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
      nlinarith [norm_nonneg x, abs_nonneg x.fst, norm_nonneg x.snd]
    linarith
  by_cases hlt : x.fst < φ x.snd
  · simp only [nitscheExtend, hlt, ↓reduceIte]
    have hvan : ∀ lam ∈ Icc (2 : ℝ) 3, u (epigraphReflect L φ lam x) = 0 := fun lam hlam ↦ by
      rcases hcoord with hy | ht
      · exact hu_zero _ (lt_of_lt_of_le hy (by simpa using (epigraphReflect L φ lam x).norm_snd_le))
      · by_cases hy : R < ‖x.snd‖
        · exact hu_zero _
            (lt_of_lt_of_le hy (by simpa using (epigraphReflect L φ lam x).norm_snd_le))
        · push Not at hy
          have hφy : |φ x.snd| ≤ M₀ := by
            have h1 : |φ x.snd - φ 0| ≤ (L : ℝ) * ‖x.snd‖ := by
              simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul x.snd 0
            have h2 : (L : ℝ) * ‖x.snd‖ ≤ (L : ℝ) * R :=
              mul_le_mul_of_nonneg_left hy L.coe_nonneg
            have h3 : |φ x.snd| ≤ |φ x.snd - φ 0| + |φ 0| := by
              simpa [sub_add_cancel] using abs_add_le (φ x.snd - φ 0) (φ 0)
            linarith
          have hM₀_nn : 0 ≤ M₀ := by positivity
          have hRt_ge : 3 * R + 4 * M₀ + 1 ≤ Rt := le_max_right _ _
          have ht_neg : x.fst < -Rt := by
            have hφ_le : φ x.snd ≤ M₀ := (le_abs_self _).trans hφy
            rcases lt_or_gt_of_ne (show x.fst ≠ 0 by
              intro h0; rw [h0, abs_zero] at ht; linarith) with hn | hp
            · rw [abs_of_neg hn] at ht; linarith
            · rw [abs_of_pos hp] at ht; linarith
          have hδ_lo := (epigraphDist_bounds hφ hlt).1
          have hlam_ge : 2 ≤ lam := hlam.1
          have hfst_gt : R < (epigraphReflect L φ lam x).fst := by
            rw [epigraphReflect_fst]
            have hφ_ge : -M₀ ≤ φ x.snd := neg_le_of_abs_le hφy
            have h1 : 2 * ((2 / 3 : ℝ) * (φ x.snd - x.fst)) ≤ lam * epigraphDist L φ x :=
              mul_le_mul hlam_ge hδ_lo (by linarith) (by linarith)
            linarith
          exact hu_zero _ (lt_of_lt_of_le hfst_gt
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
              (epigraphReflect L φ lam x).norm_fst_le)))
    have hI1 : ∫ lam in (2 : ℝ)..3, nitscheWeight lam • u (epigraphReflect L φ lam x) = 0 := by
      have hc : ∫ lam in (2 : ℝ)..3, nitscheWeight lam • u (epigraphReflect L φ lam x) =
          ∫ _lam in (2 : ℝ)..3, (0 : WithLp 2 (ℝ × E)) :=
        intervalIntegral.integral_congr fun lam hlam ↦ by
          rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hlam
          simp [hvan lam hlam]
      rw [hc]
      simp
    have hI2 : ∫ lam in (2 : ℝ)..3,
        (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
          u (epigraphReflect L φ lam x)⟫_ℝ = 0 := by
      have hc : ∫ lam in (2 : ℝ)..3,
          (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
            u (epigraphReflect L φ lam x)⟫_ℝ = ∫ _lam in (2 : ℝ)..3, (0 : ℝ) :=
        intervalIntegral.integral_congr fun lam hlam ↦ by
          rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hlam
          simp [hvan lam hlam]
      rw [hc]
      simp
    rw [hI1, hI2, zero_smul, add_zero]
  · simp only [nitscheExtend, hlt, ↓reduceIte]
    exact hu_zero x (by
      have h1 : R < R + Rt + 1 := by linarith
      linarith)

private theorem nitscheExtend_sub_graph_bound {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {Mu : ℝ≥0} (hu_lip : LipschitzWith Mu u)
    {p z : WithLp 2 (ℝ × E)} (hz : z.fst = φ z.snd) :
    ‖nitscheExtend L φ u p - u z‖ ≤
      (16 + 48 * (2 + 2 * (L : ℝ))) * (Mu : ℝ) * (6 * ((L : ℝ) + 1) + 1) * ‖p - z‖ := by
  by_cases hlt : p.fst < φ p.snd
  · simp only [nitscheExtend, hlt, ↓reduceIte]
    have hT_cont : Continuous (fun lam : ℝ ↦ epigraphReflect L φ lam p) :=
      continuous_epigraphReflect_lam L φ p
    have hu_cont : Continuous (fun lam : ℝ ↦ u (epigraphReflect L φ lam p)) :=
      hu_lip.continuous.comp hT_cont
    have hw_cont : Continuous nitscheWeight :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hdiff : nitscheExtend L φ u p - u z =
        (∫ lam in (2 : ℝ)..3, nitscheWeight lam • (u (epigraphReflect L φ lam p) - u z)) +
        (∫ lam in (2 : ℝ)..3,
          (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
            u (epigraphReflect L φ lam p) - u z⟫_ℝ) • ∇ (epigraphDist L φ) p := by
      simp only [nitscheExtend, hlt, ↓reduceIte]
      have h1 : (∫ lam in (2 : ℝ)..3, nitscheWeight lam • u (epigraphReflect L φ lam p)) - u z =
          ∫ lam in (2 : ℝ)..3, nitscheWeight lam • (u (epigraphReflect L φ lam p) - u z) := by
        have hsub : ∫ lam in (2 : ℝ)..3,
            nitscheWeight lam • (u (epigraphReflect L φ lam p) - u z) =
            (∫ lam in (2 : ℝ)..3, nitscheWeight lam • u (epigraphReflect L φ lam p)) -
              ∫ lam in (2 : ℝ)..3, nitscheWeight lam • u z := by
          simp_rw [smul_sub]
          exact intervalIntegral.integral_sub
            ((hw_cont.smul hu_cont).intervalIntegrable 2 3)
            ((hw_cont.smul continuous_const).intervalIntegrable 2 3)
        rw [hsub, intervalIntegral.integral_smul_const, integral_nitscheWeight, one_smul]
      have h2 : (∫ lam in (2 : ℝ)..3,
            (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
              u (epigraphReflect L φ lam p)⟫_ℝ) =
          ∫ lam in (2 : ℝ)..3,
            (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
              u (epigraphReflect L φ lam p) - u z⟫_ℝ := by
        have hsub : ∫ lam in (2 : ℝ)..3,
            (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
              u (epigraphReflect L φ lam p) - u z⟫_ℝ =
            (∫ lam in (2 : ℝ)..3,
              (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
                u (epigraphReflect L φ lam p)⟫_ℝ) -
            ∫ lam in (2 : ℝ)..3,
              (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)), u z⟫_ℝ := by
          simp_rw [inner_sub_right, mul_sub]
          exact intervalIntegral.integral_sub
            (((continuous_id.mul hw_cont).mul (continuous_const.inner hu_cont)).intervalIntegrable
              2 3)
            (((continuous_id.mul hw_cont).mul continuous_const).intervalIntegrable 2 3)
        rw [hsub, intervalIntegral.integral_mul_const, integral_mul_nitscheWeight, zero_mul,
          sub_zero]
      rw [h2, add_sub_right_comm, h1]
    have hstep_dist : ∀ lam ∈ Icc (2 : ℝ) 3,
        ‖u (epigraphReflect L φ lam p) - u z‖ ≤
          (Mu : ℝ) * (6 * ((L : ℝ) + 1) + 1) * ‖p - z‖ := fun lam hlam ↦ by
      have hδ_hi := (epigraphDist_bounds hφ hlt).2
      have hgap : φ p.snd - p.fst ≤ ((L : ℝ) + 1) * ‖p - z‖ := by
        have h1 : φ p.snd - φ z.snd ≤ (L : ℝ) * ‖p.snd - z.snd‖ := by
          have := (le_abs_self _).trans (by
            simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul p.snd z.snd)
          exact this
        have h2 : z.fst - p.fst ≤ ‖p - z‖ := by
          have h : |p.fst - z.fst| ≤ ‖p - z‖ := by
            simpa [Real.norm_eq_abs] using (p - z).norm_fst_le
          have : z.fst - p.fst ≤ |p.fst - z.fst| := by
            rw [abs_sub_comm]; exact le_abs_self _
          exact this.trans h
        have h3 : ‖p.snd - z.snd‖ ≤ ‖p - z‖ := (p - z).norm_snd_le
        have h4 : (L : ℝ) * ‖p.snd - z.snd‖ ≤ (L : ℝ) * ‖p - z‖ :=
          mul_le_mul_of_nonneg_left h3 L.coe_nonneg
        linarith
      have hT_dist : ‖epigraphReflect L φ lam p - z‖ ≤ (6 * ((L : ℝ) + 1) + 1) * ‖p - z‖ := by
        have hTp : ‖epigraphReflect L φ lam p - p‖ = |lam| * epigraphDist L φ p := by
          have hsub : epigraphReflect L φ lam p - p =
              (lam * epigraphDist L φ p) • (vertVec : WithLp 2 (ℝ × E)) := by
            apply WithLp.ofLp_injective 2; ext1
            · simp [epigraphReflect_fst, vertVec]
            · simp [epigraphReflect_snd, vertVec]
          rw [hsub, norm_smul, Real.norm_eq_abs, norm_vertVec, mul_one, abs_mul,
            abs_of_pos (epigraphDist_pos hφ hlt)]
        have h1 : |lam| * epigraphDist L φ p ≤ 3 * (2 * (φ p.snd - p.fst)) :=
          mul_le_mul (by rw [abs_of_pos (by linarith [hlam.1])]; exact hlam.2) hδ_hi
            (epigraphDist_pos hφ hlt).le (by norm_num)
        have htri : ‖epigraphReflect L φ lam p - z‖ ≤
            ‖epigraphReflect L φ lam p - p‖ + ‖p - z‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (epigraphReflect L φ lam p - p) (p - z)
        linarith
      calc ‖u (epigraphReflect L φ lam p) - u z‖
          = dist (u (epigraphReflect L φ lam p)) (u z) := (dist_eq_norm _ _).symm
        _ ≤ (Mu : ℝ) * dist (epigraphReflect L φ lam p) z := hu_lip.dist_le_mul _ _
        _ = (Mu : ℝ) * ‖epigraphReflect L φ lam p - z‖ := by rw [dist_eq_norm]
        _ ≤ (Mu : ℝ) * ((6 * ((L : ℝ) + 1) + 1) * ‖p - z‖) :=
            mul_le_mul_of_nonneg_left hT_dist Mu.coe_nonneg
        _ = (Mu : ℝ) * (6 * ((L : ℝ) + 1) + 1) * ‖p - z‖ := by ring
    let B : ℝ := (Mu : ℝ) * (6 * ((L : ℝ) + 1) + 1) * ‖p - z‖
    have hB_nn : 0 ≤ B := by positivity
    have hI1 : ‖∫ lam in (2 : ℝ)..3,
        nitscheWeight lam • (u (epigraphReflect L φ lam p) - u z)‖ ≤ 16 * B := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun lam : ℝ ↦ nitscheWeight lam • (u (epigraphReflect L φ lam p) - u z))
        (C := 16 * B) (a := (2 : ℝ)) (b := 3) fun lam hlam ↦ by
          rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hlam
          have hcc : lam ∈ Icc (2 : ℝ) 3 := ⟨hlam.1.le, hlam.2⟩
          rw [norm_smul, Real.norm_eq_abs]
          have hd : ‖u (epigraphReflect L φ lam p) - u z‖ ≤ B := hstep_dist lam hcc
          exact mul_le_mul (abs_nitscheWeight_le hcc) hd (norm_nonneg _) (by norm_num)
      rw [show |(3 : ℝ) - 2| = 1 by norm_num, mul_one] at h
      exact h
    have hI2 : ‖(∫ lam in (2 : ℝ)..3,
        (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
          u (epigraphReflect L φ lam p) - u z⟫_ℝ) • ∇ (epigraphDist L φ) p‖ ≤
        48 * (2 + 2 * (L : ℝ)) * B := by
      rw [norm_smul]
      have hsc : ‖∫ lam in (2 : ℝ)..3,
          (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
            u (epigraphReflect L φ lam p) - u z⟫_ℝ‖ ≤ 48 * B := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun lam : ℝ ↦
            (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
              u (epigraphReflect L φ lam p) - u z⟫_ℝ)
          (C := 48 * B) (a := (2 : ℝ)) (b := 3) fun lam hlam ↦ by
            rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hlam
            have hcc : lam ∈ Icc (2 : ℝ) 3 := ⟨hlam.1.le, hlam.2⟩
            rw [Real.norm_eq_abs, abs_mul]
            have hin : |⟪(vertVec : WithLp 2 (ℝ × E)),
                u (epigraphReflect L φ lam p) - u z⟫_ℝ| ≤ B := by
              calc |⟪(vertVec : WithLp 2 (ℝ × E)), u (epigraphReflect L φ lam p) - u z⟫_ℝ|
                  ≤ ‖(vertVec : WithLp 2 (ℝ × E))‖ * ‖u (epigraphReflect L φ lam p) - u z‖ :=
                    abs_real_inner_le_norm _ _
                _ = ‖u (epigraphReflect L φ lam p) - u z‖ := by rw [norm_vertVec, one_mul]
                _ ≤ B := hstep_dist lam hcc
            exact mul_le_mul (abs_mul_nitscheWeight_le hcc) hin (abs_nonneg _) (by norm_num)
        rw [show |(3 : ℝ) - 2| = 1 by norm_num, mul_one] at h
        exact h
      have hg := norm_gradient_epigraphDist_le hφ hlt
      calc _ ≤ (48 * B) * (2 + 2 * (L : ℝ)) :=
            mul_le_mul hsc hg (norm_nonneg _) (by positivity)
        _ = 48 * (2 + 2 * (L : ℝ)) * B := by ring
    rw [show (∫ lam in (2 : ℝ)..3, nitscheWeight lam • u (epigraphReflect L φ lam p)) +
          (∫ lam in (2 : ℝ)..3,
            (lam * nitscheWeight lam) * ⟪(vertVec : WithLp 2 (ℝ × E)),
              u (epigraphReflect L φ lam p)⟫_ℝ) • ∇ (epigraphDist L φ) p - u z =
          nitscheExtend L φ u p - u z by simp [nitscheExtend, hlt], hdiff]
    calc _ ≤ 16 * B + 48 * (2 + 2 * (L : ℝ)) * B := (norm_add_le _ _).trans (add_le_add hI1 hI2)
      _ = (16 + 48 * (2 + 2 * (L : ℝ))) * (Mu : ℝ) * (6 * ((L : ℝ) + 1) + 1) * ‖p - z‖ := by
          dsimp only [B]; ring
  · simp only [nitscheExtend, hlt, ↓reduceIte]
    have h1 : ‖u p - u z‖ ≤ (Mu : ℝ) * ‖p - z‖ := by
      simpa [dist_eq_norm] using hu_lip.dist_le_mul p z
    have h2 : (1 : ℝ) ≤ (16 + 48 * (2 + 2 * (L : ℝ))) * (6 * ((L : ℝ) + 1) + 1) := by
      nlinarith [L.coe_nonneg]
    calc ‖u p - u z‖ ≤ (Mu : ℝ) * ‖p - z‖ := h1
      _ = 1 * ((Mu : ℝ) * ‖p - z‖) := (one_mul _).symm
      _ ≤ ((16 + 48 * (2 + 2 * (L : ℝ))) * (6 * ((L : ℝ) + 1) + 1)) * ((Mu : ℝ) * ‖p - z‖) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg Mu.coe_nonneg (norm_nonneg _))
      _ = (16 + 48 * (2 + 2 * (L : ℝ))) * (Mu : ℝ) * (6 * ((L : ℝ) + 1) + 1) * ‖p - z‖ := by ring

/-- The linear map `A_λ(x) = I + λ (e₀ ⊗ ∇δ(x))`, which is the Fréchet derivative of
`epigraphReflect L φ lam` at `x ∈ {t < φ y}`. -/
private def reflectDeriv (L : ℝ≥0) (φ : E → ℝ) (lam : ℝ) (x : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
  ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)) +
    lam • (innerSL ℝ (∇ (epigraphDist L φ) x)).smulRight (vertVec : WithLp 2 (ℝ × E))

private theorem hasFDerivAt_epigraphReflect {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    (lam : ℝ) {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    HasFDerivAt (epigraphReflect L φ lam) (reflectDeriv L φ lam x) x := by
  have heq : epigraphReflect L φ lam =
      fun z : WithLp 2 (ℝ × E) ↦ z + (lam * epigraphDist L φ z) • (vertVec : WithLp 2 (ℝ × E)) := by
    funext z
    rw [epigraphReflect_eq]
    apply WithLp.ofLp_injective 2
    ext1 <;> simp [vertVec]
  rw [heq]
  have hδ : HasFDerivAt (epigraphDist L φ) (innerSL ℝ (∇ (epigraphDist L φ) x)) x := by
    have h1 := hasFDerivAt_epigraphDist hφ hx
    have h2 : epigraphDistDerivFormula L φ (epigraphDist L φ x, x.snd) =
        innerSL ℝ (∇ (epigraphDist L φ) x) := by
      ext v
      have hfd := h1.fderiv
      rw [← hfd, innerSL_apply_apply]
      have hg := congrArg (fun F : StrongDual ℝ (WithLp 2 (ℝ × E)) ↦ F v)
        (toDual_gradient (f := epigraphDist L φ) (x := x))
      simp only [InnerProductSpace.toDual_apply_apply] at hg
      exact hg.symm
    rwa [h2] at h1
  have hsmul : HasFDerivAt (fun z ↦ (lam * epigraphDist L φ z) • (vertVec : WithLp 2 (ℝ × E)))
      ((lam • innerSL ℝ (∇ (epigraphDist L φ) x)).smulRight (vertVec : WithLp 2 (ℝ × E))) x :=
    (hδ.const_mul lam).smul_const vertVec
  have hderiv_eq : ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)) +
      (lam • innerSL ℝ (∇ (epigraphDist L φ) x)).smulRight (vertVec : WithLp 2 (ℝ × E)) =
      reflectDeriv L φ lam x := by
    ext v
    simp [reflectDeriv, smul_smul]
  rw [← hderiv_eq]
  exact (hasFDerivAt_id x).add hsmul

private theorem reflectDeriv_adjoint_apply (L : ℝ≥0) (φ : E → ℝ) (lam : ℝ)
    (x v : WithLp 2 (ℝ × E)) :
    ((reflectDeriv L φ lam x)†) v =
      v + (lam * ⟪(vertVec : WithLp 2 (ℝ × E)), v⟫_ℝ) • ∇ (epigraphDist L φ) x := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [reflectDeriv, add_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm (vertVec : WithLp 2 (ℝ × E)) v]
  ring

private theorem norm_reflectDeriv_le {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {lam : ℝ} (hlam : lam ∈ Icc (2 : ℝ) 3) {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    ‖reflectDeriv L φ lam x‖ ≤ 1 + 3 * (2 + 2 * (L : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [reflectDeriv, add_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have h1 : ‖lam • (⟪∇ (epigraphDist L φ) x, v⟫_ℝ • (vertVec : WithLp 2 (ℝ × E)))‖ ≤
      3 * (2 + 2 * (L : ℝ)) * ‖v‖ := by
    rw [norm_smul, norm_smul, norm_vertVec, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith [hlam.1])]
    have hin : |⟪∇ (epigraphDist L φ) x, v⟫_ℝ| ≤ (2 + 2 * (L : ℝ)) * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_gradient_epigraphDist_le hφ hx) (norm_nonneg v))
    calc lam * |⟪∇ (epigraphDist L φ) x, v⟫_ℝ|
        ≤ 3 * ((2 + 2 * (L : ℝ)) * ‖v‖) := mul_le_mul hlam.2 hin (abs_nonneg _) (by norm_num)
      _ = 3 * (2 + 2 * (L : ℝ)) * ‖v‖ := by ring
  calc ‖v + lam • (⟪∇ (epigraphDist L φ) x, v⟫_ℝ • (vertVec : WithLp 2 (ℝ × E)))‖
      ≤ ‖v‖ + ‖lam • (⟪∇ (epigraphDist L φ) x, v⟫_ℝ • (vertVec : WithLp 2 (ℝ × E)))‖ :=
        norm_add_le _ _
    _ ≤ ‖v‖ + 3 * (2 + 2 * (L : ℝ)) * ‖v‖ := add_le_add le_rfl h1
    _ = (1 + 3 * (2 + 2 * (L : ℝ))) * ‖v‖ := by ring

/-- Exact Fréchet derivative formula for `nitscheExtend L φ u` at `x ∈ {t < φ y}`. -/
private def nitscheDeriv (L : ℝ≥0) (φ : E → ℝ) (u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
    (x : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
  (∫ lam in (2 : ℝ)..3,
      nitscheWeight lam •
        ((reflectDeriv L φ lam x)†.comp ((fderiv ℝ u (epigraphReflect L φ lam x)).comp
          (reflectDeriv L φ lam x)))) -
    (∫ lam in (2 : ℝ)..3,
      nitschePrim lam *
        ⟪(vertVec : WithLp 2 (ℝ × E)),
          symPartL (fderiv ℝ u (epigraphReflect L φ lam x))
            (vertVec : WithLp 2 (ℝ × E))⟫_ℝ) •
      (epigraphDist L φ x • fderiv ℝ (∇ (epigraphDist L φ)) x)

private theorem hasFDerivAt_nitscheExtend_below {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u)
    {x : WithLp 2 (ℝ × E)} (hx : x.fst < φ x.snd) :
    HasFDerivAt (nitscheExtend L φ u) (nitscheDeriv L φ u x) x := by
  let V := WithLp 2 (ℝ × E)
  let s : Set V := {z : V | z.fst < φ z.snd}
  have hs_open : IsOpen s :=
    isOpen_lt (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E))
      (hφ.continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)))
  have hs_nhds : s ∈ 𝓝 x := hs_open.mem_nhds hx
  have hfd_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  obtain ⟨Mu, hMu⟩ := hfd_cont.bounded_above_of_compact_support (hcpt.fderiv ℝ)
  let M : ℝ := max Mu 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hDu_bd : ∀ z : V, ‖fderiv ℝ u z‖ ≤ M := fun z ↦ (hMu z).trans (le_max_left _ _)
  have hw_cont : Continuous nitscheWeight :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hT_cont (z : V) : Continuous (fun lam : ℝ ↦ epigraphReflect L φ lam z) :=
    continuous_epigraphReflect_lam L φ z
  have hA_cont (z : V) : Continuous (fun lam : ℝ ↦ reflectDeriv L φ lam z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  let CA : ℝ := 1 + 3 * (2 + 2 * (L : ℝ))
  -- Derivative of Term 1: `z ↦ ∫_2^3 ψ(λ) u(T_λ(z)) dλ`
  let F1 : V → ℝ → V := fun z lam ↦ nitscheWeight lam • u (epigraphReflect L φ lam z)
  let F1' : V → ℝ → (V →L[ℝ] V) := fun z lam ↦
    nitscheWeight lam • ((fderiv ℝ u (epigraphReflect L φ lam z)).comp (reflectDeriv L φ lam z))
  have hF1'_cont (z : V) : Continuous (F1' z) :=
    hw_cont.smul <|
      (ContinuousLinearMap.compL ℝ V V V).isBoundedBilinearMap.continuous.comp
        ((hfd_cont.comp (hT_cont z)).prodMk (hA_cont z))
  have hTerm1 : HasFDerivAt (fun z ↦ ∫ lam in (2 : ℝ)..3, F1 z lam)
      (∫ lam in (2 : ℝ)..3, F1' x lam) x := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ ↦ 16 * (M * CA)) hs_nhds
      (Filter.Eventually.of_forall fun z ↦
        (hw_cont.smul (hu.continuous.comp (hT_cont z))).aestronglyMeasurable)
      ((hw_cont.smul (hu.continuous.comp (hT_cont x))).intervalIntegrable 2 3)
      (hF1'_cont x).aestronglyMeasurable
      (ae_of_all _ fun lam hlam z hz ↦ ?_)
      intervalIntegrable_const
      (ae_of_all _ fun lam _ z hz ↦ ?_)
    · rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hlam
      have hcc : lam ∈ Icc (2 : ℝ) 3 := ⟨hlam.1.le, hlam.2⟩
      rw [norm_smul, Real.norm_eq_abs]
      calc |nitscheWeight lam| * ‖(fderiv ℝ u (epigraphReflect L φ lam z)).comp
              (reflectDeriv L φ lam z)‖
          ≤ 16 * (‖fderiv ℝ u (epigraphReflect L φ lam z)‖ * ‖reflectDeriv L φ lam z‖) :=
            mul_le_mul (abs_nitscheWeight_le hcc) (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) (by norm_num)
        _ ≤ 16 * (M * CA) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul (hDu_bd _) (norm_reflectDeriv_le hφ hcc hz) (norm_nonneg _) hM_nn)
              (by norm_num)
    · exact ((hu.differentiable (by simp) _).hasFDerivAt.comp z
        (hasFDerivAt_epigraphReflect hφ lam hz)).const_smul (nitscheWeight lam)
  -- Derivative of scalar coefficient `c(z) = ∫_2^3 λ ψ(λ) ⟪e₀, u(T_λ(z))⟫ dλ`
  let F2 : V → ℝ → ℝ := fun z lam ↦
    (lam * nitscheWeight lam) * ⟪(vertVec : V), u (epigraphReflect L φ lam z)⟫_ℝ
  let F2' : V → ℝ → (V →L[ℝ] ℝ) := fun z lam ↦
    (lam * nitscheWeight lam) •
      ((innerSL ℝ (vertVec : V)).comp
        ((fderiv ℝ u (epigraphReflect L φ lam z)).comp (reflectDeriv L φ lam z)))
  have hF2'_cont (z : V) : Continuous (F2' z) :=
    (continuous_id.mul hw_cont).smul <|
      ((ContinuousLinearMap.compL ℝ V V ℝ) (innerSL ℝ (vertVec : V))).continuous.comp
        ((ContinuousLinearMap.compL ℝ V V V).isBoundedBilinearMap.continuous.comp
          ((hfd_cont.comp (hT_cont z)).prodMk (hA_cont z)))
  have hc_diff : HasFDerivAt (fun z ↦ ∫ lam in (2 : ℝ)..3, F2 z lam)
      (∫ lam in (2 : ℝ)..3, F2' x lam) x := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ ↦ 48 * (1 * (M * CA))) hs_nhds
      (Filter.Eventually.of_forall fun z ↦
        ((continuous_id.mul hw_cont).mul
          (continuous_const.inner (hu.continuous.comp (hT_cont z)))).aestronglyMeasurable)
      (((continuous_id.mul hw_cont).mul
        (continuous_const.inner (hu.continuous.comp (hT_cont x)))).intervalIntegrable 2 3)
      (hF2'_cont x).aestronglyMeasurable
      (ae_of_all _ fun lam hlam z hz ↦ ?_)
      intervalIntegrable_const
      (ae_of_all _ fun lam _ z hz ↦ ?_)
    · rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hlam
      have hcc : lam ∈ Icc (2 : ℝ) 3 := ⟨hlam.1.le, hlam.2⟩
      rw [norm_smul, Real.norm_eq_abs]
      have hinner_norm : ‖innerSL ℝ (vertVec : V)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [one_mul, innerSL_apply_apply, Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (by rw [norm_vertVec, one_mul])
      refine mul_le_mul (abs_mul_nitscheWeight_le hcc) ?_ (norm_nonneg _) (by norm_num)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hinner_norm
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hDu_bd _) (norm_reflectDeriv_le hφ hcc hz) (norm_nonneg _) hM_nn))
          (norm_nonneg _) zero_le_one)
    · exact ((innerSL ℝ (vertVec : V)).hasFDerivAt.comp z
        ((hu.differentiable (by simp) _).hasFDerivAt.comp z
          (hasFDerivAt_epigraphReflect hφ lam hz))).const_mul (lam * nitscheWeight lam)
  -- Differentiability of `∇ δ` at `x`
  rcases exists_gradient_epigraphDist_fderiv_bound (E := E) L with ⟨_, _, hgrad_bd⟩
  have hg_diff : HasFDerivAt (∇ (epigraphDist L φ)) (fderiv ℝ (∇ (epigraphDist L φ)) x) x :=
    (hgrad_bd φ hφ x hx).1.hasFDerivAt
  -- Product rule on `c(z) • ∇ δ(z)` and sum with Term 1
  have hsum_diff := hTerm1.add (hc_diff.smul hg_diff)
  have hev : nitscheExtend L φ u =ᶠ[𝓝 x]
      fun z ↦ (∫ lam in (2 : ℝ)..3, F1 z lam) +
        (∫ lam in (2 : ℝ)..3, F2 z lam) • ∇ (epigraphDist L φ) z := by
    filter_upwards [hs_nhds] with z hz
    change z.fst < φ z.snd at hz
    simp only [nitscheExtend, hz, ↓reduceIte, F1, F2]
  have hraw := hsum_diff.congr_of_eventuallyEq hev
  -- Now simplify the derivative to `nitscheDeriv L φ u x` via IBP in `λ` and the adjoint identity!
  -- Step A: IBP in `λ` for `c(x) = ∫_2^3 F2 x lam dλ`
  have hIBP : (∫ lam in (2 : ℝ)..3, F2 x lam) =
      -(epigraphDist L φ x *
        ∫ lam in (2 : ℝ)..3, nitschePrim lam *
          ⟪(vertVec : V),
            symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ) := by
    let g : ℝ → ℝ := fun lam ↦ ⟪(vertVec : V), u (epigraphReflect L φ lam x)⟫_ℝ
    let g' : ℝ → ℝ := fun lam ↦
      epigraphDist L φ x *
        ⟪(vertVec : V), fderiv ℝ u (epigraphReflect L φ lam x) (vertVec : V)⟫_ℝ
    have hg_deriv : ∀ lam ∈ [[(2 : ℝ), 3]], HasDerivAt g (g' lam) lam := fun lam _ ↦ by
      have hT_d : HasDerivAt (fun t : ℝ ↦ epigraphReflect L φ t x)
          (epigraphDist L φ x • (vertVec : V)) lam := by
        have heq : (fun t : ℝ ↦ epigraphReflect L φ t x) =
            fun t : ℝ ↦ x + t • (epigraphDist L φ x • (vertVec : V)) := by
          funext t
          rw [epigraphReflect_eq]
          apply WithLp.ofLp_injective 2
          ext1 <;> simp [vertVec]
        rw [heq]
        simpa using
          ((hasDerivAt_id lam).smul_const (epigraphDist L φ x • (vertVec : V))).const_add x
      have hcomp := (innerSL ℝ (vertVec : V)).hasFDerivAt.comp_hasDerivAt lam
        ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt lam hT_d)
      simp only [Function.comp_def, innerSL_apply_apply, map_smul, smul_eq_mul] at hcomp
      exact hcomp
    have hprim_int : IntervalIntegrable (fun lam ↦ lam * nitscheWeight lam) volume 2 3 :=
      (continuous_id.mul hw_cont).intervalIntegrable 2 3
    have hg'_int : IntervalIntegrable g' volume 2 3 :=
      (continuous_const.mul (continuous_const.inner
        (((ContinuousLinearMap.apply ℝ V (vertVec : V)).continuous).comp
          (hfd_cont.comp (hT_cont x))))).intervalIntegrable 2 3
    have hparts := intervalIntegral.integral_deriv_mul_eq_sub
      (fun lam _ ↦ hasDerivAt_nitschePrim lam) hg_deriv hprim_int hg'_int
    rw [nitschePrim_three, nitschePrim_two, zero_mul, zero_mul, sub_self] at hparts
    have hprim_cont : Continuous nitschePrim := by unfold nitschePrim; fun_prop
    have hsplit : ∫ lam in (2 : ℝ)..3,
        ((lam * nitscheWeight lam) * g lam + nitschePrim lam * g' lam) =
        (∫ lam in (2 : ℝ)..3, (lam * nitscheWeight lam) * g lam) +
          ∫ lam in (2 : ℝ)..3, nitschePrim lam * g' lam :=
      intervalIntegral.integral_add
        (hprim_int.mul_continuousOn (continuous_const.inner
          (hu.continuous.comp (hT_cont x))).continuousOn)
        (hg'_int.continuousOn_mul hprim_cont.continuousOn)
    rw [hsplit] at hparts
    have hpull : (∫ lam in (2 : ℝ)..3, nitschePrim lam * g' lam) =
        epigraphDist L φ x * ∫ lam in (2 : ℝ)..3,
          nitschePrim lam *
            ⟪(vertVec : V),
              symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun lam _ ↦ ?_
      dsimp only [g']
      rw [symPartL_inner_self]
      ring
    change (∫ lam in (2 : ℝ)..3, (lam * nitscheWeight lam) * g lam) = _
    linarith
  -- Step B: Combine `(∫ F1') + (∫ F2').smulRight (∇ δ x)` into `∫ ψ • (A† ∘ Du ∘ A)`
  have hcombine : (∫ lam in (2 : ℝ)..3, F1' x lam) +
      (∫ lam in (2 : ℝ)..3, F2' x lam).smulRight (∇ (epigraphDist L φ) x) =
      ∫ lam in (2 : ℝ)..3,
        nitscheWeight lam •
          ((reflectDeriv L φ lam x)†.comp ((fderiv ℝ u (epigraphReflect L φ lam x)).comp
            (reflectDeriv L φ lam x))) := by
    let smR : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V V).flip (∇ (epigraphDist L φ) x)
    have hsmR_comm : (∫ lam in (2 : ℝ)..3, F2' x lam).smulRight (∇ (epigraphDist L φ) x) =
        ∫ lam in (2 : ℝ)..3, (F2' x lam).smulRight (∇ (epigraphDist L φ) x) :=
      (smR.intervalIntegral_comp_comm ((hF2'_cont x).intervalIntegrable 2 3)).symm
    have hF2'_sm_int : IntervalIntegrable
        (fun lam ↦ (F2' x lam).smulRight (∇ (epigraphDist L φ) x)) volume 2 3 :=
      (smR.continuous.comp (hF2'_cont x)).intervalIntegrable 2 3
    rw [hsmR_comm, ← intervalIntegral.integral_add ((hF1'_cont x).intervalIntegrable 2 3)
      hF2'_sm_int]
    refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    ext v
    simp only [F1', F2', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, reflectDeriv_adjoint_apply,
      smul_add, smul_smul, smul_eq_mul]
    congr 2
    ring
  convert hraw using 1
  rw [nitscheDeriv, ← hcombine, hIBP]
  ext v
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_smul, sub_eq_add_neg, add_assoc]
  congr 1
  rw [add_comm, smul_smul, mul_comm _ (epigraphDist L φ x)]

private theorem lipschitzWith_nitscheExtend {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    {u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u) :
    ∃ M : ℝ≥0, LipschitzWith M (nitscheExtend L φ u) ∧
      (∀ x : WithLp 2 (ℝ × E), x.fst < φ x.snd → ‖nitscheDeriv L φ u x‖ ≤ (M : ℝ)) ∧
      (∀ x : WithLp 2 (ℝ × E), ‖fderiv ℝ u x‖ ≤ (M : ℝ)) := by
  let V := WithLp 2 (ℝ × E)
  have hfd_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  obtain ⟨Mu₀, hMu₀⟩ := hfd_cont.bounded_above_of_compact_support (hcpt.fderiv ℝ)
  let Mu : ℝ≥0 := Real.toNNReal (max Mu₀ 0)
  have hDu_bd : ∀ z : V, ‖fderiv ℝ u z‖ ≤ (Mu : ℝ) := fun z ↦ by
    simp only [Mu, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hMu₀ z).trans (le_max_left _ _)
  have hu_lip : LipschitzWith Mu u :=
    lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable (by simp)) fun z ↦ by
      exact_mod_cast hDu_bd z
  obtain ⟨K, hK_nn, hgrad_bd⟩ := exists_gradient_epigraphDist_fderiv_bound (E := E) L
  let CA : ℝ := 1 + 3 * (2 + 2 * (L : ℝ))
  let MD : ℝ := (16 * CA ^ 2 + 10 * K) * (Mu : ℝ)
  have hMD_nn : 0 ≤ MD := by positivity
  have hD_bound : ∀ x : V, x.fst < φ x.snd → ‖nitscheDeriv L φ u x‖ ≤ MD := fun x hx ↦ by
    unfold nitscheDeriv
    have h1 : ‖∫ lam in (2 : ℝ)..3,
        nitscheWeight lam •
          ((reflectDeriv L φ lam x)†.comp ((fderiv ℝ u (epigraphReflect L φ lam x)).comp
            (reflectDeriv L φ lam x)))‖ ≤ 16 * CA ^ 2 * (Mu : ℝ) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun lam : ℝ ↦ nitscheWeight lam •
          ((reflectDeriv L φ lam x)†.comp ((fderiv ℝ u (epigraphReflect L φ lam x)).comp
            (reflectDeriv L φ lam x))))
        (C := 16 * CA ^ 2 * (Mu : ℝ)) (a := (2 : ℝ)) (b := 3) fun lam hlam ↦ by
          rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hlam
          have hcc : lam ∈ Icc (2 : ℝ) 3 := ⟨hlam.1.le, hlam.2⟩
          rw [norm_smul, Real.norm_eq_abs]
          have hA : ‖reflectDeriv L φ lam x‖ ≤ CA := norm_reflectDeriv_le hφ hcc hx
          have hA' : ‖(reflectDeriv L φ lam x)†‖ ≤ CA := by
            rwa [LinearIsometryEquiv.norm_map]
          have hcomp : ‖(reflectDeriv L φ lam x)†.comp
              ((fderiv ℝ u (epigraphReflect L φ lam x)).comp (reflectDeriv L φ lam x))‖ ≤
              CA ^ 2 * (Mu : ℝ) := by
            calc _ ≤ ‖(reflectDeriv L φ lam x)†‖ *
                    ‖(fderiv ℝ u (epigraphReflect L φ lam x)).comp (reflectDeriv L φ lam x)‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ CA * ((Mu : ℝ) * CA) :=
                  mul_le_mul hA' ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul (hDu_bd _) hA (norm_nonneg _) Mu.coe_nonneg))
                    (norm_nonneg _) (by positivity)
              _ = CA ^ 2 * (Mu : ℝ) := by ring
          calc |nitscheWeight lam| * _ ≤ 16 * (CA ^ 2 * (Mu : ℝ)) :=
                mul_le_mul (abs_nitscheWeight_le hcc) hcomp (norm_nonneg _) (by norm_num)
            _ = 16 * CA ^ 2 * (Mu : ℝ) := by ring
      rw [show |(3 : ℝ) - 2| = 1 by norm_num, mul_one] at h
      exact h
    have h2 : ‖(∫ lam in (2 : ℝ)..3,
        nitschePrim lam *
          ⟪(vertVec : V),
            symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ) •
        (epigraphDist L φ x • fderiv ℝ (∇ (epigraphDist L φ)) x)‖ ≤ 10 * K * (Mu : ℝ) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs (epigraphDist L φ x),
        abs_of_pos (epigraphDist_pos hφ hx)]
      have hsc : ‖∫ lam in (2 : ℝ)..3,
          nitschePrim lam *
            ⟪(vertVec : V),
              symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ‖ ≤
          10 * (Mu : ℝ) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun lam : ℝ ↦ nitschePrim lam *
            ⟪(vertVec : V),
              symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ)
          (C := 10 * (Mu : ℝ)) (a := (2 : ℝ)) (b := 3) fun lam hlam ↦ by
            rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hlam
            have hcc : lam ∈ Icc (2 : ℝ) 3 := ⟨hlam.1.le, hlam.2⟩
            rw [Real.norm_eq_abs, abs_mul]
            have hin : |⟪(vertVec : V),
                symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ| ≤
                (Mu : ℝ) := by
              calc _ ≤ ‖(vertVec : V)‖ *
                      ‖symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)‖ :=
                    abs_real_inner_le_norm _ _
                _ ≤ 1 * (‖symPartL (fderiv ℝ u (epigraphReflect L φ lam x))‖ * 1) := by
                    rw [norm_vertVec]
                    gcongr
                    simpa [norm_vertVec] using
                      (symPartL (fderiv ℝ u (epigraphReflect L φ lam x))).le_opNorm vertVec
                _ ≤ (Mu : ℝ) := by
                    rw [one_mul, mul_one]
                    exact (norm_symPartL_le _).trans (hDu_bd _)
            exact mul_le_mul (abs_nitschePrim_le hcc) hin (abs_nonneg _) (by norm_num)
        rw [show |(3 : ℝ) - 2| = 1 by norm_num, mul_one] at h
        exact h
      calc _ ≤ (10 * (Mu : ℝ)) * K :=
            mul_le_mul hsc (hgrad_bd φ hφ x hx).2
              (mul_nonneg (epigraphDist_pos hφ hx).le (norm_nonneg _)) (by positivity)
        _ = 10 * K * (Mu : ℝ) := by ring
    calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
      _ ≤ 16 * CA ^ 2 * (Mu : ℝ) + 10 * K * (Mu : ℝ) := add_le_add h1 h2
      _ = MD := by dsimp only [MD]; ring
  let Cg : ℝ := (16 + 48 * (2 + 2 * (L : ℝ))) * (Mu : ℝ) * (6 * ((L : ℝ) + 1) + 1)
  let M_all : ℝ := max (max (Mu : ℝ) Cg) (2 * (2 + (L : ℝ)) * MD)
  have hM_all_nn : 0 ≤ M_all :=
    le_trans Mu.coe_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨Real.toNNReal M_all, LipschitzWith.of_dist_le_mul fun p q ↦ ?_, fun x hx ↦ ?_,
    fun x ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM_all_nn]
    by_cases hp : p.fst < φ p.snd
    · by_cases hq : q.fst < φ q.snd
      · -- Both `p` and `q` in the open hypograph: connect through cone apex `r` below both.
        let r : V := WithLp.toLp 2
          (min p.fst q.fst - (L : ℝ) * ‖p.snd - q.snd‖, (1 / 2 : ℝ) • (p.snd + q.snd))
        have hr_fst_eq : r.fst = min p.fst q.fst - (L : ℝ) * ‖p.snd - q.snd‖ := rfl
        have hr_snd_eq : r.snd = (1 / 2 : ℝ) • (p.snd + q.snd) := rfl
        have hseg_p : segment ℝ p r ⊆ {z : V | z.fst < φ z.snd} := by
          rintro z ⟨a, b, ha, hb, hab, rfl⟩
          have hz_fst : (a • p + b • r).fst = a * p.fst + b * r.fst := rfl
          have hz_snd : (a • p + b • r).snd - p.snd = (b / 2 : ℝ) • (q.snd - p.snd) := by
            have h1 : (a • p + b • r).snd = a • p.snd + b • ((1 / 2 : ℝ) • (p.snd + q.snd)) := rfl
            rw [h1]
            have ha_eq : a = 1 - b := by linarith
            rw [ha_eq]; module
          have hφ_lo : φ p.snd - (L : ℝ) * ((b / 2) * ‖p.snd - q.snd‖) ≤
              φ (a • p + b • r).snd := by
            have h1 : |φ p.snd - φ (a • p + b • r).snd| ≤
                (L : ℝ) * ‖p.snd - (a • p + b • r).snd‖ := by
              simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul p.snd (a • p + b • r).snd
            have h2 : ‖p.snd - (a • p + b • r).snd‖ = (b / 2) * ‖p.snd - q.snd‖ := by
              rw [norm_sub_rev, hz_snd, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), norm_sub_rev]
            rw [h2] at h1
            linarith [(le_abs_self _).trans h1]
          have hr_fst : r.fst ≤ p.fst - (L : ℝ) * ‖p.snd - q.snd‖ := by
            rw [hr_fst_eq]; linarith [min_le_left p.fst q.fst]
          change (a • p + b • r).fst < φ (a • p + b • r).snd
          rw [hz_fst]
          have hmul : a * p.fst + b * r.fst ≤ p.fst - b * ((L : ℝ) * ‖p.snd - q.snd‖) := by
            have h1 : b * r.fst ≤ b * (p.fst - (L : ℝ) * ‖p.snd - q.snd‖) :=
              mul_le_mul_of_nonneg_left hr_fst hb
            have h2 : a * p.fst + b * p.fst = p.fst := by
              calc a * p.fst + b * p.fst = (a + b) * p.fst := by ring
                _ = 1 * p.fst := by rw [hab]
                _ = p.fst := one_mul _
            linarith
          have hhalf : (b / 2) * ((L : ℝ) * ‖p.snd - q.snd‖) ≤
              b * ((L : ℝ) * ‖p.snd - q.snd‖) := by
            nlinarith [hb, mul_nonneg L.coe_nonneg (norm_nonneg (p.snd - q.snd))]
          linarith
        have hseg_q : segment ℝ q r ⊆ {z : V | z.fst < φ z.snd} := by
          rintro z ⟨a, b, ha, hb, hab, rfl⟩
          have hz_fst : (a • q + b • r).fst = a * q.fst + b * r.fst := rfl
          have hz_snd : (a • q + b • r).snd - q.snd = (b / 2 : ℝ) • (p.snd - q.snd) := by
            have h1 : (a • q + b • r).snd = a • q.snd + b • ((1 / 2 : ℝ) • (p.snd + q.snd)) := rfl
            rw [h1]
            have ha_eq : a = 1 - b := by linarith
            rw [ha_eq]; module
          have hφ_lo : φ q.snd - (L : ℝ) * ((b / 2) * ‖p.snd - q.snd‖) ≤
              φ (a • q + b • r).snd := by
            have h1 : |φ q.snd - φ (a • q + b • r).snd| ≤
                (L : ℝ) * ‖q.snd - (a • q + b • r).snd‖ := by
              simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul q.snd (a • q + b • r).snd
            have h2 : ‖q.snd - (a • q + b • r).snd‖ = (b / 2) * ‖p.snd - q.snd‖ := by
              rw [norm_sub_rev, hz_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            rw [h2] at h1
            linarith [(le_abs_self _).trans h1]
          have hr_fst : r.fst ≤ q.fst - (L : ℝ) * ‖p.snd - q.snd‖ := by
            rw [hr_fst_eq]; linarith [min_le_right p.fst q.fst]
          change (a • q + b • r).fst < φ (a • q + b • r).snd
          rw [hz_fst]
          have hmul : a * q.fst + b * r.fst ≤ q.fst - b * ((L : ℝ) * ‖p.snd - q.snd‖) := by
            have h1 : b * r.fst ≤ b * (q.fst - (L : ℝ) * ‖p.snd - q.snd‖) :=
              mul_le_mul_of_nonneg_left hr_fst hb
            have h2 : a * q.fst + b * q.fst = q.fst := by
              calc a * q.fst + b * q.fst = (a + b) * q.fst := by ring
                _ = 1 * q.fst := by rw [hab]
                _ = q.fst := one_mul _
            linarith
          have hhalf : (b / 2) * ((L : ℝ) * ‖p.snd - q.snd‖) ≤
              b * ((L : ℝ) * ‖p.snd - q.snd‖) := by
            nlinarith [hb, mul_nonneg L.coe_nonneg (norm_nonneg (p.snd - q.snd))]
          linarith
        have hpr : ‖nitscheExtend L φ u p - nitscheExtend L φ u r‖ ≤ MD * ‖p - r‖ := by
          have := (convex_segment p r).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun z hz ↦ (hasFDerivAt_nitscheExtend_below hφ hu hcpt (hseg_p hz)).hasFDerivWithinAt)
            (fun z hz ↦ hD_bound z (hseg_p hz)) (right_mem_segment ℝ p r) (left_mem_segment ℝ p r)
          exact this
        have hrq : ‖nitscheExtend L φ u r - nitscheExtend L φ u q‖ ≤ MD * ‖r - q‖ := by
          have := (convex_segment q r).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun z hz ↦ (hasFDerivAt_nitscheExtend_below hφ hu hcpt (hseg_q hz)).hasFDerivWithinAt)
            (fun z hz ↦ hD_bound z (hseg_q hz)) (left_mem_segment ℝ q r) (right_mem_segment ℝ q r)
          exact this
        have hdist_pr : ‖p - r‖ ≤ (2 + (L : ℝ)) * ‖p - q‖ := by
          have h1 : |(p - r).fst| ≤ (1 + (L : ℝ)) * ‖p - q‖ := by
            have hfst : (p - r).fst = (p.fst - min p.fst q.fst) + (L : ℝ) * ‖p.snd - q.snd‖ := by
              change p.fst - (min p.fst q.fst - (L : ℝ) * ‖p.snd - q.snd‖) = _
              ring
            have hnn : 0 ≤ (p - r).fst := by
              rw [hfst]; linarith [min_le_left p.fst q.fst,
                mul_nonneg L.coe_nonneg (norm_nonneg (p.snd - q.snd))]
            rw [abs_of_nonneg hnn, hfst]
            have hm : p.fst - min p.fst q.fst ≤ |p.fst - q.fst| := by
              rcases le_total p.fst q.fst with hle | hle
              · rw [min_eq_left hle, sub_self]; exact abs_nonneg _
              · rw [min_eq_right hle]; exact le_abs_self _
            have hf_le : |p.fst - q.fst| ≤ ‖p - q‖ := by
              simpa [Real.norm_eq_abs] using (p - q).norm_fst_le
            have hs_le : ‖p.snd - q.snd‖ ≤ ‖p - q‖ := (p - q).norm_snd_le
            have hL_le : (L : ℝ) * ‖p.snd - q.snd‖ ≤ (L : ℝ) * ‖p - q‖ :=
              mul_le_mul_of_nonneg_left hs_le L.coe_nonneg
            linarith
          have h2 : ‖(p - r).snd‖ ≤ ‖p - q‖ := by
            have hs : (p - r).snd = (1 / 2 : ℝ) • (p.snd - q.snd) := by
              change p.snd - (1 / 2 : ℝ) • (p.snd + q.snd) = _
              module
            rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have hs_le : ‖p.snd - q.snd‖ ≤ ‖p - q‖ := (p - q).norm_snd_le
            linarith [norm_nonneg (p.snd - q.snd)]
          have htri : ‖p - r‖ ≤ |(p - r).fst| + ‖(p - r).snd‖ := by
            have hsq : ‖p - r‖ ^ 2 = |(p - r).fst| ^ 2 + ‖(p - r).snd‖ ^ 2 := by
              rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
            nlinarith [norm_nonneg (p - r), abs_nonneg (p - r).fst, norm_nonneg (p - r).snd]
          linarith
        have hdist_rq : ‖r - q‖ ≤ (2 + (L : ℝ)) * ‖p - q‖ := by
          rw [norm_sub_rev]
          have h1 : |(q - r).fst| ≤ (1 + (L : ℝ)) * ‖p - q‖ := by
            have hfst : (q - r).fst = (q.fst - min p.fst q.fst) + (L : ℝ) * ‖p.snd - q.snd‖ := by
              change q.fst - (min p.fst q.fst - (L : ℝ) * ‖p.snd - q.snd‖) = _
              ring
            have hnn : 0 ≤ (q - r).fst := by
              rw [hfst]; linarith [min_le_right p.fst q.fst,
                mul_nonneg L.coe_nonneg (norm_nonneg (p.snd - q.snd))]
            rw [abs_of_nonneg hnn, hfst]
            have hm : q.fst - min p.fst q.fst ≤ |p.fst - q.fst| := by
              rcases le_total p.fst q.fst with hle | hle
              · rw [min_eq_left hle, abs_sub_comm]; exact le_abs_self _
              · rw [min_eq_right hle, sub_self]; exact abs_nonneg _
            have hf_le : |p.fst - q.fst| ≤ ‖p - q‖ := by
              simpa [Real.norm_eq_abs] using (p - q).norm_fst_le
            have hs_le : ‖p.snd - q.snd‖ ≤ ‖p - q‖ := (p - q).norm_snd_le
            have hL_le : (L : ℝ) * ‖p.snd - q.snd‖ ≤ (L : ℝ) * ‖p - q‖ :=
              mul_le_mul_of_nonneg_left hs_le L.coe_nonneg
            linarith
          have h2 : ‖(q - r).snd‖ ≤ ‖p - q‖ := by
            have hs : (q - r).snd = (1 / 2 : ℝ) • (q.snd - p.snd) := by
              change q.snd - (1 / 2 : ℝ) • (p.snd + q.snd) = _
              module
            rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_sub_rev]
            have hs_le : ‖p.snd - q.snd‖ ≤ ‖p - q‖ := (p - q).norm_snd_le
            linarith [norm_nonneg (p.snd - q.snd)]
          have htri : ‖q - r‖ ≤ |(q - r).fst| + ‖(q - r).snd‖ := by
            have hsq : ‖q - r‖ ^ 2 = |(q - r).fst| ^ 2 + ‖(q - r).snd‖ ^ 2 := by
              rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
            nlinarith [norm_nonneg (q - r), abs_nonneg (q - r).fst, norm_nonneg (q - r).snd]
          linarith
        have htri : ‖nitscheExtend L φ u p - nitscheExtend L φ u q‖ ≤
            ‖nitscheExtend L φ u p - nitscheExtend L φ u r‖ +
              ‖nitscheExtend L φ u r - nitscheExtend L φ u q‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (nitscheExtend L φ u p - nitscheExtend L φ u r)
              (nitscheExtend L φ u r - nitscheExtend L φ u q)
        have hM_le : 2 * (2 + (L : ℝ)) * MD ≤ M_all := le_max_right _ _
        calc ‖nitscheExtend L φ u p - nitscheExtend L φ u q‖
            ≤ MD * ‖p - r‖ + MD * ‖r - q‖ := htri.trans (add_le_add hpr hrq)
          _ ≤ MD * ((2 + (L : ℝ)) * ‖p - q‖) + MD * ((2 + (L : ℝ)) * ‖p - q‖) :=
              add_le_add (mul_le_mul_of_nonneg_left hdist_pr hMD_nn)
                (mul_le_mul_of_nonneg_left hdist_rq hMD_nn)
          _ = 2 * (2 + (L : ℝ)) * MD * ‖p - q‖ := by ring
          _ ≤ M_all * ‖p - q‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
      · -- `p` strictly below graph, `q` on or above graph: cross graph at `z` on `[p, q]`.
        let γ : ℝ → V := fun s ↦ (1 - s) • p + s • q
        let h : ℝ → ℝ := fun s ↦ (γ s).fst - φ (γ s).snd
        have hγ_cont : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hh_cont : Continuous h :=
          ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E)).comp hγ_cont).sub
            (hφ.continuous.comp
              ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)).comp hγ_cont))
        have hh0 : h 0 ≤ 0 := by simp only [h, γ, sub_zero, one_smul, zero_smul, add_zero]; linarith
        have hh1 : 0 ≤ h 1 := by simp only [h, γ, sub_self, zero_smul, one_smul, zero_add]; linarith
        obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ :=
          intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hh_cont.continuousOn ⟨hh0, hh1⟩
        let z : V := γ s₀
        have hz : z.fst = φ z.snd := sub_eq_zero.mp hs₀_eq
        have hpz : ‖nitscheExtend L φ u p - u z‖ ≤ Cg * ‖p - z‖ :=
          nitscheExtend_sub_graph_bound hφ hu_lip hz
        have hqz : ‖u z - nitscheExtend L φ u q‖ ≤ (Mu : ℝ) * ‖z - q‖ := by
          have hnq : nitscheExtend L φ u q = u q := by simp [nitscheExtend, hq]
          rw [hnq]
          simpa [dist_eq_norm] using hu_lip.dist_le_mul z q
        have hdpz : ‖p - z‖ = s₀ * ‖p - q‖ := by
          have : p - z = s₀ • (p - q) := by dsimp only [z, γ]; module
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀_mem.1]
        have hdzq : ‖z - q‖ = (1 - s₀) * ‖p - q‖ := by
          have : z - q = (1 - s₀) • (p - q) := by dsimp only [z, γ]; module
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs₀_mem.2])]
        have htri : ‖nitscheExtend L φ u p - nitscheExtend L φ u q‖ ≤
            ‖nitscheExtend L φ u p - u z‖ + ‖u z - nitscheExtend L φ u q‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (nitscheExtend L φ u p - u z) (u z - nitscheExtend L φ u q)
        have hCg_le : Cg ≤ M_all := (le_max_right _ _).trans (le_max_left _ _)
        have hMu_le : (Mu : ℝ) ≤ M_all := (le_max_left _ _).trans (le_max_left _ _)
        calc ‖nitscheExtend L φ u p - nitscheExtend L φ u q‖
            ≤ Cg * ‖p - z‖ + (Mu : ℝ) * ‖z - q‖ := htri.trans (add_le_add hpz hqz)
          _ ≤ M_all * ‖p - z‖ + M_all * ‖z - q‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hCg_le (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hMu_le (norm_nonneg _))
          _ = M_all * (‖p - z‖ + ‖z - q‖) := by ring
          _ = M_all * ‖p - q‖ := by rw [hdpz, hdzq]; ring
    · by_cases hq : q.fst < φ q.snd
      · -- Symmetric to Case 3: `q` strictly below graph, `p` on or above graph.
        let γ : ℝ → V := fun s ↦ (1 - s) • q + s • p
        let h : ℝ → ℝ := fun s ↦ (γ s).fst - φ (γ s).snd
        have hγ_cont : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hh_cont : Continuous h :=
          ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E)).comp hγ_cont).sub
            (hφ.continuous.comp
              ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)).comp hγ_cont))
        have hh0 : h 0 ≤ 0 := by simp only [h, γ, sub_zero, one_smul, zero_smul, add_zero]; linarith
        have hh1 : 0 ≤ h 1 := by simp only [h, γ, sub_self, zero_smul, one_smul, zero_add]; linarith
        obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ :=
          intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hh_cont.continuousOn ⟨hh0, hh1⟩
        let z : V := γ s₀
        have hz : z.fst = φ z.snd := sub_eq_zero.mp hs₀_eq
        have hqz : ‖nitscheExtend L φ u q - u z‖ ≤ Cg * ‖q - z‖ :=
          nitscheExtend_sub_graph_bound hφ hu_lip hz
        have hpz : ‖nitscheExtend L φ u p - u z‖ ≤ (Mu : ℝ) * ‖p - z‖ := by
          have hnp : nitscheExtend L φ u p = u p := by simp [nitscheExtend, hp]
          rw [hnp]
          simpa [dist_eq_norm] using hu_lip.dist_le_mul p z
        have hdqz : ‖q - z‖ = s₀ * ‖p - q‖ := by
          have : q - z = s₀ • (q - p) := by dsimp only [z, γ]; module
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀_mem.1, norm_sub_rev]
        have hdpz : ‖p - z‖ = (1 - s₀) * ‖p - q‖ := by
          have : p - z = (1 - s₀) • (p - q) := by dsimp only [z, γ]; module
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs₀_mem.2])]
        have htri : ‖nitscheExtend L φ u p - nitscheExtend L φ u q‖ ≤
            ‖nitscheExtend L φ u p - u z‖ + ‖nitscheExtend L φ u q - u z‖ := by
          have h := norm_add_le (nitscheExtend L φ u p - u z) (u z - nitscheExtend L φ u q)
          rwa [sub_add_sub_cancel, norm_sub_rev (u z)] at h
        have hCg_le : Cg ≤ M_all := (le_max_right _ _).trans (le_max_left _ _)
        have hMu_le : (Mu : ℝ) ≤ M_all := (le_max_left _ _).trans (le_max_left _ _)
        calc ‖nitscheExtend L φ u p - nitscheExtend L φ u q‖
            ≤ (Mu : ℝ) * ‖p - z‖ + Cg * ‖q - z‖ := htri.trans (add_le_add hpz hqz)
          _ ≤ M_all * ‖p - z‖ + M_all * ‖q - z‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hMu_le (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hCg_le (norm_nonneg _))
          _ = M_all * (‖p - z‖ + ‖q - z‖) := by ring
          _ = M_all * ‖p - q‖ := by rw [hdpz, hdqz]; ring
      · -- Both on or above graph: `nitscheExtend = u`.
        simp only [nitscheExtend, hp, hq, ↓reduceIte]
        have hMu_le : (Mu : ℝ) ≤ M_all := (le_max_left _ _).trans (le_max_left _ _)
        calc ‖u p - u q‖ ≤ (Mu : ℝ) * ‖p - q‖ := by
              simpa [dist_eq_norm] using hu_lip.dist_le_mul p q
          _ ≤ M_all * ‖p - q‖ := mul_le_mul_of_nonneg_right hMu_le (norm_nonneg _)
  · rw [Real.coe_toNNReal _ hM_all_nn]
    have h1 : MD ≤ 2 * (2 + (L : ℝ)) * MD := by nlinarith [L.coe_nonneg, hMD_nn]
    exact (hD_bound x hx).trans (h1.trans (le_max_right _ _))
  · rw [Real.coe_toNNReal _ hM_all_nn]
    exact (hDu_bd x).trans ((le_max_left _ _).trans (le_max_left _ _))

private theorem volume_graph_eq_zero (φ : E → ℝ) (hφ : Continuous φ) :
    volume {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} = 0 := by
  let S : Set (WithLp 2 (ℝ × E)) := {x | x.fst = φ x.snd}
  have hS_meas : MeasurableSet S :=
    isClosed_eq (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E))
      (hφ.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E))) |>.measurableSet
  have hmp := WithLp.volume_preserving_toLp ℝ E
  rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
  have hpre : WithLp.toLp 2 ⁻¹' S = {p : ℝ × E | p.1 = φ p.2} := by ext p; rfl
  rw [hpre]
  have hm_pre : MeasurableSet {p : ℝ × E | p.1 = φ p.2} :=
    (isClosed_eq continuous_fst (hφ.comp continuous_snd)).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm_pre]
  simp

/-- Cauchy--Schwarz on `[2, 3]`: `(∫_2^3 g)² ≤ ∫_2^3 g²` for continuous `g : ℝ → ℝ`. -/
private theorem sq_intervalIntegral_two_three_le {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ lam in (2 : ℝ)..3, g lam) ^ 2 ≤ ∫ lam in (2 : ℝ)..3, (g lam) ^ 2 := by
  let c : ℝ := ∫ lam in (2 : ℝ)..3, g lam
  have hnn : 0 ≤ ∫ lam in (2 : ℝ)..3, (g lam - c) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hexp : (fun lam ↦ (g lam - c) ^ 2) = fun lam ↦ (g lam) ^ 2 - (2 * c) * g lam + c ^ 2 := by
    funext lam; ring
  have h1 : IntervalIntegrable (fun lam ↦ (g lam) ^ 2 - (2 * c) * g lam) volume 2 3 :=
    (by fun_prop : Continuous fun lam ↦ (g lam) ^ 2 - (2 * c) * g lam).intervalIntegrable 2 3
  have h2 : IntervalIntegrable (fun lam ↦ (g lam) ^ 2) volume 2 3 :=
    (by fun_prop : Continuous fun lam ↦ (g lam) ^ 2).intervalIntegrable 2 3
  have h3 : IntervalIntegrable (fun lam ↦ (2 * c) * g lam) volume 2 3 :=
    (by fun_prop : Continuous fun lam ↦ (2 * c) * g lam).intervalIntegrable 2 3
  rw [hexp, intervalIntegral.integral_add h1 intervalIntegrable_const,
    intervalIntegral.integral_sub h2 h3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnn
  have hc_eq : (∫ lam in (2 : ℝ)..3, g lam) = c := rfl
  rw [hc_eq] at hnn
  norm_num at hnn
  nlinarith

end NitscheEpigraph

/-- **Smooth Epigraph Korn Inequality (under standard Lean axioms)**: for any Lipschitz constant
`L` on a
finite-dimensional real inner product space `E`, there exists `C > 0` depending only on `E` and `L`
such that for every `L`-Lipschitz graph `φ : E → ℝ` and every `C^∞_c` field
`u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)`,
`∫_{φ(y) < t} eucHsSq(Du) ≤ C ∫_{φ(y) < t} eucHsSq(symPartL(Du))`. -/
theorem exists_epigraph_korn_bound (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : E → ℝ), LipschitzWith L φ →
      ∀ (u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)),
        ContDiff ℝ ∞ u → HasCompactSupport u →
        ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, eucHsSq (fderiv ℝ u x) ≤
          C * ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst},
            eucHsSq (symPartL (fderiv ℝ u x)) := by
  let V := WithLp 2 (ℝ × E)
  obtain ⟨K, hK_nn, hgrad_bd⟩ := exists_gradient_epigraphDist_fderiv_bound (E := E) L
  let CA : ℝ := 1 + 3 * (2 + 2 * (L : ℝ))
  let Csym : ℝ := 16 * CA ^ 2 + 10 * K
  let C₁ : ℝ := (Module.finrank ℝ V : ℝ) * Csym ^ 2
  let C_epi : ℝ := 2 * (1 + 3 * C₁)
  refine ⟨C_epi, by positivity, fun φ hφ u hu hcpt ↦ ?_⟩
  let Spos : Set V := {x : V | φ x.snd < x.fst}
  let Sneg : Set V := {x : V | x.fst < φ x.snd}
  have hSpos_open : IsOpen Spos :=
    isOpen_lt (hφ.continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)))
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E))
  have hSneg_open : IsOpen Sneg :=
    isOpen_lt (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E))
      (hφ.continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)))
  have hfd_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  let w : V → V := nitscheExtend L φ u
  let D : V → (V →L[ℝ] V) := fun x ↦ if x.fst < φ x.snd then nitscheDeriv L φ u x else fderiv ℝ u x
  obtain ⟨M, hM_lip, hM_D, hM_Du⟩ := lipschitzWith_nitscheExtend hφ hu hcpt
  have hcompl_zero : volume {x : V | x.fst = φ x.snd} = 0 :=
    volume_graph_eq_zero φ hφ.continuous
  have hD_ae : ∀ᵐ x ∂volume, HasFDerivAt w (D x) x := by
    filter_upwards [compl_mem_ae_iff.mpr hcompl_zero] with x hx
    have hne : x.fst ≠ φ x.snd := hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [D, hlt, ↓reduceIte]
      exact hasFDerivAt_nitscheExtend_below hφ hu hcpt hlt
    · have hnot : ¬(x.fst < φ x.snd) := not_lt.mpr hgt.le
      simp only [D, hnot, ↓reduceIte]
      have hev : w =ᶠ[𝓝 x] u := by
        filter_upwards [hSpos_open.mem_nhds hgt] with z hz
        change φ z.snd < z.fst at hz
        simp only [w, nitscheExtend, not_lt.mpr hz.le, ↓reduceIte]
      exact (hu.differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq hev
  have hD_meas : AEStronglyMeasurable D volume :=
    (measurable_fderiv ℝ w).aestronglyMeasurable.congr (hD_ae.mono fun _ hx ↦ hx.fderiv)
  have hD_bd : ∀ᵐ x ∂volume, ‖D x‖ ≤ (M : ℝ) :=
    ae_of_all _ fun x ↦ by
      dsimp only [D]
      split_ifs with hx
      · exact hM_D x hx
      · exact hM_Du x
  have hkorn_w : ∫ x : V, eucHsSq (D x) ≤ 2 * ∫ x : V, eucHsSq (symPartL (D x)) :=
    integral_hsNormSq_le_two_mul_symPart_of_lipschitz hM_lip
      (hasCompactSupport_nitscheExtend hφ hcpt) hD_ae hD_meas hD_bd
  have hD_zero_out : ∀ᵐ x ∂volume, x ∉ tsupport w → D x = 0 := by
    filter_upwards [hD_ae] with x hx hnot
    have hev : w =ᶠ[𝓝 x] fun _ ↦ (0 : V) :=
      Filter.eventuallyEq_of_mem ((isClosed_tsupport w).isOpen_compl.mem_nhds hnot)
        fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
    rw [← hx.fderiv, hev.fderiv_eq, fderiv_const_apply]
  have hKw_cpt : IsCompact (tsupport w) := (hasCompactSupport_nitscheExtend hφ hcpt).isCompact
  have hint_D : Integrable (fun x : V ↦ eucHsSq (D x)) volume := by
    let B : ℝ := (Module.finrank ℝ V : ℝ) * (M : ℝ) ^ 2
    have hind_int : Integrable ((tsupport w).indicator (fun _ : V ↦ B)) volume :=
      (integrable_indicator_iff hKw_cpt.measurableSet).mpr
        (integrableOn_const (hs := hKw_cpt.measure_lt_top.ne))
    refine hind_int.mono' (continuous_eucHsSq.comp_aestronglyMeasurable hD_meas) ?_
    filter_upwards [hD_bd, hD_zero_out] with x hbd hzero
    rw [Real.norm_of_nonneg (eucHsSq_nonneg _)]
    by_cases hxK : x ∈ tsupport w
    · rw [Set.indicator_of_mem hxK]
      exact (hsNormSq_le_finrank_mul_opNorm_sq _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (Nat.cast_nonneg _))
    · rw [Set.indicator_of_notMem hxK, hzero hxK, eucHsSq_zero]
  have hint_symD : Integrable (fun x : V ↦ eucHsSq (symPartL (D x))) volume := by
    refine hint_D.mono'
      ((continuous_eucHsSq.comp symPartL.continuous).comp_aestronglyMeasurable hD_meas)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (eucHsSq_nonneg _)]
    exact hsNormSq_symPartL_le _
  let G : V → ℝ := fun z ↦ eucHsSq (symPartL (fderiv ℝ u z))
  have hG_cont : Continuous G := continuous_eucHsSq.comp (symPartL.continuous.comp hfd_cont)
  have hG_int : Integrable G volume :=
    hG_cont.integrable_of_hasCompactSupport
      ((hcpt.fderiv ℝ).comp_left (g := fun T : V →L[ℝ] V ↦ eucHsSq (symPartL T))
        (by simp [map_zero, eucHsSq_zero]))
  have hpos_le : ∫ x in Spos, eucHsSq (fderiv ℝ u x) ≤ ∫ x : V, eucHsSq (D x) := by
    have heq : ∫ x in Spos, eucHsSq (fderiv ℝ u x) = ∫ x in Spos, eucHsSq (D x) :=
      setIntegral_congr_fun hSpos_open.measurableSet fun x hx ↦ by
        change φ x.snd < x.fst at hx
        simp only [D, not_lt.mpr hx.le, ↓reduceIte]
    rw [heq]
    exact setIntegral_le_integral hint_D (ae_of_all _ fun x ↦ eucHsSq_nonneg _)
  have hsplit_sym : ∫ x : V, eucHsSq (symPartL (D x)) =
      (∫ x in Spos, G x) + ∫ x in Sneg, eucHsSq (symPartL (D x)) := by
    have hcompl : volume (Spos ∪ Sneg)ᶜ = 0 := by
      have : (Spos ∪ Sneg)ᶜ = {x : V | x.fst = φ x.snd} := by
        ext x
        change ¬(φ x.snd < x.fst ∨ x.fst < φ x.snd) ↔ x.fst = φ x.snd
        rw [not_or, not_lt, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
      rw [this]; exact hcompl_zero
    rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr hcompl),
      setIntegral_union
        (disjoint_left.mpr fun x h1 h2 ↦
          lt_asymm (show φ x.snd < x.fst from h1) (show x.fst < φ x.snd from h2))
        hSneg_open.measurableSet
        hint_symD.integrableOn hint_symD.integrableOn]
    congr 1
    exact setIntegral_congr_fun hSpos_open.measurableSet fun x hx ↦ by
      change φ x.snd < x.fst at hx
      simp only [D, G, not_lt.mpr hx.le, ↓reduceIte]
  -- Pointwise symmetric-strain bound on `Sneg`
  have hw_cont : Continuous nitscheWeight :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hpt_neg : ∀ x ∈ Sneg,
      eucHsSq (symPartL (D x)) ≤
        C₁ * ∫ lam in (2 : ℝ)..3, G (epigraphReflect L φ lam x) := fun x hx ↦ by
    change x.fst < φ x.snd at hx
    have hDx : D x = nitscheDeriv L φ u x := by simp only [D, hx, ↓reduceIte]
    rw [hDx]
    have hT_cont : Continuous (fun lam : ℝ ↦ epigraphReflect L φ lam x) :=
      continuous_epigraphReflect_lam L φ x
    have hA_cont : Continuous (fun lam : ℝ ↦ reflectDeriv L φ lam x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    let g : ℝ → ℝ := fun lam ↦ ‖symPartL (fderiv ℝ u (epigraphReflect L φ lam x))‖
    have hg_cont : Continuous g :=
      continuous_norm.comp (symPartL.continuous.comp (hfd_cont.comp hT_cont))
    let I1_fn : ℝ → (V →L[ℝ] V) := fun lam ↦
      nitscheWeight lam •
        ((reflectDeriv L φ lam x)†.comp ((fderiv ℝ u (epigraphReflect L φ lam x)).comp
          (reflectDeriv L φ lam x)))
    have hI1_cont : Continuous I1_fn :=
      hw_cont.smul <|
        (ContinuousLinearMap.compL ℝ V V V).isBoundedBilinearMap.continuous.comp
          ((ContinuousLinearMap.adjoint.continuous.comp hA_cont).prodMk
            ((ContinuousLinearMap.compL ℝ V V V).isBoundedBilinearMap.continuous.comp
              ((hfd_cont.comp hT_cont).prodMk hA_cont)))
    have hterm1 : ‖symPartL (∫ lam in (2 : ℝ)..3, I1_fn lam)‖ ≤
        (16 * CA ^ 2) * ∫ lam in (2 : ℝ)..3, g lam := by
      rw [← symPartL.intervalIntegral_comp_comm (hI1_cont.intervalIntegrable 2 3),
        ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((symPartL.continuous.comp hI1_cont).norm.intervalIntegrable 2 3)
        ((continuous_const.mul hg_cont).intervalIntegrable 2 3) fun lam hlam ↦ ?_
      have hsym_pt : symPartL (I1_fn lam) =
          nitscheWeight lam •
            ((reflectDeriv L φ lam x)†.comp
              ((symPartL (fderiv ℝ u (epigraphReflect L φ lam x))).comp
                (reflectDeriv L φ lam x))) := by
        simp only [I1_fn, map_smul, symPartL_adjoint_comp_comp]
      rw [hsym_pt, norm_smul, Real.norm_eq_abs]
      have hA : ‖reflectDeriv L φ lam x‖ ≤ CA := norm_reflectDeriv_le hφ hlam hx
      have hA' : ‖(reflectDeriv L φ lam x)†‖ ≤ CA := by rwa [LinearIsometryEquiv.norm_map]
      have hcomp : ‖(reflectDeriv L φ lam x)†.comp
          ((symPartL (fderiv ℝ u (epigraphReflect L φ lam x))).comp (reflectDeriv L φ lam x))‖ ≤
          CA ^ 2 * g lam := by
        calc _ ≤ ‖(reflectDeriv L φ lam x)†‖ *
                ‖(symPartL (fderiv ℝ u (epigraphReflect L φ lam x))).comp
                  (reflectDeriv L φ lam x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ CA * (g lam * CA) :=
              mul_le_mul hA' ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left hA (norm_nonneg _))) (norm_nonneg _) (by positivity)
          _ = CA ^ 2 * g lam := by ring
      calc |nitscheWeight lam| * _ ≤ 16 * (CA ^ 2 * g lam) :=
            mul_le_mul (abs_nitscheWeight_le hlam) hcomp (norm_nonneg _) (by norm_num)
        _ = 16 * CA ^ 2 * g lam := by ring
    have hterm2 : ‖symPartL ((∫ lam in (2 : ℝ)..3,
          nitschePrim lam *
            ⟪(vertVec : V),
              symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ) •
          (epigraphDist L φ x • fderiv ℝ (∇ (epigraphDist L φ)) x))‖ ≤
        (10 * K) * ∫ lam in (2 : ℝ)..3, g lam := by
      rw [map_smul, norm_smul]
      have hsc_int : IntervalIntegrable (fun lam : ℝ ↦
          nitschePrim lam *
            ⟪(vertVec : V),
              symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ) volume 2 3 := by
        have hprim_cont : Continuous nitschePrim := by unfold nitschePrim; fun_prop
        have hin_cont : Continuous (fun lam : ℝ ↦
            ⟪(vertVec : V),
              symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ) :=
          continuous_const.inner
            (((ContinuousLinearMap.apply ℝ V (vertVec : V)).continuous).comp
              (symPartL.continuous.comp (hfd_cont.comp hT_cont)))
        exact (hprim_cont.mul hin_cont).intervalIntegrable 2 3
      have hsc : ‖∫ lam in (2 : ℝ)..3,
          nitschePrim lam *
            ⟪(vertVec : V),
              symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ‖ ≤
          10 * ∫ lam in (2 : ℝ)..3, g lam := by
        rw [← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
        refine intervalIntegral.integral_mono_on (by norm_num)
          hsc_int.norm ((continuous_const.mul hg_cont).intervalIntegrable 2 3) fun lam hlam ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hin : |⟪(vertVec : V),
            symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)⟫_ℝ| ≤ g lam := by
          calc _ ≤ ‖(vertVec : V)‖ *
                  ‖symPartL (fderiv ℝ u (epigraphReflect L φ lam x)) (vertVec : V)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ 1 * (g lam * 1) := by
                rw [norm_vertVec]
                gcongr
                simpa [g, norm_vertVec] using
                  (symPartL (fderiv ℝ u (epigraphReflect L φ lam x))).le_opNorm vertVec
            _ = g lam := by ring
        exact mul_le_mul (abs_nitschePrim_le hlam) hin (abs_nonneg _) (by norm_num)
      have hhess : ‖symPartL (epigraphDist L φ x • fderiv ℝ (∇ (epigraphDist L φ)) x)‖ ≤ K := by
        refine (norm_symPartL_le _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (epigraphDist_pos hφ hx)]
        exact (hgrad_bd φ hφ x hx).2
      calc _ ≤ (10 * ∫ lam in (2 : ℝ)..3, g lam) * K :=
            mul_le_mul hsc hhess (norm_nonneg _) (by
              exact mul_nonneg (by norm_num)
                (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _))
        _ = 10 * K * ∫ lam in (2 : ℝ)..3, g lam := by ring
    have hnorm_sym : ‖symPartL (nitscheDeriv L φ u x)‖ ≤ Csym * ∫ lam in (2 : ℝ)..3, g lam := by
      unfold nitscheDeriv
      rw [map_sub]
      calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
        _ ≤ (16 * CA ^ 2) * (∫ lam in (2 : ℝ)..3, g lam) +
              (10 * K) * (∫ lam in (2 : ℝ)..3, g lam) := add_le_add hterm1 hterm2
        _ = Csym * ∫ lam in (2 : ℝ)..3, g lam := by dsimp only [Csym]; ring
    have hcs : (∫ lam in (2 : ℝ)..3, g lam) ^ 2 ≤
        ∫ lam in (2 : ℝ)..3, G (epigraphReflect L φ lam x) :=
      (sq_intervalIntegral_two_three_le hg_cont).trans <|
        intervalIntegral.integral_mono_on (by norm_num)
          ((hg_cont.pow 2).intervalIntegrable 2 3)
          ((hG_cont.comp hT_cont).intervalIntegrable 2 3) fun lam _ ↦
            opNorm_sq_le_eucHsSq _
    calc eucHsSq (symPartL (nitscheDeriv L φ u x))
        ≤ (Module.finrank ℝ V : ℝ) * ‖symPartL (nitscheDeriv L φ u x)‖ ^ 2 :=
          hsNormSq_le_finrank_mul_opNorm_sq _
      _ ≤ (Module.finrank ℝ V : ℝ) * (Csym * ∫ lam in (2 : ℝ)..3, g lam) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_sym 2)
            (Nat.cast_nonneg _)
      _ = C₁ * (∫ lam in (2 : ℝ)..3, g lam) ^ 2 := by dsimp only [C₁]; ring
      _ ≤ C₁ * ∫ lam in (2 : ℝ)..3, G (epigraphReflect L φ lam x) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
  -- Measurable reflection map for Tonelli / Fubini in `ENNReal`
  let δ_meas : V → ℝ := Sneg.indicator (epigraphDist L φ)
  have hδ_meas : Measurable δ_meas := by
    have hopen_inter (U : Set ℝ) (hU : IsOpen U) : IsOpen (Sneg ∩ epigraphDist L φ ⁻¹' U) :=
      isOpen_iff_mem_nhds.mpr fun x ⟨hxS, hxU⟩ ↦
        Filter.inter_mem (hSneg_open.mem_nhds hxS)
          ((hasFDerivAt_epigraphDist hφ hxS).continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
    refine measurable_of_isOpen fun U hU ↦ ?_
    by_cases h0 : (0 : ℝ) ∈ U
    · have hpre : δ_meas ⁻¹' U = Snegᶜ ∪ (Sneg ∩ epigraphDist L φ ⁻¹' U) := by
        ext x
        by_cases hx : x ∈ Sneg
        · simp [δ_meas, hx]
        · simp [δ_meas, hx, h0]
      rw [hpre]
      exact hSneg_open.isClosed_compl.measurableSet.union (hopen_inter U hU).measurableSet
    · have hpre : δ_meas ⁻¹' U = Sneg ∩ epigraphDist L φ ⁻¹' U := by
        ext x
        by_cases hx : x ∈ Sneg
        · simp [δ_meas, hx]
        · simp [δ_meas, hx, h0]
      rw [hpre]
      exact (hopen_inter U hU).measurableSet
  let R_meas : ℝ → V → V := fun lam x ↦ WithLp.toLp 2 (x.fst + lam * δ_meas x, x.snd)
  have hR_eq : ∀ lam : ℝ, ∀ x ∈ Sneg, R_meas lam x = epigraphReflect L φ lam x := fun lam x hx ↦ by
    rw [epigraphReflect_eq]
    simp only [R_meas, δ_meas, Set.indicator_of_mem hx]
  have hR_meas : Measurable (fun p : V × ℝ ↦ R_meas p.2 p.1) := by
    have hfst : Measurable (fun p : V × ℝ ↦ p.1.fst) :=
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ E)).measurable.comp measurable_fst
    have hsnd : Measurable (fun p : V × ℝ ↦ p.1.snd) :=
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ E)).measurable.comp measurable_fst
    exact (WithLp.prod_continuous_toLp 2 ℝ E).measurable.comp
      ((hfst.add (measurable_snd.mul (hδ_meas.comp measurable_fst))).prodMk hsnd)
  let F : V → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (G z)
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp hG_cont.measurable
  -- `V`-dimensional reflection bound for each `lam ∈ [2, 3]`
  have hrefl_V (lam : ℝ) (hlam : lam ∈ Icc (2 : ℝ) 3) :
      ∫⁻ x in Sneg, F (R_meas lam x) ≤ 3 * ∫⁻ x in Spos, F x := by
    have hmp := WithLp.volume_preserving_toLp ℝ E
    have hemb : MeasurableEmbedding (WithLp.toLp 2 : ℝ × E → V) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph.toMeasurableEquiv
        |>.measurableEmbedding
    have hR_lam_meas : Measurable (R_meas lam) :=
      hR_meas.comp (measurable_id.prodMk measurable_const)
    have hLHS : ∫⁻ x in Sneg, F (R_meas lam x) =
        ∫⁻ y : E, ∫⁻ t in Iio (φ y),
          F (WithLp.toLp 2 (t + lam * epigraphDist L φ (WithLp.toLp 2 (t, y)), y)) := by
      rw [← lintegral_indicator hSneg_open.measurableSet, ← hmp.lintegral_comp_emb hemb]
      rw [Measure.volume_eq_prod]
      have hmeas_ind : Measurable (fun p : ℝ × E ↦
          Sneg.indicator (fun x ↦ F (R_meas lam x)) (WithLp.toLp 2 p)) :=
        ((hF_meas.comp hR_lam_meas).indicator hSneg_open.measurableSet).comp hemb.measurable
      rw [lintegral_prod_symm _ hmeas_ind.aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      rw [← lintegral_indicator measurableSet_Iio]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t < φ y
      · have hxS : WithLp.toLp 2 (t, y) ∈ Sneg := ht
        simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (show t ∈ Iio (φ y) from ht),
          R_meas, δ_meas]
      · have hxS : WithLp.toLp 2 (t, y) ∉ Sneg := ht
        simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (show t ∉ Iio (φ y) from ht)]
    have hRHS : ∫⁻ x in Spos, F x =
        ∫⁻ y : E, ∫⁻ r in Ioi (φ y), F (WithLp.toLp 2 (r, y)) := by
      rw [← lintegral_indicator hSpos_open.measurableSet, ← hmp.lintegral_comp_emb hemb]
      rw [Measure.volume_eq_prod]
      have hmeas_ind : Measurable (fun p : ℝ × E ↦
          Spos.indicator F (WithLp.toLp 2 p)) :=
        (hF_meas.indicator hSpos_open.measurableSet).comp hemb.measurable
      rw [lintegral_prod_symm _ hmeas_ind.aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : φ y < r
      · have hxS : WithLp.toLp 2 (r, y) ∈ Spos := hr
        simp [Set.indicator_of_mem hxS, Set.indicator_of_mem (show r ∈ Ioi (φ y) from hr)]
      · have hxS : WithLp.toLp 2 (r, y) ∉ Spos := hr
        simp [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (show r ∉ Ioi (φ y) from hr)]
    rw [hLHS, hRHS, ← lintegral_const_mul' 3 _ (by simp)]
    refine lintegral_mono fun y ↦ ?_
    exact lintegral_comp_epigraphReflect_le hφ hlam y (fun t ↦ F (WithLp.toLp 2 (t, y)))
  -- Integrate `hpt_neg` over `Sneg` using Tonelli (`lintegral_lintegral_swap`)
  have hneg_le : ∫ x in Sneg, eucHsSq (symPartL (D x)) ≤ 3 * C₁ * ∫ x in Spos, G x := by
    have hpos_int_nn : 0 ≤ ∫ x in Spos, G x :=
      setIntegral_nonneg hSpos_open.measurableSet fun _ _ ↦ eucHsSq_nonneg _
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [ofReal_integral_eq_lintegral_ofReal hint_symD.integrableOn
      (ae_of_all _ fun _ ↦ eucHsSq_nonneg _)]
    have hstep1 : ∫⁻ x in Sneg, ENNReal.ofReal (eucHsSq (symPartL (D x))) ≤
        ENNReal.ofReal C₁ *
          ∫⁻ x in Sneg, ∫⁻ lam in Ioc (2 : ℝ) 3, F (R_meas lam x) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' hSneg_open.measurableSet (ae_of_all _ fun x hx ↦ ?_)
      have h1 := ENNReal.ofReal_le_ofReal (hpt_neg x hx)
      rw [ENNReal.ofReal_mul (by positivity)] at h1
      have hT_cont : Continuous (fun lam : ℝ ↦ epigraphReflect L φ lam x) :=
        continuous_epigraphReflect_lam L φ x
      have h2 : ENNReal.ofReal (∫ lam in (2 : ℝ)..3, G (epigraphReflect L φ lam x)) =
          ∫⁻ lam in Ioc (2 : ℝ) 3, F (R_meas lam x) := by
        have hGT_int : IntegrableOn (fun lam ↦ G (epigraphReflect L φ lam x)) (Ioc (2 : ℝ) 3)
            volume :=
          (hG_cont.comp hT_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3),
          ofReal_integral_eq_lintegral_ofReal hGT_int (ae_of_all _ fun _ ↦ eucHsSq_nonneg _)]
        exact lintegral_congr fun lam ↦ by simp only [F, hR_eq lam x hx]
      rwa [h2] at h1
    have hswap : ∫⁻ x in Sneg, ∫⁻ lam in Ioc (2 : ℝ) 3, F (R_meas lam x) =
        ∫⁻ lam in Ioc (2 : ℝ) 3, ∫⁻ x in Sneg, F (R_meas lam x) :=
      lintegral_lintegral_swap (hF_meas.comp hR_meas).aemeasurable
    have hstep2 : ∫⁻ lam in Ioc (2 : ℝ) 3, ∫⁻ x in Sneg, F (R_meas lam x) ≤
        3 * ∫⁻ x in Spos, F x := by
      calc ∫⁻ lam in Ioc (2 : ℝ) 3, ∫⁻ x in Sneg, F (R_meas lam x)
          ≤ ∫⁻ _lam in Ioc (2 : ℝ) 3, 3 * ∫⁻ x in Spos, F x :=
            setLIntegral_mono_ae' measurableSet_Ioc
              (ae_of_all _ fun lam hlam ↦ hrefl_V lam ⟨hlam.1.le, hlam.2⟩)
        _ = (3 * ∫⁻ x in Spos, F x) * volume (Ioc (2 : ℝ) 3) := setLIntegral_const _ _
        _ = 3 * ∫⁻ x in Spos, F x := by
            rw [Real.volume_Ioc]
            norm_num
    have hRHS_eq : ENNReal.ofReal (3 * C₁ * ∫ x in Spos, G x) =
        ENNReal.ofReal C₁ * (3 * ∫⁻ x in Spos, F x) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ofReal_integral_eq_lintegral_ofReal hG_int.integrableOn
          (ae_of_all _ fun _ ↦ eucHsSq_nonneg _)]
      have h3 : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
      rw [h3]
      ring
    rw [hRHS_eq]
    calc ∫⁻ x in Sneg, ENNReal.ofReal (eucHsSq (symPartL (D x)))
        ≤ ENNReal.ofReal C₁ * ∫⁻ x in Sneg, ∫⁻ lam in Ioc (2 : ℝ) 3, F (R_meas lam x) := hstep1
      _ = ENNReal.ofReal C₁ * ∫⁻ lam in Ioc (2 : ℝ) 3, ∫⁻ x in Sneg, F (R_meas lam x) := by
          rw [hswap]
      _ ≤ ENNReal.ofReal C₁ * (3 * ∫⁻ x in Spos, F x) := by gcongr
  calc ∫ x in Spos, eucHsSq (fderiv ℝ u x)
      ≤ ∫ x : V, eucHsSq (D x) := hpos_le
    _ ≤ 2 * ∫ x : V, eucHsSq (symPartL (D x)) := hkorn_w
    _ = 2 * ((∫ x in Spos, G x) + ∫ x in Sneg, eucHsSq (symPartL (D x))) := by rw [hsplit_sym]
    _ ≤ 2 * ((∫ x in Spos, G x) + 3 * C₁ * ∫ x in Spos, G x) := by linarith
    _ = C_epi * ∫ x in Spos, G x := by dsimp only [C_epi]; ring

end TauCeti.PDE
