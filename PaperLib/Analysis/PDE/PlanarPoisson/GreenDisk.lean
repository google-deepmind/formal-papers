/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.PDE.GreenFunction.Planar

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Set Oscillation, Removable Punctured-Disk Harmonics, and Unit-Disk Green Continuity

This module introduces set oscillation `PaperLib.Real.oscOn`, proves the removable-singularity
theorem for bounded harmonic functions on the punctured unit disk vanishing on the unit circle,
defines the unit-disk Dirichlet Green potential
`PaperLib.PDE.PlanarPoisson.greenPotentialUnitDisk` for `L^p` sources (`1 < p < ∞`), and
establishes its `L¹` kernel integrability, boundary vanishing on `sphere 0 1`, and continuity up
to the boundary on `closedBall 0 1`.

## Main declarations

* `PaperLib.Real.oscOn`: oscillation `sSup (f '' s) - sInf (f '' s)` of a real function on a set.
* `PaperLib.PDE.PlanarPoisson.eq_zero_of_harmonicOnNhd_punctured_unitBall`: removable singularity
  for bounded harmonic functions on the punctured unit disk vanishing on the unit circle.
* `PaperLib.PDE.PlanarPoisson.greenPotentialUnitDisk`: Dirichlet Green potential
  `∫ w in ball 0 1, planarGreenKernel z w * f w`.
* `PaperLib.PDE.PlanarPoisson.integrableOn_planarGreenKernel_mul`,
  `PaperLib.PDE.PlanarPoisson.greenPotentialUnitDisk_eq_zero_of_norm_eq_one`,
  `PaperLib.PDE.PlanarPoisson.continuousOn_closedBall_greenPotentialUnitDisk`: kernel
  integrability, boundary vanishing, and continuity on `closedBall 0 1` for `f ∈ L^p(B_1)`
  (`1 < p`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate ENNReal Real Topology

/-! ### Set oscillation -/

namespace PaperLib.Real

/-- The oscillation `sSup (f '' s) - sInf (f '' s)` of a real-valued function `f` on a set `s`.
Uses Mathlib's conditionally complete lattice defaults when `s` is empty or `f '' s` is
unbounded. -/
def oscOn {α : Type*} (f : α → ℝ) (s : Set α) : ℝ := sSup (f '' s) - sInf (f '' s)

/-- Defining formula for `PaperLib.Real.oscOn`. -/
theorem oscOn_def {α : Type*} (f : α → ℝ) (s : Set α) :
    oscOn f s = sSup (f '' s) - sInf (f '' s) := by rw [oscOn]

@[simp] theorem oscOn_empty {α : Type*} (f : α → ℝ) : oscOn f ∅ = 0 := by simp [oscOn_def]

@[simp] theorem oscOn_const {α : Type*} (c : ℝ) (s : Set α) : oscOn (fun _ ↦ c) s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [oscOn_def, hs.image_const, csSup_singleton, csInf_singleton, sub_self]

theorem oscOn_nonneg {α : Type*} {f : α → ℝ} {s : Set α}
    (hbdd : BddAbove (f '' s)) (hblw : BddBelow (f '' s)) : 0 ≤ oscOn f s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact sub_nonneg.mpr ((csInf_le hblw ⟨x, hx, rfl⟩).trans (le_csSup hbdd ⟨x, hx, rfl⟩))

theorem abs_sub_le_oscOn {α : Type*} {f : α → ℝ} {s : Set α}
    (hbdd : BddAbove (f '' s)) (hblw : BddBelow (f '' s))
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : |f x - f y| ≤ oscOn f s := by
  rw [oscOn_def, abs_le]; constructor <;>
    linarith [le_csSup hbdd ⟨x, hx, rfl⟩, csInf_le hblw ⟨x, hx, rfl⟩,
      le_csSup hbdd ⟨y, hy, rfl⟩, csInf_le hblw ⟨y, hy, rfl⟩]

theorem oscOn_congr {α : Type*} {f g : α → ℝ} {s : Set α} (h : EqOn f g s) :
    oscOn f s = oscOn g s := by rw [oscOn_def, oscOn_def, h.image_eq]

theorem oscOn_add_const {α : Type*} {f : α → ℝ} {s : Set α} (c : ℝ)
    (hbdd : BddAbove (f '' s)) (hblw : BddBelow (f '' s)) :
    oscOn (fun x ↦ f x + c) s = oscOn f s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hsup : sSup ((fun x ↦ f x + c) '' s) = sSup (f '' s) + c := by
      refine le_antisymm
        (csSup_le (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup hbdd ⟨x, hx, rfl⟩]))
        ?_
      have h1 : sSup (f '' s) ≤ sSup ((fun x ↦ f x + c) '' s) - c :=
        csSup_le (hs.image _) (by
          rintro _ ⟨x, hx, rfl⟩
          have h2 : f x + c ≤ sSup ((fun x ↦ f x + c) '' s) :=
            le_csSup (by obtain ⟨B, hB⟩ := hbdd; exact ⟨B + c, by
              rintro _ ⟨y, hy, rfl⟩; linarith [hB ⟨y, hy, rfl⟩]⟩) ⟨x, hx, rfl⟩
          linarith)
      linarith
    have hinf : sInf ((fun x ↦ f x + c) '' s) = sInf (f '' s) + c := by
      refine le_antisymm ?_
        (le_csInf (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hblw ⟨x, hx, rfl⟩]))
      have h1 : sInf ((fun x ↦ f x + c) '' s) - c ≤ sInf (f '' s) :=
        le_csInf (hs.image _) (by
          rintro _ ⟨x, hx, rfl⟩
          have h2 : sInf ((fun x ↦ f x + c) '' s) ≤ f x + c :=
            csInf_le (by obtain ⟨B, hB⟩ := hblw; exact ⟨B + c, by
              rintro _ ⟨y, hy, rfl⟩; linarith [hB ⟨y, hy, rfl⟩]⟩) ⟨x, hx, rfl⟩
          linarith)
      linarith
    rw [oscOn_def, oscOn_def, hsup, hinf]; ring

theorem oscOn_add_mul_log_norm_sphere {U : ℂ → ℝ} (a : ℝ) :
    oscOn (fun z : ℂ ↦ U z + a * Real.log ‖z‖) (sphere 0 1) = oscOn U (sphere 0 1) :=
  oscOn_congr fun z hz ↦ by simp [mem_sphere_zero_iff_norm.mp hz]

end PaperLib.Real

/-! ### Punctured-disk removable singularity and unit-disk Green potential -/

namespace PaperLib.PDE.PlanarPoisson

private lemma harmonicAt_log_div_norm {c : ℝ} {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (fun w : ℂ ↦ c * Real.log (2 / ‖w‖)) z := by
  have hfn : (fun w : ℂ ↦ c * Real.log (2 / ‖w‖)) =ᶠ[𝓝 z]
      fun w ↦ (-c) • Real.log ‖w‖ + c * Real.log 2 := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [Real.log_div two_ne_zero (norm_ne_zero_iff.mpr hw), smul_eq_mul]; ring
  exact (harmonicAt_congr_nhds hfn).2
    (((analyticAt_id.harmonicAt_log_norm hz).const_smul (c := -c)).add (harmonicAt_const _))

/-- **Removable singularity for bounded harmonic functions on the punctured unit disk.**
If `h : ℂ → ℝ` is continuous on `closedBall 0 1`, harmonic on `ball 0 1 \ {0}`, and vanishes on
`sphere 0 1`, then `h` vanishes on all of `closedBall 0 1`. -/
theorem eq_zero_of_harmonicOnNhd_punctured_unitBall {h : ℂ → ℝ}
    (hcont : ContinuousOn h (closedBall (0 : ℂ) 1))
    (hharm : HarmonicOnNhd h (ball (0 : ℂ) 1 \ {0}))
    (hbdry : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, h z = 0 := by
  have h_punct : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, h z = 0 := fun z hz ↦ by
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    let δ' := δ / (Real.log (2 / ‖z‖) + 1)
    have hlog_pos : 0 < Real.log (2 / ‖z‖) :=
      Real.log_pos ((one_lt_div hzn).mpr (by linarith [mem_closedBall_zero_iff.mp hz.1]))
    have hδ' : 0 < δ' := by positivity
    let ε := min (‖z‖ / 2) (2 * Real.exp (-(M + 1) / δ'))
    have hεpos : 0 < ε := lt_min (half_pos hzn) (mul_pos two_pos (Real.exp_pos _))
    let A : Set ℂ := closedBall (0 : ℂ) 1 \ ball (0 : ℂ) ε
    have hA_cpt : IsCompact A := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
    have hA_ne : ∀ w ∈ A, w ≠ 0 := fun w hw hw0 ↦ hw.2 (hw0 ▸ mem_ball_self hεpos)
    have hzA : z ∈ A := ⟨hz.1, fun hzb ↦
      ((min_le_left _ _).trans_lt (half_lt_self hzn)).not_gt (mem_ball_zero_iff.mp hzb)⟩
    have hA_int : ∀ w ∈ interior A, w ∈ ball (0 : ℂ) 1 \ {0} := fun w hw ↦ by
      have hwb := interior_mono sdiff_subset hw
      rw [interior_closedBall (0 : ℂ) one_ne_zero] at hwb; exact ⟨hwb, hA_ne w (interior_subset hw)⟩
    have hA_fr : frontier A ⊆ sphere (0 : ℂ) 1 ∪ sphere (0 : ℂ) ε := fun w hw ↦ by
      have hwA := hA_cpt.isClosed.frontier_subset hw
      by_cases h1 : ‖w‖ = 1
      · exact Or.inl (mem_sphere_zero_iff_norm.mpr h1)
      · by_cases h2 : ‖w‖ = ε
        · exact Or.inr (mem_sphere_zero_iff_norm.mpr h2)
        · exfalso
          have hw1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hwA.1) h1
          have hw2 := lt_of_le_of_ne (not_lt.mp (by simpa [mem_ball_zero_iff] using hwA.2))
            (Ne.symm h2)
          have hsub : ball (0 : ℂ) 1 \ closedBall (0 : ℂ) ε ⊆ A :=
            fun y hy ↦ ⟨ball_subset_closedBall hy.1, fun hyb ↦ hy.2 (ball_subset_closedBall hyb)⟩
          exact hw.2 ((isOpen_ball.sdiff isClosed_closedBall).subset_interior_iff.mpr hsub
            ⟨mem_ball_zero_iff.mpr hw1, fun hb ↦ hw2.not_ge (mem_closedBall_zero_iff.mp hb)⟩)
    let Φ : ℂ → ℝ := fun w ↦ δ' * Real.log (2 / ‖w‖)
    have hΦ_cont : ContinuousOn Φ A := continuousOn_const.mul ((continuousOn_const.div
      continuous_norm.continuousOn fun w hw ↦ norm_ne_zero_iff.mpr (hA_ne w hw)).log fun w hw ↦
        div_ne_zero two_ne_zero (norm_ne_zero_iff.mpr (hA_ne w hw)))
    have hΦ_harm : ∀ w ∈ interior A, HarmonicAt Φ w :=
      fun w hw ↦ harmonicAt_log_div_norm (hA_ne w (interior_subset hw))
    have hΦ_bdry : ∀ w ∈ frontier A, |h w| ≤ Φ w := fun w hw ↦ by
      rcases hA_fr hw with hw1 | hwε
      · rw [hbdry w hw1, abs_zero]
        simpa [Φ, mem_sphere_zero_iff_norm.mp hw1] using
          mul_nonneg hδ'.le (Real.log_nonneg (by norm_num))
      · have hhw : |h w| ≤ M := by
          simpa [Real.norm_eq_abs] using hM w (hA_cpt.isClosed.frontier_subset hw).1
        have hdiv : Real.exp ((M + 1) / δ') ≤ (2 : ℝ) / ε := by
          rw [le_div_iff₀ hεpos]
          calc Real.exp ((M + 1) / δ') * ε
              ≤ Real.exp ((M + 1) / δ') * (2 * Real.exp (-(M + 1) / δ')) := by
                gcongr; exact min_le_right _ _
            _ = 2 := by rw [mul_left_comm, ← Real.exp_add,
                show (M + 1) / δ' + -(M + 1) / δ' = 0 by ring, Real.exp_zero, mul_one]
        have hlg : (M + 1) / δ' ≤ Real.log (2 / ‖w‖) := by
          rw [mem_sphere_zero_iff_norm.mp hwε, ← Real.log_exp ((M + 1) / δ')]
          exact Real.log_le_log (Real.exp_pos _) hdiv
        calc |h w| ≤ M + 1 := by linarith
          _ = δ' * ((M + 1) / δ') := by field_simp [hδ'.ne']
          _ ≤ δ' * Real.log (2 / ‖w‖) := mul_le_mul_of_nonneg_left hlg hδ'.le
    have h_up := le_of_laplacian_nonneg_le_frontier hA_cpt ((hcont.mono sdiff_subset).sub hΦ_cont)
      (fun w hw ↦ (hharm w (hA_int w hw)).1.sub (hΦ_harm w hw).1)
      (fun w hw ↦ by rw [(hharm w (hA_int w hw)).1.laplacian_sub (hΦ_harm w hw).1]
                     simp [(hharm w (hA_int w hw)).2.self_of_nhds, (hΦ_harm w hw).2.self_of_nhds])
      (fun w hw ↦ by change h w - Φ w ≤ 0; linarith [(abs_le.mp (hΦ_bdry w hw)).2]) (x := z) hzA
    have h_lo := ge_of_laplacian_nonpos_ge_frontier hA_cpt ((hcont.mono sdiff_subset).add hΦ_cont)
      (fun w hw ↦ (hharm w (hA_int w hw)).1.add (hΦ_harm w hw).1)
      (fun w hw ↦ by rw [(hharm w (hA_int w hw)).1.laplacian_add (hΦ_harm w hw).1]
                     simp [(hharm w (hA_int w hw)).2.self_of_nhds, (hΦ_harm w hw).2.self_of_nhds])
      (fun w hw ↦ by change (0 : ℝ) ≤ h w + Φ w; linarith [(abs_le.mp (hΦ_bdry w hw)).1])
      (x := z) hzA
    simp only [Pi.sub_apply, Pi.add_apply] at h_up h_lo
    have hΦz : Φ z ≤ δ := by
      dsimp only [Φ, δ']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    rw [Real.dist_eq, sub_zero, abs_le]; constructor <;> linarith
  intro z hz; by_cases hz0 : z = 0
  · subst hz0
    have hne : (𝓝[closedBall (0 : ℂ) 1 \ {0}] (0 : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
      let r : ℝ := min (1 / 2) (ε / 2); have hr : 0 < r := lt_min (by norm_num) (half_pos hε)
      have hr1 : r ≤ 1 := (min_le_left (1 / 2) (ε / 2)).trans (by norm_num)
      have hrε : r < ε := (min_le_right (1 / 2) (ε / 2)).trans_lt (half_lt_self hε)
      exact ⟨(r : ℂ), ⟨⟨by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact hr1,
        Complex.ofReal_ne_zero.mpr hr.ne'⟩, by
        rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact hrε⟩⟩
    exact tendsto_nhds_unique
      ((hcont 0 (mem_closedBall_self zero_le_one)).mono_left (nhdsWithin_mono _ sdiff_subset))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (h_punct w hw).symm))
  · exact h_punct z ⟨hz, hz0⟩

theorem planarGreenKernel_comm (a z : ℂ) : planarGreenKernel a z = planarGreenKernel z a := by
  rw [planarGreenKernel_def, planarGreenKernel_def, planarNewtonianKernel_sub_comm z a]
  congr 1; exact planarNewtonianKernel_eq_of_norm_eq (Complex.norm_one_sub_conj_mul_comm z a)

/-- The unit-disk Dirichlet Green potential of a source `f : ℂ → ℝ`:
`∫ w in ball 0 1, planarGreenKernel z w * f w`. -/
def greenPotentialUnitDisk (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ w in ball (0 : ℂ) 1, planarGreenKernel z w * f w

/-- Defining formula for `PaperLib.PDE.PlanarPoisson.greenPotentialUnitDisk`. -/
theorem greenPotentialUnitDisk_def (f : ℂ → ℝ) (z : ℂ) :
    greenPotentialUnitDisk f z = ∫ w in ball (0 : ℂ) 1, planarGreenKernel z w * f w := by
  rw [greenPotentialUnitDisk]

@[simp] theorem greenPotentialUnitDisk_zero (z : ℂ) :
    greenPotentialUnitDisk (fun _ ↦ 0) z = 0 := by simp [greenPotentialUnitDisk_def]

@[simp]
theorem greenPotentialUnitDisk_eq_zero_of_norm_eq_one {f : ℂ → ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    greenPotentialUnitDisk f z = 0 := by
  rw [greenPotentialUnitDisk_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun w _ ↦ ?_
  rw [planarGreenKernel_comm, planarGreenKernel_eq_zero_of_norm_eq_one hz, zero_mul]

private lemma memLp_log_norm_sub_ball {q : ℝ} (hq : 1 ≤ q) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    MemLp (fun w : ℂ ↦ Real.log ‖w - c‖) (ENNReal.ofReal q) (volume.restrict (ball 0 R)) := by
  have hmeas : AEStronglyMeasurable (fun w : ℂ ↦ Real.log ‖w - c‖) (volume.restrict (ball 0 R)) :=
    (by fun_prop : Measurable fun w : ℂ ↦ Real.log ‖w - c‖).aestronglyMeasurable
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine (integrable_norm_rpow_iff hmeas (by positivity) (by simp)).1 ?_
  rw [ENNReal.toReal_ofReal hq0.le]
  let T := R + ‖c‖ + 1; have hT : 1 ≤ T := by linarith [norm_nonneg c]
  have hsub : ball (0 : ℂ) R ⊆ ball c T := fun w hw ↦ by
    rw [mem_ball, dist_zero_right] at hw; rw [mem_ball, dist_eq_norm]; linarith [norm_sub_le w c]
  have hint_pow : IntegrableOn (fun w : ℂ ↦ ‖w - c‖ ^ (-(1 : ℝ))) (ball c T) := by
    simpa only [norm_sub_rev] using
      integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -1) (by simp) c (R := T)
  refine (((hint_pow.mono_set hsub).add (integrableOn_const (C := 1 + T ^ q)
      (hs := measure_ball_lt_top.ne))).const_mul ((4 * q) ^ q)).mono'
    (hmeas.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have hw_n : ‖w - c‖ ≤ T := (mem_ball_iff_norm.mp (hsub hw)).le
  have hlow :=
    Real.neg_rpow_div_le_log (norm_nonneg (w - c)) (by positivity : (0 : ℝ) < 1 / (2 * q))
  have hdiv : ‖w - c‖ ^ (-(1 / (2 * q))) / (1 / (2 * q)) =
      (2 * q) * ‖w - c‖ ^ (-(1 / (2 * q))) := by rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]
  rw [neg_div, hdiv] at hlow
  have hlog_b : |Real.log ‖w - c‖| ≤ (2 * q) * (‖w - c‖ ^ (-(1 / (2 * q) : ℝ)) + T) :=
    abs_le.mpr ⟨by nlinarith [Real.rpow_nonneg (norm_nonneg (w - c)) (-(1 / (2 * q))),
      show 0 ≤ (2 * q) * T by positivity], (Real.log_le_self (norm_nonneg (w - c))).trans (by
        nlinarith [Real.rpow_nonneg (norm_nonneg (w - c)) (-(1 / (2 * q))),
          show 1 ≤ 2 * q by linarith])⟩
  have hhalf : ‖w - c‖ ^ (-(1 / 2 : ℝ)) ≤ ‖w - c‖ ^ (-(1 : ℝ)) + 1 := by
    rcases le_or_gt ‖w - c‖ 1 with hle | hgt
    · rcases eq_or_lt_of_le (norm_nonneg (w - c)) with h0 | hpos
      · simp [← h0]
      · linarith [Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num : -(1 : ℝ) ≤ -(1 / 2))]
    · linarith [Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by norm_num : -(1 / 2 : ℝ) ≤ 0),
        Real.rpow_nonneg (norm_nonneg (w - c)) (-(1 : ℝ))]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
  have hmax : (2 * max (‖w - c‖ ^ (-(1 / (2 * q) : ℝ))) T) ^ q ≤
      2 ^ q * ((‖w - c‖ ^ (-(1 / (2 * q) : ℝ))) ^ q + T ^ q) := by
    rw [Real.mul_rpow (by positivity) (le_max_of_le_right (by linarith))]; gcongr
    rcases le_total (‖w - c‖ ^ (-(1 / (2 * q) : ℝ))) T with hle | hle
    · rw [max_eq_right hle]
      linarith [Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg (w - c)) (-(1 / (2 * q)))) q]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (by linarith : 0 ≤ T) q]
  calc |Real.log ‖w - c‖| ^ q
      ≤ ((2 * q) * (‖w - c‖ ^ (-(1 / (2 * q) : ℝ)) + T)) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) hlog_b hq0.le
    _ ≤ (2 * q) ^ q * (2 * max (‖w - c‖ ^ (-(1 / (2 * q) : ℝ))) T) ^ q := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        gcongr; linarith [le_max_left (‖w - c‖ ^ (-(1 / (2 * q) : ℝ))) T,
          le_max_right (‖w - c‖ ^ (-(1 / (2 * q) : ℝ))) T]
    _ ≤ (4 * q) ^ q * (‖w - c‖ ^ (-(1 / 2 : ℝ)) + T ^ q) := by
        refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq ?_
        rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
          show (2 * q) * 2 = 4 * q by ring, ← Real.rpow_mul (norm_nonneg _),
          show -(1 / (2 * q)) * q = -(1 / 2 : ℝ) by field_simp [hq0.ne']]
    _ ≤ (4 * q) ^ q * (‖w - c‖ ^ (-(1 : ℝ)) + (1 + T ^ q)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma integrableOn_log_norm_sub_mul {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1))) (c : ℂ) :
    IntegrableOn (fun w : ℂ ↦ Real.log ‖w - c‖ * f w) (ball (0 : ℂ) 1) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have : ENNReal.HolderTriple (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) 1 :=
    ⟨by simpa only [inv_one] using hpq.symm.inv_add_inv_ennreal⟩
  exact (memLp_log_norm_sub_ball hpq.symm.lt.le c zero_le_one).integrable_mul hf

theorem integrableOn_planarNewtonianKernel_sub_mul {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1))) (c : ℂ) :
    IntegrableOn (fun w : ℂ ↦ planarNewtonianKernel (w - c) * f w) (ball (0 : ℂ) 1) := by
  have heq : (fun w : ℂ ↦ planarNewtonianKernel (w - c) * f w) =
      fun w ↦ -(2 * Real.pi)⁻¹ * (Real.log ‖w - c‖ * f w) := by
    ext w; rw [planarNewtonianKernel_def]; ring
  rw [heq]; exact (integrableOn_log_norm_sub_mul hp hf c).const_mul _

private lemma planarNewtonianKernel_one_sub_conj_mul_eq {z w : ℂ} (hz : z ≠ 0)
    (hw : w ∈ ball (0 : ℂ) 1) (hz1 : ‖z‖ ≤ 1) :
    planarNewtonianKernel (1 - starRingEnd ℂ z * w) =
      planarNewtonianKernel (w - (starRingEnd ℂ z)⁻¹) + planarNewtonianKernel z := by
  have hconj : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz
  have hne : w - (starRingEnd ℂ z)⁻¹ ≠ 0 := fun h0 ↦ by
    have hinv : 1 ≤ ‖(starRingEnd ℂ z)⁻¹‖ := by
      rw [norm_inv, Complex.norm_conj]; exact (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hz1
    linarith [sub_eq_zero.mp h0 ▸ mem_ball_zero_iff.mp hw]
  have hfac : 1 - starRingEnd ℂ z * w = -(starRingEnd ℂ z) * (w - (starRingEnd ℂ z)⁻¹) := by
    field_simp [hconj]; ring
  rw [hfac, planarNewtonianKernel_def, planarNewtonianKernel_def, planarNewtonianKernel_def,
    norm_mul, norm_neg, Complex.norm_conj,
    Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hne)]; ring

theorem integrableOn_of_memLp_ball {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1))) :
    IntegrableOn f (ball (0 : ℂ) 1) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) := ⟨by simp⟩
  exact hf.integrable (ENNReal.one_le_ofReal.mpr hp.le)

theorem integrableOn_reflected_planarNewtonianKernel_mul {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    IntegrableOn (fun w : ℂ ↦ planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w)
      (ball (0 : ℂ) 1) := by
  by_cases hz0 : z = 0
  · subst hz0
    exact integrableOn_zero.congr_fun
      (fun w _ ↦ by simp [planarNewtonianKernel_def]) measurableSet_ball
  · exact ((integrableOn_planarNewtonianKernel_sub_mul hp hf ((starRingEnd ℂ z)⁻¹)).add
      ((integrableOn_of_memLp_ball hp hf).const_mul (planarNewtonianKernel z))).congr_fun
      (fun w hw ↦ by
        simp only [Pi.add_apply, planarNewtonianKernel_one_sub_conj_mul_eq hz0 hw
          (mem_closedBall_zero_iff.mp hz)]; ring) measurableSet_ball

/-- For `f ∈ L^p(B_1)` (`1 < p`), the unit-disk Green kernel integrand `w ↦ G_D(z, w) f(w)` is
integrable on `ball 0 1` for every `z ∈ closedBall 0 1`. -/
theorem integrableOn_planarGreenKernel_mul {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    IntegrableOn (fun w : ℂ ↦ planarGreenKernel z w * f w) (ball (0 : ℂ) 1) :=
  ((integrableOn_planarNewtonianKernel_sub_mul hp hf z).sub
    (integrableOn_reflected_planarNewtonianKernel_mul hp hf hz)).congr_fun
    (fun w _ ↦ by simp only [Pi.sub_apply, planarGreenKernel_def]; ring) measurableSet_ball

private lemma tendsto_setIntegral_log_norm_sub_mul {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1))) (c₀ : ℂ) :
    Tendsto (fun c : ℂ ↦ ∫ w in ball (0 : ℂ) 1, Real.log ‖w - c‖ * f w)
      (𝓝 c₀) (𝓝 (∫ w in ball (0 : ℂ) 1, Real.log ‖w - c₀‖ * f w)) := by
  have hpq := Real.HolderConjugate.conjExponent hp; set q := Real.conjExponent p
  have hq1 : 1 ≤ q := hpq.symm.lt.le; have hq0 : 0 < q := hpq.symm.pos
  let R : ℝ := ‖c₀‖ + 2
  have hk₀ : MemLp ((ball (0 : ℂ) R).indicator (fun y ↦ Real.log ‖y‖))
      (ENNReal.ofReal q) volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
      (by simpa only [sub_zero] using memLp_log_norm_sub_ball hq1 0 (by positivity))
  let k₀ : Lp ℝ (ENNReal.ofReal q) volume := hk₀.toLp _
  let tr : ℂ → C(ℂ, ℂ) := fun c ↦ ⟨fun w ↦ w + (-c), by fun_prop⟩
  have htr_mp : ∀ c : ℂ, MeasurePreserving (tr c) volume volume :=
    fun c ↦ measurePreserving_add_right (volume : Measure ℂ) (-c)
  have htr_cont : Continuous tr := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add continuous_fst.neg)
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using hq1⟩
  have hk_cont : Continuous fun c : ℂ ↦ Lp.compMeasurePreserving (tr c) (htr_mp c) k₀ :=
    continuous_const.compMeasurePreservingLp htr_cont htr_mp (by simp : ENNReal.ofReal q ≠ ∞)
  set Fp : ℝ := (∫ w in ball (0 : ℂ) 1, ‖f w‖ ^ p) ^ (1 / p)
  have hbound : ∀ᶠ c in 𝓝 c₀,
      dist (∫ w in ball (0 : ℂ) 1, Real.log ‖w - c‖ * f w)
        (∫ w in ball (0 : ℂ) 1, Real.log ‖w - c₀‖ * f w) ≤
        ‖Lp.compMeasurePreserving (tr c) (htr_mp c) k₀ -
          Lp.compMeasurePreserving (tr c₀) (htr_mp c₀) k₀‖ * Fp := by
    filter_upwards [Metric.ball_mem_nhds c₀ one_pos] with c hc
    have hlog_eq : ∀ d : ℂ, ‖d - c₀‖ < 1 →
        (fun w ↦ (Lp.compMeasurePreserving (tr d) (htr_mp d) k₀ : ℂ → ℝ) w) =ᵐ[volume.restrict
          (ball 0 1)] fun w ↦ Real.log ‖w - d‖ := fun d hd ↦ by
      have hae := ae_restrict_of_ae (s := ball (0 : ℂ) 1)
        ((Lp.coeFn_compMeasurePreserving k₀ (htr_mp d)).trans
          ((htr_mp d).quasiMeasurePreserving.ae_eq_comp hk₀.coeFn_toLp))
      filter_upwards [hae, ae_restrict_mem measurableSet_ball] with w hwa hw
      rw [hwa, Function.comp_apply, ContinuousMap.coe_mk, ← sub_eq_add_neg, Set.indicator_of_mem]
      rw [mem_ball_zero_iff]
      calc ‖w - d‖ = ‖w - c₀ - (d - c₀)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖c₀‖ + ‖d - c₀‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ < 1 + ‖c₀‖ + 1 := by linarith [mem_ball_zero_iff.mp hw]
        _ = R := by dsimp [R]; ring
    have hdiff_memLp : MemLp (fun w : ℂ ↦ Real.log ‖w - c‖ - Real.log ‖w - c₀‖)
        (ENNReal.ofReal q) (volume.restrict (ball 0 1)) :=
      (memLp_log_norm_sub_ball hq1 c zero_le_one).sub (memLp_log_norm_sub_ball hq1 c₀ zero_le_one)
    have hdiff_ae : (fun w ↦ ((Lp.compMeasurePreserving (tr c) (htr_mp c) k₀ -
        Lp.compMeasurePreserving (tr c₀) (htr_mp c₀) k₀ : Lp ℝ (ENNReal.ofReal q) volume) :
        ℂ → ℝ) w) =ᵐ[volume.restrict (ball 0 1)] fun w ↦ Real.log ‖w - c‖ - Real.log ‖w - c₀‖ := by
      have hsub_ae := ae_restrict_of_ae (s := ball (0 : ℂ) 1)
        (Lp.coeFn_sub (Lp.compMeasurePreserving (tr c) (htr_mp c) k₀)
          (Lp.compMeasurePreserving (tr c₀) (htr_mp c₀) k₀))
      filter_upwards [hsub_ae, hlog_eq c (by simpa [mem_ball, dist_eq_norm] using hc),
        hlog_eq c₀ (by simp)] with w h1 h2 h3
      exact h1.trans (congrArg₂ (· - ·) h2 h3)
    have hnorm_lp : (∫ w in ball (0 : ℂ) 1, ‖Real.log ‖w - c‖ - Real.log ‖w - c₀‖‖ ^ q) ^ (1 / q)
        ≤ ‖Lp.compMeasurePreserving (tr c) (htr_mp c) k₀ -
          Lp.compMeasurePreserving (tr c₀) (htr_mp c₀) k₀‖ := by
      have h1 : (∫ w in ball (0 : ℂ) 1, ‖Real.log ‖w - c‖ - Real.log ‖w - c₀‖‖ ^ q) ^ (1 / q) =
          (eLpNorm (fun w ↦ Real.log ‖w - c‖ - Real.log ‖w - c₀‖) (ENNReal.ofReal q)
            (volume.restrict (ball 0 1))).toReal := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hq0]) (by simp)
          hdiff_memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow,
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
            (hdiff_memLp.aestronglyMeasurable.norm.aemeasurable.pow
              aemeasurable_const).aestronglyMeasurable]
        congr 2; exact lintegral_congr fun w ↦ by rw [← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      rw [h1, Lp.norm_def, ← eLpNorm_congr_ae hdiff_ae]
      exact ENNReal.toReal_mono (Lp.memLp
        (Lp.compMeasurePreserving (tr c) (htr_mp c) k₀ -
          Lp.compMeasurePreserving (tr c₀) (htr_mp c₀) k₀)).eLpNorm_ne_top
        (eLpNorm_restrict_le _ _ _ _)
    rw [Real.dist_eq, ← integral_sub (integrableOn_log_norm_sub_mul hp hf c)
      (integrableOn_log_norm_sub_mul hp hf c₀),
      ← setIntegral_congr_fun measurableSet_ball fun w _ ↦ sub_mul _ _ _]
    calc ‖∫ w in ball (0 : ℂ) 1, (Real.log ‖w - c‖ - Real.log ‖w - c₀‖) * f w‖
        ≤ ∫ w in ball (0 : ℂ) 1, ‖Real.log ‖w - c‖ - Real.log ‖w - c₀‖‖ * ‖f w‖ :=
          (norm_integral_le_integral_norm _).trans_eq
            (setIntegral_congr_fun measurableSet_ball fun _ _ ↦ norm_mul _ _)
      _ ≤ (∫ w in ball (0 : ℂ) 1, ‖Real.log ‖w - c‖ - Real.log ‖w - c₀‖‖ ^ q) ^ (1 / q) * Fp :=
          integral_mul_norm_le_Lp_mul_Lq hpq.symm hdiff_memLp hf
      _ ≤ _ := mul_le_mul_of_nonneg_right hnorm_lp (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ by positivity) _)
  have hlim : Tendsto (fun c : ℂ ↦ ‖Lp.compMeasurePreserving (tr c) (htr_mp c) k₀ -
      Lp.compMeasurePreserving (tr c₀) (htr_mp c₀) k₀‖ * Fp) (𝓝 c₀) (𝓝 0) := by
    have h0 := ((hk_cont.continuousAt (x := c₀)).sub
      (continuousAt_const (y := Lp.compMeasurePreserving (tr c₀) (htr_mp c₀) k₀))).norm.mul_const
      Fp
    simpa using h0.tendsto
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    hbound hlim)

private lemma tendsto_setIntegral_planarNewtonianKernel_sub_mul {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1))) (c₀ : ℂ) :
    Tendsto (fun c : ℂ ↦ ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - c) * f w)
      (𝓝 c₀) (𝓝 (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - c₀) * f w)) := by
  have heq : ∀ c : ℂ, (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - c) * f w) =
      -(2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) 1, Real.log ‖w - c‖ * f w := fun c ↦ by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by rw [planarNewtonianKernel_def]; ring
  simp_rw [heq]; exact (tendsto_setIntegral_log_norm_sub_mul hp hf c₀).const_mul _

/-- For `f ∈ L^p(B_1)` (`1 < p`), the unit-disk Green potential `greenPotentialUnitDisk f` is
continuous on the closed unit disk `closedBall 0 1`. -/
theorem continuousOn_closedBall_greenPotentialUnitDisk {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1))) :
    ContinuousOn (greenPotentialUnitDisk f) (closedBall (0 : ℂ) 1) := by
  intro z₀ hz₀; have hf1 := integrableOn_of_memLp_ball hp hf
  have h1 := tendsto_setIntegral_planarNewtonianKernel_sub_mul hp hf z₀
  have h2 : Tendsto
      (fun z : ℂ ↦ ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w)
      (𝓝[closedBall (0 : ℂ) 1] z₀)
      (𝓝 (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (1 - starRingEnd ℂ z₀ * w) * f w)) := by
    by_cases hz0 : z₀ = 0
    · subst hz0
      have hdom : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] (0 : ℂ), ∀ᵐ w ∂(volume.restrict (ball 0 1)),
          ‖planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w‖ ≤
            (2 * Real.pi)⁻¹ * Real.log 2 * |f w| := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
          (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        have hZW : ‖starRingEnd ℂ z * w‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_conj]
          nlinarith [norm_nonneg z, norm_nonneg w, mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw]
        have hlo : 1 / 2 ≤ ‖1 - starRingEnd ℂ z * w‖ := by
          have := norm_sub_norm_le 1 (starRingEnd ℂ z * w); rw [norm_one] at this; linarith
        have hlog_abs : |Real.log ‖1 - starRingEnd ℂ z * w‖| ≤ Real.log 2 := abs_le.mpr
          ⟨(by rw [one_div, Real.log_inv] : -Real.log 2 = Real.log (1 / 2)) ▸
              Real.log_le_log (by norm_num) hlo,
            Real.log_le_log (by linarith) ((norm_sub_le 1 _).trans (by rw [norm_one]; linarith))⟩
        rw [planarNewtonianKernel_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_inv,
          abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_abs (by positivity))
          (abs_nonneg _)
      refine tendsto_integral_filter_of_dominated_convergence
          (fun w ↦ (2 * Real.pi)⁻¹ * Real.log 2 * |f w|) ?_ hdom ((hf1.abs).const_mul _) ?_
      · filter_upwards with z
        have hm : Measurable fun w : ℂ ↦ planarNewtonianKernel (1 - starRingEnd ℂ z * w) := by
          simpa only [planarNewtonianKernel_def] using (by fun_prop : Measurable fun w : ℂ ↦
            -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ z * w‖)
        exact hm.aestronglyMeasurable.mul hf1.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball] with w _
        refine Tendsto.mul ((ContinuousAt.comp (g := planarNewtonianKernel)
          (contDiffAt_planarNewtonianKernel (n := 1) (by simp)).continuousAt
          (continuousAt_const.sub (Complex.continuous_conj.continuousAt.mul
            continuousAt_const))).tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    · have hsplit : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 →
          ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w =
            (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - (starRingEnd ℂ z)⁻¹) * f w) +
              planarNewtonianKernel z * ∫ w in ball (0 : ℂ) 1, f w := fun z hz1 hz_ne ↦ by
        rw [← integral_const_mul,
          ← integral_add (integrableOn_planarNewtonianKernel_sub_mul hp hf _) (hf1.const_mul _)]
        refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
        simp only [planarNewtonianKernel_one_sub_conj_mul_eq hz_ne hw
          (mem_closedBall_zero_iff.mp hz1)]; ring
      have hcongr : (fun z : ℂ ↦ ∫ w in ball (0 : ℂ) 1,
          planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w) =ᶠ[𝓝[closedBall (0 : ℂ) 1] z₀]
          fun z : ℂ ↦ (∫ w in ball (0 : ℂ) 1,
            planarNewtonianKernel (w - (starRingEnd ℂ z)⁻¹) * f w) +
              planarNewtonianKernel z * ∫ w in ball (0 : ℂ) 1, f w := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)]
        exact hsplit
      have hterm1 := (tendsto_setIntegral_planarNewtonianKernel_sub_mul hp hf
        ((starRingEnd ℂ z₀)⁻¹)).comp ((Complex.continuous_conj.continuousAt.tendsto.inv₀
          ((map_ne_zero _).mpr hz0)).mono_left (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1)))
      have hterm2 := ((contDiffAt_planarNewtonianKernel (n := 1) hz0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1))).mul
        (tendsto_const_nhds (x := ∫ w in ball (0 : ℂ) 1, f w))
      rw [hsplit z₀ hz₀ hz0]; exact (hterm1.add hterm2).congr' hcongr.symm
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1, greenPotentialUnitDisk f z =
      (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - z) * f w) -
        (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (1 - starRingEnd ℂ z * w) * f w) :=
      fun z hz ↦ by
    rw [greenPotentialUnitDisk_def, ← integral_sub (integrableOn_planarNewtonianKernel_sub_mul hp
      hf z) (integrableOn_reflected_planarNewtonianKernel_mul hp hf hz)]
    exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ by
      simp only [planarGreenKernel_def]; ring
  rw [ContinuousWithinAt, heq z₀ hz₀]
  refine ((h1.mono_left nhdsWithin_le_nhds).sub h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using (heq z hz).symm


end PaperLib.PDE.PlanarPoisson

/-! ### Non-vacuity and sharpness witnesses -/

namespace PaperLib.PDE.PlanarPoisson

/-- Non-vacuity witness: `PaperLib.Real.oscOn` is strictly positive for `z ↦ z.re` on
`sphere (0 : ℂ) 1`. -/
theorem oscOn_re_sphere_pos : 0 < PaperLib.Real.oscOn Complex.re (sphere (0 : ℂ) 1) := by
  have hbdd : BddAbove (Complex.re '' sphere (0 : ℂ) 1) :=
    ((isCompact_sphere (0 : ℂ) 1).image Complex.continuous_re).bddAbove
  have hblw : BddBelow (Complex.re '' sphere (0 : ℂ) 1) :=
    ((isCompact_sphere (0 : ℂ) 1).image Complex.continuous_re).bddBelow
  have hge := PaperLib.Real.abs_sub_le_oscOn hbdd hblw (x := (1 : ℂ)) (y := (-1 : ℂ))
    (by simp) (by simp)
  norm_num at hge; linarith

/-- Sharpness witness for `eq_zero_of_harmonicOnNhd_punctured_unitBall`: `z ↦ Real.log ‖z‖` is
harmonic on `ball 0 1 \ {0}` and vanishes on `sphere 0 1`, yet is nonzero in `ball 0 1 \ {0}`
when continuity across `0` is omitted. -/
theorem exists_harmonicOnNhd_punctured_unitBall_bdry_zero_ne_zero :
    ∃ h : ℂ → ℝ, HarmonicOnNhd h (ball (0 : ℂ) 1 \ {0}) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, h z = 0) ∧
      ∃ z ∈ ball (0 : ℂ) 1 \ {0}, h z ≠ 0 := by
  refine ⟨fun z ↦ Real.log ‖z‖, fun z hz ↦ analyticAt_id.harmonicAt_log_norm hz.2,
    fun z hz ↦ by simp [mem_sphere_zero_iff_norm.mp hz], (1 / 2 : ℂ), ?_, ?_⟩
  · exact ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
  · simp only [one_div, norm_inv, show ‖(2 : ℂ)‖ = 2 by simp, Real.log_inv, ne_eq, neg_eq_zero]
    exact (Real.log_pos one_lt_two).ne'

end PaperLib.PDE.PlanarPoisson
