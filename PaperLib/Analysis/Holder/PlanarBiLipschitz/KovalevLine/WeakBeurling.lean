/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.ConvexTruncation
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.LogStrip
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.ComplexTruncation
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.SubharmonicBoundary
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.PoissonBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Normalized weak Beurling estimate

A smooth logarithmic section, strip-energy and radial comparison give the quantitative weak
Beurling bound.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter MeasureTheory Metric Complex Topology InnerProductSpace
open scoped ContDiff Topology Laplacian
open TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

private lemma weak_beurling_constant_bound (d : ℝ) :
    Real.sqrt (1 / (2 * Real.pi)) *
      Real.sqrt ((2 * Real.pi) * Real.exp (-(d - 1))) ≤ 2 * Real.exp (-d / 2) := by
  let A := Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt ((2 * Real.pi) * Real.exp (-(d - 1)))
  let B := 2 * Real.exp (-d / 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAsq : A ^ 2 = Real.exp (1 - d) := by
    dsimp [A]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h : -(d - 1) = 1 - d := by ring
    rw [h]
    field_simp [Real.pi_ne_zero]
  have hBsq : B ^ 2 = 4 * Real.exp (-d) := by
    dsimp [B]
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_two, ← Real.exp_add]
    congr 2
    ring
  have hExp : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hsq : A ^ 2 ≤ B ^ 2 := by
    rw [hAsq, hBsq, sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < A + B by linarith)]

private lemma one_le_beurling_bound_of_le_one {d : ℝ} (hd : d ≤ 1) :
    1 ≤ 2 * Real.exp (-d / 2) := by
  let B := 2 * Real.exp (-d / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBsq : B ^ 2 = 4 * Real.exp (-d) := by
    dsimp [B]
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_two, ← Real.exp_add]
    congr 2
    ring
  have he : Real.exp d ≤ 4 :=
    (Real.exp_le_exp.mpr hd).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h : 1 ≤ B ^ 2 := by
    rw [hBsq, Real.exp_neg]
    have hh : (1 : ℝ) ≤ 4 / Real.exp d :=
      (le_div_iff₀ (Real.exp_pos d)).2 (by simpa only [one_mul] using he)
    simpa [div_eq_mul_inv] using hh
  by_contra! hn
  nlinarith

private lemma log_section_boundary_limit {Ω : Set ℂ} {g F : ℂ → ℂ} {d : ℝ}
    (hΩ : IsOpen Ω) (hgc : ContinuousOn g Ω)
    (hge : ∀ z ∈ Ω, Complex.exp (g z) = z)
    (hfront : ∀ z ∈ frontier Ω, Real.exp (-d) < ‖z‖ →
      Tendsto (fun w ↦ (F w).re) (𝓝[Ω] z) (𝓝 0))
    (z : ℂ) (hz : z ∈ {z : ℂ | -d < z.re} ∩ frontier (g '' Ω)) :
    Tendsto (fun w ↦ (F (Complex.exp w)).re) (𝓝[g '' Ω] z) (𝓝 0) := by
  let G := g '' Ω
  have hMap : MapsTo Complex.exp G Ω := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hge z hz]
  have hnot : Complex.exp z ∉ Ω := log_section_frontier_exp_notMem hΩ hgc hge hz.2
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hz.2.1
  have hcl : Complex.exp z ∈ closure Ω :=
    mem_closure_iff_seq_limit.mpr ⟨fun n ↦ Complex.exp (s n), fun n ↦ hMap (hs n),
      Complex.continuous_exp.continuousAt.tendsto.comp hlim⟩
  have hbdry : Complex.exp z ∈ frontier Ω := ⟨hcl, by simpa [hΩ.interior_eq] using hnot⟩
  have hnorm : Real.exp (-d) < ‖Complex.exp z‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_lt_exp.mpr hz.1
  have hexpWithin : Tendsto Complex.exp (𝓝[G] z) (𝓝[Ω] (Complex.exp z)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun w hw ↦ hMap hw))⟩
  exact (hfront _ hbdry hnorm).comp hexpWithin

private lemma poisson_radial_sequence :
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
    (∀ n, 0 ≤ r n ∧ r n < 1) ∧ Tendsto r atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 ≤ r n ∧ r n < 1 := by
    dsimp [r]
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
  have hrLim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨hr, hrLim⟩

private lemma rotated_strip_poisson {u : ℂ → ℝ} {d : ℝ} (hd' : 1 < d)
    (hu : ContDiffOn ℝ 2 u {z | -d < z.re})
    (hLap : ∀ z, -d < z.re → 0 ≤ Δ u z)
    (hB : ∀ z, -d < z.re → 0 ≤ u z ∧ u z ≤ 1) :
    let V : ℂ → ℝ := u ∘ (fun z ↦ -1 - I * z)
    (u 0 ≤ ∫ t : ℝ, upperHalfPlanePoissonKernel I t * V t) ∧
      Continuous (fun t : ℝ ↦ V t) ∧ (∀ t : ℝ, 0 ≤ V t) ∧
      (∀ t : ℝ, V (t : ℂ) = u ((-1 : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
  let W : Set ℂ := {z | -d < z.re}
  have hWo : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  let Q : ℂ → ℂ := fun z ↦ -1 - I * z
  let V : ℂ → ℝ := u ∘ Q
  have hQdiff : Differentiable ℂ Q := by unfold Q; fun_prop
  have hQmaps : MapsTo Q {z : ℂ | 0 ≤ z.im} W := by
    intro z hz
    change 0 ≤ z.im at hz
    -- Rotation sends the real boundary to the line of real part -1.
    change -d < (Q z).re
    simp [Q, Complex.mul_re]
    linarith
  have hQmaps' : MapsTo Q UpperHalfPlane.upperHalfPlaneSet W := by
    intro z hz
    have hz' : 0 < z.im := hz
    exact hQmaps (show z ∈ {z : ℂ | 0 ≤ z.im} from hz'.le)
  have hQCD : ContDiff ℂ 2 Q := by unfold Q; fun_prop
  have hVCD : ContDiffOn ℝ 2 V UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    exact ((hu.contDiffAt (hWo.mem_nhds (hQmaps' hz))).comp z
      (hQCD.contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  have hVLap (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : 0 ≤ Δ V z := by
    change 0 ≤ Δ (u ∘ Q) z
    rw [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul (f := u) (m := Q) (z := z)
      (hu.contDiffAt (hWo.mem_nhds (hQmaps' hz))) hQCD.contDiffAt, smul_eq_mul]
    exact mul_nonneg (sq_nonneg _) (hLap _ (hQmaps' hz))
  have hVc : ContinuousOn V {z : ℂ | 0 ≤ z.im} :=
    hu.continuousOn.comp hQdiff.continuous.continuousOn hQmaps
  have hVB (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      0 ≤ V z ∧ V z ≤ 1 := hB _ (hQmaps' hz)
  obtain ⟨hr, hrLim⟩ := poisson_radial_sequence
  have hP := upperHalfPlane_smooth_poisson_le hVCD hVLap hVc hVB hr hrLim
  have htrace (t : ℝ) : V (t : ℂ) = u ((-1 : ℂ) + ((-t : ℝ) : ℂ) * I) := by
    change u (Q t) = _
    congr 1
    simp [Q]
    ring
  have hQzero : Q I = 0 := by simp [Q, Complex.I_mul_I]
  change u (Q I) ≤ ∫ t : ℝ, upperHalfPlanePoissonKernel I t * V t at hP
  rw [hQzero] at hP
  have htraceC : Continuous (fun t : ℝ ↦ V t) :=
    hVc.comp_continuous Complex.continuous_ofReal (fun _ ↦ by simp)
  have htrace0 (t : ℝ) : 0 ≤ V t := (hB _ (hQmaps (by simp))).1
  exact ⟨hP, htraceC, htrace0, htrace⟩

private lemma strip_center_bound {u : ℂ → ℝ} {d : ℝ} (hd' : 1 < d)
    (hu : ContDiffOn ℝ 2 u {z | -d < z.re})
    (hLap : ∀ z, -d < z.re → 0 ≤ Δ u z)
    (hB : ∀ z, -d < z.re → 0 ≤ u z ∧ u z ≤ 1)
    (hSlice : Integrable (fun y : ℝ ↦ u (((-1 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) ∧
      (∫ y : ℝ, u (((-1 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) ≤
        (2 * Real.pi) * Real.exp (-((-1 : ℝ) - (-d)))) :
    u 0 ≤ 2 * Real.exp (-d / 2) := by
  let V : ℂ → ℝ := u ∘ (fun z ↦ -1 - I * z)
  obtain ⟨hP, htraceC, htrace0, htrace⟩ := rotated_strip_poisson hd' hu hLap hB
  let q : ℝ → ℝ := fun y ↦ u (((-1 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2
  have htraceComp : (fun t : ℝ ↦ V t ^ 2) = q ∘ Neg.neg := by
    funext t
    have ht : V (t : ℂ) = u ((-1 : ℂ) + ((-t : ℝ) : ℂ) * I) := htrace t
    rw [ht]; simp [q]
  have htrace2 : Integrable (fun t : ℝ ↦ V t ^ 2) := by
    rw [htraceComp]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (show Integrable q from hSlice.1)
  have htraceSq : (∫ t : ℝ, V t ^ 2) ≤ (2 * Real.pi) * Real.exp (-((-1 : ℝ) - (-d))) := by
    calc
      (∫ t : ℝ, V t ^ 2) = ∫ t : ℝ, q (-t) := by
        rw [htraceComp]
        rfl
      _ = ∫ t : ℝ, q t := integral_neg_eq_self q volume
      _ ≤ _ := hSlice.2
  have hL2 := poisson_I_l2_bound htraceC.aestronglyMeasurable htrace0 htrace2
  have h0 : u 0 ≤ 2 * Real.exp (-d / 2) := by
    refine hP.trans (hL2.trans ?_)
    have hh := Real.sqrt_le_sqrt htraceSq
    have h := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (1 / (2 * Real.pi)))
    have heq : -((-1 : ℝ) - (-d)) = -(d - 1) := by ring
    rw [heq] at h
    exact h.trans (weak_beurling_constant_bound d)
  exact h0

/-- The normalized weak Beurling estimate. The point 1 is the image of the
original evaluation point, and radius exp(-d) is the normalized small disk. -/
theorem normalized_weak_beurling
    {Ω : Set ℂ} {g F : ℂ → ℂ} {d : ℝ}
    (hΩ : IsOpen Ω) (h1 : (1 : ℂ) ∈ Ω)
    (hgc : ContinuousOn g Ω) (hge : ∀ z ∈ Ω, Complex.exp (g z) = z)
    (hg1 : g 1 = 0)
    (hF : ∀ z ∈ Ω, ContDiffAt ℂ 2 F z)
    (hFB : ∀ z ∈ Ω, 0 ≤ (F z).re ∧ (F z).re ≤ 1)
    (hfront : ∀ z ∈ frontier Ω, Real.exp (-d) < ‖z‖ →
      Tendsto (fun w ↦ (F w).re) (𝓝[Ω] z) (𝓝 0)) :
    (F 1).re ≤ 2 * Real.exp (-d / 2) := by
  by_cases hd : d ≤ 1
  · exact (hFB 1 h1).2.trans (one_le_beurling_bound_of_le_one hd)
  have hd' : 1 < d := lt_of_not_ge hd
  let G := g '' Ω
  have hG : IsOpen G := log_section_image_open hΩ hgc hge
  have hG0 : (0 : ℂ) ∈ G := ⟨1, h1, hg1⟩
  have hExp : InjOn Complex.exp G := exp_injOn_log_section_image hge
  have hMap : MapsTo Complex.exp G Ω := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hge z hz]
  let H : ℂ → ℂ := F ∘ Complex.exp
  have hH (z : ℂ) (hz : z ∈ G) : ContDiffAt ℂ 2 H z :=
    (hF _ (hMap hz)).comp z Complex.contDiff_exp.contDiffAt
  have hHB (z : ℂ) (hz : z ∈ G) : 0 ≤ (H z).re ∧ (H z).re ≤ 1 :=
    hFB _ (hMap hz)
  have hHfront := log_section_boundary_limit hΩ hgc hge hfront
  have hεbound (ε : ℝ) (hε : 0 < ε) :
      (F 1).re - 2 * ε ≤ 2 * Real.exp (-d / 2) := by
    obtain ⟨θ, hθ, hθ'', hθzero, hθB⟩ := exists_convex_truncation hε
    obtain ⟨u, hu, hB, hLap, hzero, hTheq⟩ :=
      truncatedField_contDiff_laplacian hG hε hH hθ hθ'' hθzero hθB hHB hHfront
    have hSlice := log_strip_sq_decay_of_complex hExp hu hLap hB hzero
      (b := (-1 : ℝ)) (by linarith)
    have h0 := strip_center_bound hd' hu hLap hB hSlice
    have hθ0 := hθB (F 1).re (hFB 1 h1).1
    have heq : u 0 = θ (F 1).re := by rw [hTheq 0 hG0]; simp [H]
    rw [heq] at h0
    exact hθ0.2.2.trans h0
  by_contra! h
  let ε := ((F 1).re - 2 * Real.exp (-d / 2)) / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h' := hεbound ε hε
  dsimp [ε] at h'
  linarith

end PaperLib.EuclideanSpace.KovalevLine
