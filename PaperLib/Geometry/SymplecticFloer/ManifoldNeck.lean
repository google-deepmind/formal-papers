/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticFloer.NeckAnalysis
import PaperLib.Geometry.SymplecticFloer.CurveRegularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Manifold annular neck trapping, removal of singularities, and plane compactification

Building on `PaperLib.Geometry.SymplecticFloer.NeckAnalysis`, this module establishes:
1. **Manifold annular neck trapping and oscillation**
   (`DarbouxAtlas.exists_manifold_neck_oscillation`): a smooth `J`-holomorphic curve on an open
   annulus `{a/2 < |z - z₀| < 2b}` with small total energy stays trapped inside a single Darboux
   chart covering `u(z₀ + b)` and has chart oscillation bounded by `C_neck * √E`.
2. **Manifold removal of singularities** (`DarbouxAtlas.exists_contMDiffOn_extend_puncture`):
   a finite-energy `J`-holomorphic curve on a punctured disc extends smoothly across the puncture.
3. **Plane-to-sphere compactification** (`DarbouxAtlas.exists_sphere_compactification_of_plane`):
   a finite-energy `J`-holomorphic plane extends to a smooth `J`-holomorphic sphere `S² → M`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.5 and 4.7.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff EuclideanSpace Manifold Real RealInnerProductSpace

namespace TauCeti

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Manifold annular neck trapping, removable singularity, and plane compactification -/

section ManifoldNeck

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}

omit [T2Space M] in
private theorem DarbouxAtlas.annular_oscillation_in_chart
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) (i : Fin A.N)
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω) {u : ℂ → M} {z₀ : ℂ} {a' b' : ℝ}
    (ha'_pos : 0 < a') (hab' : 4 * a' ≤ b')
    (hA'_sub : {z : ℂ | a' ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b'} ⊆ Ω)
    (hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u Ω)
    (hu_hol : ∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (hu_int : IntegrableOn (complexAreaDensity σ u) Ω)
    (hE_lt_euc : ∫ z in Ω, complexAreaDensity σ u z < A.cTame * A.deltaEuc)
    (htr : ∀ z, a' ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b' →
      u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 3 * A.r i)
    {z₁ z₂ : ℂ} (h1a : 2 * a' ≤ ‖z₁ - z₀‖) (h1b : ‖z₁ - z₀‖ ≤ b' / 2)
    (h2a : 2 * a' ≤ ‖z₂ - z₀‖) (h2b : ‖z₂ - z₀‖ ≤ b' / 2) :
    ‖A.ψ i (u z₁) - A.ψ i (u z₂)‖ ≤
      ((4 / (2 * A.cTame / (1 + A.boundJ) ^ 2) + 4 * Real.pi) * (1 + A.boundJ) *
        √(32 / Real.pi) / √A.cTame) * √(∫ z in Ω, complexAreaDensity σ u z) := by
  let g : ℂ → SymplSpace A.n := A.ψ i ∘ u
  let Ji := J.chartPushforward (A.ψ i).toOpenPartialHomeomorph
  let A' := {z : ℂ | a' ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b'}
  set E := ∫ z in Ω, complexAreaDensity σ u z
  have hnn : ∀ z ∈ Ω, 0 ≤ complexAreaDensity σ u z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol z hz)
  have hE_nn : 0 ≤ E := setIntegral_nonneg hΩ_open.measurableSet hnn
  have hM0 : 0 < 1 + A.boundJ := by linarith [A.hM_J]
  let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
  have hc := A.hc_tame
  have hβ_pos : 0 < β := by positivity
  let C_osc : ℝ := (4 / β + 4 * Real.pi) * (1 + A.boundJ) * √(32 / Real.pi)
  have hC_osc_pos : 0 < C_osc := by positivity
  have hA'_closed : IsClosed A' :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hA'_comp : IsCompact A' := (isCompact_closedBall z₀ b').of_isClosed_subset hA'_closed
    (fun z hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2)
  have hg_cd (z : ℂ) (hz : z ∈ A') : ContDiffAt ℝ 3 g z := by
    have hu_at := hu_sm.contMDiffAt (hΩ_open.mem_nhds (hA'_sub hz))
    have hψ_at := (A.ψ i).contMDiffOn_toFun.contMDiffAt
      ((A.ψ i).open_source.mem_nhds (htr z hz.1 hz.2).1)
    exact (contMDiffAt_iff_contDiffAt.mp (hψ_at.comp z hu_at)).of_le (by simp)
  have hg_CR (z : ℂ) (hz : z ∈ A') : fderiv ℝ g z I = Ji (g z) (fderiv ℝ g z 1) :=
    A.fderiv_comp_I_eq i (hu_hol z (hA'_sub hz)) (htr z hz.1 hz.2).1
  have hg_mem (z : ℂ) (hz : z ∈ A') : g z ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i) := by
    simpa [g, mem_closedBall, dist_zero_right] using (htr z hz.1 hz.2).2.le
  have hg_tame (z : ℂ) (hz : z ∈ A') (v : SymplSpace A.n) :
      A.cTame * ‖v‖ ^ 2 ≤ stdSympL2 A.n v (Ji (g z) v) :=
    A.htame_chart i (g z) (hg_mem z hz) v
  have hg_J (z : ℂ) (hz : z ∈ A') : ‖Ji (g z)‖ ≤ A.boundJ :=
    A.hnorm_J i (g z) (hg_mem z hz)
  have hEA'_le : ∫ z in A', ‖fderiv ℝ g z 1‖ ^ 2 ≤ E / A.cTame := by
    have hg_int : IntegrableOn (fun z ↦ ‖fderiv ℝ g z 1‖ ^ 2) A' :=
      (show ContinuousOn (fun z ↦ ‖fderiv ℝ g z 1‖ ^ 2) A' from fun z hz ↦
        ((((hg_cd z hz).continuousAt_fderiv (by norm_num)).clm_apply
          continuousAt_const).norm.pow 2).continuousWithinAt).integrableOn_compact hA'_comp
    have hmono : ∫ z in A', ‖fderiv ℝ g z 1‖ ^ 2 ≤
        ∫ z in A', complexAreaDensity σ u z / A.cTame := by
      refine setIntegral_mono_on hg_int ((hu_int.mono_set hA'_sub).div_const A.cTame)
        hA'_closed.measurableSet fun z hz ↦ ?_
      have hc1 := A.c_tame_mul_sq_le_complexAreaDensity i
        (hu_hol z (hA'_sub hz)) (htr z hz.1 hz.2).1 (hg_mem z hz)
      exact (le_div_iff₀ A.hc_tame).mpr (by linarith)
    rw [integral_div] at hmono
    exact hmono.trans (div_le_div_of_nonneg_right
      (setIntegral_mono_set hu_int (ae_restrict_of_forall_mem hΩ_open.measurableSet hnn)
        hA'_sub.eventuallySubset) A.hc_tame.le)
  have hEA'_lt : ∫ z in A', ‖fderiv ℝ g z 1‖ ^ 2 < A.deltaEuc :=
    hEA'_le.trans_lt ((div_lt_iff₀ A.hc_tame).mpr (by linarith))
  have hosc := annular_neck_oscillation_le (om := stdSympL2 A.n) (J₀ := stdJ0L2 A.n)
    (u := g) (J := Ji) (z₀ := z₀) (a := a') (b := b') (c := A.cTame) (M := A.boundJ)
    (δ_euc := A.deltaEuc) (stdSympL2_apply_stdJ0L2 A.n) ha'_pos hab' A.hc_tame
    (by linarith [A.hM_J]) hg_cd hg_CR hg_tame hg_J
    (fun z ρ hρ hcb hlt ↦
      A.hmean_euc i hρ.le
        (fun w hw ↦ (hg_cd w (hcb (ball_subset_closedBall hw))).contDiffWithinAt)
        (fun w hw ↦ (((hg_cd w (hcb hw)).continuousAt_fderiv (by norm_num)).clm_apply
          continuousAt_const).continuousWithinAt)
        (fun w hw ↦ hg_CR w (hcb (ball_subset_closedBall hw)))
        (fun w hw ↦ hg_mem w (hcb (ball_subset_closedBall hw))) hlt)
    hEA'_lt z₁ z₂ h1a h1b h2a h2b
  have hrt : √(∫ z in A', ‖fderiv ℝ g z 1‖ ^ 2) ≤ √E / √A.cTame := by
    rw [← Real.sqrt_div hE_nn]
    exact Real.sqrt_le_sqrt hEA'_le
  calc ‖g z₁ - g z₂‖ ≤ C_osc * √(∫ z in A', ‖fderiv ℝ g z 1‖ ^ 2) := hosc
    _ ≤ C_osc * (√E / √A.cTame) := mul_le_mul_of_nonneg_left hrt hC_osc_pos.le
    _ = (C_osc / √A.cTame) * √E := by ring

private theorem DarbouxAtlas.annular_radial_capture
    (A : DarbouxAtlas σ J) (i : Fin A.N)
    {u : ℂ → M} {z₀ dir : ℂ} {a b r₁ r₂ R₀ K₁ E : ℝ}
    (ha : 0 < a) (hK₁_nn : 0 ≤ K₁)
    (hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b})
    (hu_hol : ∀ z, a / 2 < ‖z - z₀‖ → ‖z - z₀‖ < 2 * b →
      IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (hpt_spd : ∀ z, a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b →
      (1 + A.boundJ) * √(complexAreaDensity σ u z / A.cTame) ≤ K₁ * √E / ‖z - z₀‖)
    (hdir : ‖dir‖ = 1) (hr₁ : a ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ b)
    (hs_src : u (z₀ + (r₂ : ℂ) * dir) ∈ (A.ψ i).source)
    (hs_nrm : ‖A.ψ i (u (z₀ + (r₂ : ℂ) * dir))‖ < R₀)
    (hRlt : R₀ + ((r₂ - r₁) / r₁) * K₁ * √E < 2 * A.r i) :
    u (z₀ + (r₁ : ℂ) * dir) ∈ (A.ψ i).source ∧
    ‖A.ψ i (u (z₀ + (r₁ : ℂ) * dir)) - A.ψ i (u (z₀ + (r₂ : ℂ) * dir))‖ ≤
      ((r₂ - r₁) / r₁) * K₁ * √E ∧
    ‖A.ψ i (u (z₀ + (r₁ : ℂ) * dir))‖ < 2 * A.r i := by
  let Ω := {z : ℂ | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hr₁_pos : 0 < r₁ := by linarith
  let γ : ℝ → ℂ := fun t ↦ z₀ + (((r₂ - t * (r₂ - r₁)) : ℝ) : ℂ) * dir
  have hγ_d (t : ℝ) : HasDerivAt γ (-(((r₂ - r₁ : ℝ) : ℂ) * dir)) t := by
    have hγ_eq : γ = fun x : ℝ ↦ (z₀ + (r₂ : ℂ) * dir) +
        (x : ℂ) * (-(((r₂ - r₁ : ℝ) : ℂ) * dir)) := by
      funext x; simp only [γ, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    rw [hγ_eq]
    have h2 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
      (-(((r₂ - r₁ : ℝ) : ℂ) * dir))).const_add (z₀ + (r₂ : ℂ) * dir)
    simpa [Complex.ofRealCLM_apply] using h2
  have hγ_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a ≤ ‖γ t - z₀‖ ∧ ‖γ t - z₀‖ ≤ b := by
    have hv_nn : r₁ ≤ r₂ - t * (r₂ - r₁) := by nlinarith [ht.2]
    have hv_hi : r₂ - t * (r₂ - r₁) ≤ r₂ := by nlinarith [ht.1]
    have hgn : ‖γ t - z₀‖ = r₂ - t * (r₂ - r₁) := by
      simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, hdir, mul_one,
        Real.norm_of_nonneg (by linarith : 0 ≤ r₂ - t * (r₂ - r₁))]
    rw [hgn]
    exact ⟨hr₁.trans hv_nn, hv_hi.trans hr₂⟩
  have hL_nn : 0 ≤ ((r₂ - r₁) / r₁) * K₁ * √E := by
    have : 0 ≤ r₂ - r₁ := by linarith
    positivity
  have hcap := A.path_chart_capture i hΩ_open hu_sm (fun z hz ↦ hu_hol z hz.1 hz.2)
    (γ := γ) (T := 1) (R₀ := R₀) (R₁ := 2 * A.r i) (L := ((r₂ - r₁) / r₁) * K₁ * √E)
    zero_le_one hL_nn (by linarith [A.hr i]) (by simpa using hRlt)
    (fun t _ ↦ (hγ_d t).differentiableAt)
    (fun t ht ↦ ⟨by linarith [(hγ_mem t ht).1], by linarith [(hγ_mem t ht).2]⟩)
    (by simpa [γ] using hs_src) (by simpa [γ] using hs_nrm)
    (fun t ht ↦ by
      rw [(hγ_d t).deriv, norm_neg, norm_mul, Complex.norm_real, hdir, mul_one,
        Real.norm_of_nonneg (by linarith : 0 ≤ r₂ - r₁)]
      have hrad_ge : r₁ ≤ ‖γ t - z₀‖ := by
        have hv : r₁ ≤ r₂ - t * (r₂ - r₁) := by nlinarith [ht.2]
        simpa only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, hdir, mul_one,
          Real.norm_of_nonneg (by linarith : 0 ≤ r₂ - t * (r₂ - r₁))] using hv
      have hsp := hpt_spd (γ t) (hγ_mem t ht).1 (hγ_mem t ht).2
      have hdiv : K₁ * √E / ‖γ t - z₀‖ ≤ K₁ * √E / r₁ :=
        div_le_div_of_nonneg_left (by positivity) hr₁_pos hrad_ge
      calc (r₂ - r₁) * (1 + A.boundJ) * √(complexAreaDensity σ u (γ t) / A.cTame)
          = (r₂ - r₁) * ((1 + A.boundJ) * √(complexAreaDensity σ u (γ t) / A.cTame)) := by ring
        _ ≤ (r₂ - r₁) * (K₁ * √E / r₁) :=
            mul_le_mul_of_nonneg_left (hsp.trans hdiv) (by linarith)
        _ = ((r₂ - r₁) / r₁) * K₁ * √E := by ring)
  simpa [γ] using hcap 1 ⟨zero_le_one, le_rfl⟩

private theorem DarbouxAtlas.annular_sphere_capture
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) (i : Fin A.N)
    {u : ℂ → M} {z₀ : ℂ} {a b K₁ E : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hK₁_nn : 0 ≤ K₁)
    (hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b})
    (hu_hol : ∀ z, a / 2 < ‖z - z₀‖ → ‖z - z₀‖ < 2 * b →
      IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (hpt_spd : ∀ z, a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b →
      (1 + A.boundJ) * √(complexAreaDensity σ u z / A.cTame) ≤ K₁ * √E / ‖z - z₀‖)
    (hbase_src : u (z₀ + (b : ℂ)) ∈ (A.ψ i).source)
    (hbase_nrm : ‖A.ψ i (u (z₀ + (b : ℂ)))‖ < A.r i)
    (hsmall : 2 * Real.pi * K₁ * √E < A.r i) :
    ∀ z ∈ sphere z₀ b, u z ∈ (A.ψ i).source ∧
      ‖A.ψ i (u z) - A.ψ i (u (z₀ + (b : ℂ)))‖ ≤ 2 * Real.pi * K₁ * √E ∧
      ‖A.ψ i (u z)‖ < A.r i + 2 * Real.pi * K₁ * √E := by
  let Ω := {z : ℂ | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hM0 : 0 < 1 + A.boundJ := by linarith [A.hM_J]
  have hb_pos : 0 < b := by linarith
  have hB_le : ∀ z ∈ sphere z₀ b,
      complexAreaDensity σ u z ≤ (K₁ * √E / ((1 + A.boundJ) * b)) ^ 2 * A.cTame := by
    intro z hz
    have hzn : ‖z - z₀‖ = b := by simpa [mem_sphere, dist_eq_norm] using hz
    have hsp := hpt_spd z (by rw [hzn]; exact hab) (by rw [hzn])
    rw [hzn] at hsp
    have hrt : √(complexAreaDensity σ u z / A.cTame) ≤ K₁ * √E / ((1 + A.boundJ) * b) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hb_pos).mp hsp
      linarith
    have hsq : complexAreaDensity σ u z / A.cTame ≤ (K₁ * √E / ((1 + A.boundJ) * b)) ^ 2 := by
      have hnn_d : 0 ≤ complexAreaDensity σ u z / A.cTame :=
        div_nonneg (complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame
          (hu_hol z (by rw [hzn]; linarith) (by rw [hzn]; linarith))) A.hc_tame.le
      rw [← Real.sq_sqrt hnn_d]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    exact (div_le_iff₀ A.hc_tame).mp hsq
  have hsimp_B : 2 * Real.pi * b * (1 + A.boundJ) *
      √(((K₁ * √E / ((1 + A.boundJ) * b)) ^ 2 * A.cTame) / A.cTame) =
      2 * Real.pi * K₁ * √E := by
    rw [mul_div_cancel_right₀ _ A.hc_tame.ne', Real.sqrt_sq (by positivity)]
    field_simp [hM0.ne', hb_pos.ne']
  have hbase_cm : circleMap z₀ b 0 = z₀ + (b : ℂ) := by simp [circleMap]
  have hmc := A.mapsTo_sphere_of_complexAreaDensity_le i hΩ_open hb_pos
    (fun z hz ↦ by
      have hzn : ‖z - z₀‖ = b := by simpa [mem_sphere, dist_eq_norm] using hz
      exact ⟨by rw [hzn]; linarith, by rw [hzn]; linarith⟩)
    hu_sm (fun z hz ↦ hu_hol z hz.1 hz.2)
    (by rwa [hbase_cm]) (by rwa [hbase_cm]) hB_le (by rwa [hsimp_B])
  intro z hz
  obtain ⟨h1, h2, -⟩ := hmc z hz
  rw [hbase_cm, hsimp_B] at h2
  refine ⟨h1, h2, ?_⟩
  have htri := norm_sub_norm_le (A.ψ i (u z)) (A.ψ i (u (z₀ + (b : ℂ))))
  linarith

omit [T2Space M] in
private theorem DarbouxAtlas.annular_point_capture_of_outer_trapped
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) (i : Fin A.N)
    {u : ℂ → M} {z₀ z : ℂ} {a b K₁ C_osc K_tot E : ℝ}
    (ha : 0 < a) (hK₁_pos : 0 < K₁) (hC_osc_pos : 0 < C_osc)
    (hK_tot_def : K_tot = (2 * Real.pi + 7) * K₁ + C_osc / √A.cTame)
    (hK_small : K_tot * √E < A.r i / 2)
    (hza : a ≤ ‖z - z₀‖) (hzb : ‖z - z₀‖ ≤ b)
    (hbase_src : u (z₀ + (b : ℂ)) ∈ (A.ψ i).source)
    (hbase_nrm : ‖A.ψ i (u (z₀ + (b : ℂ)))‖ < A.r i)
    (hrad_cap : ∀ (dir : ℂ) (r₁ r₂ R₀ : ℝ), ‖dir‖ = 1 → a ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ b →
      u (z₀ + (r₂ : ℂ) * dir) ∈ (A.ψ i).source →
      ‖A.ψ i (u (z₀ + (r₂ : ℂ) * dir))‖ < R₀ →
      R₀ + ((r₂ - r₁) / r₁) * K₁ * √E < 2 * A.r i →
      u (z₀ + (r₁ : ℂ) * dir) ∈ (A.ψ i).source ∧
      ‖A.ψ i (u (z₀ + (r₁ : ℂ) * dir)) - A.ψ i (u (z₀ + (r₂ : ℂ) * dir))‖ ≤
        ((r₂ - r₁) / r₁) * K₁ * √E ∧
      ‖A.ψ i (u (z₀ + (r₁ : ℂ) * dir))‖ < 2 * A.r i)
    (hsph_cap : ∀ w ∈ sphere z₀ b, u w ∈ (A.ψ i).source ∧
      ‖A.ψ i (u w) - A.ψ i (u (z₀ + (b : ℂ)))‖ ≤ 2 * Real.pi * K₁ * √E ∧
      ‖A.ψ i (u w)‖ < A.r i + 2 * Real.pi * K₁ * √E)
    (heuc_osc : ∀ {a' b' : ℝ}, a ≤ a' → 4 * a' ≤ b' → b' ≤ b →
      (∀ w, a' ≤ ‖w - z₀‖ → ‖w - z₀‖ ≤ b' →
        u w ∈ (A.ψ i).source ∧ ‖A.ψ i (u w)‖ < 3 * A.r i) →
      ∀ z₁ z₂, 2 * a' ≤ ‖z₁ - z₀‖ → ‖z₁ - z₀‖ ≤ b' / 2 →
        2 * a' ≤ ‖z₂ - z₀‖ → ‖z₂ - z₀‖ ≤ b' / 2 →
        ‖A.ψ i (u z₁) - A.ψ i (u z₂)‖ ≤ (C_osc / √A.cTame) * √E)
    (houter : ‖z - z₀‖ < b / 8 → ∀ w, 3 * ‖z - z₀‖ / 2 ≤ ‖w - z₀‖ → ‖w - z₀‖ ≤ b →
      u w ∈ (A.ψ i).source ∧ ‖A.ψ i (u w)‖ < 3 * A.r i) :
    u z ∈ (A.ψ i).source ∧
    ‖A.ψ i (u z) - A.ψ i (u (z₀ + (b : ℂ)))‖ ≤ K_tot * √E ∧
    ‖A.ψ i (u z)‖ < 2 * A.r i := by
  have _ := htame
  set r := ‖z - z₀‖
  have hr_pos : 0 < r := by linarith
  let dir : ℂ := ((r⁻¹ : ℝ) : ℂ) * (z - z₀)
  have hdir_nrm : ‖dir‖ = 1 := by
    rw [show dir = ((r⁻¹ : ℝ) : ℂ) * (z - z₀) from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hz_eq : z₀ + (r : ℂ) * dir = z := by
    have h1 : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ hr_pos.ne'
    calc z₀ + (r : ℂ) * dir
        = z₀ + ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * (z - z₀) := by dsimp [dir]; ring
      _ = z := by rw [h1, one_mul, add_sub_cancel]
  by_cases hbig : b / 8 ≤ r
  · let w := z₀ + (b : ℂ) * dir
    have hw_sph : w ∈ sphere z₀ b := by
      simp [w, hdir_nrm, abs_of_pos (by linarith : 0 < b)]
    obtain ⟨hw_src, hw_diff, hw_nrm⟩ := hsph_cap w hw_sph
    have hratio : (b - r) / r ≤ 7 := by rw [div_le_iff₀ hr_pos]; linarith
    have hK_le : (2 * Real.pi + (b - r) / r) * K₁ ≤ K_tot := by
      rw [hK_tot_def]
      have h1 : 0 ≤ C_osc / √A.cTame := by positivity
      nlinarith [hK₁_pos, hratio]
    have hle_tot : (2 * Real.pi + (b - r) / r) * K₁ * √E ≤ K_tot * √E :=
      mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg E)
    have hRlt : (A.r i + 2 * Real.pi * K₁ * √E) + ((b - r) / r) * K₁ * √E < 2 * A.r i := by
      linarith [A.hr i]
    have hres := hrad_cap dir r b (A.r i + 2 * Real.pi * K₁ * √E) hdir_nrm
      hza hzb le_rfl hw_src hw_nrm hRlt
    rw [hz_eq] at hres
    have htri := norm_sub_le_norm_sub_add_norm_sub (A.ψ i (u z)) (A.ψ i (u w))
      (A.ψ i (u (z₀ + (b : ℂ))))
    exact ⟨hres.1, by linarith [hres.2.1], hres.2.2⟩
  · push Not at hbig
    have hgood_outer := houter hbig
    have hb_ne : b ≠ 0 := by linarith
    have hhalf_ratio : (b - b / 2) / (b / 2) = 1 := by field_simp [hb_ne]; ring
    have hK1_le : K₁ ≤ K_tot := by
      rw [hK_tot_def]
      have h1 : 0 ≤ C_osc / √A.cTame := by positivity
      have h2 : 0 < 2 * Real.pi * K₁ := by positivity
      linarith
    have hRlt1 : A.r i + ((b - b / 2) / (b / 2)) * K₁ * √E < 2 * A.r i := by
      rw [hhalf_ratio]
      have hle : K₁ * √E ≤ K_tot * √E := mul_le_mul_of_nonneg_right hK1_le (Real.sqrt_nonneg E)
      linarith [A.hr i]
    have hw1 := hrad_cap 1 (b / 2) b (A.r i) norm_one (by linarith) (by linarith) le_rfl
      (by simpa using hbase_src) (by simpa using hbase_nrm) hRlt1
    have hw1_diff : ‖A.ψ i (u (z₀ + ((b / 2 : ℝ) : ℂ))) - A.ψ i (u (z₀ + (b : ℂ)))‖ ≤
        K₁ * √E := by
      have h2 := hw1.2.1
      rw [hhalf_ratio, one_mul, mul_one, mul_one] at h2
      exact h2
    let w₂ := z₀ + ((3 * r : ℝ) : ℂ) * dir
    have hw₂_nrm_z : ‖w₂ - z₀‖ = 3 * r := by
      rw [show w₂ - z₀ = ((3 * r : ℝ) : ℂ) * dir by dsimp [w₂]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hdir_nrm, mul_one]
    have hw₁_nrm_z : ‖(z₀ + ((b / 2 : ℝ) : ℂ)) - z₀‖ = b / 2 := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hosc := heuc_osc (a' := 3 * r / 2) (b' := b) (by linarith) (by linarith) le_rfl
      hgood_outer w₂ (z₀ + ((b / 2 : ℝ) : ℂ)) (by rw [hw₂_nrm_z]; linarith)
      (by rw [hw₂_nrm_z]; linarith) (by rw [hw₁_nrm_z]; linarith) (by rw [hw₁_nrm_z])
    have hw₂_src : u w₂ ∈ (A.ψ i).source :=
      (hgood_outer w₂ (by rw [hw₂_nrm_z]; linarith) (by rw [hw₂_nrm_z]; linarith)).1
    have hw₂_nrm : ‖A.ψ i (u w₂)‖ < A.r i + K₁ * √E + (C_osc / √A.cTame) * √E := by
      have htri1 := norm_sub_norm_le (A.ψ i (u w₂)) (A.ψ i (u (z₀ + ((b / 2 : ℝ) : ℂ))))
      have htri2 := norm_sub_norm_le (A.ψ i (u (z₀ + ((b / 2 : ℝ) : ℂ))))
        (A.ψ i (u (z₀ + (b : ℂ))))
      linarith
    have hratio2 : (3 * r - r) / r = 2 := by field_simp [hr_pos.ne']; ring
    have hK_le : 3 * K₁ + C_osc / √A.cTame ≤ K_tot := by
      rw [hK_tot_def]
      have : 0 < 2 * Real.pi * K₁ := by positivity
      linarith
    have hle_tot : (3 * K₁ + C_osc / √A.cTame) * √E ≤ K_tot * √E :=
      mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg E)
    have hRlt2 : (A.r i + K₁ * √E + (C_osc / √A.cTame) * √E) +
        ((3 * r - r) / r) * K₁ * √E < 2 * A.r i := by
      rw [hratio2]; linarith [A.hr i]
    have hres := hrad_cap dir r (3 * r)
      (A.r i + K₁ * √E + (C_osc / √A.cTame) * √E) hdir_nrm
      hza (by linarith) (by linarith) hw₂_src hw₂_nrm hRlt2
    rw [hz_eq, hratio2] at hres
    have htri1 : ‖A.ψ i (u z) - A.ψ i (u (z₀ + (b : ℂ)))‖ ≤
        ‖A.ψ i (u z) - A.ψ i (u w₂)‖ + ‖A.ψ i (u w₂) - A.ψ i (u (z₀ + ((b / 2 : ℝ) : ℂ)))‖ +
          ‖A.ψ i (u (z₀ + ((b / 2 : ℝ) : ℂ))) - A.ψ i (u (z₀ + (b : ℂ)))‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (A.ψ i (u z)) (A.ψ i (u w₂))
          (A.ψ i (u (z₀ + (b : ℂ)))),
        norm_sub_le_norm_sub_add_norm_sub (A.ψ i (u w₂))
          (A.ψ i (u (z₀ + ((b / 2 : ℝ) : ℂ)))) (A.ψ i (u (z₀ + (b : ℂ))))]
    exact ⟨hres.1, by linarith [hres.2.1], hres.2.2⟩

/-- **Manifold annular neck trapping and oscillation.**
If `u` is smooth and `J`-holomorphic on the open annulus `{a / 2 < |z - z₀| < 2 * b}` (`0 < a ≤ b`)
with total energy `< δ_neck` and `u (z₀ + b)` lies in the inner chart ball `‖A.ψ i‖ < A.r i`, then
`u` maps the closed annulus `{a ≤ |z - z₀| ≤ b}` into `(A.ψ i)⁻¹(ball 0 (3 * A.r i))` with chart
oscillation bounded by `C_neck * √E_ann`. -/
theorem DarbouxAtlas.exists_manifold_neck_oscillation
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) :
    ∃ δ_neck > 0, ∃ C_neck > 0,
      ∀ {u : ℂ → M} {z₀ : ℂ} {a b : ℝ} {i : Fin A.N},
        0 < a → a ≤ b →
        ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b} →
        (∀ z, a / 2 < ‖z - z₀‖ → ‖z - z₀‖ < 2 * b →
          IsPseudoholomorphicAt complexAlmostComplexStructure J u z) →
        IntegrableOn (complexAreaDensity σ u) {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b} →
        (∫ z in {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b}, complexAreaDensity σ u z) < δ_neck →
        u (z₀ + (b : ℂ)) ∈ (A.ψ i).source →
        ‖A.ψ i (u (z₀ + (b : ℂ)))‖ < A.r i →
        (∀ z, a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b →
          u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 3 * A.r i) ∧
        (∀ z₁ z₂, a ≤ ‖z₁ - z₀‖ → ‖z₁ - z₀‖ ≤ b → a ≤ ‖z₂ - z₀‖ → ‖z₂ - z₀‖ ≤ b →
          ‖A.ψ i (u z₁) - A.ψ i (u z₂)‖ ≤
            C_neck * √(∫ z in {z | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b},
              complexAreaDensity σ u z)) := by
  obtain ⟨δ_M, hδ_M, C_M, hC_M, -, hmean⟩ := A.exists_manifold_mean_value htame
  have hM0 : 0 < 1 + A.boundJ := by linarith [A.hM_J]
  have hc := A.hc_tame
  let K₁ : ℝ := 4 * (1 + A.boundJ) * √(C_M / A.cTame)
  have hK₁_pos : 0 < K₁ := by positivity
  let β : ℝ := 2 * A.cTame / (1 + A.boundJ) ^ 2
  have hβ_pos : 0 < β := by positivity
  let C_osc : ℝ := (4 / β + 4 * Real.pi) * (1 + A.boundJ) * √(32 / Real.pi)
  have hC_osc_pos : 0 < C_osc := by positivity
  let K_tot : ℝ := (2 * Real.pi + 7) * K₁ + C_osc / √A.cTame
  have hK_tot_pos : 0 < K_tot := by positivity
  let δ_neck : ℝ := min (min δ_M (A.cTame * A.deltaEuc)) ((A.rMin / (2 * K_tot)) ^ 2)
  let C_neck : ℝ := 2 * K_tot
  have hδ_neck_pos : 0 < δ_neck :=
    lt_min (lt_min hδ_M (mul_pos A.hc_tame A.hδ_euc))
      (sq_pos_of_pos (div_pos A.rMin_pos (by positivity)))
  refine ⟨δ_neck, hδ_neck_pos, C_neck, by positivity, ?_⟩
  intro u z₀ a b i ha hab hu_sm hu_hol hu_int hE_lt hbase_src hbase_nrm
  let Ω := {z : ℂ | a / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * b}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  set E := ∫ z in Ω, complexAreaDensity σ u z
  have hnn : ∀ z ∈ Ω, 0 ≤ complexAreaDensity σ u z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol z hz.1 hz.2)
  have hE_nn : 0 ≤ E := setIntegral_nonneg hΩ_open.measurableSet hnn
  have hE_lt_M : E < δ_M := hE_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hE_lt_euc : E < A.cTame * A.deltaEuc :=
    hE_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hK_small : K_tot * √E < A.r i / 2 := by
    have hsq_lt : E < (A.rMin / (2 * K_tot)) ^ 2 := hE_lt.trans_le (min_le_right _ _)
    have hrt : √E < A.rMin / (2 * K_tot) := by
      have h := Real.sqrt_lt_sqrt hE_nn hsq_lt
      rwa [Real.sqrt_sq (div_nonneg A.rMin_pos.le (by positivity))] at h
    have h1 : K_tot * √E < A.rMin / 2 := by
      have := mul_lt_mul_of_pos_left hrt hK_tot_pos
      have hsimp : K_tot * (A.rMin / (2 * K_tot)) = A.rMin / 2 := by field_simp [hK_tot_pos.ne']
      linarith
    exact h1.trans_le (div_le_div_of_nonneg_right (A.rMin_le i) zero_le_two)
  have hpt_spd : ∀ z, a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b →
      (1 + A.boundJ) * √(complexAreaDensity σ u z / A.cTame) ≤ K₁ * √E / ‖z - z₀‖ := by
    intro z hza hzb
    set r := ‖z - z₀‖
    have hr_pos : 0 < r := by linarith
    have hball_sub : ball z (r / 4) ⊆ Ω := by
      intro w hw
      have hdist : ‖w - z‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hw
      have hlo : 3 * r / 4 < ‖w - z₀‖ := by
        have htri := norm_sub_norm_le (z - z₀) (z - w)
        have heq : z - z₀ - (z - w) = w - z₀ := by ring
        rw [heq, norm_sub_rev z w] at htri
        linarith
      have hhi : ‖w - z₀‖ < 5 * r / 4 := by
        have htri := norm_add_le (w - z) (z - z₀)
        have heq : w - z + (z - z₀) = w - z₀ := by ring
        rw [heq] at htri
        linarith
      exact ⟨by linarith, by linarith⟩
    have hEb_le : ∫ w in ball z (r / 4), complexAreaDensity σ u w ≤ E :=
      setIntegral_mono_set hu_int (ae_restrict_of_forall_mem hΩ_open.measurableSet hnn)
        hball_sub.eventuallySubset
    have hmv := (hmean (by positivity : 0 < r / 4) (hu_sm.mono hball_sub)
      (fun w hw ↦ hu_hol w (hball_sub hw).1 (hball_sub hw).2)
      (hu_int.mono_set hball_sub) (hEb_le.trans_lt hE_lt_M)).2
    have hdens : complexAreaDensity σ u z / A.cTame ≤
        (4 / r) ^ 2 * (C_M / A.cTame) * E := by
      have h1 : (r / 4) ^ 2 * complexAreaDensity σ u z ≤ C_M * E :=
        hmv.trans (mul_le_mul_of_nonneg_left hEb_le hC_M.le)
      have h2 := (le_div_iff₀' (by positivity : 0 < (r / 4) ^ 2)).mpr h1
      have h3 := div_le_div_of_nonneg_right h2 A.hc_tame.le
      have hrw : C_M * E / (r / 4) ^ 2 / A.cTame = (4 / r) ^ 2 * (C_M / A.cTame) * E := by
        field_simp [hr_pos.ne', A.hc_tame.ne']
      linarith
    have hrt := Real.sqrt_le_sqrt hdens
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at hrt
    calc (1 + A.boundJ) * √(complexAreaDensity σ u z / A.cTame)
        ≤ (1 + A.boundJ) * (4 / r * √(C_M / A.cTame) * √E) :=
          mul_le_mul_of_nonneg_left hrt hM0.le
      _ = K₁ * √E / r := by dsimp [K₁]; ring
  have hrad_cap : ∀ (dir : ℂ) (r₁ r₂ R₀ : ℝ), ‖dir‖ = 1 → a ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ b →
      u (z₀ + (r₂ : ℂ) * dir) ∈ (A.ψ i).source →
      ‖A.ψ i (u (z₀ + (r₂ : ℂ) * dir))‖ < R₀ →
      R₀ + ((r₂ - r₁) / r₁) * K₁ * √E < 2 * A.r i →
      u (z₀ + (r₁ : ℂ) * dir) ∈ (A.ψ i).source ∧
      ‖A.ψ i (u (z₀ + (r₁ : ℂ) * dir)) - A.ψ i (u (z₀ + (r₂ : ℂ) * dir))‖ ≤
        ((r₂ - r₁) / r₁) * K₁ * √E ∧
      ‖A.ψ i (u (z₀ + (r₁ : ℂ) * dir))‖ < 2 * A.r i :=
    fun _ _ _ _ ↦ A.annular_radial_capture i ha hK₁_pos.le hu_sm hu_hol hpt_spd
  have hsmall_sph : 2 * Real.pi * K₁ * √E < A.r i := by
    have h1 : 2 * Real.pi * K₁ ≤ K_tot := by
      dsimp [K_tot]
      have : 0 ≤ C_osc / √A.cTame := by positivity
      linarith
    have hle := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg E)
    linarith [A.hr i]
  have hsph_cap := A.annular_sphere_capture htame i ha hab hK₁_pos.le hu_sm hu_hol
    hpt_spd hbase_src hbase_nrm hsmall_sph
  have heuc_osc : ∀ {a' b' : ℝ}, a ≤ a' → 4 * a' ≤ b' → b' ≤ b →
      (∀ z, a' ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b' →
        u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 3 * A.r i) →
      ∀ z₁ z₂, 2 * a' ≤ ‖z₁ - z₀‖ → ‖z₁ - z₀‖ ≤ b' / 2 →
        2 * a' ≤ ‖z₂ - z₀‖ → ‖z₂ - z₀‖ ≤ b' / 2 →
        ‖A.ψ i (u z₁) - A.ψ i (u z₂)‖ ≤ (C_osc / √A.cTame) * √E :=
    fun ha' hab' hb' htr _ _ h1a h1b h2a h2b ↦
      A.annular_oscillation_in_chart htame i hΩ_open (by linarith) hab'
        (fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩) hu_sm
        (fun z hz ↦ hu_hol z hz.1 hz.2) hu_int hE_lt_euc htr h1a h1b h2a h2b
  -- Part 1: Trapping `A(a, b)` inside `U = (A.ψ i).source ∩ (A.ψ i)⁻¹(ball 0 (3 * A.r i))`.
  have htrap : ∀ z, a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b →
      u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 3 * A.r i := by
    let U : Set M := (A.ψ i).source ∩ (A.ψ i) ⁻¹' ball 0 (3 * A.r i)
    have hU_open : IsOpen U :=
      (A.ψ i).toOpenPartialHomeomorph.continuousOn_toFun.isOpen_inter_preimage
        (A.ψ i).open_source isOpen_ball
    let Aab := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
    have hAab_sub : Aab ⊆ Ω := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hAab_closed : IsClosed Aab :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    have hAab_comp : IsCompact Aab := (isCompact_closedBall z₀ b).of_isClosed_subset hAab_closed
      (fun z hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2)
    let Sbad : Set ℂ := {z ∈ Aab | u z ∉ U}
    have hSbad_closed : IsClosed Sbad :=
      (hu_sm.continuousOn.mono hAab_sub).preimage_isClosed_of_isClosed hAab_closed
        hU_open.isClosed_compl
    have hSbad_comp : IsCompact Sbad := hAab_comp.of_isClosed_subset hSbad_closed (fun _ h ↦ h.1)
    have hSbad_empty : Sbad = ∅ := by
      by_contra hne
      obtain ⟨z_star, hz_star, hmax⟩ := hSbad_comp.exists_isMaxOn
        (Set.ne_empty_iff_nonempty.mp hne)
        (continuous_id.sub (continuous_const (y := z₀))).norm.continuousOn
      have hres := A.annular_point_capture_of_outer_trapped htame i ha hK₁_pos hC_osc_pos
        rfl hK_small hz_star.1.1 hz_star.1.2 hbase_src hbase_nrm hrad_cap hsph_cap heuc_osc
        (fun _ w hwl hwu ↦ by
          by_contra hnot
          have hmem : w ∈ Sbad := by
            refine ⟨⟨by linarith [hz_star.1.1], hwu⟩, fun hU ↦ hnot ⟨hU.1, ?_⟩⟩
            simpa [U, mem_ball, dist_zero_right] using hU.2
          have hle : ‖w - z₀‖ ≤ ‖z_star - z₀‖ := hmax hmem
          linarith [hz_star.1.1])
      exact hz_star.2 ⟨hres.1, by
        simpa [mem_ball, dist_zero_right] using hres.2.2.trans (by linarith [A.hr i])⟩
    intro z hza hzb
    by_contra hnot
    have hmem : z ∈ Sbad := by
      refine ⟨⟨hza, hzb⟩, fun hU ↦ hnot ⟨hU.1, ?_⟩⟩
      simpa [U, mem_ball, dist_zero_right] using hU.2
    rw [hSbad_empty] at hmem
    exact hmem
  -- Part 2: Oscillation bound relative to `z₀ + b`, then triangle inequality.
  have hdist_base : ∀ z, a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b →
      ‖A.ψ i (u z) - A.ψ i (u (z₀ + (b : ℂ)))‖ ≤ K_tot * √E := fun z hza hzb ↦
    (A.annular_point_capture_of_outer_trapped htame i ha hK₁_pos hC_osc_pos rfl hK_small
      hza hzb hbase_src hbase_nrm hrad_cap hsph_cap heuc_osc
      (fun _ w hwl hwu ↦ htrap w (by linarith) hwu)).2.1
  refine ⟨htrap, fun z₁ z₂ h1a h1b h2a h2b ↦ ?_⟩
  have h1 := hdist_base z₁ h1a h1b
  have h2 := hdist_base z₂ h2a h2b
  have htri : ‖A.ψ i (u z₁) - A.ψ i (u z₂)‖ ≤
      ‖A.ψ i (u z₁) - A.ψ i (u (z₀ + (b : ℂ)))‖ +
        ‖A.ψ i (u z₂) - A.ψ i (u (z₀ + (b : ℂ)))‖ := by
    rw [norm_sub_rev (A.ψ i (u z₂))]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  dsimp [C_neck]
  linarith

omit [T2Space M] in
/-- If `g : ℂ → SymplSpace A.n` is differentiable at `z` with `g z ∈ (A.ψ i).target` and solves
the chart Cauchy–Riemann equation at `z`, then `(A.ψ i).symm ∘ g` is `J`-holomorphic at `z`. -/
theorem DarbouxAtlas.isPseudoholomorphicAt_symm_comp (A : DarbouxAtlas σ J) (i : Fin A.N)
    {g : ℂ → SymplSpace A.n} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hgt : g z ∈ (A.ψ i).target)
    (hCR : fderiv ℝ g z I =
      J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (g z) (fderiv ℝ g z 1)) :
    IsPseudoholomorphicAt complexAlmostComplexStructure J ((A.ψ i).symm ∘ g) z := by
  have hψsd : MDifferentiableAt 𝓘(ℝ, SymplSpace A.n) I' (A.ψ i).symm (g z) :=
    (A.ψ i).symm.mdifferentiableAt (by simp) hgt
  have hψd : MDifferentiableAt I' 𝓘(ℝ, SymplSpace A.n) (A.ψ i) ((A.ψ i).symm (g z)) :=
    (A.ψ i).mdifferentiableAt (by simp) ((A.ψ i).map_target hgt)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) I' ((A.ψ i).symm ∘ g) z :=
    hψsd.comp z (mdifferentiableAt_iff_differentiableAt.mpr hg)
  let L : ℂ →L[ℝ] TangentSpace I' ((A.ψ i).symm (g z)) :=
    mfderiv 𝓘(ℝ, ℂ) I' ((A.ψ i).symm ∘ g) z
  have hmf (v : ℂ) : L v =
      mfderiv 𝓘(ℝ, SymplSpace A.n) I' (A.ψ i).symm (g z) (fderiv ℝ g z v) := by
    have h1 := mfderiv_comp z hψsd (mdifferentiableAt_iff_differentiableAt.mpr hg)
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, SymplSpace A.n) g z = fderiv ℝ g z := mfderiv_eq_fderiv
    change mfderiv 𝓘(ℝ, ℂ) I' ((A.ψ i).symm ∘ g) z v = _
    rw [h1, h2]; rfl
  have hinter : ∀ w : SymplSpace A.n,
      mfderiv 𝓘(ℝ, SymplSpace A.n) I' (A.ψ i).symm (g z)
        (J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (g z) w) =
      J ((A.ψ i).symm (g z)) (mfderiv 𝓘(ℝ, SymplSpace A.n) I' (A.ψ i).symm (g z) w) := by
    intro w
    rw [← J.toContMDiff_chartPushforward ⊤ (A.ψ i).toOpenPartialHomeomorph,
      ContMDiffAlmostComplexStructure.chartPushforward_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    let e := (A.ψ i).toOpenPartialHomeomorph
    have hleft : ∀ q, e (e.symm (g z)) = q → ∀ v : TangentSpace I' (e.symm (g z)),
        mfderiv 𝓘(ℝ, SymplSpace A.n) I' e.symm q
          (mfderiv I' 𝓘(ℝ, SymplSpace A.n) e (e.symm (g z)) v) = v := by
      rintro q rfl
      exact e.mfderiv_symm_apply_mfderiv_apply (e.map_target hgt) hψd (by rwa [e.right_inv hgt])
    exact hleft (g z) (e.right_inv hgt) _
  have h1 : L I = J ((A.ψ i).symm (g z)) (L 1) := by
    rw [hmf I, hCR, hinter, ← hmf 1]
  have hI : L (-1 : ℂ) = J ((A.ψ i).symm (g z)) (L I) := by
    rw [h1, J.apply_apply, map_neg]
  refine isPseudoholomorphicAt_of_hasMFDerivAt hmd.hasMFDerivAt fun v ↦ ?_
  let vc : ℂ := v
  have hv_dec : vc = vc.re • (1 : ℂ) + vc.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have hIv_dec : complexAlmostComplexStructure z vc = vc.re • I + vc.im • (-1 : ℂ) := by
    rw [complexAlmostComplexStructure_apply]
    apply Complex.ext <;> simp
  change L (complexAlmostComplexStructure z vc) = J ((A.ψ i).symm (g z)) (L vc)
  rw [hIv_dec, map_add, map_smul, map_smul, h1, hI]
  conv_rhs => rw [hv_dec]
  simp only [map_add, map_smul]

/-- **Manifold removal of singularities.**
A smooth `J`-holomorphic curve `u` on a punctured disc `ball z₀ R \ {z₀}` with finite symplectic
energy extends to a smooth `J`-holomorphic curve on `ball z₀ R`. -/
theorem DarbouxAtlas.exists_contMDiffOn_extend_puncture [BoundarylessManifold I' M]
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u (ball z₀ R \ {z₀}))
    (hu_hol : ∀ z ∈ ball z₀ R \ {z₀}, IsPseudoholomorphicAt complexAlmostComplexStructure J u z)
    (hu_int : IntegrableOn (complexAreaDensity σ u) (ball z₀ R \ {z₀})) :
    ∃ u' : ℂ → M, EqOn u' u (ball z₀ R \ {z₀}) ∧ ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u' (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, IsPseudoholomorphicAt complexAlmostComplexStructure J u' z := by
  classical
  obtain ⟨δ_neck, hδ_neck, _, _, hneck⟩ := A.exists_manifold_neck_oscillation htame
  have hnn : ∀ z ∈ ball z₀ R \ {z₀}, 0 ≤ complexAreaDensity σ u z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol z hz)
  -- Energy on `ball z₀ (R / (n + 2)) \ {z₀}` tends to `0` by dominated convergence.
  have htend0 : Tendsto
      (fun n : ℕ ↦ ∫ z in ball z₀ (R / ((n : ℝ) + 2)) \ {z₀}, complexAreaDensity σ u z)
      atTop (𝓝 0) := by
    let μ := volume.restrict (ball z₀ R \ {z₀})
    let F : ℕ → ℂ → ℝ := fun n ↦
      (ball z₀ (R / ((n : ℝ) + 2)) \ {z₀}).indicator (complexAreaDensity σ u)
    have hF_eq (n : ℕ) :
        ∫ z in ball z₀ (R / ((n : ℝ) + 2)) \ {z₀}, complexAreaDensity σ u z =
          ∫ z, F n z ∂μ := by
      have hsub : ball z₀ (R / ((n : ℝ) + 2)) \ {z₀} ⊆ ball z₀ R \ {z₀} :=
        sdiff_subset_sdiff_left (ball_subset_ball (div_le_self hR.le (by linarith)))
      dsimp only [F, μ]
      rw [integral_indicator (measurableSet_ball.diff (measurableSet_singleton _)),
        Measure.restrict_restrict (measurableSet_ball.diff (measurableSet_singleton _)),
        inter_eq_self_of_subset_left hsub]
    simp_rw [hF_eq]
    have hlim : Tendsto (fun n ↦ ∫ z, F n z ∂μ) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (complexAreaDensity σ u) ?_ hu_int ?_ ?_
      · intro n
        exact hu_int.aestronglyMeasurable.indicator
          (measurableSet_ball.diff (measurableSet_singleton _))
      · intro n
        refine (ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton _))).mono
          fun z hz ↦ ?_
        by_cases hzm : z ∈ ball z₀ (R / ((n : ℝ) + 2)) \ {z₀}
        · simp [F, hzm, Real.norm_of_nonneg (hnn z hz)]
        · simp [F, hzm, hnn z hz]
      · refine (ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton _))).mono
          fun z hz ↦ ?_
        have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
        have hrad : Tendsto (fun n : ℕ ↦ R / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hrad.eventually (gt_mem_nhds hpos)] with n hn
        have hnot : z ∉ ball z₀ (R / ((n : ℝ) + 2)) \ {z₀} := fun h ↦ by
          have : ‖z - z₀‖ < R / ((n : ℝ) + 2) := by simpa [mem_ball, dist_eq_norm] using h.1
          linarith
        simp [F, hnot]
    simpa using hlim
  obtain ⟨n₀, hn₀⟩ := (htend0.eventually (gt_mem_nhds hδ_neck)).exists
  let b : ℝ := R / (2 * ((n₀ : ℝ) + 2))
  have hb_pos : 0 < b := by positivity
  have h2b : 2 * b = R / ((n₀ : ℝ) + 2) := by dsimp [b]; field_simp
  have h2b_lt : 2 * b < R := by
    rw [h2b]
    exact div_lt_self hR (by linarith)
  obtain ⟨i, hbase_src, hbase_nrm⟩ := A.hcov (u (z₀ + (b : ℂ)))
  -- Trap all of `ball z₀ b \ {z₀}` into `A.ψ i` via `exists_manifold_neck_oscillation`.
  have htrap_disc : ∀ z ∈ ball z₀ b \ {z₀},
      u z ∈ (A.ψ i).source ∧ ‖A.ψ i (u z)‖ < 3 * A.r i := by
    intro z hz
    set a := ‖z - z₀‖
    have ha_pos : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
    have hab : a ≤ b := by
      have : ‖z - z₀‖ < b := by simpa [mem_ball, dist_eq_norm] using hz.1
      exact this.le
    let Ω_a := {w : ℂ | a / 2 < ‖w - z₀‖ ∧ ‖w - z₀‖ < 2 * b}
    have hΩa_sub : Ω_a ⊆ ball z₀ (2 * b) \ {z₀} := fun w hw ↦
      ⟨by simpa [mem_ball, dist_eq_norm] using hw.2, fun h0 ↦ by
        have hw0 : w = z₀ := mem_singleton_iff.mp h0
        have hw1 : a / 2 < ‖w - z₀‖ := hw.1
        rw [hw0, sub_self, norm_zero] at hw1
        linarith⟩
    have hΩa_subR : Ω_a ⊆ ball z₀ R \ {z₀} :=
      hΩa_sub.trans (sdiff_subset_sdiff_left (ball_subset_ball h2b_lt.le))
    have hEa_lt : ∫ w in Ω_a, complexAreaDensity σ u w < δ_neck := by
      have hle : ∫ w in Ω_a, complexAreaDensity σ u w ≤
          ∫ w in ball z₀ (2 * b) \ {z₀}, complexAreaDensity σ u w :=
        setIntegral_mono_set
          (hu_int.mono_set (sdiff_subset_sdiff_left (ball_subset_ball h2b_lt.le)))
          (ae_restrict_of_forall_mem (measurableSet_ball.diff (measurableSet_singleton _))
            fun w hw ↦ hnn w ⟨ball_subset_ball h2b_lt.le hw.1, hw.2⟩)
          hΩa_sub.eventuallySubset
      rw [h2b] at hle
      exact hle.trans_lt hn₀
    exact (hneck ha_pos hab (hu_sm.mono hΩa_subR)
      (fun w hw1 hw2 ↦ hu_hol w (hΩa_subR ⟨hw1, hw2⟩))
      (hu_int.mono_set hΩa_subR) hEa_lt hbase_src hbase_nrm).1 z le_rfl hab
  -- Apply Euclidean removal of singularities to `g = A.ψ i ∘ u` on `ball z₀ b \ {z₀}`.
  let g : ℂ → SymplSpace A.n := A.ψ i ∘ u
  let Ji := J.chartPushforward (A.ψ i).toOpenPartialHomeomorph
  let W : Set (SymplSpace A.n) := ball 0 (4 * A.r i)
  let K : Set (SymplSpace A.n) := closedBall 0 (3 * A.r i)
  have hW_sub : W ⊆ (A.ψ i).target := ball_subset_closedBall.trans (A.hclosed i)
  have hKW : K ⊆ W := closedBall_subset_ball (by linarith [A.hr i])
  have hJ_sm : ContDiffOn ℝ ∞ Ji W :=
    (contDiffOn_chartPushforward J (A.ψ i)).mono hW_sub
  have hJ_sq : ∀ x ∈ W, ∀ v, Ji x (Ji x v) = -v := fun x hx ↦
    chartPushforward_apply_apply J (A.ψ i) (hW_sub hx)
  have hsubR : ball z₀ b \ {z₀} ⊆ ball z₀ R \ {z₀} :=
    sdiff_subset_sdiff_left (ball_subset_ball (by linarith))
  have hg_sm : ContDiffOn ℝ ∞ g (ball z₀ b \ {z₀}) :=
    contMDiffOn_iff_contDiffOn.mp ((A.ψ i).contMDiffOn_toFun.comp (hu_sm.mono hsubR)
      fun z hz ↦ (htrap_disc z hz).1)
  have hg_CR : ∀ z ∈ ball z₀ b \ {z₀}, fderiv ℝ g z I = Ji (g z) (fderiv ℝ g z 1) :=
    fun z hz ↦ A.fderiv_comp_I_eq i (hu_hol z (hsubR hz)) (htrap_disc z hz).1
  have hg_K : MapsTo g (ball z₀ b \ {z₀}) K := fun z hz ↦ by
    simpa [g, K, mem_closedBall, dist_zero_right] using (htrap_disc z hz).2.le
  have hg_tame : ∀ z ∈ ball z₀ b \ {z₀}, ∀ v, A.cTame * ‖v‖ ^ 2 ≤ stdSympL2 A.n v (Ji (g z) v) :=
    fun z hz ↦ A.htame_chart i (g z) (hg_K hz)
  have hg_int : IntegrableOn (fun z ↦ ‖fderiv ℝ g z 1‖ ^ 2) (ball z₀ b) := by
    have hae : (ball z₀ b \ {z₀} : Set ℂ) =ᵐ[volume] ball z₀ b :=
      sdiff_null_ae_eq_self (measure_singleton z₀)
    rw [IntegrableOn, ← Measure.restrict_congr_set hae]
    have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ g z 1‖ ^ 2) (ball z₀ b \ {z₀}) :=
      ((hg_sm.continuousOn_fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
        (by simp)).clm_apply continuousOn_const).norm.pow 2
    refine ((hu_int.mono_set hsubR).div_const A.cTame).mono'
      (hcont.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))) ?_
    refine (ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton _))).mono
      fun z hz ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hc1 := A.c_tame_mul_sq_le_complexAreaDensity i (hu_hol z (hsubR hz))
      (htrap_disc z hz).1 (hg_K hz)
    exact (le_div_iff₀ A.hc_tame).mpr (by linarith)
  obtain ⟨g', hg'_eq, hg'_sm, hg'_K, hg'_CR⟩ :=
    (stdSympL2 A.n).exists_contDiffOn_extend_of_finite_energy (J₀ := stdJ0L2 A.n)
      (stdSympL2_apply_stdJ0L2 A.n) A.hc_tame hb_pos isOpen_ball hJ_sm
      (isCompact_closedBall _ _) hKW hJ_sq hg_sm hg_CR hg_K hg_tame hg_int
  let u' : ℂ → M := Function.update u z₀ ((A.ψ i).symm (g' z₀))
  have hu'_eq : EqOn u' u (ball z₀ R \ {z₀}) := fun z hz ↦ Function.update_of_ne hz.2 _ _
  have hu'_on_b : EqOn u' ((A.ψ i).symm ∘ g') (ball z₀ b) := by
    intro z hz
    by_cases h0 : z = z₀
    · simp [u', h0]
    · simp only [u', Function.update_of_ne h0, Function.comp_apply]
      rw [hg'_eq ⟨hz, h0⟩]
      exact ((A.ψ i).left_inv (htrap_disc z ⟨hz, h0⟩).1).symm
  have hu'_sm_b : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u' (ball z₀ b) := by
    have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ ((A.ψ i).symm ∘ g') (ball z₀ b) :=
      (A.ψ i).contMDiffOn_invFun.comp (contMDiffOn_iff_contDiffOn.mpr hg'_sm)
        fun z hz ↦ hW_sub (hKW (hg'_K hz))
    exact hcomp.congr hu'_on_b
  have hhol_congr {f₁ f₂ : ℂ → M} {z : ℂ}
      (h1 : IsPseudoholomorphicAt complexAlmostComplexStructure J f₁ z)
      (hev : f₂ =ᶠ[𝓝 z] f₁) :
      IsPseudoholomorphicAt complexAlmostComplexStructure J f₂ z := by
    have hval : f₂ z = f₁ z := hev.eq_of_nhds
    refine isPseudoholomorphicAt_of_hasMFDerivAt
      (h1.mdifferentiableAt.hasMFDerivAt.congr_of_eventuallyEq_abuse hev) fun v ↦ ?_
    rw [hval]
    exact h1.mfderiv_apply_commute v
  refine ⟨u', hu'_eq, ?_, ?_⟩
  · intro z hz
    by_cases h0 : z = z₀
    · rw [h0]
      exact (hu'_sm_b.contMDiffAt (ball_mem_nhds z₀ hb_pos)).contMDiffWithinAt
    · exact ((hu_sm.congr hu'_eq).contMDiffAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, h0⟩)).contMDiffWithinAt
  · intro z hz
    by_cases h0 : z = z₀
    · rw [h0]
      have hhol_c := A.isPseudoholomorphicAt_symm_comp i
        ((hg'_sm.contDiffAt (ball_mem_nhds z₀ hb_pos)).differentiableAt (by simp))
        (hW_sub (hKW (hg'_K (mem_ball_self hb_pos)))) (hg'_CR z₀ (mem_ball_self hb_pos))
      have hev : u' =ᶠ[𝓝 z₀] (A.ψ i).symm ∘ g' :=
        eventually_of_mem (ball_mem_nhds z₀ hb_pos) hu'_on_b
      exact hhol_congr hhol_c hev
    · have hev : u' =ᶠ[𝓝 z] u :=
        eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, h0⟩) hu'_eq
      exact hhol_congr (hu_hol z ⟨hz, h0⟩) hev

omit [T2Space M] in
/-- Under a complex-differentiable reparametrization `g : ℂ → ℂ` with complex derivative `a` at
`z`, the planar area density scales by `‖a‖ ^ 2`. -/
theorem complexAreaDensity_comp_hasDerivAt (σ : SmoothTwoForm I' M)
    {w : ℂ → M} {g : ℂ → ℂ} {z a : ℂ}
    (hw : MDifferentiableAt 𝓘(ℝ, ℂ) I' w (g z)) (hg : HasDerivAt g a z) :
    complexAreaDensity σ (w ∘ g) z = ‖a‖ ^ 2 * complexAreaDensity σ w (g z) := by
  have hg_f : HasFDerivAt g
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) z :=
    hg.hasFDerivAt.restrictScalars ℝ
  have hcomp := mfderiv_comp z hw hg_f.differentiableAt.mdifferentiableAt
  let Lw : ℂ →L[ℝ] TangentSpace I' (w (g z)) := mfderiv 𝓘(ℝ, ℂ) I' w (g z)
  let Lwg : ℂ →L[ℝ] TangentSpace I' (w (g z)) := mfderiv 𝓘(ℝ, ℂ) I' (w ∘ g) z
  have hmf (v : ℂ) : Lwg v = Lw (a * v) := by
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z v = a * v := by
      rw [mfderiv_eq_fderiv, hg_f.fderiv]
      change v * a = a * v
      ring
    change (mfderiv 𝓘(ℝ, ℂ) I' (w ∘ g) z) v = Lw (a * v)
    rw [hcomp]
    change Lw (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z v) = Lw (a * v)
    rw [h2]
  let e1 : TangentSpace I' (w (g z)) := Lw (1 : ℂ)
  let e2 : TangentSpace I' (w (g z)) := Lw I
  have hL_1 : Lw (a * 1) = a.re • e1 + a.im • e2 := by
    have h : a * 1 = a.re • (1 : ℂ) + a.im • I := by
      apply Complex.ext <;> simp
    rw [h, map_add, map_smul, map_smul]
  have hL_I : Lw (a * I) = (-a.im) • e1 + a.re • e2 := by
    have h : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
      apply Complex.ext <;> simp
    rw [h, map_add, map_smul, map_smul]
  rw [complexAreaDensity_def, complexAreaDensity_def, SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_apply]
  change (σ.val (w (g z))) ![Lwg 1, Lwg I] = ‖a‖ ^ 2 * (σ.val (w (g z))) ![e1, e2]
  rw [hmf 1, hmf I, hL_1, hL_I]
  set om := σ.val (w (g z))
  have hdiag1 : om ![e1, e1] = 0 := om.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hdiag2 : om ![e2, e2] = 0 := om.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hswap : om ![e2, e1] = -om ![e1, e2] := by
    have h := om.map_swap ![e1, e2] (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hvec : ![e1, e2] ∘ Equiv.swap (0 : Fin 2) 1 = ![e2, e1] := by
      ext k; fin_cases k <;> rfl
    rwa [hvec] at h
  have hbi1 : om ![a.re • e1 + a.im • e2, (-a.im) • e1 + a.re • e2] =
      a.re * om ![e1, (-a.im) • e1 + a.re • e2] + a.im * om ![e2, (-a.im) • e1 + a.re • e2] := by
    have h1 := om.map_update_add ![e1, (-a.im) • e1 + a.re • e2] 0 (a.re • e1) (a.im • e2)
    have h2 := om.map_update_smul ![e1, (-a.im) • e1 + a.re • e2] 0 a.re e1
    have h3 := om.map_update_smul ![e1, (-a.im) • e1 + a.re • e2] 0 a.im e2
    have hu0 : Function.update ![e1, (-a.im) • e1 + a.re • e2] 0 (a.re • e1 + a.im • e2) =
        ![a.re • e1 + a.im • e2, (-a.im) • e1 + a.re • e2] := by ext k; fin_cases k <;> rfl
    have hu1 : Function.update ![e1, (-a.im) • e1 + a.re • e2] 0 (a.re • e1) =
        ![a.re • e1, (-a.im) • e1 + a.re • e2] := by ext k; fin_cases k <;> rfl
    have hu2 : Function.update ![e1, (-a.im) • e1 + a.re • e2] 0 (a.im • e2) =
        ![a.im • e2, (-a.im) • e1 + a.re • e2] := by ext k; fin_cases k <;> rfl
    have hu3 : Function.update ![e1, (-a.im) • e1 + a.re • e2] 0 e1 =
        ![e1, (-a.im) • e1 + a.re • e2] := by ext k; fin_cases k <;> rfl
    have hu4 : Function.update ![e1, (-a.im) • e1 + a.re • e2] 0 e2 =
        ![e2, (-a.im) • e1 + a.re • e2] := by ext k; fin_cases k <;> rfl
    rw [hu0, hu1, hu2] at h1
    rw [hu1, hu3] at h2
    rw [hu2, hu4] at h3
    exact h1.trans (by rw [h2, h3]; rfl)
  have hbi2 (u : TangentSpace I' (w (g z))) :
      om ![u, (-a.im) • e1 + a.re • e2] = (-a.im) * om ![u, e1] + a.re * om ![u, e2] := by
    have h1 := om.map_update_add ![u, e1] 1 ((-a.im) • e1) (a.re • e2)
    have h2 := om.map_update_smul ![u, e1] 1 (-a.im) e1
    have h3 := om.map_update_smul ![u, e1] 1 a.re e2
    have hu0 : Function.update ![u, e1] 1 ((-a.im) • e1 + a.re • e2) =
        ![u, (-a.im) • e1 + a.re • e2] := by ext k; fin_cases k <;> rfl
    have hu1 : Function.update ![u, e1] 1 ((-a.im) • e1) = ![u, (-a.im) • e1] := by
      ext k; fin_cases k <;> rfl
    have hu2 : Function.update ![u, e1] 1 (a.re • e2) = ![u, a.re • e2] := by
      ext k; fin_cases k <;> rfl
    have hu3 : Function.update ![u, e1] 1 e1 = ![u, e1] := by ext k; fin_cases k <;> rfl
    have hu4 : Function.update ![u, e1] 1 e2 = ![u, e2] := by ext k; fin_cases k <;> rfl
    rw [hu0, hu1, hu2] at h1
    rw [hu1, hu3] at h2
    rw [hu2, hu4] at h3
    exact h1.trans (by rw [h2, h3]; rfl)
  change om ![a.re • e1 + a.im • e2, (-a.im) • e1 + a.re • e2] = ‖a‖ ^ 2 * om ![e1, e2]
  rw [hbi1, hbi2 e1, hbi2 e2, hdiag1, hdiag2, hswap, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Plane-to-sphere compactification.**
Every smooth finite-energy pseudoholomorphic plane `w : ℂ → M` extends to a smooth
pseudoholomorphic sphere `v : S² → M` with `v (stereoSphere z) = w z` for all `z : ℂ`. -/
theorem DarbouxAtlas.exists_sphere_compactification_of_plane [BoundarylessManifold I' M]
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) {w : ℂ → M}
    (hw_sm : ContMDiff 𝓘(ℝ, ℂ) I' ∞ w)
    (hw_hol : IsPseudoholomorphic complexAlmostComplexStructure J w)
    (hw_int : Integrable (complexAreaDensity σ w)) :
    ∃ v : S² → M, ContMDiff (𝓡 2) I' ∞ v ∧
      IsPseudoholomorphic
        isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v ∧
      ∀ z : ℂ, v (stereoSphere z) = w z := by
  let w_inv : ℂ → M := fun z ↦ w z⁻¹
  have hinv_ne_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ w_inv {0}ᶜ := by
    have hcd : ContDiffOn ℝ ∞ (fun z : ℂ ↦ z⁻¹) {0}ᶜ :=
      (contDiffOn_inv (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ
    exact hw_sm.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.mpr hcd)
  have hinv_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ w_inv (ball (0 : ℂ) 1 \ {0}) :=
    hinv_ne_sm.mono fun _ hz ↦ hz.2
  have hinv_hol : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      IsPseudoholomorphicAt complexAlmostComplexStructure J w_inv z := by
    intro z hz
    have hdz : HasDerivAt (fun y : ℂ ↦ y⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz.2
    have hfz := hdz.hasFDerivAt.restrictScalars ℝ
    have hg_hol : IsPseudoholomorphicAt complexAlmostComplexStructure
        complexAlmostComplexStructure (fun y : ℂ ↦ y⁻¹) z := by
      refine isPseudoholomorphicAt_of_hasMFDerivAt hfz.hasMFDerivAt fun v ↦ ?_
      let vc : ℂ := v
      have h1 : complexAlmostComplexStructure z vc = I * vc :=
        complexAlmostComplexStructure_apply z vc
      change ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)
          (complexAlmostComplexStructure z vc) =
        complexAlmostComplexStructure z⁻¹
          (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹) vc)
      rw [h1, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
        complexAlmostComplexStructure_apply, smul_eq_mul, smul_eq_mul]
      ring
    exact (hw_hol.isPseudoholomorphicAt z⁻¹).comp hg_hol
  have hdens_inv : ∀ z : ℂ, z ≠ 0 →
      complexAreaDensity σ w_inv z = ‖z‖⁻¹ ^ 4 * complexAreaDensity σ w z⁻¹ := by
    intro z hz
    have h1 := complexAreaDensity_comp_hasDerivAt σ ((hw_sm.mdifferentiable (by simp)) z⁻¹)
      (hasDerivAt_inv hz)
    have hn : ‖-(z ^ 2)⁻¹‖ ^ 2 = ‖z‖⁻¹ ^ 4 := by
      rw [norm_neg, norm_inv, norm_pow]; ring
    exact h1.trans (by rw [hn])
  -- Integrability of `complexAreaDensity σ w_inv` on `ball 0 1 \ {0}` via polar inversion.
  have hnn_w : ∀ z : ℂ, 0 ≤ complexAreaDensity σ w z := fun z ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hw_hol.isPseudoholomorphicAt z)
  have hnn_inv : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, 0 ≤ complexAreaDensity σ w_inv z := fun z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hinv_hol z hz)
  have hcont_w : Continuous (complexAreaDensity σ w) :=
    continuousOn_univ.mp (continuousOn_complexAreaDensity isOpen_univ hw_sm.contMDiffOn)
  have hcont_ne : ContinuousOn (complexAreaDensity σ w_inv) {0}ᶜ :=
    continuousOn_complexAreaDensity isOpen_compl_singleton hinv_ne_sm
  have hcont_inv : ContinuousOn (complexAreaDensity σ w_inv) (ball (0 : ℂ) 1 \ {0}) :=
    hcont_ne.mono fun _ hz ↦ hz.2
  have hann_eq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ z in {z : ℂ | ε ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1}, complexAreaDensity σ w_inv z =
        ∫ z in {z : ℂ | 1 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ ε⁻¹}, complexAreaDensity σ w z := by
    intro ε hε hε1
    have hcont_ann : ContinuousOn (complexAreaDensity σ w_inv)
        {z : ℂ | ε ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} :=
      hcont_ne.mono fun z hz ↦ norm_pos_iff.mp (by simpa using hε.trans_le hz.1)
    have hcomp_ann : IsCompact {z : ℂ | ε ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} :=
      (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        (fun z hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2)
    rw [integral_annulus_eq_integral_circleMap hε.le hε1.le
        (hcont_ann.integrableOn_compact hcomp_ann),
      integral_annulus_eq_integral_circleMap zero_le_one ((one_le_inv₀ hε).mpr hε1.le)
        hw_int.integrableOn]
    let g : ℝ → ℝ := fun s ↦ s * ∫ θ in -π..π, complexAreaDensity σ w (circleMap 0 s θ)
    have hg_cont : ContinuousOn g (Icc 1 ε⁻¹) :=
      continuousOn_id.mul (continuousOn_circleIntegral zero_le_one hcont_w.continuousOn)
    have hinner (r : ℝ) (hr : r ∈ Icc ε 1) :
        r * ∫ θ in -π..π, complexAreaDensity σ w_inv (circleMap 0 r θ) =
          -(g r⁻¹ * (-(r ^ 2)⁻¹)) := by
      have hr_pos : 0 < r := hε.trans_le hr.1
      have hcm_inv (θ : ℝ) : (circleMap 0 r θ)⁻¹ = circleMap 0 r⁻¹ (-θ) := by
        simp only [circleMap, zero_add, mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]
        congr 2; push_cast; ring
      have hcm_eq (θ : ℝ) :
          complexAreaDensity σ w_inv (circleMap 0 r θ) =
            r⁻¹ ^ 4 * complexAreaDensity σ w (circleMap 0 r⁻¹ (-θ)) := by
        have hnz : circleMap 0 r θ ≠ 0 := by
          rw [← norm_pos_iff, norm_circleMap_zero, abs_of_pos hr_pos]; exact hr_pos
        rw [hdens_inv _ hnz, norm_circleMap_zero, abs_of_pos hr_pos, hcm_inv]
      simp_rw [hcm_eq, intervalIntegral.integral_const_mul]
      have hneg : ∫ θ in -π..π, complexAreaDensity σ w (circleMap 0 r⁻¹ (-θ)) =
          ∫ θ in -π..π, complexAreaDensity σ w (circleMap 0 r⁻¹ θ) := by
        simpa using intervalIntegral.integral_comp_neg
          (f := fun θ ↦ complexAreaDensity σ w (circleMap 0 r⁻¹ θ)) (a := -π) (b := π)
      rw [hneg]
      dsimp [g]
      field_simp [hr_pos.ne']
    have hcongr : ∫ r in ε..1, r * ∫ θ in -π..π, complexAreaDensity σ w_inv (circleMap 0 r θ) =
        -(∫ r in ε..1, g r⁻¹ * (-(r ^ 2)⁻¹)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun r hr ↦ hinner r (by rwa [uIcc_of_le hε1.le] at hr)
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := 1)
      (f := fun r : ℝ ↦ r⁻¹) (f' := fun r : ℝ ↦ -(r ^ 2)⁻¹) (g := g)
      (fun r hr ↦ hasDerivAt_inv (by rw [uIcc_of_le hε1.le] at hr; linarith [hr.1]))
      (fun r hr ↦ (((continuousAt_id.pow 2).inv₀ (show r ^ 2 ≠ 0 from by
        rw [uIcc_of_le hε1.le] at hr
        exact pow_ne_zero 2 (by linarith [hr.1]))).neg).continuousWithinAt)
      (hg_cont.mono fun y hy ↦ by
        obtain ⟨r, hr, rfl⟩ := hy
        rw [uIcc_of_le hε1.le] at hr
        exact ⟨(one_le_inv₀ (hε.trans_le hr.1)).mpr hr.2,
          inv_anti₀ hε hr.1⟩)
    rw [inv_one] at hsub
    simp_rw [smul_eq_mul]
    rw [hcongr]
    change -(∫ x in ε..1, (g ∘ fun r ↦ r⁻¹) x * -(x ^ 2)⁻¹) = ∫ x in 1..ε⁻¹, g x
    rw [hsub, ← intervalIntegral.integral_symm]
  have hinv_int : IntegrableOn (complexAreaDensity σ w_inv) (ball (0 : ℂ) 1 \ {0}) := by
    have hmeas : AEStronglyMeasurable (complexAreaDensity σ w_inv)
        (volume.restrict (ball (0 : ℂ) 1 \ {0})) :=
      hcont_inv.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem
      (measurableSet_ball.diff (measurableSet_singleton _)) hnn_inv)]
    let S : ℕ → Set ℂ := fun n ↦ {z : ℂ | (((n : ℝ) + 2)⁻¹) ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1}
    have hS_meas (n : ℕ) : MeasurableSet (S n) :=
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
    have hS_mono : Monotone S := fun m n hmn z hz ↦
      ⟨(inv_anti₀ (by positivity) (by gcongr)).trans hz.1, hz.2⟩
    have hsub_union : ball (0 : ℂ) 1 \ {0} ⊆ ⋃ n : ℕ, S n := by
      intro z hz
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
      have hlt : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz.1
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖⁻¹
      refine mem_iUnion.mpr ⟨n, ?_, by simpa using hlt.le⟩
      have h1 : ‖z‖⁻¹ ≤ (n : ℝ) + 2 := by linarith
      simpa using (inv_le_iff_one_le_mul₀ (by positivity)).mpr
        ((inv_le_iff_one_le_mul₀ hpos).mp h1 |>.trans_eq (mul_comm _ _))
    have hle_lint : ∫⁻ z in ball (0 : ℂ) 1 \ {0}, ENNReal.ofReal (complexAreaDensity σ w_inv z) ≤
        ENNReal.ofReal (∫ z : ℂ, complexAreaDensity σ w z) := by
      calc ∫⁻ z in ball (0 : ℂ) 1 \ {0}, ENNReal.ofReal (complexAreaDensity σ w_inv z)
          ≤ ∫⁻ z in ⋃ n : ℕ, S n, ENNReal.ofReal (complexAreaDensity σ w_inv z) :=
            lintegral_mono_set hsub_union
        _ = ⨆ n : ℕ, ∫⁻ z in S n, ENNReal.ofReal (complexAreaDensity σ w_inv z) :=
            setLIntegral_iUnion_of_directed _ hS_mono.directed_le
        _ ≤ ENNReal.ofReal (∫ z : ℂ, complexAreaDensity σ w z) := by
            refine iSup_le fun n ↦ ?_
            have hε : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
            have hε1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            have hcomp : IsCompact (S n) := (isCompact_closedBall 0 1).of_isClosed_subset
              ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
                (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
              (fun z hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2)
            have hcont_Sn : ContinuousOn (complexAreaDensity σ w_inv) (S n) :=
              hcont_ne.mono fun z hz ↦ norm_pos_iff.mp (by simpa using hε.trans_le hz.1)
            have hint_Sn : IntegrableOn (complexAreaDensity σ w_inv) (S n) :=
              hcont_Sn.integrableOn_compact hcomp
            have hnn_Sn : ∀ z ∈ S n, 0 ≤ complexAreaDensity σ w_inv z := fun z hz ↦ by
              have hnz : z ≠ 0 := norm_pos_iff.mp (by simpa using hε.trans_le hz.1)
              rw [hdens_inv z hnz]
              exact mul_nonneg (by positivity) (hnn_w z⁻¹)
            rw [← ofReal_integral_eq_lintegral_ofReal hint_Sn
              (ae_restrict_of_forall_mem (hS_meas n) hnn_Sn)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hann_eq _ hε hε1]
            exact setIntegral_le_integral hw_int (ae_of_all _ hnn_w)
    exact hle_lint.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨w_inv', hinv'_eq, hinv'_sm, -⟩ :=
    A.exists_contMDiffOn_extend_puncture htame zero_lt_one hinv_sm hinv_hol hinv_int
  obtain ⟨v, hv_sm, hv_hol, hv_st, -⟩ :=
    exists_sphere_extension_of_inv_contMDiffOn zero_lt_one hw_sm hw_hol hinv'_sm
      (fun z hz hnz ↦ hinv'_eq ⟨hz, hnz⟩)
  exact ⟨v, hv_sm, hv_hol, hv_st⟩

end ManifoldNeck

end TauCeti
