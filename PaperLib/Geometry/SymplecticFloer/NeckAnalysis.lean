/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticFloer.DarbouxAtlas
public import PaperLib.Geometry.SymplecticFloer.SphereGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Isoperimetric
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Sphere energy quantization and Euclidean annular neck decay

This module proves:
1. **Sphere energy quantization** (`DarbouxAtlas.le_integralTopForm_sphere_of_nonconstant`):
   every nonconstant smooth pseudoholomorphic sphere `v : S² → M` has symplectic area at least
   a positive constant `ħ > 0` depending only on the `DarbouxAtlas`.
2. **Euclidean annular neck decay and oscillation** (`annular_neck_energy_decay`,
   `annular_neck_oscillation_le`): for a uniformly tamed Euclidean `J`-holomorphic annulus,
   shrinking the annulus logarithmically decays the energy exponentially at rate
   `β = 2 c / (1 + M)²`, yielding a scale-invariant oscillation bound `C_osc * √E` on the middle
   sub-annulus.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.1, 4.4, and 4.7.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff EuclideanSpace Manifold Real RealInnerProductSpace

namespace TauCeti

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Sphere energy quantization -/

section SphereQuantization

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}

/-- **Sphere energy quantization.** Every nonconstant smooth pseudoholomorphic sphere
`v : S² → M` has symplectic area at least a strictly positive constant `ħ` depending only on the
`DarbouxAtlas` of `(M, σ, J)`. -/
theorem DarbouxAtlas.le_integralTopForm_sphere_of_nonconstant
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) :
    ∃ ħ > 0, ∀ (v : S² → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
      IsPseudoholomorphic
        isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure J v →
      (¬ ∀ x y, v x = v y) →
      ħ ≤ integralTopForm
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
        (SmoothForm.mpullback v hv σ).val := by
  obtain ⟨δ_M, hδ_M, C_M, hC_M, -, hmean⟩ := A.exists_manifold_mean_value htame
  refine ⟨δ_M, hδ_M, fun v hv hv_hol hv_nc ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set E := integralTopForm
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
    (SmoothForm.mpullback v hv σ).val
  let u : ℂ → M := v ∘ stereoSphere
  have hu_sm : ContMDiff 𝓘(ℝ, ℂ) I' ∞ u := hv.comp contMDiff_stereoSphere
  have hu_hol : IsPseudoholomorphic complexAlmostComplexStructure J u :=
    hv_hol.comp isPseudoholomorphic_stereoSphere
  obtain ⟨hint_u, harea_eq⟩ := integralTopForm_sphere_eq_integral_complexAreaDensity σ hv
  have hnn : ∀ z : ℂ, 0 ≤ complexAreaDensity σ u z := fun z ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol.isPseudoholomorphicAt z)
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    rw [harea_eq]
    exact integral_nonneg hnn
  have hzero_e : ∀ z₀ : ℂ, complexAreaDensity σ u z₀ = 0 := by
    intro z₀
    by_contra hne
    have hpos : 0 < complexAreaDensity σ u z₀ := lt_of_le_of_ne (hnn z₀) (Ne.symm hne)
    let R : ℝ := √(C_M * E / complexAreaDensity σ u z₀) + 1
    have hR : 0 < R := by positivity
    have hball_le : ∫ z in ball z₀ R, complexAreaDensity σ u z ≤ E := by
      dsimp only [E]
      rw [harea_eq]
      exact setIntegral_le_integral hint_u (ae_of_all _ hnn)
    have hmv := (hmean hR hu_sm.contMDiffOn (fun z _ ↦ hu_hol.isPseudoholomorphicAt z)
      hint_u.integrableOn (hball_le.trans_lt hlt)).2
    have hRsq : C_M * E / complexAreaDensity σ u z₀ < R ^ 2 := by
      have hs : 0 ≤ √(C_M * E / complexAreaDensity σ u z₀) := Real.sqrt_nonneg _
      have hsq : √(C_M * E / complexAreaDensity σ u z₀) ^ 2 =
          C_M * E / complexAreaDensity σ u z₀ :=
        Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (√(C_M * E / complexAreaDensity σ u z₀))]
    have hmul : C_M * E < R ^ 2 * complexAreaDensity σ u z₀ :=
      (div_lt_iff₀ hpos).mp hRsq
    have hup : C_M * ∫ z in ball z₀ R, complexAreaDensity σ u z ≤ C_M * E :=
      mul_le_mul_of_nonneg_left hball_le hC_M.le
    linarith
  have hmf_zero : ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) I' u z = 0 := fun z ↦
    (complexAreaDensity_eq_zero_iff_mfderiv_eq_zero htame
      (hu_hol.isPseudoholomorphicAt z)).mp (hzero_e z)
  have hu_const : ∀ z : ℂ, u z = u 0 := fun z ↦
    (hu_sm.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf_zero z 0
  have hv_ne_sp : ∀ x : S², x ≠ southPole → v x = v northPole := by
    intro x hx
    have h1 : x = stereoSphere (stereoSphereInv x) := (stereoSphere_stereoSphereInv hx).symm
    rw [h1, ← stereoSphere_zero]
    exact hu_const (stereoSphereInv x)
  have hv_sp : v southPole = v northPole := by
    let seq : ℕ → S² := fun n ↦ stereoSouth (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
    have hseq_tend : Tendsto seq atTop (𝓝 southPole) := by
      have h0 : Tendsto (fun n : ℕ ↦ (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝 (0 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ ↦ stereoSouth (((1 / ((n : ℝ) + 1) : ℝ) : ℂ))) atTop
          (𝓝 (stereoSouth 0)) := contMDiff_stereoSouth.continuous.continuousAt.tendsto.comp h0
      simpa [seq, stereoSouth_zero] using h1
    have hseq_ne : ∀ n, seq n ≠ southPole := by
      intro n
      have hnz : (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      dsimp [seq]
      rw [stereoSouth_eq_stereoSphere_inv hnz]
      exact stereoSphere_ne_southPole _
    have hv_t1 : Tendsto (fun n ↦ v (seq n)) atTop (𝓝 (v southPole)) :=
      hv.continuous.continuousAt.tendsto.comp hseq_tend
    have hv_t2 : Tendsto (fun n ↦ v (seq n)) atTop (𝓝 (v northPole)) := by
      have heq : (fun n ↦ v (seq n)) = fun _ ↦ v northPole :=
        funext fun n ↦ hv_ne_sp (seq n) (hseq_ne n)
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hv_t1 hv_t2
  apply hv_nc
  intro x y
  have hx : v x = v northPole := by
    by_cases h : x = southPole
    · rw [h, hv_sp]
    · exact hv_ne_sp x h
  have hy : v y = v northPole := by
    by_cases h : y = southPole
    · rw [h, hv_sp]
    · exact hv_ne_sp y h
  rw [hx, hy]

end SphereQuantization

/-! ### Euclidean annular neck energy decay and oscillation -/

section EuclideanNeck

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem angular_energy_le_annulus {u : ℂ → V} {J : V → V →L[ℝ] V} {z₀ : ℂ} {M r : ℝ}
    (hr : 0 < r)
    (hu : ∀ θ, ContDiffAt ℝ 1 u (circleMap z₀ r θ))
    (hCR : ∀ θ, fderiv ℝ u (circleMap z₀ r θ) I =
      J (u (circleMap z₀ r θ)) (fderiv ℝ u (circleMap z₀ r θ) 1))
    (hJ : ∀ θ, ‖J (u (circleMap z₀ r θ))‖ ≤ M) :
    (∫ θ in -π..π, ‖deriv (fun θ ↦ u (circleMap z₀ r θ)) θ‖ ^ 2) ≤
      (1 + M) ^ 2 * r ^ 2 *
        ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ ^ 2 := by
  have hdu : Continuous (fun θ ↦ fderiv ℝ u (circleMap z₀ r θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      ((hu θ).continuousAt_fderiv (by norm_num)).comp
        (continuous_circleMap z₀ r).continuousAt
  have hd (θ : ℝ) := ((hu θ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_circleMap z₀ r θ)
  have heq (θ : ℝ) : deriv (fun θ ↦ u (circleMap z₀ r θ)) θ =
      fderiv ℝ u (circleMap z₀ r θ) (circleMap 0 r θ * I) := (hd θ).deriv
  have hcont : Continuous (fun θ ↦ ‖deriv (fun θ ↦ u (circleMap z₀ r θ)) θ‖ ^ 2) := by
    simp_rw [heq]
    exact (hdu.clm_apply ((continuous_circleMap 0 r).mul continuous_const)).norm.pow 2
  have hbcont : Continuous (fun θ ↦ ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ ^ 2) :=
    (hdu.clm_apply continuous_const).norm.pow 2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hcont.intervalIntegrable _ _) ((hbcont.const_mul _).intervalIntegrable _ _)
  intro θ _
  have hs : ‖deriv (fun θ ↦ u (circleMap z₀ r θ)) θ‖ ≤
      (1 + M) * r * ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ := by
    rw [heq]
    calc _ ≤ ‖fderiv ℝ u (circleMap z₀ r θ)‖ * ‖circleMap 0 r θ * I‖ :=
          (fderiv ℝ u (circleMap z₀ r θ)).le_opNorm _
      _ ≤ ((1 + M) * ‖fderiv ℝ u (circleMap z₀ r θ) 1‖) * r := by
          rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr]
          gcongr
          exact (fderiv ℝ u (circleMap z₀ r θ)).norm_le_of_apply_I_eq (hCR θ) (hJ θ) le_rfl
      _ = _ := by ring
  calc _ ≤ ((1 + M) * r * ‖fderiv ℝ u (circleMap z₀ r θ) 1‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- Continuity of the circle integral of a continuous density on a closed annulus. -/
theorem continuousOn_circleIntegral {f : ℂ → ℝ} {z₀ : ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : ContinuousOn f {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) :
    ContinuousOn (fun r ↦ ∫ θ in -π..π, f (circleMap z₀ r θ)) (Icc a b) := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hP : Continuous (fun p : ℝ × ℝ ↦ circleMap z₀ p.1 p.2) := by
    simp only [circleMap]; fun_prop
  have hmem (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc (-π) π) :
      circleMap z₀ p.1 p.2 ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
    simpa only [mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero,
      abs_of_nonneg (ha.trans hp.1.1)] using (mem_Icc.mp hp.1)
  have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ f (circleMap z₀ p.1 p.2))
      (Icc a b ×ˢ Icc (-π) π) := hf.comp hP.continuousOn hmem
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcomp
  have hfun : (fun r ↦ ∫ θ in -π..π, f (circleMap z₀ r θ)) =
      fun r ↦ ∫ θ in Ioc (-π) π, f (circleMap z₀ r θ) := by
    funext r
    exact intervalIntegral.integral_of_le hpi
  rw [hfun]
  refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrableOn_const (by simp)) ?_
  · intro r hr
    have hc : ContinuousOn (fun θ ↦ f (circleMap z₀ r θ)) (Icc (-π) π) :=
      hcomp.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ ↦ ⟨hr, hθ⟩)
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro r hr
    refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    exact hC (r, θ) ⟨hr, Ioc_subset_Icc_self hθ⟩
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    exact hcomp.comp (continuousOn_id.prodMk continuousOn_const)
      (fun r hr ↦ ⟨hr, Ioc_subset_Icc_self hθ⟩)

/-- **Exponential energy decay on a Euclidean `J`-holomorphic annulus.**
Shrinking the closed annulus `{a ≤ |z - z₀| ≤ b}` symmetrically in logarithmic coordinates by `t`
decays the `‖∂_s u‖²`-energy by at least `exp (-β * t)` with `β = 2 * c / (1 + M) ^ 2`. -/
theorem annular_neck_energy_decay {om : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    {u : ℂ → V} {J : V → V →L[ℝ] V} {z₀ : ℂ} {a b c M t : ℝ}
    (hg : ∀ v w, om v (J₀ w) = ⟪v, w⟫) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hM : 0 ≤ M)
    (ht : t ∈ Icc (0 : ℝ) (Real.log (b / a) / 2))
    (hu : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 u z)
    (hCR : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (htame : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ om v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖J (u z)‖ ≤ M) :
    (∫ z in {z : ℂ | a * Real.exp t ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b * Real.exp (-t)},
        ‖fderiv ℝ u z 1‖ ^ 2) ≤
      Real.exp (-(2 * c / (1 + M) ^ 2) * t) *
        ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 := by
  let A := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  let T : ℝ := Real.log (b / a) / 2
  have hT_pos : 0 < T := by
    have h1 : 1 < b / a := (one_lt_div ha).mpr hab
    exact div_pos (Real.log_pos h1) two_pos
  have hf_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) A := fun z hz ↦
    ((((hu z hz).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).norm.pow
      2).continuousWithinAt
  let q : ℝ → ℝ := fun r ↦ r * ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ ^ 2
  have hq_cont : ContinuousOn q (Icc a b) :=
    continuousOn_id.mul (continuousOn_circleIntegral ha.le hf_cont)
  let F : ℝ → ℝ := fun s ↦ ∫ r in (a * Real.exp s)..(b * Real.exp (-s)), q r
  have hbounds (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      a ≤ a * Real.exp s ∧ a * Real.exp s ≤ b * Real.exp (-s) ∧ b * Real.exp (-s) ≤ b := by
    have h1 : a ≤ a * Real.exp s := le_mul_of_one_le_right ha.le (Real.one_le_exp hs.1)
    have h3 : b * Real.exp (-s) ≤ b :=
      mul_le_of_le_one_right (ha.trans hab).le (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    have h2 : a * Real.exp s ≤ b * Real.exp (-s) := by
      have hexp : Real.exp (2 * s) ≤ b / a := by
        calc Real.exp (2 * s) ≤ Real.exp (Real.log (b / a)) :=
              Real.exp_le_exp.mpr (by dsimp [T] at hs; linarith [hs.2])
          _ = b / a := Real.exp_log (div_pos (ha.trans hab) ha)
      have hmul : a * Real.exp (2 * s) ≤ b := by
        linarith [(le_div_iff₀ ha).mp hexp]
      have hrewrite : a * Real.exp (2 * s) = a * Real.exp s * Real.exp s := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hrewrite] at hmul
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos s)]
      exact hmul
    exact ⟨h1, h2, h3⟩
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hA_comp : IsCompact A := (isCompact_closedBall z₀ b).of_isClosed_subset hA_closed
    (fun z hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2)
  have hf_int : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) A :=
    hf_cont.integrableOn_compact hA_comp
  have hF_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      F s = ∫ z in {z : ℂ | a * Real.exp s ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b * Real.exp (-s)},
        ‖fderiv ℝ u z 1‖ ^ 2 := by
    obtain ⟨h1, h2, h3⟩ := hbounds s hs
    have hsub : {z : ℂ | a * Real.exp s ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b * Real.exp (-s)} ⊆ A :=
      fun z hz ↦ ⟨h1.trans hz.1, hz.2.trans h3⟩
    exact (integral_annulus_eq_integral_circleMap (ha.le.trans h1) h2
      (hf_int.mono_set hsub)).symm
  let β : ℝ := 2 * c / (1 + M) ^ 2
  have hM1 : 0 < 1 + M := by linarith
  have hβ_pos : 0 < β := by positivity
  let G : ℝ → ℝ := fun s ↦ Real.exp (β * s) * F s
  have hF_split (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      F s = (∫ r in a..(b * Real.exp (-s)), q r) - ∫ r in a..(a * Real.exp s), q r := by
    obtain ⟨h1, h2, h3⟩ := hbounds s hs
    have hi1 : IntervalIntegrable q volume a (a * Real.exp s) :=
      (hq_cont.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ⟨h1, h2.trans h3⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable q volume (a * Real.exp s) (b * Real.exp (-s)) :=
      (hq_cont.mono (uIcc_subset_Icc ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩)).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) T) := by
    have hq_int : IntegrableOn q (uIcc a b) volume := by
      rw [uIcc_of_le hab.le]
      exact hq_cont.integrableOn_Icc
    have hPhi : ContinuousOn (fun x : ℝ ↦ ∫ r in a..x, q r) (Icc a b) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval hq_int
      rwa [uIcc_of_le hab.le] at hprim
    have h1 : ContinuousOn (fun s ↦ ∫ r in a..(b * Real.exp (-s)), q r) (Icc 0 T) :=
      hPhi.comp (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)
        fun s hs ↦ ⟨(hbounds s hs).1.trans (hbounds s hs).2.1, (hbounds s hs).2.2⟩
    have h2 : ContinuousOn (fun s ↦ ∫ r in a..(a * Real.exp s), q r) (Icc 0 T) :=
      hPhi.comp (continuousOn_const.mul Real.continuous_exp.continuousOn)
        fun s hs ↦ ⟨(hbounds s hs).1, (hbounds s hs).2.1.trans (hbounds s hs).2.2⟩
    exact (h1.sub h2).congr hF_split
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hF_cont
  have hF_deriv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      HasDerivAt F (-(b * Real.exp (-s)) * q (b * Real.exp (-s)) -
        (a * Real.exp s) * q (a * Real.exp s)) s := by
    have hs_cc : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
    obtain ⟨h1, h2, h3⟩ := hbounds s hs_cc
    have hr1_gt : a < a * Real.exp s := lt_mul_of_one_lt_right ha (Real.one_lt_exp_iff.mpr hs.1)
    have hr2_lt : b * Real.exp (-s) < b :=
      mul_lt_of_lt_one_right (ha.trans hab) (Real.exp_lt_one_iff.mpr (by linarith [hs.1]))
    have hr1_lt : a * Real.exp s < b := h2.trans_lt hr2_lt
    have hr2_gt : a < b * Real.exp (-s) := hr1_gt.trans_le h2
    have hq_r2 : ContinuousAt q (b * Real.exp (-s)) :=
      hq_cont.continuousAt (Icc_mem_nhds hr2_gt hr2_lt)
    have hq_r1 : ContinuousAt q (a * Real.exp s) :=
      hq_cont.continuousAt (Icc_mem_nhds hr1_gt hr1_lt)
    have hq_sm : ∀ x ∈ Ioo a b, StronglyMeasurableAtFilter q (𝓝 x) volume :=
      (hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo
    have hi_r2 : IntervalIntegrable q volume a (b * Real.exp (-s)) :=
      (hq_cont.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ⟨hr2_gt.le, hr2_lt.le⟩)).intervalIntegrable
    have hi_r1 : IntervalIntegrable q volume a (a * Real.exp s) :=
      (hq_cont.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ⟨hr1_gt.le, hr1_lt.le⟩)).intervalIntegrable
    have hd_r2 : HasDerivAt (fun x ↦ b * Real.exp (-x)) (-(b * Real.exp (-s))) s := by
      have h := ((hasDerivAt_neg s).exp).const_mul b
      convert h using 1; ring
    have hd_r1 : HasDerivAt (fun x ↦ a * Real.exp x) (a * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul a
    have hP2 := (intervalIntegral.integral_hasDerivAt_right hi_r2
      (hq_sm _ ⟨hr2_gt, hr2_lt⟩) hq_r2).comp s hd_r2
    have hP1 := (intervalIntegral.integral_hasDerivAt_right hi_r1
      (hq_sm _ ⟨hr1_gt, hr1_lt⟩) hq_r1).comp s hd_r1
    have hsub := hP2.sub hP1
    have hev : F =ᶠ[𝓝 s] fun x ↦ (∫ r in a..(b * Real.exp (-x)), q r) -
        ∫ r in a..(a * Real.exp x), q r :=
      eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hF_split
    refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hG_deriv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      HasDerivAt G (Real.exp (β * s) * (β * F s +
        (-(b * Real.exp (-s)) * q (b * Real.exp (-s)) -
          (a * Real.exp s) * q (a * Real.exp s)))) s := by
    have he : HasDerivAt (fun x ↦ Real.exp (β * x)) (Real.exp (β * s) * β) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul β).exp
    convert he.mul (hF_deriv s hs) using 1
    ring
  have hG_anti : AntitoneOn G (Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hG_cont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hG_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hG_deriv s hs).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hs_cc := Ioo_subset_Icc_self hs
      obtain ⟨h1, h2, h3⟩ := hbounds s hs_cc
      set r₁ := a * Real.exp s
      set r₂ := b * Real.exp (-s)
      have hr₁_pos : 0 < r₁ := mul_pos ha (Real.exp_pos s)
      have hr₂_pos : 0 < r₂ := mul_pos (ha.trans hab) (Real.exp_pos (-s))
      have hsub : {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂} ⊆ A :=
        fun z hz ↦ ⟨h1.trans hz.1, hz.2.trans h3⟩
      have hiso := om.integral_norm_fderiv_one_sq_annulus_le z₀ hg hr₁_pos.le h2 hc
        (fun z hz ↦ hu z (hsub hz)) (fun z hz ↦ hCR z (hsub hz)) (fun z hz ↦ htame z (hsub hz))
      rw [← hF_eq s hs_cc] at hiso
      have hmem1 (θ : ℝ) : circleMap z₀ r₁ θ ∈ A := by
        refine ⟨?_, ?_⟩
        · simpa [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr₁_pos] using h1
        · simpa [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr₁_pos] using h2.trans h3
      have hmem2 (θ : ℝ) : circleMap z₀ r₂ θ ∈ A := by
        refine ⟨?_, ?_⟩
        · simpa [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr₂_pos] using h1.trans h2
        · simpa [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr₂_pos] using h3
      have hang1 := angular_energy_le_annulus hr₁_pos
        (fun θ ↦ (hu _ (hmem1 θ)).of_le (by norm_num))
        (fun θ ↦ hCR _ (hmem1 θ)) (fun θ ↦ hJ _ (hmem1 θ))
      have hang2 := angular_energy_le_annulus hr₂_pos
        (fun θ ↦ (hu _ (hmem2 θ)).of_le (by norm_num))
        (fun θ ↦ hCR _ (hmem2 θ)) (fun θ ↦ hJ _ (hmem2 θ))
      have hq1 : (1 + M) ^ 2 * r₁ ^ 2 *
          ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ r₁ θ) 1‖ ^ 2 =
          (1 + M) ^ 2 * (r₁ * q r₁) := by dsimp [q]; ring
      have hq2 : (1 + M) ^ 2 * r₂ ^ 2 *
          ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ r₂ θ) 1‖ ^ 2 =
          (1 + M) ^ 2 * (r₂ * q r₂) := by dsimp [q]; ring
      rw [hq1] at hang1
      rw [hq2] at hang2
      have hcomb : 2 * c * F s ≤ (1 + M) ^ 2 * (r₂ * q r₂ + r₁ * q r₁) := by
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * c)).mp hiso
        linarith
      have hβF : β * F s ≤ r₂ * q r₂ + r₁ * q r₁ := by
        dsimp [β]
        rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hM1)]
        linarith
      linarith
  have hle : G t ≤ G 0 := hG_anti ⟨le_rfl, hT_pos.le⟩ ht ht.1
  have hF0 : F 0 = ∫ z in A, ‖fderiv ℝ u z 1‖ ^ 2 := by
    simpa [A] using hF_eq 0 ⟨le_rfl, hT_pos.le⟩
  rw [← hF_eq t ht]
  have hmul : Real.exp (β * t) * F t ≤ F 0 := by simpa [G] using hle
  rw [← hF0, neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos (β * t))]
  linarith

/-- **Scale-invariant Euclidean annular oscillation bound.**
For a `C³` Euclidean `J`-holomorphic annulus `{a ≤ |z - z₀| ≤ b}` with `4 a ≤ b` and total energy
`E_A < δ_euc`, the oscillation on the middle sub-annulus `{2 a ≤ |z - z₀| ≤ b / 2}` is bounded by
`C_osc * √E_A`, where `C_osc` depends only on `c` and `M` (independent of `a` and `b`). -/
theorem annular_neck_oscillation_le {om : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    {u : ℂ → V} {J : V → V →L[ℝ] V} {z₀ : ℂ} {a b c M δ_euc : ℝ}
    (hg : ∀ v w, om v (J₀ w) = ⟪v, w⟫) (ha : 0 < a) (hab : 4 * a ≤ b)
    (hc : 0 < c) (hM : 0 ≤ M)
    (hu : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 3 u z)
    (hCR : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (htame : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ om v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖J (u z)‖ ≤ M)
    (hmean : ∀ ⦃z : ℂ⦄ ⦃ρ : ℝ⦄, 0 < ρ → closedBall z ρ ⊆ {w | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b} →
      ∫ w in ball z ρ, ‖fderiv ℝ u w 1‖ ^ 2 < δ_euc →
      Real.pi * ρ ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2 ≤ 8 * ∫ w in ball z ρ, ‖fderiv ℝ u w 1‖ ^ 2)
    (hE_lt : ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 < δ_euc) :
    ∀ z₁ z₂, 2 * a ≤ ‖z₁ - z₀‖ → ‖z₁ - z₀‖ ≤ b / 2 →
      2 * a ≤ ‖z₂ - z₀‖ → ‖z₂ - z₀‖ ≤ b / 2 →
      ‖u z₁ - u z₂‖ ≤
        (4 / (2 * c / (1 + M) ^ 2) + 4 * Real.pi) * (1 + M) * √(32 / Real.pi) *
          √(∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2) := by
  let A := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  set E_A := ∫ z in A, ‖fderiv ℝ u z 1‖ ^ 2
  let β : ℝ := 2 * c / (1 + M) ^ 2
  have hM1 : 0 < 1 + M := by linarith
  have hβ_pos : 0 < β := by positivity
  have hab_lt : a < b := by linarith
  have hb_pos : 0 < b := by linarith
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hA_comp : IsCompact A := (isCompact_closedBall z₀ b).of_isClosed_subset hA_closed
    (fun z hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2)
  have hE_int : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) A :=
    (show ContinuousOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) A from fun z hz ↦
      ((((hu z hz).continuousAt_fderiv (by norm_num)).clm_apply
        continuousAt_const).norm.pow 2).continuousWithinAt).integrableOn_compact hA_comp
  have hE_nn : 0 ≤ E_A := setIntegral_nonneg hA_closed.measurableSet fun _ _ ↦ sq_nonneg _
  let K : ℝ := (1 + M) * √(32 / Real.pi) * √E_A
  have hK_nn : 0 ≤ K := by positivity
  -- Pointwise derivative bound on the middle sub-annulus `A(2a, b/2)`.
  have hgrad : ∀ z, 2 * a ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ b / 2 →
      ‖fderiv ℝ u z‖ ≤ K * ((2 * a) ^ (β / 2) * ‖z - z₀‖ ^ (-1 - β / 2) +
        (2 / b) ^ (β / 2) * ‖z - z₀‖ ^ (β / 2 - 1)) := by
    intro z hza hzb
    set r := ‖z - z₀‖
    have hr_pos : 0 < r := by linarith
    let t : ℝ := min (Real.log (r / (2 * a))) (Real.log (b / (2 * r)))
    have ht_nn : 0 ≤ t := le_min
      (Real.log_nonneg ((one_le_div (by positivity)).mpr hza))
      (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith)))
    have ht_hi : t ≤ Real.log (b / a) / 2 := by
      have h1 : t ≤ Real.log (r / (2 * a)) := min_le_left _ _
      have h2 : t ≤ Real.log (b / (2 * r)) := min_le_right _ _
      have hadd : Real.log (r / (2 * a)) + Real.log (b / (2 * r)) = Real.log (b / (4 * a)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp; ring
      have hlog : Real.log (b / (4 * a)) ≤ Real.log (b / a) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by linarith) ha (by linarith))
      linarith
    have hball_sub_t : ball z (r / 2) ⊆
        {w : ℂ | a * Real.exp t ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b * Real.exp (-t)} := by
      intro w hw
      have hdist : ‖w - z‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hw
      have hlo : r / 2 < ‖w - z₀‖ := by
        have htri := norm_sub_norm_le (z - z₀) (z - w)
        have heq : z - z₀ - (z - w) = w - z₀ := by ring
        rw [heq, norm_sub_rev z w] at htri
        linarith
      have hhi : ‖w - z₀‖ < 3 * r / 2 := by
        have htri := norm_add_le (w - z) (z - z₀)
        have heq : w - z + (z - z₀) = w - z₀ := by ring
        rw [heq] at htri
        linarith
      have hta : a * Real.exp t ≤ r / 2 := by
        have hexp : Real.exp t ≤ r / (2 * a) := by
          calc Real.exp t ≤ Real.exp (Real.log (r / (2 * a))) :=
                Real.exp_le_exp.mpr (min_le_left _ _)
            _ = r / (2 * a) := Real.exp_log (by positivity)
        have := mul_le_mul_of_nonneg_left hexp ha.le
        have hsimp : a * (r / (2 * a)) = r / 2 := by field_simp
        linarith
      have htb : 2 * r ≤ b * Real.exp (-t) := by
        have hexp : Real.exp t ≤ b / (2 * r) := by
          calc Real.exp t ≤ Real.exp (Real.log (b / (2 * r))) :=
                Real.exp_le_exp.mpr (min_le_right _ _)
            _ = b / (2 * r) := Real.exp_log (by positivity)
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos t)]
        have := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp hexp
        linarith
      exact ⟨hta.trans hlo.le, hhi.le.trans (by linarith)⟩
    have hcb_sub : closedBall z (r / 2) ⊆ A := by
      intro w hw
      have hdist : ‖w - z‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw
      have hlo : r / 2 ≤ ‖w - z₀‖ := by
        have htri := norm_sub_norm_le (z - z₀) (z - w)
        have heq : z - z₀ - (z - w) = w - z₀ := by ring
        rw [heq, norm_sub_rev z w] at htri
        linarith
      have hhi : ‖w - z₀‖ ≤ 3 * r / 2 := by
        have htri := norm_add_le (w - z) (z - z₀)
        have heq : w - z + (z - z₀) = w - z₀ := by ring
        rw [heq] at htri
        linarith
      exact ⟨by linarith, by linarith⟩
    have hsub_tA : {w : ℂ | a * Real.exp t ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b * Real.exp (-t)} ⊆ A := by
      intro w hw
      have h1 : a ≤ a * Real.exp t := le_mul_of_one_le_right ha.le (Real.one_le_exp ht_nn)
      have h2 : b * Real.exp (-t) ≤ b :=
        mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr (by linarith))
      exact ⟨h1.trans hw.1, hw.2.trans h2⟩
    have hdec := annular_neck_energy_decay hg ha hab_lt hc hM ⟨ht_nn, ht_hi⟩
      (fun w hw ↦ (hu w hw).of_le (by norm_num)) hCR htame hJ
    have hball_le_t : ∫ w in ball z (r / 2), ‖fderiv ℝ u w 1‖ ^ 2 ≤
        ∫ w in {w : ℂ | a * Real.exp t ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b * Real.exp (-t)},
          ‖fderiv ℝ u w 1‖ ^ 2 :=
      setIntegral_mono_set (hE_int.mono_set hsub_tA)
        (ae_of_all _ fun _ ↦ sq_nonneg _) hball_sub_t.eventuallySubset
    have hball_lt : ∫ w in ball z (r / 2), ‖fderiv ℝ u w 1‖ ^ 2 < δ_euc := by
      have hle : ∫ w in ball z (r / 2), ‖fderiv ℝ u w 1‖ ^ 2 ≤ E_A :=
        setIntegral_mono_set hE_int (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ball_subset_closedBall.trans hcb_sub).eventuallySubset
      exact hle.trans_lt hE_lt
    have hmv := hmean (half_pos hr_pos) hcb_sub hball_lt
    have hsq_le : ‖fderiv ℝ u z 1‖ ^ 2 ≤ (32 / Real.pi) * E_A * r⁻¹ ^ 2 * Real.exp (-β * t) := by
      have h1 : Real.pi * (r / 2) ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2 ≤
          8 * (Real.exp (-β * t) * E_A) :=
        hmv.trans (mul_le_mul_of_nonneg_left (hball_le_t.trans hdec) (by norm_num))
      have hden : 0 < Real.pi * (r / 2) ^ 2 := by positivity
      have h2 := (le_div_iff₀' hden).mpr h1
      have hrw : 8 * (Real.exp (-β * t) * E_A) / (Real.pi * (r / 2) ^ 2) =
          (32 / Real.pi) * E_A * r⁻¹ ^ 2 * Real.exp (-β * t) := by
        field_simp [hr_pos.ne', Real.pi_pos.ne']
        ring
      linarith
    have hnorm1 : ‖fderiv ℝ u z 1‖ ≤ √(32 / Real.pi) * √E_A * r⁻¹ * Real.exp (-(β / 2) * t) := by
      have hsq : (√(32 / Real.pi) * √E_A * r⁻¹ * Real.exp (-(β / 2) * t)) ^ 2 =
          (32 / Real.pi) * E_A * r⁻¹ ^ 2 * Real.exp (-β * t) := by
        have h1 : √(32 / Real.pi) ^ 2 = 32 / Real.pi := Real.sq_sqrt (by positivity)
        have h2 : √E_A ^ 2 = E_A := Real.sq_sqrt hE_nn
        have h3 : Real.exp (-(β / 2) * t) ^ 2 = Real.exp (-β * t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc (√(32 / Real.pi) * √E_A * r⁻¹ * Real.exp (-(β / 2) * t)) ^ 2
            = √(32 / Real.pi) ^ 2 * √E_A ^ 2 * r⁻¹ ^ 2 * Real.exp (-(β / 2) * t) ^ 2 := by ring
          _ = _ := by rw [h1, h2, h3]
      rw [← hsq] at hsq_le
      have hnn_rhs : 0 ≤ √(32 / Real.pi) * √E_A * r⁻¹ * Real.exp (-(β / 2) * t) := by positivity
      nlinarith [sq_nonneg (‖fderiv ℝ u z 1‖ - √(32 / Real.pi) * √E_A * r⁻¹ *
        Real.exp (-(β / 2) * t))]
    have hfull : ‖fderiv ℝ u z‖ ≤ (1 + M) * ‖fderiv ℝ u z 1‖ :=
      (fderiv ℝ u z).norm_le_of_apply_I_eq
        (hCR z ⟨by linarith, by linarith⟩) (hJ z ⟨by linarith, by linarith⟩) le_rfl
    have hexp_bound : Real.exp (-(β / 2) * t) ≤
        (2 * a / r) ^ (β / 2) + (2 * r / b) ^ (β / 2) := by
      rcases min_cases (Real.log (r / (2 * a))) (Real.log (b / (2 * r))) with ⟨ht_eq, _⟩ |
        ⟨ht_eq, _⟩
      · have hval : Real.exp (-(β / 2) * t) = (2 * a / r) ^ (β / 2) := by
          dsimp only [t]
          rw [ht_eq, Real.rpow_def_of_pos (by positivity)]
          congr 1
          have : Real.log (2 * a / r) = -Real.log (r / (2 * a)) := by
            rw [← Real.log_inv, inv_div]
          rw [this]; ring
        rw [hval]
        linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * r / b) (β / 2)]
      · have hval : Real.exp (-(β / 2) * t) = (2 * r / b) ^ (β / 2) := by
          dsimp only [t]
          rw [ht_eq, Real.rpow_def_of_pos (by positivity)]
          congr 1
          have : Real.log (2 * r / b) = -Real.log (b / (2 * r)) := by
            rw [← Real.log_inv, inv_div]
          rw [this]; ring
        rw [hval]
        linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * a / r) (β / 2)]
    have hpow_alg : r⁻¹ * ((2 * a / r) ^ (β / 2) + (2 * r / b) ^ (β / 2)) =
        (2 * a) ^ (β / 2) * r ^ (-1 - β / 2) + (2 / b) ^ (β / 2) * r ^ (β / 2 - 1) := by
      have hp1 : (2 * a / r) ^ (β / 2) = (2 * a) ^ (β / 2) * r ^ (-(β / 2)) := by
        rw [Real.div_rpow (by positivity) hr_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
      have hp2 : (2 * r / b) ^ (β / 2) = (2 / b) ^ (β / 2) * r ^ (β / 2) := by
        have : 2 * r / b = (2 / b) * r := by ring
        rw [this, Real.mul_rpow (by positivity) hr_pos.le]
      have hr1 : r⁻¹ * r ^ (-(β / 2)) = r ^ (-1 - β / 2) := by
        calc r⁻¹ * r ^ (-(β / 2)) = r ^ (-1 : ℝ) * r ^ (-(β / 2)) := by rw [Real.rpow_neg_one]
          _ = r ^ (-1 + -(β / 2)) := (Real.rpow_add hr_pos _ _).symm
          _ = r ^ (-1 - β / 2) := by rw [sub_eq_add_neg]
      have hr2 : r⁻¹ * r ^ (β / 2) = r ^ (β / 2 - 1) := by
        calc r⁻¹ * r ^ (β / 2) = r ^ (-1 : ℝ) * r ^ (β / 2) := by rw [Real.rpow_neg_one]
          _ = r ^ (-1 + β / 2) := (Real.rpow_add hr_pos _ _).symm
          _ = r ^ (β / 2 - 1) := by congr 1; ring
      rw [hp1, hp2, mul_add]
      calc r⁻¹ * ((2 * a) ^ (β / 2) * r ^ (-(β / 2))) + r⁻¹ * ((2 / b) ^ (β / 2) * r ^ (β / 2))
          = (2 * a) ^ (β / 2) * (r⁻¹ * r ^ (-(β / 2))) +
              (2 / b) ^ (β / 2) * (r⁻¹ * r ^ (β / 2)) := by ring
        _ = _ := by rw [hr1, hr2]
    calc ‖fderiv ℝ u z‖ ≤ (1 + M) * ‖fderiv ℝ u z 1‖ := hfull
      _ ≤ (1 + M) * (√(32 / Real.pi) * √E_A * r⁻¹ * Real.exp (-(β / 2) * t)) :=
            mul_le_mul_of_nonneg_left hnorm1 hM1.le
      _ = K * (r⁻¹ * Real.exp (-(β / 2) * t)) := by dsimp [K]; ring
      _ ≤ K * (r⁻¹ * ((2 * a / r) ^ (β / 2) + (2 * r / b) ^ (β / 2))) := by
            gcongr
      _ = K * ((2 * a) ^ (β / 2) * r ^ (-1 - β / 2) +
            (2 / b) ^ (β / 2) * r ^ (β / 2 - 1)) := by rw [hpow_alg]
  -- Radial oscillation bound via explicit antiderivative.
  have hrad (θ r₁ r₂ : ℝ) (hr₁ : 2 * a ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ b / 2) :
      ‖u (circleMap z₀ r₂ θ) - u (circleMap z₀ r₁ θ)‖ ≤ (4 / β) * K := by
    let γ : ℝ → ℂ := fun r ↦ circleMap z₀ r θ
    have hγ_d (r : ℝ) : HasDerivAt γ (Complex.exp (θ * I)) r := by
      have h1 : γ = fun r : ℝ ↦ (r : ℂ) * Complex.exp (θ * I) + z₀ := by
        funext r; simp [γ, circleMap, add_comm]
      rw [h1]
      have h2 := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (θ * I))).add_const
        z₀
      simpa [Complex.ofRealCLM_apply] using h2
    have hγ_mem (r : ℝ) (hr : r ∈ Icc r₁ r₂) : γ r ∈ A := by
      have hrp : 0 < r := by linarith [hr.1]
      simp only [γ, A, mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hrp]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have huγ_d (r : ℝ) (hr : r ∈ Icc r₁ r₂) :
        HasDerivAt (u ∘ γ) (fderiv ℝ u (γ r) (Complex.exp (θ * I))) r :=
      ((hu (γ r) (hγ_mem r hr)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
        (hγ_d r)
    have hcont_d : ContinuousOn (fun r ↦ fderiv ℝ u (γ r) (Complex.exp (θ * I))) (Icc r₁ r₂) := by
      intro r hr
      have hfd : ContinuousAt (fderiv ℝ u) (γ r) := (hu (γ r) (hγ_mem r hr)).continuousAt_fderiv
        (by norm_num)
      exact ((hfd.comp (hγ_d r).continuousAt).clm_apply continuousAt_const).continuousWithinAt
    have hftc : u (γ r₂) - u (γ r₁) =
        ∫ r in r₁..r₂, fderiv ℝ u (γ r) (Complex.exp (θ * I)) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := u ∘ γ) (f' := fun r ↦ fderiv ℝ u (γ r) (Complex.exp (θ * I)))
        (a := r₁) (b := r₂)
        (fun r hr ↦ huγ_d r (by rwa [uIcc_of_le h12] at hr))
        ((hcont_d.mono (by rw [uIcc_of_le h12])).intervalIntegrable)
      exact h1.symm
    let H : ℝ → ℝ := fun r ↦ K * (-(2 / β) * (2 * a) ^ (β / 2) * r ^ (-(β / 2)) +
      (2 / β) * (2 / b) ^ (β / 2) * r ^ (β / 2))
    let h' : ℝ → ℝ := fun r ↦ K * ((2 * a) ^ (β / 2) * r ^ (-1 - β / 2) +
      (2 / b) ^ (β / 2) * r ^ (β / 2 - 1))
    have hH_d (r : ℝ) (hr : r ∈ Icc r₁ r₂) : HasDerivAt H (h' r) r := by
      have hr_ne : r ≠ 0 := by linarith [hr.1]
      have hd1 := Real.hasDerivAt_rpow_const (p := -(β / 2)) (Or.inl hr_ne)
      have hd2 := Real.hasDerivAt_rpow_const (p := β / 2) (Or.inl hr_ne)
      have hcomb := ((hd1.const_mul (-(2 / β) * (2 * a) ^ (β / 2))).add
        (hd2.const_mul ((2 / β) * (2 / b) ^ (β / 2)))).const_mul K
      refine hcomb.congr_deriv ?_
      dsimp [h']
      have he1 : -(β / 2) - 1 = -1 - β / 2 := by ring
      rw [he1]
      field_simp [hβ_pos.ne']
    have hh'_cont : ContinuousOn h' (Icc r₁ r₂) := by
      intro r hr
      have hr_ne : r ≠ 0 := by linarith [hr.1]
      have hc1 : ContinuousAt (fun x : ℝ ↦ x ^ (-1 - β / 2)) r :=
        Real.continuousAt_rpow_const r _ (Or.inl hr_ne)
      have hc2 : ContinuousAt (fun x : ℝ ↦ x ^ (β / 2 - 1)) r :=
        Real.continuousAt_rpow_const r _ (Or.inl hr_ne)
      exact (((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).const_mul
        K).continuousWithinAt
    have hH_ftc : ∫ r in r₁..r₂, h' r = H r₂ - H r₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hH_d r (by rwa [uIcc_of_le h12] at hr))
        (by exact (hh'_cont.mono (by rw [uIcc_of_le h12])).intervalIntegrable)
    have hpt : ∀ r ∈ Icc r₁ r₂, ‖fderiv ℝ u (γ r) (Complex.exp (θ * I))‖ ≤ h' r := by
      intro r hr
      have hrp : 0 < r := by linarith [hr.1]
      have hgn : ‖γ r - z₀‖ = r := by
        simp [γ, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hrp]
      calc ‖fderiv ℝ u (γ r) (Complex.exp (θ * I))‖
          ≤ ‖fderiv ℝ u (γ r)‖ * ‖Complex.exp (θ * I)‖ := (fderiv ℝ u (γ r)).le_opNorm _
        _ = ‖fderiv ℝ u (γ r)‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ h' r := by
            have := hgrad (γ r) (by rw [hgn]; linarith [hr.1]) (by rw [hgn]; linarith [hr.2])
            simpa [h', hgn] using this
    have hbound_H : H r₂ - H r₁ ≤ (4 / β) * K := by
      have hr₁_pos : 0 < r₁ := by linarith
      have hr₂_pos : 0 < r₂ := by linarith
      have ht1 : (2 * a) ^ (β / 2) * r₁ ^ (-(β / 2)) ≤ 1 := by
        have : (2 * a) ^ (β / 2) * r₁ ^ (-(β / 2)) = (2 * a / r₁) ^ (β / 2) := by
          rw [Real.div_rpow (by positivity) hr₁_pos.le, Real.rpow_neg hr₁_pos.le]
          ring
        rw [this]
        exact Real.rpow_le_one (by positivity) ((div_le_one hr₁_pos).mpr hr₁) (by positivity)
      have ht2 : (2 / b) ^ (β / 2) * r₂ ^ (β / 2) ≤ 1 := by
        have : (2 / b) ^ (β / 2) * r₂ ^ (β / 2) = (2 * r₂ / b) ^ (β / 2) := by
          have h : 2 * r₂ / b = (2 / b) * r₂ := by ring
          rw [h, Real.mul_rpow (by positivity) hr₂_pos.le]
        rw [this]
        exact Real.rpow_le_one (by positivity) ((div_le_one hb_pos).mpr (by linarith))
          (by positivity)
      have hnn1 : 0 ≤ (2 * a) ^ (β / 2) * r₂ ^ (-(β / 2)) := by positivity
      have hnn2 : 0 ≤ (2 / b) ^ (β / 2) * r₁ ^ (β / 2) := by positivity
      have hdiff : H r₂ - H r₁ = K * ((2 / β) * ((2 * a) ^ (β / 2) * r₁ ^ (-(β / 2)) +
          (2 / b) ^ (β / 2) * r₂ ^ (β / 2) - (2 * a) ^ (β / 2) * r₂ ^ (-(β / 2)) -
          (2 / b) ^ (β / 2) * r₁ ^ (β / 2))) := by dsimp [H]; ring
      rw [hdiff]
      have hsum_le : (2 * a) ^ (β / 2) * r₁ ^ (-(β / 2)) + (2 / b) ^ (β / 2) * r₂ ^ (β / 2) -
          (2 * a) ^ (β / 2) * r₂ ^ (-(β / 2)) - (2 / b) ^ (β / 2) * r₁ ^ (β / 2) ≤ 2 := by
        linarith
      have hinner : (2 / β) * ((2 * a) ^ (β / 2) * r₁ ^ (-(β / 2)) +
          (2 / b) ^ (β / 2) * r₂ ^ (β / 2) - (2 * a) ^ (β / 2) * r₂ ^ (-(β / 2)) -
          (2 / b) ^ (β / 2) * r₁ ^ (β / 2)) ≤ 4 / β := by
        have h2β : 0 < 2 / β := by positivity
        calc (2 / β) * _ ≤ (2 / β) * 2 := mul_le_mul_of_nonneg_left hsum_le h2β.le
          _ = 4 / β := by ring
      calc K * _ ≤ K * (4 / β) := mul_le_mul_of_nonneg_left hinner hK_nn
        _ = (4 / β) * K := mul_comm _ _
    rw [show u (circleMap z₀ r₂ θ) - u (circleMap z₀ r₁ θ) = u (γ r₂) - u (γ r₁) from rfl, hftc]
    calc ‖∫ r in r₁..r₂, fderiv ℝ u (γ r) (Complex.exp (θ * I))‖
        ≤ ∫ r in r₁..r₂, ‖fderiv ℝ u (γ r) (Complex.exp (θ * I))‖ :=
          intervalIntegral.norm_integral_le_integral_norm h12
      _ ≤ ∫ r in r₁..r₂, h' r :=
          intervalIntegral.integral_mono_on h12
            ((hcont_d.norm.mono (by rw [uIcc_of_le h12])).intervalIntegrable)
            ((hh'_cont.mono (by rw [uIcc_of_le h12])).intervalIntegrable)
            hpt
      _ = H r₂ - H r₁ := hH_ftc
      _ ≤ (4 / β) * K := hbound_H
  -- Circular oscillation bound at any radius `r ∈ [2a, b/2]`.
  have hcirc (r θ₁ θ₂ : ℝ) (hra : 2 * a ≤ r) (hrb : r ≤ b / 2) (h12 : θ₁ ≤ θ₂)
      (hgap : θ₂ - θ₁ ≤ 2 * Real.pi) :
      ‖u (circleMap z₀ r θ₂) - u (circleMap z₀ r θ₁)‖ ≤ 4 * Real.pi * K := by
    have hr_pos : 0 < r := by linarith
    have hmem (θ : ℝ) : circleMap z₀ r θ ∈ A := by
      simp only [A, mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr_pos]
      exact ⟨by linarith, by linarith⟩
    have hd (θ : ℝ) : HasDerivAt (fun t ↦ u (circleMap z₀ r t))
        (fderiv ℝ u (circleMap z₀ r θ) (circleMap 0 r θ * I)) θ :=
      ((hu _ (hmem θ)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
        (hasDerivAt_circleMap z₀ r θ)
    have hsp (θ : ℝ) : ‖fderiv ℝ u (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ≤ 2 * K := by
      have hgn : ‖circleMap z₀ r θ - z₀‖ = r := by
        simp [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr_pos]
      have hgr := hgrad (circleMap z₀ r θ) (by rw [hgn]; exact hra) (by rw [hgn]; exact hrb)
      rw [hgn] at hgr
      have hr_mul : r * ((2 * a) ^ (β / 2) * r ^ (-1 - β / 2) +
          (2 / b) ^ (β / 2) * r ^ (β / 2 - 1)) ≤ 2 := by
        have hp1 : r * r ^ (-1 - β / 2) = r ^ (-(β / 2)) := by
          calc r * r ^ (-1 - β / 2) = r ^ (1 : ℝ) * r ^ (-1 - β / 2) := by rw [Real.rpow_one]
            _ = r ^ (1 + (-1 - β / 2)) := (Real.rpow_add hr_pos _ _).symm
            _ = r ^ (-(β / 2)) := by congr 1; ring
        have hp2 : r * r ^ (β / 2 - 1) = r ^ (β / 2) := by
          calc r * r ^ (β / 2 - 1) = r ^ (1 : ℝ) * r ^ (β / 2 - 1) := by rw [Real.rpow_one]
            _ = r ^ (1 + (β / 2 - 1)) := (Real.rpow_add hr_pos _ _).symm
            _ = r ^ (β / 2) := by congr 1; ring
        have h1 : (2 * a) ^ (β / 2) * r ^ (-(β / 2)) ≤ 1 := by
          have : (2 * a) ^ (β / 2) * r ^ (-(β / 2)) = (2 * a / r) ^ (β / 2) := by
            rw [Real.div_rpow (by positivity) hr_pos.le, Real.rpow_neg hr_pos.le]
            ring
          rw [this]
          exact Real.rpow_le_one (by positivity) ((div_le_one hr_pos).mpr hra) (by positivity)
        have h2 : (2 / b) ^ (β / 2) * r ^ (β / 2) ≤ 1 := by
          have : (2 / b) ^ (β / 2) * r ^ (β / 2) = (2 * r / b) ^ (β / 2) := by
            have : 2 * r / b = (2 / b) * r := by ring
            rw [this, Real.mul_rpow (by positivity) hr_pos.le]
          rw [this]
          exact Real.rpow_le_one (by positivity) ((div_le_one hb_pos).mpr (by linarith))
            (by positivity)
        calc r * ((2 * a) ^ (β / 2) * r ^ (-1 - β / 2) + (2 / b) ^ (β / 2) * r ^ (β / 2 - 1))
            = (2 * a) ^ (β / 2) * (r * r ^ (-1 - β / 2)) +
                (2 / b) ^ (β / 2) * (r * r ^ (β / 2 - 1)) := by ring
          _ = (2 * a) ^ (β / 2) * r ^ (-(β / 2)) + (2 / b) ^ (β / 2) * r ^ (β / 2) := by
              rw [hp1, hp2]
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
      calc ‖fderiv ℝ u (circleMap z₀ r θ) (circleMap 0 r θ * I)‖
          ≤ ‖fderiv ℝ u (circleMap z₀ r θ)‖ * ‖circleMap 0 r θ * I‖ :=
            (fderiv ℝ u (circleMap z₀ r θ)).le_opNorm _
        _ = r * ‖fderiv ℝ u (circleMap z₀ r θ)‖ := by
            rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr_pos, mul_comm]
        _ ≤ r * (K * ((2 * a) ^ (β / 2) * r ^ (-1 - β / 2) +
              (2 / b) ^ (β / 2) * r ^ (β / 2 - 1))) := mul_le_mul_of_nonneg_left hgr hr_pos.le
        _ = K * (r * ((2 * a) ^ (β / 2) * r ^ (-1 - β / 2) +
              (2 / b) ^ (β / 2) * r ^ (β / 2 - 1))) := by ring
        _ ≤ K * 2 := mul_le_mul_of_nonneg_left hr_mul hK_nn
        _ = 2 * K := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ u (circleMap z₀ r t))
      (f' := fun t ↦ fderiv ℝ u (circleMap z₀ r t) (circleMap 0 r t * I))
      (s := Icc θ₁ θ₂) (C := 2 * K) (fun θ _ ↦ (hd θ).hasDerivWithinAt) (fun θ _ ↦ hsp θ)
      (convex_Icc θ₁ θ₂) ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h12)] at hmv
    calc ‖u (circleMap z₀ r θ₂) - u (circleMap z₀ r θ₁)‖ ≤ (2 * K) * (θ₂ - θ₁) := hmv
      _ ≤ (2 * K) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = 4 * Real.pi * K := by ring
  -- Combine radial + circular paths for any `z₁, z₂ ∈ A(2a, b/2)`.
  have hmain : ∀ z₁ z₂, 2 * a ≤ ‖z₁ - z₀‖ → ‖z₁ - z₀‖ ≤ ‖z₂ - z₀‖ → ‖z₂ - z₀‖ ≤ b / 2 →
      ‖u z₁ - u z₂‖ ≤ (4 / β + 4 * Real.pi) * K := by
    intro z₁ z₂ h1a h12 h2b
    set r₁ := ‖z₁ - z₀‖
    set r₂ := ‖z₂ - z₀‖
    let θ₁ : ℝ := Complex.arg (z₁ - z₀)
    let θ₂0 : ℝ := Complex.arg (z₂ - z₀)
    let θ₂ : ℝ := if θ₁ ≤ θ₂0 then θ₂0 else θ₂0 + 2 * Real.pi
    have hθ_le : θ₁ ≤ θ₂ := by
      by_cases h : θ₁ ≤ θ₂0
      · simp [θ₂, h]
      · simp only [θ₂, h, ↓reduceIte]
        linarith [Complex.arg_le_pi (z₁ - z₀), Complex.neg_pi_lt_arg (z₂ - z₀)]
    have hθ_gap : θ₂ - θ₁ ≤ 2 * Real.pi := by
      by_cases h : θ₁ ≤ θ₂0
      · simp only [θ₂, h, ↓reduceIte]
        linarith [Complex.arg_le_pi (z₂ - z₀), Complex.neg_pi_lt_arg (z₁ - z₀)]
      · simp only [θ₂, h, ↓reduceIte]
        linarith
    have hz₁_eq : circleMap z₀ r₁ θ₁ = z₁ := by
      simp only [circleMap, r₁, θ₁, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    have hz₂_eq : circleMap z₀ r₂ θ₂ = z₂ := by
      have hexp : Complex.exp (θ₂ * I) = Complex.exp (θ₂0 * I) := by
        by_cases h : θ₁ ≤ θ₂0
        · simp [θ₂, h]
        · simp only [θ₂, h, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add]
          have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
            simpa [mul_assoc] using Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one]
      simp only [circleMap, hexp, r₂, θ₂0, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    have hmid1 := hrad θ₁ r₁ r₂ h1a h12 h2b
    have hmid2 := hcirc r₂ θ₁ θ₂ (h1a.trans h12) h2b hθ_le hθ_gap
    rw [hz₁_eq] at hmid1
    rw [hz₂_eq] at hmid2
    calc ‖u z₁ - u z₂‖
        = ‖-(u (circleMap z₀ r₂ θ₁) - u z₁) - (u z₂ - u (circleMap z₀ r₂ θ₁))‖ := by
          congr 1; abel
      _ ≤ ‖-(u (circleMap z₀ r₂ θ₁) - u z₁)‖ + ‖u z₂ - u (circleMap z₀ r₂ θ₁)‖ :=
          norm_sub_le _ _
      _ = ‖u (circleMap z₀ r₂ θ₁) - u z₁‖ + ‖u z₂ - u (circleMap z₀ r₂ θ₁)‖ := by rw [norm_neg]
      _ ≤ (4 / β) * K + 4 * Real.pi * K := add_le_add hmid1 hmid2
      _ = (4 / β + 4 * Real.pi) * K := by ring
  intro z₁ z₂ h1a h1b h2a h2b
  rcases le_total ‖z₁ - z₀‖ ‖z₂ - z₀‖ with hle | hle
  · simpa [K, β, mul_assoc] using hmain z₁ z₂ h1a hle h2b
  · rw [norm_sub_rev]
    simpa [K, β, mul_assoc] using hmain z₂ z₁ h2a hle h1b

end EuclideanNeck

end TauCeti
