/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.LittlewoodPaley

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Hardy Composition Operators and Sharp Norm Bounds

Constructs bounded composition operators `Complex.DiskHardySpace.compOp p hφ hmaps` on
`Complex.DiskHardySpace p` ($1 \le p < \infty$) for any holomorphic self-map `φ` of the open unit
disc `Metric.ball (0 : ℂ) 1`, and proves both sharp two-sided operator-norm bounds:
$$
  \left(\frac{1}{1 - |\varphi(0)|^2}\right)^{1/p}
  \le \|C_\varphi\|_{H^p \to H^p}
  \le \left(\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}\right)^{1/p}.
$$

## Main declarations

* `Complex.DiskHardySpace.satisfiesHardyBound_comp`,
  `Complex.DiskHardySpace.compOp`, `Complex.DiskHardySpace.compOp_def`,
  `Complex.DiskHardySpace.compOp_apply_of_mem`,
  `Complex.DiskHardySpace.compOp_apply_of_notMem`,
  `Complex.DiskHardySpace.compOp_id`:
  bounded composition operator $C_\varphi : H^p(\mathbb{D}) \to H^p(\mathbb{D})$ via Littlewood
  subordination and harmonic majorization.
* `Complex.DiskHardySpace.compTestKernel`, `Complex.DiskHardySpace.compTestKernel_def`,
  `Complex.DiskHardySpace.compTestKernel_apply_of_mem`,
  `Complex.DiskHardySpace.compTestKernel_apply_of_notMem`,
  `Complex.DiskHardySpace.norm_compTestKernel`:
  normalized reproducing-kernel test family $k_{a,p}(z) = (1 - |a|^2)^{1/p}(1 - \bar a z)^{-2/p}$
  of unit norm in $H^p(\mathbb{D})$.
* `Complex.DiskHardySpace.norm_compOp_le`,
  `Complex.DiskHardySpace.le_norm_compOp`,
  `Complex.DiskHardySpace.norm_compOp_bounds`,
  `Complex.DiskHardySpace.norm_compOp_eq_one_of_apply_zero`:
  sharp upper and lower operator-norm bounds and isometric specialization at $\varphi(0) = 0$.

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1

private lemma circleAverage_eq_integral_circleChar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) (r : ℝ) :
    Real.circleAverage g 0 r =
      ∫ θ : AddCircle (1 : ℝ), g ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
    dsimp only; rw [PolydiscHardyCore.circleChar_def, AddCircle.fourier_apply, one_zsmul, add_zero])

/-! ### 1. Littlewood Subordination and Upper Operator-Norm Bound -/

section Subordination

private lemma harmonicOnNhd_comp_analytic' {u : ℂ → ℝ} {φ : ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V) (hu : HarmonicOnNhd u V) (hφ : DifferentiableOn ℂ φ U)
    (hU : IsOpen U) (hmap : MapsTo φ U V) : HarmonicOnNhd (u ∘ φ) U := fun z hz ↦ by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hV (φ z) (hmap hz)
  obtain ⟨F, hF_an, hF_re⟩ := (hu.mono hbr).exists_analyticOnNhd_ball_re_eq (z := φ z) (R := r)
  have hφ_an : AnalyticAt ℂ φ z := hφ.analyticAt (hU.mem_nhds hz)
  refine (harmonicAt_congr_nhds ?_).mpr ((hF_an (φ z) (mem_ball_self hr)).comp hφ_an).harmonicAt_re
  filter_upwards [hφ_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with w hw
  exact (hF_re hw).symm

private lemma norm_rpow_le_planarPoissonIntegral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p R : ℝ} (hp : 1 ≤ p)
    (hR0 : 0 < R) (hR1 : R < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ‖f w‖ ^ p ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ p) 0 R w := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hfcl : DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
    ⟨hf.mono (ball_subset_ball hR1.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR1))⟩
  let K : AddCircle (1 : ℝ) → ℝ :=
    fun θ ↦ poissonKernel 0 w ((R : ℂ) * PolydiscHardyCore.circleChar θ)
  let F : AddCircle (1 : ℝ) → ℂ :=
    fun θ ↦ f ((R : ℂ) * PolydiscHardyCore.circleChar θ)
  have hmem_sph : ∀ θ : AddCircle (1 : ℝ),
      (R : ℂ) * PolydiscHardyCore.circleChar θ ∈ sphere (0 : ℂ) |R| := fun θ ↦ by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      PolydiscHardyCore.norm_circleChar, mul_one]
  have hK_nn : ∀ θ, 0 ≤ K θ := fun _ ↦ TauCeti.poissonKernel_nonneg (by
    rw [sub_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact (mem_ball_zero_iff.mp hw).le)
  have hK_cont : Continuous K :=
    (TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
      (by simpa [abs_of_pos hR0] using sphere_disjoint_ball) hw)).comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmem_sph
  have hF_cont : Continuous F := hf.continuousOn.comp_continuous
    (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (mul_circleChar_mem_ball hR0.le hR1)
  let μ : Measure (AddCircle (1 : ℝ)) :=
    PolydiscHardyCore.unitCircleMeasure.withDensity (fun θ ↦ ENNReal.ofReal (K θ))
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall hK_nn),
      ← circleAverage_eq_integral_circleChar (poissonKernel 0 w) R,
      TauCeti.circleAverage_poissonKernel (by simpa [abs_of_pos hR0] using hw),
      ENNReal.ofReal_one]⟩
  have hfw_eq : f w = ∫ θ, F θ ∂μ := by
    rw [← hfcl.circleAverage_poissonKernel_smul hw,
      circleAverage_eq_integral_circleChar (poissonKernel 0 w • f) R,
      integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only [Pi.smul_apply, K, F]; rw [ENNReal.toReal_ofReal (hK_nn θ)]; rfl)
  have hF1 : Integrable (fun θ ↦ ‖F θ‖) μ :=
    hF_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFp : Integrable (fun θ ↦ ‖F θ‖ ^ p) μ :=
    (hF_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hjensen := DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := p) hF1 hFp
  refine ((Real.rpow_le_rpow (norm_nonneg _) (hfw_eq ▸ norm_integral_le_integral_norm _)
    hp0.le).trans hjensen).trans_eq ?_
  rw [TauCeti.planarPoissonIntegral_def,
    circleAverage_eq_integral_circleChar (poissonKernel 0 w • fun ζ ↦ ‖f ζ‖ ^ p) R,
    integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
    dsimp only [Pi.smul_apply, K, F]; rw [ENNReal.toReal_ofReal (hK_nn θ), smul_eq_mul]; rfl)

private lemma radialMean_comp_le {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace.radialMean p (f ∘ φ) r ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖f‖ ^ p := by
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let s : ℝ := (r + 1) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  obtain ⟨z₀, hz₀, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) s).exists_isMaxOn
    ⟨0, mem_closedBall_self (by dsimp [s]; linarith)⟩
    (hφ.continuousOn.mono (closedBall_subset_ball hs1)).norm
  let R₀ : ℝ := ‖φ z₀‖
  have hR₀_lt : R₀ < 1 := mem_ball_zero_iff.mp (hmaps (closedBall_subset_ball hs1 hz₀))
  have hφ0_le : ‖φ 0‖ ≤ R₀ := hz₀_max (mem_closedBall_self (by dsimp [s]; linarith))
  have hφ0_lt : ‖φ 0‖ < 1 := hφ0_le.trans_lt hR₀_lt
  have hlim : Tendsto (fun R : ℝ ↦ ((R + ‖φ 0‖) / (R - ‖φ 0‖)) * DiskHardySpace.radialMean p f R)
      (𝓝[<] (1 : ℝ)) (𝓝 (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖f‖ ^ p)) :=
    (((continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hφ0_lt.ne')).tendsto.mono_left nhdsWithin_le_nhds).mul
      (DiskHardySpace.tendsto_radialMean f)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (max_lt hR₀_lt zero_lt_one)] with R ⟨hR_lo, hR1⟩
  have hR0 : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR_lo
  have hR₀_R : R₀ < R := lt_of_le_of_lt (le_max_left _ _) hR_lo
  have hφ_ball : ∀ z ∈ closedBall (0 : ℂ) s, φ z ∈ ball (0 : ℂ) R := fun z hz ↦
    mem_ball_zero_iff.mpr ((hz₀_max hz).trans_lt hR₀_R)
  have hsph_ball : sphere (0 : ℂ) |R| ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_pos hR0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hR1)
  let u : ℂ → ℝ := TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ p) 0 R
  have hu_harm : HarmonicOnNhd u (ball (0 : ℂ) R) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral
      (((f.continuousOn.mono hsph_ball).norm.rpow_const
        fun _ _ ↦ Or.inr hp0.le).circleIntegrable')).mono
      (Set.disjoint_right.mp (by simpa [abs_of_pos hR0] using sphere_disjoint_ball))
  have huφ_harm : HarmonicOnNhd (u ∘ φ) (closedBall (0 : ℂ) |r|) :=
    (harmonicOnNhd_comp_analytic' isOpen_ball hu_harm (hφ.mono (ball_subset_ball hs1.le))
      isOpen_ball (fun z hz ↦ hφ_ball z (ball_subset_closedBall hz))).mono
      (closedBall_subset_ball (by rw [abs_of_nonneg hr0]; exact hrs))
  have havg_le : Real.circleAverage (fun z ↦ ‖f (φ z)‖ ^ p) 0 r ≤
      Real.circleAverage (u ∘ φ) 0 r := by
    have hsub : sphere (0 : ℂ) |r| ⊆ closedBall (0 : ℂ) s := by
      rw [abs_of_nonneg hr0]
      exact sphere_subset_closedBall.trans (closedBall_subset_closedBall hrs.le)
    refine Real.circleAverage_mono
      ((((f.continuousOn.comp (hφ.continuousOn.mono (closedBall_subset_ball hs1))
        fun z hz ↦ hmaps (closedBall_subset_ball hs1 hz)).norm.rpow_const
        fun _ _ ↦ Or.inr hp0.le).mono hsub).circleIntegrable')
      (huφ_harm.continuousOn.mono sphere_subset_closedBall).circleIntegrable' fun z hz ↦
      norm_rpow_le_planarPoissonIntegral f.differentiableOn hp hR0 hR1 (hφ_ball z (hsub hz))
  have hK_le : ∀ ζ ∈ sphere (0 : ℂ) |R|,
      poissonKernel 0 (φ 0) ζ ≤ (R + ‖φ 0‖) / (R - ‖φ 0‖) := fun ζ hζ ↦ by
    have hζR : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR0] using hζ
    have hsub_pos : 0 < R - ‖φ 0‖ := by linarith
    have hadd_pos : 0 < R + ‖φ 0‖ := by linarith [norm_nonneg (φ 0)]
    have hden_sq : (R - ‖φ 0‖) ^ 2 ≤ ‖ζ - φ 0‖ ^ 2 :=
      pow_le_pow_left₀ hsub_pos.le (by rw [← hζR]; exact norm_sub_norm_le ζ (φ 0)) 2
    rw [poissonKernel_def, sub_zero, sub_zero, hζR,
      show R ^ 2 - ‖φ 0‖ ^ 2 = (R - ‖φ 0‖) * (R + ‖φ 0‖) by ring,
      div_le_div_iff₀ (lt_of_lt_of_le (sq_pos_of_pos hsub_pos) hden_sq) hsub_pos]
    nlinarith [mul_le_mul_of_nonneg_left hden_sq (mul_pos hsub_pos hadd_pos).le]
  have hci_f : CircleIntegrable (fun ζ ↦ ‖f ζ‖ ^ p) 0 R :=
    ((f.continuousOn.mono hsph_ball).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).circleIntegrable'
  have hmono : Real.circleAverage (fun ζ ↦ poissonKernel 0 (φ 0) ζ * ‖f ζ‖ ^ p) 0 R ≤
      Real.circleAverage (fun ζ ↦ ((R + ‖φ 0‖) / (R - ‖φ 0‖)) * ‖f ζ‖ ^ p) 0 R :=
    Real.circleAverage_mono (hci_f.continuousOn_smul (TauCeti.continuousOn_poissonKernel
      (Set.disjoint_right.mp (by simpa [abs_of_pos hR0] using sphere_disjoint_ball)
        (hφ_ball 0 (mem_closedBall_self (by dsimp [s]; linarith)))))) (hci_f.const_mul _)
      fun ζ hζ ↦ mul_le_mul_of_nonneg_right (hK_le ζ hζ) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [show DiskHardySpace.radialMean p (f ∘ φ) r = Real.circleAverage (fun z ↦ ‖f (φ z)‖ ^ p) 0 r by
        rw [circleAverage_eq_integral_circleChar, DiskHardySpace.radialMean_def]; rfl,
    show DiskHardySpace.radialMean p f R = Real.circleAverage (fun ζ ↦ ‖f ζ‖ ^ p) 0 R by
      rw [circleAverage_eq_integral_circleChar, DiskHardySpace.radialMean_def]]
  refine (havg_le.trans_eq
    (by simpa using InnerProductSpace.HarmonicOnNhd.circleAverage_eq huφ_harm)).trans ?_
  dsimp only [Function.comp_apply, u]; rw [TauCeti.planarPoissonIntegral_def]
  exact hmono.trans_eq (by
    rw [Real.circleAverage_def, Real.circleAverage_def, intervalIntegral.integral_const_mul,
      smul_eq_mul, smul_eq_mul]; ring)

end Subordination

/-! ### 2. Composition Operators and Sharp Two-Sided Norm Bounds -/

namespace DiskHardySpace

/-- Composition with a holomorphic self-map of `ball 0 1` preserves `SatisfiesHardyBound p`. -/
theorem satisfiesHardyBound_comp {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    SatisfiesHardyBound p (f ∘ φ) :=
  (satisfiesHardyBound_iff p _).mpr
    ⟨((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖f‖ ^ p, fun _ hr ↦ radialMean_comp_le f hφ hmaps hr.1 hr.2⟩

/-- Bounded composition operator `C_φ f = f ∘ φ` on `DiskHardySpace p` ($1 \le p < \infty$)
induced by a holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1`. -/
def compOp (p : ℝ) [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn (f ∘ φ) (f.differentiableOn.comp hφ hmaps)
        (satisfiesHardyBound_comp f hφ hmaps)
      map_add' := fun f g ↦ ext fun z hz ↦ by simp [hz]
      map_smul' := fun c f ↦ ext fun z hz ↦ by simp [hz] }
    (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (1 / p))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
      have hden0 : 0 ≤ 1 - ‖φ 0‖ := sub_nonneg.mpr
        (mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))).le
      have hC_nn : 0 ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (1 / p) :=
        Real.rpow_nonneg (div_nonneg (by positivity) hden0) _
      refine norm_le_of_forall_radialMean_le _ (mul_nonneg hC_nn (norm_nonneg f)) fun r hr ↦ ?_
      rw [show radialMean p (mkOfDifferentiableOn (f ∘ φ)
            (f.differentiableOn.comp hφ hmaps) (satisfiesHardyBound_comp f hφ hmaps)) r =
            radialMean p (f ∘ φ) r from
          integral_congr_ae (Eventually.of_forall fun θ ↦ by
            dsimp only
            rw [mkOfDifferentiableOn_apply_of_mem _ _ (mul_circleChar_mem_ball hr.1 hr.2 θ)]),
        Real.mul_rpow hC_nn (norm_nonneg f),
        ← Real.rpow_mul (div_nonneg (by positivity) hden0), one_div_mul_cancel hp0.ne',
        Real.rpow_one]
      exact radialMean_comp_le f hφ hmaps hr.1 hr.2)

/-- Definitional expansion of `DiskHardySpace.compOp`. -/
theorem compOp_def (p : ℝ) [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    compOp p hφ hmaps f = mkOfDifferentiableOn (f ∘ φ) (f.differentiableOn.comp hφ hmaps)
      (satisfiesHardyBound_comp f hφ hmaps) := by rfl

@[simp, grind =]
theorem compOp_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOp p hφ hmaps f z = f (φ z) := by
  rw [compOp_def]; exact mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside `ball 0 1`, `compOp p hφ hmaps f` vanishes. -/
@[grind =]
theorem compOp_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compOp p hφ hmaps f z = 0 := by
  rw [compOp_def]; exact mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Composition with the identity map is the identity operator on `DiskHardySpace p`. -/
@[simp]
theorem compOp_id (p : ℝ) [Fact (1 ≤ p)] :
    compOp p differentiableOn_id (mapsTo_id (ball (0 : ℂ) 1)) =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  ext f z hz; simp only [compOp_apply_of_mem _ _ _ _ hz, id_eq, ContinuousLinearMap.coe_id']

/-- **Sharp upper operator-norm bound** for Hardy composition operators:
`‖compOp p hφ hmaps‖ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (1 / p)`. -/
theorem norm_compOp_le (p : ℝ) [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ‖compOp p hφ hmaps‖ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (1 / p) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (div_nonneg (by positivity)
    (sub_nonneg.mpr (mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))).le)) _) _

private lemma one_sub_star_mul_mem_slitPlane {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - star a * z ∈ Complex.slitPlane := by
  left
  have hmul : ‖star a * z‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg a, norm_nonneg z, mem_ball_zero_iff.mp ha, mem_ball_zero_iff.mp hz]
  have hre := Complex.re_le_norm (star a * z)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma radialMean_compTestKernelFun (p : ℝ) (hp0 : 0 < p) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialMean p (fun z ↦ (((1 - ‖a‖ ^ 2) ^ (1 / p) : ℝ) : ℂ) *
        (1 - star a * z) ^ ((-(2 / p) : ℝ) : ℂ)) r =
      (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  let w : ℂ := (r : ℂ) * a
  have hw : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg a]
  have hw_sq : ‖w‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
  rw [radialMean_def]
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ‖(((1 - ‖a‖ ^ 2) ^ (1 / p) : ℝ) : ℂ) *
          (1 - star a * ((r : ℂ) * PolydiscHardyCore.circleChar θ)) ^ ((-(2 / p) : ℝ) : ℂ)‖ ^ p =
        ((1 - ‖a‖ ^ 2) / (1 - ‖w‖ ^ 2)) *
          poissonKernel 0 w (PolydiscHardyCore.circleChar θ) := fun θ ↦ by
    let ζ : ℂ := PolydiscHardyCore.circleChar θ
    have hζ : ‖ζ‖ = 1 := PolydiscHardyCore.norm_circleChar θ
    have hmem : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := mul_circleChar_mem_ball hr0 hr1 θ
    have hne : 1 - star a * ((r : ℂ) * ζ) ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_star_mul_mem_slitPlane ha hmem)
    have hnorm_eq : ‖1 - star a * ((r : ℂ) * ζ)‖ = ‖ζ - w‖ := by
      have hmul_ζ : ζ * star ζ = 1 := by rw [Complex.star_def, Complex.mul_conj', hζ]; simp
      rw [show 1 - star a * ((r : ℂ) * ζ) = ζ * star (ζ - w) by
        rw [star_sub, mul_sub, hmul_ζ]; simp [w]; ring, norm_mul, norm_star, hζ, one_mul]
    have hcpow : ‖(1 - star a * ((r : ℂ) * ζ)) ^ ((-(2 / p) : ℝ) : ℂ)‖ =
        ‖ζ - w‖ ^ (-(2 / p)) := by
      rw [Complex.norm_cpow_of_ne_zero hne, hnorm_eq]; simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1a.le _), hcpow,
      Real.mul_rpow (Real.rpow_nonneg h1a.le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul h1a.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg _), neg_mul, div_mul_cancel₀ 2 hp0.ne',
      poissonKernel_def, sub_zero, sub_zero, hζ, one_pow,
      Real.rpow_neg (norm_nonneg _), ← Real.rpow_natCast ‖ζ - w‖ 2]
    have hζw : ‖ζ - w‖ ≠ 0 := hnorm_eq ▸ norm_ne_zero_iff.mpr hne
    norm_cast; field_simp [h1w.ne', hζw]
  simp_rw [hpt, integral_const_mul]
  have h1 := circleAverage_eq_integral_circleChar (poissonKernel 0 w) 1
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [← h1, TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) (by simpa [abs_one] using hw),
    mul_one, hw_sq]

/-- Normalized reproducing-kernel test function
`z ↦ (1 - ‖a‖ ^ 2) ^ (1 / p) * (1 - star a * z) ^ (-(2 / p))` in `DiskHardySpace p`
for `a ∈ Metric.ball (0 : ℂ) 1`. -/
def compTestKernel (p : ℝ) [Fact (1 ≤ p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DiskHardySpace p :=
  mkOfDifferentiableOn
    (fun z ↦ (((1 - ‖a‖ ^ 2) ^ (1 / p) : ℝ) : ℂ) * (1 - star a * z) ^ ((-(2 / p) : ℝ) : ℂ))
    (fun z hz ↦ by
      have hmul : ‖star a * z‖ < 1 := by
        rw [norm_mul, norm_star]
        nlinarith [norm_nonneg a, norm_nonneg z, mem_ball_zero_iff.mp ha, mem_ball_zero_iff.mp hz]
      have hre := Complex.re_le_norm (star a * z)
      have hslit : 1 - star a * z ∈ Complex.slitPlane :=
        Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith)
      exact ((differentiableAt_const _).mul (((differentiableAt_const 1).sub
        ((differentiableAt_const (star a)).mul differentiableAt_id)).cpow_const
        hslit)).differentiableWithinAt)
    ((satisfiesHardyBound_iff p _).mpr ⟨1, fun r hr ↦ by
      rw [radialMean_compTestKernelFun p (lt_of_lt_of_le zero_lt_one Fact.out) ha hr.1 hr.2]
      have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a, mem_ball_zero_iff.mp ha]
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      rw [div_le_one (by nlinarith [sq_nonneg r, sq_nonneg ‖a‖])]
      nlinarith [sq_nonneg ‖a‖]⟩)

@[simp, grind =]
theorem compTestKernel_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compTestKernel p ha z =
      (((1 - ‖a‖ ^ 2) ^ (1 / p) : ℝ) : ℂ) * (1 - star a * z) ^ ((-(2 / p) : ℝ) : ℂ) := by
  dsimp only [compTestKernel]; exact mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside `ball 0 1`, `compTestKernel p ha` vanishes. -/
@[grind =]
theorem compTestKernel_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : compTestKernel p ha z = 0 := by
  dsimp only [compTestKernel]; exact mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Definitional expansion of `DiskHardySpace.compTestKernel`. -/
theorem compTestKernel_def (p : ℝ) [Fact (1 ≤ p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (z : ℂ) :
    compTestKernel p ha z = (ball (0 : ℂ) 1).indicator
      (fun w ↦ (((1 - ‖a‖ ^ 2) ^ (1 / p) : ℝ) : ℂ) *
        (1 - star a * w) ^ ((-(2 / p) : ℝ) : ℂ)) z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hz]; exact compTestKernel_apply_of_mem p ha hz
  · rw [indicator_of_notMem hz]; exact compTestKernel_apply_of_notMem p ha hz

/-- The test kernel `compTestKernel p ha` has unit norm `‖compTestKernel p ha‖ = 1`. -/
@[simp]
theorem norm_compTestKernel (p : ℝ) [Fact (1 ≤ p)] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖compTestKernel p ha‖ = 1 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a, mem_ball_zero_iff.mp ha]
  have h1a : 1 - ‖a‖ ^ 2 ≠ 0 := by linarith
  have hmean : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      radialMean p (compTestKernel p ha) r = (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) := fun r hr ↦ by
    rw [show radialMean p (compTestKernel p ha) r =
          radialMean p (fun z ↦ (((1 - ‖a‖ ^ 2) ^ (1 / p) : ℝ) : ℂ) *
            (1 - star a * z) ^ ((-(2 / p) : ℝ) : ℂ)) r from
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only; rw [compTestKernel_apply_of_mem p ha (mul_circleChar_mem_ball hr.1 hr.2 θ)]),
      radialMean_compTestKernelFun p hp0 ha hr.1 hr.2]
  have hcont : Tendsto (fun r : ℝ ↦ (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2)) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 - ‖a‖ ^ 2) / (1 - 1 ^ 2 * ‖a‖ ^ 2))) :=
    (continuousAt_const.div
      (continuousAt_const.sub ((continuousAt_id.pow 2).mul continuousAt_const))
      (by simpa using h1a)).tendsto.mono_left nhdsWithin_le_nhds
  rw [one_pow, one_mul, div_self h1a] at hcont
  have hpow1 : ‖compTestKernel p ha‖ ^ p = 1 := tendsto_nhds_unique
    (tendsto_radialMean (compTestKernel p ha)) (hcont.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact (hmean r ⟨hr0.le, hr1⟩).symm))
  exact Real.rpow_left_injOn hp0.ne' (norm_nonneg _) zero_le_one (by simpa using hpow1)

/-- **Sharp lower operator-norm bound** for Hardy composition operators:
`((1 - ‖φ 0‖ ^ 2)⁻¹) ^ (1 / p) ≤ ‖compOp p hφ hmaps‖`. -/
theorem le_norm_compOp (p : ℝ) [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ (1 / p) ≤ ‖compOp p hφ hmaps‖ := by
  have ha : φ 0 ∈ ball (0 : ℂ) 1 := hmaps (mem_ball_self zero_lt_one)
  have h1a : 0 < 1 - ‖φ 0‖ ^ 2 := by nlinarith [norm_nonneg (φ 0), mem_ball_zero_iff.mp ha]
  let k : DiskHardySpace p := compTestKernel p ha
  have heval0 : ‖compOp p hφ hmaps k 0‖ = ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ (1 / p) := by
    rw [compOp_apply_of_mem p hφ hmaps k (mem_ball_self zero_lt_one),
      compTestKernel_apply_of_mem p ha ha,
      show 1 - star (φ 0) * φ 0 = ((1 - ‖φ 0‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1a.le _),
      Complex.norm_cpow_eq_rpow_re_of_pos h1a, Complex.ofReal_re, ← Real.rpow_add h1a,
      show (1 / p + -(2 / p) : ℝ) = -(1 / p) by ring, Real.rpow_neg h1a.le, Real.inv_rpow h1a.le]
  calc ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ (1 / p) = ‖compOp p hφ hmaps k 0‖ := heval0.symm
    _ ≤ ‖compOp p hφ hmaps k‖ := by
        simpa using norm_apply_le (compOp p hφ hmaps k) (mem_ball_self zero_lt_one)
    _ ≤ ‖compOp p hφ hmaps‖ * ‖k‖ := (compOp p hφ hmaps).le_opNorm k
    _ = ‖compOp p hφ hmaps‖ := by rw [norm_compTestKernel p ha, mul_one]

/-- **Two-sided sharp operator-norm estimate** for Hardy composition operators:
`((1 - ‖φ 0‖ ^ 2)⁻¹) ^ (1 / p) ≤ ‖compOp p hφ hmaps‖ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (1 / p)`. -/
theorem norm_compOp_bounds (p : ℝ) [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ((1 - ‖φ 0‖ ^ 2)⁻¹) ^ (1 / p) ≤ ‖compOp p hφ hmaps‖ ∧
      ‖compOp p hφ hmaps‖ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (1 / p) :=
  ⟨le_norm_compOp p hφ hmaps, norm_compOp_le p hφ hmaps⟩

/-- Any holomorphic self-map `φ` fixing `0` (`φ 0 = 0`) induces an operator of norm `1` on
`DiskHardySpace p`. -/
theorem norm_compOp_eq_one_of_apply_zero (p : ℝ) [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : φ 0 = 0) :
    ‖compOp p hφ hmaps‖ = 1 := by
  have hlo := le_norm_compOp p hφ hmaps; rw [h0, norm_zero] at hlo; norm_num at hlo
  have hhi := norm_compOp_le p hφ hmaps; rw [h0, norm_zero] at hhi; norm_num at hhi
  exact le_antisymm hhi hlo

end DiskHardySpace

end Complex
