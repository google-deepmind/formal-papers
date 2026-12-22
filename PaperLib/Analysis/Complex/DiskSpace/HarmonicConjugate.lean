/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HarmonicHardy
public import Mathlib.Analysis.Complex.Harmonic.Analytic

import PaperLib.Analysis.Complex.BorelCaratheodory
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Topological Structure of $h^p(\mathbb{D})$ and Continuity of the Harmonic Conjugate

This module completes the F-space theory of the harmonic Hardy spaces
`Complex.HarmonicHardySpace p` ($0 < p < \infty$) and develops the normalized harmonic conjugate on
the open unit disc `Metric.ball (0 : ℂ) 1` together with two independent proofs of its locally
uniform continuity:

1. **Baire property, topological vector space structure & contractive embeddings**:
   `HarmonicHardySpace.baireSpace`, `HarmonicHardySpace.instContinuousAdd`,
   `HarmonicHardySpace.instIsTopologicalAddGroup`, `HarmonicHardySpace.instContinuousSMul` (over
   `ℝ`), `HarmonicHardySpace.instT2Space`, the contractive inclusion
   `HarmonicHardySpace.toSmaller : HarmonicHardySpace q →L[ℝ] HarmonicHardySpace p` (`0 < p ≤ q`),
   and the real-part contraction
   `HarmonicHardySpace.realPartOfDiskHardy : DiskHardyFSpace p →L[ℝ] HarmonicHardySpace p`.
2. **Holomorphic lift & normalized harmonic conjugate**: `Complex.harmonicLift` producing the
   unique holomorphic function $F$ on $\mathbb{D}$ with $\mathrm{Re}\, F = u$ on $\mathbb{D}$,
   $\mathrm{Im}\, F(0) = 0$, and $F = 0$ outside $\mathbb{D}$
   (`Complex.harmonicLift_eq_of_differentiableOn`), together with the normalized harmonic conjugate
   `Complex.harmonicConjugate` ($\widetilde{u}(0) = 0$), its harmonicity on $\mathbb{D}$,
   $\mathbb{R}$-linearity, and `Complex.HarmonicHardySpace.conj`.
3. **Locally uniform continuity — Route 1 (Borel--Carathéodory) & Route 2 (concentric $h^2$
   Parseval isometry)**:
   - Route 1 via unrestricted symmetric Borel--Carathéodory:
     `Complex.tendstoLocallyUniformlyOn_harmonicLift`,
     `Complex.tendstoLocallyUniformlyOn_harmonicConjugate`, and
     `Complex.HarmonicHardySpace.tendstoLocallyUniformlyOn_conj`.
   - Route 2 via the concentric $h^2$ / $H^2$ Parseval identity
     `harmonicRadialMean 2 (harmonicConjugate u) s + (u 0) ^ 2 = harmonicRadialMean 2 u s`
     (`Complex.harmonicRadialMean_two_harmonicConjugate_add_sq`,
     `Complex.harmonicRadialMean_two_harmonicConjugate_le`) and the $H^2$ reproducing-kernel
     interior bound: `Complex.abs_harmonicConjugate_le_of_harmonicRadialMean_two` and
     `Complex.tendstoLocallyUniformlyOn_harmonicConjugate_via_h2`.

## Main declarations

- `Complex.HarmonicHardySpace.baireSpace`, `Complex.HarmonicHardySpace.instContinuousAdd`,
  `Complex.HarmonicHardySpace.instIsTopologicalAddGroup`,
  `Complex.HarmonicHardySpace.instContinuousSMul`, `Complex.HarmonicHardySpace.instT2Space`
- `Complex.HarmonicHardySpace.toSmaller`, `Complex.HarmonicHardySpace.toSmaller_apply`,
  `Complex.HarmonicHardySpace.toSmaller_apply_of_mem`,
  `Complex.HarmonicHardySpace.norm_toSmaller_le`, `Complex.HarmonicHardySpace.toSmaller_refl`,
  `Complex.HarmonicHardySpace.toSmaller_comp`,
  `Complex.HarmonicHardySpace.realPartOfDiskHardy`,
  `Complex.HarmonicHardySpace.realPartOfDiskHardy_apply_of_mem`,
  `Complex.HarmonicHardySpace.norm_realPartOfDiskHardy_le`
- `Complex.harmonicLift`, `Complex.harmonicLift_differentiableOn`,
  `Complex.harmonicLift_re_eq`, `Complex.harmonicLift_im_zero`,
  `Complex.harmonicLift_eq_zero_of_notMem`, `Complex.harmonicLift_eq_of_differentiableOn`
- `Complex.harmonicConjugate`, `Complex.harmonicConjugate_zero_at_zero`,
  `Complex.harmonicOnNhd_harmonicConjugate`, `Complex.harmonicConjugate_eq_im_of_differentiableOn`,
  `Complex.harmonicConjugate_add`, `Complex.harmonicConjugate_neg`,
  `Complex.harmonicConjugate_sub`, `Complex.harmonicConjugate_smul`,
  `Complex.harmonicConjugate_eq_of_eqOn`, `Complex.harmonicConjugate_eq_zero_of_notMem`,
  `Complex.HarmonicHardySpace.conj`
- `Complex.tendstoLocallyUniformlyOn_harmonicLift`,
  `Complex.tendstoLocallyUniformlyOn_harmonicConjugate`,
  `Complex.HarmonicHardySpace.tendstoLocallyUniformlyOn_conj`,
  `Complex.harmonicRadialMean_two_harmonicConjugate_add_sq`,
  `Complex.harmonicRadialMean_two_harmonicConjugate_le`,
  `Complex.harmonicLiftDilateH2`, `Complex.hasSum_taylorCoeff_sq_harmonicLift_dilate`,
  `Complex.abs_harmonicConjugate_le_of_harmonicRadialMean_two`,
  `Complex.tendstoLocallyUniformlyOn_harmonicConjugate_via_h2`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace HarmonicHardySpace

/-! ### Section 1: Baire Property, Topological Vector Space Structure, and Embeddings -/

/-- `HarmonicHardySpace p` is a Baire space (as a complete metric space) for every `0 < p < ∞`. -/
theorem baireSpace (p : ℝ) [Fact (0 < p)] : BaireSpace (HarmonicHardySpace p) :=
  inferInstance

section TopologicalVectorSpace

variable {p : ℝ} [Fact (0 < p)]

private lemma dist_add_add_le (u₁ u₂ v₁ v₂ : HarmonicHardySpace p) :
    dist (u₁ + u₂) (v₁ + v₂) ≤ dist u₁ v₁ + dist u₂ v₂ := by
  have hsub : (u₁ + u₂) - (v₁ + v₂) = (u₁ - v₁) + (u₂ - v₂) := by abel
  rw [dist_def, dist_def, dist_def, hsub]
  split_ifs with hp1
  · exact norm_add_rpow_le hp1.le (u₁ - v₁) (u₂ - v₂)
  · exact norm_add_le_of_one_le (not_lt.mp hp1) (u₁ - v₁) (u₂ - v₂)

/-- Addition on `HarmonicHardySpace p` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (HarmonicHardySpace p) where
  continuous_add := by
    rw [Metric.continuous_iff]
    intro q₀ ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
    have h1 : dist q.1 q₀.1 < ε / 2 := (le_max_left _ _).trans_lt hq
    have h2 : dist q.2 q₀.2 < ε / 2 := (le_max_right _ _).trans_lt hq
    exact (dist_add_add_le q.1 q.2 q₀.1 q₀.2).trans_lt (by linarith)

/-- `HarmonicHardySpace p` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (HarmonicHardySpace p) where
  continuous_add := continuous_add
  continuous_neg := by
    rw [Metric.continuous_iff]
    intro u₀ ε hε
    refine ⟨ε, hε, fun u hu ↦ ?_⟩
    have hsub : (-u) - (-u₀) = u₀ - u := by abel
    simpa only [dist_def, hsub, norm_sub_rev u₀ u] using hu

/-- Real scalar multiplication on `HarmonicHardySpace p` is jointly continuous. -/
instance instContinuousSMul : ContinuousSMul ℝ (HarmonicHardySpace p) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨c₀, u₀⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    set K : ℝ := max 1 ((2 : ℝ) ^ (1 / p - 1))
    have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
    have hbound : ∀ q : ℝ × HarmonicHardySpace p,
        ‖q.1 • q.2 - c₀ • u₀‖ ≤
          K * (|q.1 - c₀| * ‖q.2 - u₀‖ +
            K * (|q.1 - c₀| * ‖u₀‖ + |c₀| * ‖q.2 - u₀‖)) := fun q ↦ by
      have hdecomp : q.1 • q.2 - c₀ • u₀ =
          (q.1 - c₀) • (q.2 - u₀) + ((q.1 - c₀) • u₀ + c₀ • (q.2 - u₀)) := by
        ext z _
        simp only [sub_apply, add_apply, smul_apply]
        ring
      rw [hdecomp]
      calc ‖(q.1 - c₀) • (q.2 - u₀) + ((q.1 - c₀) • u₀ + c₀ • (q.2 - u₀))‖
          ≤ K * (‖(q.1 - c₀) • (q.2 - u₀)‖ + ‖(q.1 - c₀) • u₀ + c₀ • (q.2 - u₀)‖) :=
            norm_add_le_general _ _
        _ ≤ K * (|q.1 - c₀| * ‖q.2 - u₀‖ + K * (|q.1 - c₀| * ‖u₀‖ + |c₀| * ‖q.2 - u₀‖)) := by
            rw [norm_smul]
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hK0
            simpa only [norm_smul] using norm_add_le_general ((q.1 - c₀) • u₀) (c₀ • (q.2 - u₀))
    have ht_c : Tendsto (fun q : ℝ × HarmonicHardySpace p ↦ |q.1 - c₀|)
        (𝓝 (c₀, u₀)) (𝓝 0) := by
      simpa [sub_self] using
        ((continuous_fst.sub (continuous_const (y := c₀))).abs.tendsto (c₀, u₀))
    have ht_u : Tendsto (fun q : ℝ × HarmonicHardySpace p ↦ ‖q.2 - u₀‖)
        (𝓝 (c₀, u₀)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto (c₀, u₀))
    have ht_rhs : Tendsto (fun q : ℝ × HarmonicHardySpace p ↦
        K * (|q.1 - c₀| * ‖q.2 - u₀‖ +
          K * (|q.1 - c₀| * ‖u₀‖ + |c₀| * ‖q.2 - u₀‖))) (𝓝 (c₀, u₀)) (𝓝 0) := by
      have h0 : (0 : ℝ) = K * (0 * 0 + K * (0 * ‖u₀‖ + |c₀| * 0)) := by ring
      rw [h0]
      exact (((ht_c.mul ht_u).add
        (((ht_c.mul_const ‖u₀‖).add (ht_u.const_mul |c₀|)).const_mul K)).const_mul K)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound ht_rhs

/-- `HarmonicHardySpace p` is a Hausdorff topological space. -/
instance instT2Space : T2Space (HarmonicHardySpace p) :=
  inferInstance

end TopologicalVectorSpace

section Embeddings

private lemma radial_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2

private lemma continuous_linearMap_between_of_norm_le {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
    (T : HarmonicHardySpace q →ₗ[ℝ] HarmonicHardySpace p) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : HarmonicHardySpace q, ‖T u‖ ≤ C * ‖u‖) : Continuous T := by
  rw [continuous_iff_continuousAt]; intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id (x := 𝓝 u₀))
  filter_upwards [(Metric.tendsto_nhds.mp hnorm) (ε / (C + 1)) (div_pos hε (by linarith))] with u hu
  have hlt : ‖u - u₀‖ < ε / (C + 1) := by
    simpa only [id_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← map_sub]
  calc ‖T (u - u₀)‖ ≤ C * ‖u - u₀‖ := hbound (u - u₀)
    _ ≤ (C + 1) * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma continuous_linearMap_from_diskHardy_of_norm_le {p : ℝ} [Fact (0 < p)]
    (T : DiskHardyFSpace p →ₗ[ℝ] HarmonicHardySpace p) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : DiskHardyFSpace p, ‖T f‖ ≤ C * ‖f‖) : Continuous T := by
  rw [continuous_iff_continuousAt]; intro f₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  have hnorm := DiskHardyFSpace.tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id (x := 𝓝 f₀))
  filter_upwards [(Metric.tendsto_nhds.mp hnorm) (ε / (C + 1)) (div_pos hε (by linarith))] with f hf
  have hlt : ‖f - f₀‖ < ε / (C + 1) := by
    simpa only [id_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (DiskHardyFSpace.norm_nonneg _)] using hf
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← map_sub]
  calc ‖T (f - f₀)‖ ≤ C * ‖f - f₀‖ := hbound (f - f₀)
    _ ≤ (C + 1) * ‖f - f₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (DiskHardyFSpace.norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma harmonicRadialMean_le_norm_rpow_of_le {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
    (hpq : p ≤ q) (u : HarmonicHardySpace q) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean p u r ≤ ‖u‖ ^ p := by
  have hp0 : 0 < p := Fact.out
  have hq0 : 0 < q := Fact.out
  have hj := harmonicRadialMean_rpow_le_of_le hp0 hpq u.continuousOn hr
  have hq_le : (harmonicRadialMean q u r) ^ (1 / q) ≤ ‖u‖ := by
    calc (harmonicRadialMean q u r) ^ (1 / q)
        ≤ (‖u‖ ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (harmonicRadialMean_nonneg q u r)
            (harmonicRadialMean_le_norm_rpow u hr) (by positivity)
      _ = ‖u‖ := by
          rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hq0.ne', Real.rpow_one]
  calc harmonicRadialMean p u r
      = ((harmonicRadialMean p u r) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (harmonicRadialMean_nonneg p u r), one_div_mul_cancel hp0.ne',
          Real.rpow_one]
    _ ≤ ‖u‖ ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg (harmonicRadialMean_nonneg p u r) _)
          (hj.trans hq_le) hp0.le

/-- Contractive continuous `ℝ`-linear inclusion
`HarmonicHardySpace q →L[ℝ] HarmonicHardySpace p` for `0 < p ≤ q < ∞`. -/
noncomputable def toSmaller {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q) :
    HarmonicHardySpace q →L[ℝ] HarmonicHardySpace p :=
  ContinuousLinearMap.mk
    { toFun := fun u ↦ mkOfHarmonicOnNhd u u.harmonicOnNhd
        (by exact ⟨‖u‖ ^ p, fun _ hr ↦ harmonicRadialMean_le_norm_rpow_of_le hpq u hr⟩)
      map_add' := fun u v ↦ ext fun z hz ↦ by
        simp only [add_apply, mkOfHarmonicOnNhd_apply_of_mem _ _ hz]
      map_smul' := fun c u ↦ ext fun z hz ↦ by
        simp only [RingHom.id_apply, smul_apply, mkOfHarmonicOnNhd_apply_of_mem _ _ hz] }
    (by
      refine continuous_linearMap_between_of_norm_le _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      refine norm_le_of_forall_harmonicRadialMean_le _ (norm_nonneg u) fun r hr ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)).trans_le
        (harmonicRadialMean_le_norm_rpow_of_le hpq u hr)
      rw [mkOfHarmonicOnNhd_apply_of_mem _ _ (radial_mem_ball hr θ)])

@[simp] theorem toSmaller_apply_of_mem {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (u : HarmonicHardySpace q) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    toSmaller hpq u z = u z := by
  dsimp only [toSmaller, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  exact mkOfHarmonicOnNhd_apply_of_mem _ _ hz

/-- Pointwise evaluation of `toSmaller hpq` agrees with `u` everywhere on `ℂ`. -/
theorem toSmaller_apply {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (u : HarmonicHardySpace q) (z : ℂ) : toSmaller hpq u z = u z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact toSmaller_apply_of_mem hpq u hz
  · rw [(toSmaller hpq u).eq_zero_of_notMem hz, u.eq_zero_of_notMem hz]

/-- Contractivity of the harmonic Hardy inclusion `toSmaller`: `‖toSmaller hpq u‖ ≤ ‖u‖`. -/
theorem norm_toSmaller_le {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)] (hpq : p ≤ q)
    (u : HarmonicHardySpace q) : ‖toSmaller hpq u‖ ≤ ‖u‖ := by
  refine norm_le_of_forall_harmonicRadialMean_le (toSmaller hpq u) (norm_nonneg u) fun r hr ↦ ?_
  simpa only [harmonicRadialMean_def, toSmaller_apply] using
    harmonicRadialMean_le_norm_rpow_of_le hpq u hr

/-- Reflexivity of `toSmaller` at equal exponents `p = p`. -/
@[simp] theorem toSmaller_refl (p : ℝ) [Fact (0 < p)] :
    toSmaller (le_rfl : p ≤ p) = ContinuousLinearMap.id ℝ (HarmonicHardySpace p) := by
  ext u z; exact toSmaller_apply le_rfl u z

/-- Transitivity of `toSmaller` under composition for `p ≤ q ≤ r`. -/
theorem toSmaller_comp {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)] [Fact (0 < r)]
    (hpq : p ≤ q) (hqr : q ≤ r) :
    (toSmaller hpq).comp (toSmaller hqr) = toSmaller (hpq.trans hqr) := by
  ext u z; simp only [ContinuousLinearMap.comp_apply, toSmaller_apply]

private lemma harmonicRadialMean_re_le_radialMean {p : ℝ} (hp : 0 < p) (f : DiskHardyFSpace p)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean p (fun z ↦ (f z).re) r ≤ DiskHardySpace.radialMean p f r := by
  rw [harmonicRadialMean_def, DiskHardySpace.radialMean_def]
  have hf_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      f ((r : ℂ) * PolydiscHardyCore.circleChar θ) :=
    f.continuousOn.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (radial_mem_ball hr)
  exact MeasureTheory.integral_mono
    ((((Complex.continuous_re.comp hf_cont).norm).rpow_const
      fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hf_cont.norm.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun θ ↦ Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) hp.le

/-- Taking the real part defines a contractive continuous `ℝ`-linear map
`DiskHardyFSpace p →L[ℝ] HarmonicHardySpace p` for every `0 < p < ∞`. -/
noncomputable def realPartOfDiskHardy (p : ℝ) [Fact (0 < p)] :
    DiskHardyFSpace p →L[ℝ] HarmonicHardySpace p :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦ mkOfHarmonicOnNhd (fun z ↦ (f z).re)
        (by exact fun _ hz ↦ (f.analyticAt hz).harmonicAt_re)
        (by exact ⟨‖f‖ ^ p, fun _ hr ↦
          (harmonicRadialMean_re_le_radialMean Fact.out f hr).trans (f.radialMean_le_norm_rpow hr)⟩)
      map_add' := fun f g ↦ ext fun z hz ↦ by
        simp only [add_apply, mkOfHarmonicOnNhd_apply_of_mem _ _ hz,
          DiskHardyFSpace.add_apply, Complex.add_re]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        simp only [RingHom.id_apply, smul_apply, mkOfHarmonicOnNhd_apply_of_mem _ _ hz,
          DiskHardyFSpace.real_smul_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] }
    (by
      refine continuous_linearMap_from_diskHardy_of_norm_le _ zero_le_one fun f ↦ ?_
      rw [one_mul]
      refine norm_le_of_forall_harmonicRadialMean_le _ (DiskHardyFSpace.norm_nonneg f) fun r hr ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)).trans_le
        ((harmonicRadialMean_re_le_radialMean Fact.out f hr).trans (f.radialMean_le_norm_rpow hr))
      rw [mkOfHarmonicOnNhd_apply_of_mem _ _ (radial_mem_ball hr θ)])

@[simp] theorem realPartOfDiskHardy_apply_of_mem (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : realPartOfDiskHardy p f z = (f z).re := by
  dsimp only [realPartOfDiskHardy, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  exact mkOfHarmonicOnNhd_apply_of_mem _ _ hz

/-- Pointwise evaluation of `realPartOfDiskHardy p f` equals `(f z).re` everywhere on `ℂ`. -/
theorem realPartOfDiskHardy_apply (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) (z : ℂ) :
    realPartOfDiskHardy p f z = (f z).re := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact realPartOfDiskHardy_apply_of_mem p f hz
  · rw [(realPartOfDiskHardy p f).eq_zero_of_notMem hz, f.eq_zero_of_notMem hz, Complex.zero_re]

/-- Taking the real part is a contraction from `DiskHardyFSpace p` to `HarmonicHardySpace p`. -/
theorem norm_realPartOfDiskHardy_le (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) :
    ‖realPartOfDiskHardy p f‖ ≤ ‖f‖ := by
  refine norm_le_of_forall_harmonicRadialMean_le (realPartOfDiskHardy p f)
    (DiskHardyFSpace.norm_nonneg f) fun r hr ↦ ?_
  simpa only [harmonicRadialMean_def, realPartOfDiskHardy_apply] using
    (harmonicRadialMean_re_le_radialMean Fact.out f hr).trans (f.radialMean_le_norm_rpow hr)

end Embeddings

end HarmonicHardySpace

/-! ### Section 2: Holomorphic Lift and Normalized Harmonic Conjugate on the Unit Disc -/

/-- Canonical holomorphic lift of a harmonic function `u : ℂ → ℝ` on `Metric.ball (0 : ℂ) 1`,
normalized by `(harmonicLift u hu 0).im = 0` and extended by `0` outside `Metric.ball (0 : ℂ) 1`. -/
noncomputable def harmonicLift (u : ℂ → ℝ)
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) (z : ℂ) : ℂ :=
  by classical exact
    if z ∈ Metric.ball (0 : ℂ) 1 then
      hu.exists_analyticOnNhd_ball_re_eq.choose z -
        ((hu.exists_analyticOnNhd_ball_re_eq.choose 0).im : ℂ) * Complex.I
    else 0

/-- `harmonicLift u hu` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicLift_differentiableOn {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (harmonicLift u hu) (Metric.ball (0 : ℂ) 1) := by
  classical
  have hG := (hu.exists_analyticOnNhd_ball_re_eq.choose_spec.1).differentiableOn.sub
    (differentiableOn_const (((hu.exists_analyticOnNhd_ball_re_eq.choose 0).im : ℂ) * Complex.I))
  refine hG.congr fun z hz ↦ ?_
  change (if z ∈ Metric.ball (0 : ℂ) 1 then _ else 0) = _
  simp [hz]

@[simp]
theorem harmonicLift_re_eq {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (harmonicLift u hu z).re = u z := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then _ else (0 : ℂ)).re = u z
  simp [hz, hu.exists_analyticOnNhd_ball_re_eq.choose_spec.2 hz]

@[simp]
theorem harmonicLift_im_zero {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) :
    (harmonicLift u hu 0).im = 0 := by
  classical
  change (if (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 then _ else (0 : ℂ)).im = 0
  simp [mem_ball_self zero_lt_one]

@[simp]
theorem harmonicLift_eq_zero_of_notMem {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : harmonicLift u hu z = 0 := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then _ else 0) = 0; simp [hz]

/-- **Uniqueness of the normalized holomorphic lift**: if `G` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `(G z).re = u z` on `Metric.ball (0 : ℂ) 1` and `(G 0).im = 0`, then
`harmonicLift u hu z = G z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonicLift_eq_of_differentiableOn {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, (G z).re = u z) (him : (G 0).im = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, harmonicLift u hu z = G z := by
  intro z hz
  have hre0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, |((harmonicLift u hu - G) w).re| ≤ 0 := fun w hw ↦ by
    simp [harmonicLift_re_eq hu hw, hre w hw]
  have hbc := Complex.norm_le_borelCaratheodory_abs_re_im (_root_.norm_nonneg z)
    (mem_ball_zero_iff.mp hz) ((harmonicLift_differentiableOn hu).sub hG) hre0
    (mem_closedBall_zero_iff.mpr le_rfl)
  simp only [Pi.sub_apply, Complex.sub_im, harmonicLift_im_zero hu, him, sub_self, abs_zero,
    mul_zero, add_zero] at hbc
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbc)

/-- The canonical normalized harmonic conjugate $\widetilde{u}$ of `u : ℂ → ℝ` on
`Metric.ball (0 : ℂ) 1` (equal to `(harmonicLift u hu z).im` when `u` is harmonic on
`Metric.ball (0 : ℂ) 1`, and `0` otherwise). -/
noncomputable def harmonicConjugate (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  by classical exact
    if hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) then
      (harmonicLift u hu z).im else 0

/-- For `u` harmonic on `Metric.ball (0 : ℂ) 1`, `harmonicConjugate u z` equals the imaginary part
of `harmonicLift u hu z`. -/
theorem harmonicConjugate_eq_im_harmonicLift {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    harmonicConjugate u z = (harmonicLift u hu z).im := by
  classical
  change (if h : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) then
      (harmonicLift u h z).im else 0) = (harmonicLift u hu z).im; simp [hu]

/-- Decomposition `harmonicLift u hu z = u z + harmonicConjugate u z * I` on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicLift_eq_add_mul_I {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    harmonicLift u hu z = (u z : ℂ) + (harmonicConjugate u z : ℂ) * Complex.I := by
  rw [harmonicConjugate_eq_im_harmonicLift hu z, ← harmonicLift_re_eq hu hz]
  exact (Complex.re_add_im (harmonicLift u hu z)).symm

@[simp]
theorem harmonicConjugate_zero_at_zero (u : ℂ → ℝ) : harmonicConjugate u 0 = 0 := by
  classical
  unfold harmonicConjugate; split_ifs with hu
  · exact harmonicLift_im_zero hu
  · rfl

@[simp]
theorem harmonicConjugate_eq_zero_of_notMem (u : ℂ → ℝ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : harmonicConjugate u z = 0 := by
  classical
  unfold harmonicConjugate; split_ifs with hu
  · simp [harmonicLift_eq_zero_of_notMem hu hz]
  · rfl

/-- If `u` is harmonic on `Metric.ball (0 : ℂ) 1`, then `harmonicConjugate u` is also harmonic on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_harmonicConjugate {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (harmonicConjugate u) (Metric.ball (0 : ℂ) 1) := by
  rw [show harmonicConjugate u = fun z ↦ (harmonicLift u hu z).im from
    funext (harmonicConjugate_eq_im_harmonicLift hu)]
  exact fun z hz ↦
    ((harmonicLift_differentiableOn hu).analyticAt (Metric.isOpen_ball.mem_nhds hz)).harmonicAt_im

/-- If `f` is holomorphic on `Metric.ball (0 : ℂ) 1` with `(f 0).im = 0`, then the harmonic
conjugate of `w ↦ (f w).re` agrees with `z ↦ (f z).im` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicConjugate_eq_im_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (him : (f 0).im = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, harmonicConjugate (fun w ↦ (f w).re) z = (f z).im := by
  intro z hz
  have hu : InnerProductSpace.HarmonicOnNhd (fun w ↦ (f w).re) (Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦ (hf.analyticAt (Metric.isOpen_ball.mem_nhds hw)).harmonicAt_re
  rw [harmonicConjugate_eq_im_harmonicLift hu z,
    harmonicLift_eq_of_differentiableOn hu hf (fun _ _ ↦ rfl) him z hz]

/-- `harmonicConjugate` depends only on the values of `u` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicConjugate_eq_of_eqOn {u v : ℂ → ℝ}
    (h : Set.EqOn u v (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    harmonicConjugate u z = harmonicConjugate v z := by
  have hiff : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) ↔
      InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1) :=
    ⟨fun hu w hw ↦ (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) h.symm)).mpr (hu w hw),
     fun hv w hw ↦ (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) h)).mpr (hv w hw)⟩
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · by_cases hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)
    · have hv := hiff.mp hu
      rw [harmonicConjugate_eq_im_harmonicLift hu z, harmonicConjugate_eq_im_harmonicLift hv z]
      exact congrArg Complex.im ((harmonicLift_eq_of_differentiableOn hv
        (harmonicLift_differentiableOn hu)
        (fun w hw ↦ (harmonicLift_re_eq hu hw).trans (h hw)) (harmonicLift_im_zero hu) z hz).symm)
    · have hv : ¬InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1) := mt hiff.mpr hu
      classical unfold harmonicConjugate; simp [hu, hv]
  · rw [harmonicConjugate_eq_zero_of_notMem u hz, harmonicConjugate_eq_zero_of_notMem v hz]

/-- Additivity of `harmonicConjugate` for harmonic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicConjugate_add {u v : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    harmonicConjugate (u + v) z = harmonicConjugate u z + harmonicConjugate v z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [harmonicConjugate_eq_im_harmonicLift (hu.add hv) z,
      harmonicConjugate_eq_im_harmonicLift hu z, harmonicConjugate_eq_im_harmonicLift hv z]
    have hEq := harmonicLift_eq_of_differentiableOn (hu.add hv)
      ((harmonicLift_differentiableOn hu).add (harmonicLift_differentiableOn hv))
      (fun w hw ↦ by simp [harmonicLift_re_eq hu hw, harmonicLift_re_eq hv hw])
      (by simp [harmonicLift_im_zero hu, harmonicLift_im_zero hv]) z hz
    rw [hEq, Pi.add_apply, Complex.add_im]
  · simp [harmonicConjugate_eq_zero_of_notMem _ hz]

/-- Negation equivariance of `harmonicConjugate`. -/
theorem harmonicConjugate_neg (u : ℂ → ℝ) (z : ℂ) :
    harmonicConjugate (-u) z = -harmonicConjugate u z := by
  have hiff : InnerProductSpace.HarmonicOnNhd (-u) (Metric.ball (0 : ℂ) 1) ↔
      InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) :=
    ⟨fun h ↦ neg_neg u ▸ h.neg, fun h ↦ h.neg⟩
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · by_cases hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)
    · have hnu := hiff.mpr hu
      rw [harmonicConjugate_eq_im_harmonicLift hnu z, harmonicConjugate_eq_im_harmonicLift hu z]
      have hEq := harmonicLift_eq_of_differentiableOn hnu (harmonicLift_differentiableOn hu).neg
        (fun w hw ↦ by simp [harmonicLift_re_eq hu hw]) (by simp [harmonicLift_im_zero hu]) z hz
      rw [hEq, Pi.neg_apply, Complex.neg_im]
    · have hnu : ¬InnerProductSpace.HarmonicOnNhd (-u) (Metric.ball (0 : ℂ) 1) := mt hiff.mp hu
      classical unfold harmonicConjugate; simp [hu, hnu]
  · simp [harmonicConjugate_eq_zero_of_notMem _ hz]

/-- Subtraction formula for `harmonicConjugate` of harmonic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicConjugate_sub {u v : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    harmonicConjugate (u - v) z = harmonicConjugate u z - harmonicConjugate v z := by
  rw [sub_eq_add_neg, harmonicConjugate_add hu hv.neg, harmonicConjugate_neg, sub_eq_add_neg]

/-- Real scalar homogeneity of `harmonicConjugate`. -/
theorem harmonicConjugate_smul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    harmonicConjugate (c • u) z = c * harmonicConjugate u z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, zero_mul]
      have h0 : InnerProductSpace.HarmonicOnNhd (0 : ℂ → ℝ) (Metric.ball (0 : ℂ) 1) :=
        InnerProductSpace.harmonicOnNhd_const 0
      rw [harmonicConjugate_eq_im_harmonicLift h0 z,
        harmonicLift_eq_of_differentiableOn h0 (differentiableOn_const 0)
          (fun _ _ ↦ Complex.zero_re) Complex.zero_im z hz, Complex.zero_im]
    · have hiff : InnerProductSpace.HarmonicOnNhd (c • u) (Metric.ball (0 : ℂ) 1) ↔
          InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) :=
        ⟨fun h ↦ (inv_smul_smul₀ hc u) ▸ h.const_smul, fun h ↦ h.const_smul⟩
      by_cases hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)
      · have hcu := hiff.mpr hu
        rw [harmonicConjugate_eq_im_harmonicLift hcu z, harmonicConjugate_eq_im_harmonicLift hu z]
        have hEq := harmonicLift_eq_of_differentiableOn hcu
          ((differentiableOn_const (c : ℂ)).mul (harmonicLift_differentiableOn hu))
          (fun w hw ↦ by simp [harmonicLift_re_eq hu hw]) (by simp [harmonicLift_im_zero hu]) z hz
        rw [hEq]; simp
      · have hcu : ¬InnerProductSpace.HarmonicOnNhd (c • u) (Metric.ball (0 : ℂ) 1) :=
          mt hiff.mp hu
        classical unfold harmonicConjugate; simp [hu, hcu]
  · simp [harmonicConjugate_eq_zero_of_notMem _ hz]

namespace HarmonicHardySpace

/-- The normalized harmonic conjugate `u.conj : ℂ → ℝ` of an element `u : HarmonicHardySpace p`. -/
noncomputable def conj {p : ℝ} (u : HarmonicHardySpace p) : ℂ → ℝ := harmonicConjugate u

/-- Definitional expansion of `HarmonicHardySpace.conj`. -/
theorem conj_def {p : ℝ} (u : HarmonicHardySpace p) : u.conj = harmonicConjugate u := rfl

@[simp] theorem conj_zero_at_zero {p : ℝ} (u : HarmonicHardySpace p) : u.conj 0 = 0 :=
  harmonicConjugate_zero_at_zero u

@[simp] theorem conj_eq_zero_of_notMem {p : ℝ} (u : HarmonicHardySpace p) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : u.conj z = 0 :=
  harmonicConjugate_eq_zero_of_notMem u hz

/-- For every `u : HarmonicHardySpace p`, `u.conj` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_conj {p : ℝ} (u : HarmonicHardySpace p) :
    InnerProductSpace.HarmonicOnNhd u.conj (Metric.ball (0 : ℂ) 1) :=
  harmonicOnNhd_harmonicConjugate u.harmonicOnNhd

@[simp] theorem conj_zero {p : ℝ} [Fact (0 < p)] (z : ℂ) : (0 : HarmonicHardySpace p).conj z = 0 :=
  by
    have h0 : ((0 : HarmonicHardySpace p) : ℂ → ℝ) = 0 := rfl
    rw [conj_def, h0]
    simpa only [zero_smul, zero_mul] using harmonicConjugate_smul 0 (0 : ℂ → ℝ) z

@[simp] theorem conj_add {p : ℝ} [Fact (0 < p)] (u v : HarmonicHardySpace p) (z : ℂ) :
    (u + v).conj z = u.conj z + v.conj z := harmonicConjugate_add u.harmonicOnNhd v.harmonicOnNhd z

@[simp] theorem conj_neg {p : ℝ} (u : HarmonicHardySpace p) (z : ℂ) : (-u).conj z = -u.conj z :=
  harmonicConjugate_neg u z

@[simp] theorem conj_sub {p : ℝ} [Fact (0 < p)] (u v : HarmonicHardySpace p) (z : ℂ) :
    (u - v).conj z = u.conj z - v.conj z := harmonicConjugate_sub u.harmonicOnNhd v.harmonicOnNhd z

@[simp] theorem conj_smul {p : ℝ} (c : ℝ) (u : HarmonicHardySpace p) (z : ℂ) :
    (c • u).conj z = c * u.conj z := harmonicConjugate_smul c u z

end HarmonicHardySpace

/-! ### Section 3: Continuity Route 1 — Unrestricted Borel--Carathéodory -/

/-- **Locally uniform continuity of `harmonicLift`**: if harmonic functions `u i` converge locally
uniformly on `Metric.ball (0 : ℂ) 1` to a harmonic function `v` along `l`, then their normalized
holomorphic lifts `harmonicLift (u i) (hu i)` converge locally uniformly on
`Metric.ball (0 : ℂ) 1` to `harmonicLift v hv`. -/
theorem tendstoLocallyUniformlyOn_harmonicLift {ι : Type*} {l : Filter ι}
    {u : ι → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ i, InnerProductSpace.HarmonicOnNhd (u i) (Metric.ball (0 : ℂ) 1))
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (huv : TendstoLocallyUniformlyOn u v l (Metric.ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn (fun i ↦ harmonicLift (u i) (hu i)) (harmonicLift v hv) l
      (Metric.ball (0 : ℂ) 1) :=
  Complex.tendstoLocallyUniformlyOn_filter_of_re zero_lt_one
    (Eventually.of_forall fun i ↦ harmonicLift_differentiableOn (hu i))
    (harmonicLift_differentiableOn hv)
    ((huv.congr fun i _ hz ↦ (harmonicLift_re_eq (hu i) hz).symm).congr_right fun _ hz ↦
      (harmonicLift_re_eq hv hz).symm)
    (by simp only [harmonicLift_im_zero, tendsto_const_nhds])

/-- **Locally uniform continuity of `harmonicConjugate` (Route 1, Borel--Carathéodory)**: if
`u i → v` locally uniformly on `Metric.ball (0 : ℂ) 1` along `l`, `u i` are eventually harmonic on
`Metric.ball (0 : ℂ) 1`, and `v` is harmonic on `Metric.ball (0 : ℂ) 1`, then
`harmonicConjugate (u i) → harmonicConjugate v` locally uniformly on `Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_harmonicConjugate {ι : Type*} {l : Filter ι}
    {u : ι → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ᶠ i in l, InnerProductSpace.HarmonicOnNhd (u i) (Metric.ball (0 : ℂ) 1))
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (huv : TendstoLocallyUniformlyOn u v l (Metric.ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn (fun i ↦ harmonicConjugate (u i)) (harmonicConjugate v) l
      (Metric.ball (0 : ℂ) 1) := by
  classical
  set F : ι → ℂ → ℂ := fun i ↦
    if hi : InnerProductSpace.HarmonicOnNhd (u i) (Metric.ball (0 : ℂ) 1) then
      harmonicLift (u i) hi else 0
  have hF_diff : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (Metric.ball (0 : ℂ) 1) :=
    hu.mono fun i hi ↦ by
      change DifferentiableOn ℂ (if h : _ then harmonicLift (u i) h else 0) _
      rw [dite_eq_left hi]; exact harmonicLift_differentiableOn hi
  have hF_re : TendstoLocallyUniformlyOn (fun i z ↦ (F i z).re)
      (fun z ↦ (harmonicLift v hv z).re) l (Metric.ball (0 : ℂ) 1) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε x hx
    obtain ⟨t, ht, hlim⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp huv) ε hε x hx
    refine ⟨t ∩ Metric.ball (0 : ℂ) 1,
      Filter.inter_mem ht (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx)), ?_⟩
    filter_upwards [hu, hlim] with i hi hlim_i y ⟨hyt, hyb⟩
    have hFi : (F i y).re = u i y := by
      change ((if h : _ then harmonicLift (u i) h else 0) y).re = u i y
      rw [dite_eq_left hi, harmonicLift_re_eq hi hyb]
    rw [harmonicLift_re_eq hv hyb, hFi]; exact hlim_i y hyt
  have hF_im0 : ∀ i, (F i 0).im = 0 := fun i ↦ by
    dsimp only [F]; split_ifs with hi
    · exact harmonicLift_im_zero hi
    · exact Complex.zero_im
  have hF_lim := Complex.tendstoLocallyUniformlyOn_filter_of_re zero_lt_one hF_diff
    (harmonicLift_differentiableOn hv) hF_re
    (by simp only [hF_im0, harmonicLift_im_zero hv, tendsto_const_nhds])
  refine ((Complex.uniformContinuous_im.comp_tendstoLocallyUniformlyOn hF_lim).congr
    fun i z _ ↦ ?_).congr_right fun z _ ↦ (harmonicConjugate_eq_im_harmonicLift hv z).symm
  change (F i z).im = harmonicConjugate (u i) z
  dsimp only [F]; split_ifs with hi
  · exact (harmonicConjugate_eq_im_harmonicLift hi z).symm
  · unfold harmonicConjugate; simp [hi]

namespace HarmonicHardySpace

/-- **Locally uniform continuity of `HarmonicHardySpace.conj` on `Metric.ball (0 : ℂ) 1`**:
convergence `U i → u` in `HarmonicHardySpace p` (`0 < p < ∞`) implies locally uniform convergence
`(U i).conj → u.conj` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_conj {p : ℝ} [Fact (0 < p)] {ι : Type*} {l : Filter ι}
    {U : ι → HarmonicHardySpace p} {u : HarmonicHardySpace p} (hU : Tendsto U l (𝓝 u)) :
    TendstoLocallyUniformlyOn (fun i z ↦ (U i).conj z) u.conj l (Metric.ball (0 : ℂ) 1) :=
  tendstoLocallyUniformlyOn_harmonicConjugate (Eventually.of_forall fun i ↦ (U i).harmonicOnNhd)
    u.harmonicOnNhd (tendstoLocallyUniformlyOn_of_tendsto hU)

end HarmonicHardySpace

/-! ### Section 4: Continuity Route 2 — Concentric $h^2$ Parseval Isometry -/

private lemma mul_circleChar_mem_ball {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (θ : AddCircle (1 : ℝ)) : (s : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hs.2

private lemma mul_mul_circleChar_mem_closedBall {R ρ : ℝ} (hR0 : 0 ≤ R) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (θ : AddCircle (1 : ℝ)) :
    (R : ℂ) * ((ρ : ℂ) * PolydiscHardyCore.circleChar θ) ∈ Metric.closedBall (0 : ℂ) R := by
  rw [mem_closedBall_zero_iff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hR0, Real.norm_of_nonneg hρ.1, PolydiscHardyCore.norm_circleChar, mul_one]
  exact mul_le_of_le_one_right hR0 hρ.2.le

private lemma integrable_abs_sq_radial {w : ℂ → ℝ}
    (hw : ContinuousOn w (Metric.ball (0 : ℂ) 1)) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun θ : AddCircle (1 : ℝ) ↦
      |w ((s : ℂ) * PolydiscHardyCore.circleChar θ)| ^ (2 : ℝ))
      PolydiscHardyCore.unitCircleMeasure :=
  (((hw.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (mul_circleChar_mem_ball hs)).norm).rpow_const fun _ ↦
      Or.inr zero_le_two).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_unitCircleMeasure_eq_circleAverage (g : ℂ → ℝ) (s : ℝ) :
    ∫ θ, g ((s : ℂ) * PolydiscHardyCore.circleChar θ)
      ∂PolydiscHardyCore.unitCircleMeasure = Real.circleAverage g 0 s := by
  let hfact1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ)) g 0 s
  rw [← PolydiscHardyCore.unitCircleMeasure_def] at h
  have hcoe : ∀ θ : AddCircle (1 : ℝ),
      (AddCircle.toCircle θ : ℂ) = PolydiscHardyCore.circleChar θ := fun θ ↦ by
    induction θ using QuotientAddGroup.induction_on with
    | H x =>
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, PolydiscHardyCore.circleChar_coe_real]
      congr 1; push_cast; ring
  simpa only [add_zero, hcoe] using h

/-- **Concentric $h^2$ Parseval isometry**: for every harmonic function `u` on
`Metric.ball (0 : ℂ) 1` and every radius `s ∈ Set.Ico (0 : ℝ) 1`,
`harmonicRadialMean 2 (harmonicConjugate u) s + (u 0) ^ 2 = harmonicRadialMean 2 u s`. -/
theorem harmonicRadialMean_two_harmonicConjugate_add_sq {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean 2 (harmonicConjugate u) s + (u 0) ^ 2 = harmonicRadialMean 2 u s := by
  set F : ℂ → ℂ := harmonicLift u hu
  set h : ℂ → ℝ := fun z ↦ (F z ^ 2).re
  have hF_sq : DifferentiableOn ℂ (fun z ↦ F z ^ 2) (Metric.ball (0 : ℂ) 1) :=
    (harmonicLift_differentiableOn hu).pow 2
  have hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.closedBall (0 : ℂ) |s|) := by
    rw [abs_of_nonneg hs.1]
    exact fun z hz ↦ (hF_sq.analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hs.2 hz))).harmonicAt_re
  have hmv : Real.circleAverage h 0 s = (u 0) ^ 2 := by
    rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq hh_harm]; dsimp only [h, F]
    rw [harmonicLift_eq_add_mul_I hu (mem_ball_self zero_lt_one), harmonicConjugate_zero_at_zero]
    simp [sq]
  rw [← integral_unitCircleMeasure_eq_circleAverage] at hmv
  have hpt : ∀ θ : AddCircle (1 : ℝ), h ((s : ℂ) * PolydiscHardyCore.circleChar θ) =
      |u ((s : ℂ) * PolydiscHardyCore.circleChar θ)| ^ (2 : ℝ) -
        |harmonicConjugate u ((s : ℂ) * PolydiscHardyCore.circleChar θ)| ^ (2 : ℝ) := fun θ ↦ by
    dsimp only [h, F]
    rw [harmonicLift_eq_add_mul_I hu (mul_circleChar_mem_ball hs θ), Real.rpow_two,
      Real.rpow_two, sq_abs, sq_abs]; simp [sq, Complex.mul_re]
  simp_rw [hpt] at hmv
  rw [MeasureTheory.integral_sub (integrable_abs_sq_radial hu.continuousOn hs)
    (integrable_abs_sq_radial (harmonicOnNhd_harmonicConjugate hu).continuousOn hs),
    ← harmonicRadialMean_def, ← harmonicRadialMean_def] at hmv
  linarith

/-- Concentric $h^2$ contraction of `harmonicConjugate`: for every harmonic `u` on
`Metric.ball (0 : ℂ) 1` and `s ∈ Set.Ico (0 : ℝ) 1`,
`harmonicRadialMean 2 (harmonicConjugate u) s ≤ harmonicRadialMean 2 u s`. -/
theorem harmonicRadialMean_two_harmonicConjugate_le {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean 2 (harmonicConjugate u) s ≤ harmonicRadialMean 2 u s := by
  linarith [harmonicRadialMean_two_harmonicConjugate_add_sq hu hs, sq_nonneg (u 0)]

private lemma differentiableOn_harmonicLift_dilate {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ harmonicLift u hu ((R : ℂ) * z)) (Metric.ball (0 : ℂ) 1) :=
  (harmonicLift_differentiableOn hu).comp
    ((differentiable_const (R : ℂ)).mul differentiable_id).differentiableOn fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0]
      exact (mul_le_of_le_one_right hR0 (mem_ball_zero_iff.mp hz).le).trans_lt hR1

/-- Dilated normalized holomorphic lift `z ↦ harmonicLift u hu (R * z)` bundled in
`DiskHardySpace 2` for `0 ≤ R < 1`. -/
noncomputable def harmonicLiftDilateH2 {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) : DiskHardySpace 2 :=
  DiskHardySpace.mkOfDifferentiableOn (fun z : ℂ ↦ harmonicLift u hu ((R : ℂ) * z))
    (by exact differentiableOn_harmonicLift_dilate hu hR0 hR1)
    (by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
        ((harmonicLift_differentiableOn hu).continuousOn.mono (Metric.closedBall_subset_ball hR1))
      refine (DiskHardySpace.satisfiesHardyBound_iff 2 _).mpr ⟨(|M| + 1) ^ (2 : ℝ), fun ρ hρ ↦ ?_⟩
      rw [DiskHardySpace.radialMean_def]
      have hhd := (differentiableOn_harmonicLift_dilate hu hR0 hR1).continuousOn
      have hrad := (continuous_const (y := (ρ : ℂ))).mul PolydiscHardyCore.continuous_circleChar
      have hcont := (((hhd.comp_continuous hrad (mul_circleChar_mem_ball hρ)).norm).rpow_const
        fun _ ↦ Or.inr zero_le_two)
      calc ∫ θ, ‖harmonicLift u hu ((R : ℂ) * ((ρ : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ (2 : ℝ)
              ∂PolydiscHardyCore.unitCircleMeasure
          ≤ ∫ _ : AddCircle (1 : ℝ), (|M| + 1) ^ (2 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure :=
            MeasureTheory.integral_mono
              (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun θ ↦ Real.rpow_le_rpow (_root_.norm_nonneg _)
                ((hM _ (mul_mul_circleChar_mem_closedBall hR0 hρ θ)).trans
                  (by linarith [le_abs_self M])) zero_le_two
        _ = (|M| + 1) ^ (2 : ℝ) := by simp [MeasureTheory.probReal_univ])

@[simp] theorem harmonicLiftDilateH2_apply_of_mem {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    harmonicLiftDilateH2 hu hR0 hR1 z = harmonicLift u hu ((R : ℂ) * z) :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

private lemma norm_sq_harmonicLiftDilateH2 {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ‖harmonicLiftDilateH2 hu hR0 hR1‖ ^ 2 = 2 * harmonicRadialMean 2 u R - (u 0) ^ 2 := by
  set FR : DiskHardySpace 2 := harmonicLiftDilateH2 hu hR0 hR1
  set F : ℂ → ℂ := harmonicLift u hu
  have ht1 : Tendsto (fun ρ : ℝ ↦ DiskHardySpace.radialMean 2 FR ρ) (𝓝[<] 1) (𝓝 (‖FR‖ ^ 2)) := by
    simpa only [Real.rpow_two] using DiskHardySpace.tendsto_radialMean FR
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((harmonicLift_differentiableOn hu).continuousOn.mono (Metric.closedBall_subset_ball hR1))
  have ht2 : Tendsto (fun ρ : ℝ ↦ DiskHardySpace.radialMean 2 FR ρ)
      (𝓝[<] (1 : ℝ)) (𝓝 (DiskHardySpace.radialMean 2 F R)) := by
    simp_rw [DiskHardySpace.radialMean_def]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : AddCircle (1 : ℝ) ↦ (|M| + 1) ^ (2 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      exact (((FR.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (mul_circleChar_mem_ball ⟨hρ0.le, hρ1⟩)).norm).rpow_const
        fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      refine Eventually.of_forall fun θ ↦ ?_
      have hFR_eq : FR ((ρ : ℂ) * PolydiscHardyCore.circleChar θ) =
          F ((R : ℂ) * ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)) :=
        harmonicLiftDilateH2_apply_of_mem hu hR0 hR1 (mul_circleChar_mem_ball ⟨hρ0.le, hρ1⟩ θ)
      rw [hFR_eq, Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      exact Real.rpow_le_rpow (_root_.norm_nonneg _)
        ((hM _ (mul_mul_circleChar_mem_closedBall hR0 ⟨hρ0.le, hρ1⟩ θ)).trans
          (by linarith [le_abs_self M])) zero_le_two
    · refine Eventually.of_forall fun θ ↦ ?_
      have hcF : ContinuousAt F ((R : ℂ) * PolydiscHardyCore.circleChar θ) :=
        ((harmonicLift_differentiableOn hu).analyticAt
          (Metric.isOpen_ball.mem_nhds (mul_circleChar_mem_ball ⟨hR0, hR1⟩ θ))).continuousAt
      have hcont_at : ContinuousAt
          (fun ρ : ℝ ↦ ‖F ((R : ℂ) * ((ρ : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ (2 : ℝ)) 1 :=
        ((hcF.comp_of_eq
          (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)).continuousAt
          (by simp)).norm).rpow_const (Or.inr zero_le_two)
      refine ((hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).trans (by simp)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      dsimp only [FR, F]
      rw [harmonicLiftDilateH2_apply_of_mem hu hR0 hR1 (mul_circleChar_mem_ball ⟨hρ0.le, hρ1⟩ θ)]
  have hnorm_eq : ‖FR‖ ^ 2 = DiskHardySpace.radialMean 2 F R := tendsto_nhds_unique ht1 ht2
  have hsum_means : DiskHardySpace.radialMean 2 F R =
      harmonicRadialMean 2 u R + harmonicRadialMean 2 (harmonicConjugate u) R := by
    rw [DiskHardySpace.radialMean_def, harmonicRadialMean_def, harmonicRadialMean_def,
      ← MeasureTheory.integral_add (integrable_abs_sq_radial hu.continuousOn ⟨hR0, hR1⟩)
        (integrable_abs_sq_radial (harmonicOnNhd_harmonicConjugate hu).continuousOn ⟨hR0, hR1⟩)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F]
    rw [harmonicLift_eq_add_mul_I hu (mul_circleChar_mem_ball ⟨hR0, hR1⟩ θ), Real.rpow_two,
      Real.rpow_two, Real.rpow_two, Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]
    simp [sq]
  rw [hnorm_eq, hsum_means]
  linarith [harmonicRadialMean_two_harmonicConjugate_add_sq hu ⟨hR0, hR1⟩]

/-- **Concentric $H^2$ Taylor--Parseval series for `harmonicRadialMean 2 u` and
`harmonicConjugate u`**: for `u` harmonic on `Metric.ball (0 : ℂ) 1` and `s ∈ Set.Ico (0 : ℝ) 1`,
the squared Taylor coefficients of `harmonicLiftDilateH2 hu hs.1 hs.2` sum to
`2 * harmonicRadialMean 2 u s - (u 0) ^ 2`. -/
theorem hasSum_taylorCoeff_sq_harmonicLift_dilate {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    HasSum
      (fun n : ℕ ↦ ‖DiskHardySpace.taylorCoeffCLM 2 n (harmonicLiftDilateH2 hu hs.1 hs.2)‖ ^ 2)
      (2 * harmonicRadialMean 2 u s - (u 0) ^ 2) := by
  rw [← norm_sq_harmonicLiftDilateH2 hu hs.1 hs.2]
  exact DiskHardySpace.parseval_diskHardySpace_two (harmonicLiftDilateH2 hu hs.1 hs.2)

/-- **Interior $h^2$ reproducing-kernel bound on `harmonicConjugate`**: for `0 ≤ r < R < 1`,
`u` harmonic on `Metric.ball (0 : ℂ) 1`, and `z ∈ Metric.closedBall (0 : ℂ) r`,
`|harmonicConjugate u z| ≤
  (1 - (r / R) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * harmonicRadialMean 2 u R)`. -/
theorem abs_harmonicConjugate_le_of_harmonicRadialMean_two {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hR1 : R < 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    |harmonicConjugate u z| ≤
      (1 - (r / R) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * harmonicRadialMean 2 u R) := by
  have hR0 : 0 < R := hr0.trans_lt hrR
  set FR : DiskHardySpace 2 := harmonicLiftDilateH2 hu hR0.le hR1
  set ζ : ℂ := z / (R : ℂ)
  have hζ_norm : ‖ζ‖ ≤ r / R := by
    dsimp [ζ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hz) hR0.le
  have hrR_div : r / R < 1 := (div_lt_one hR0).mpr hrR
  have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ_norm.trans_lt hrR_div)
  have hRζ : (R : ℂ) * ζ = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hR0.ne')
  have hFR_ζ : FR ζ = harmonicLift u hu z := by
    rw [harmonicLiftDilateH2_apply_of_mem hu hR0.le hR1 hζ_ball, hRζ]
  have hker := DiskHardySpace.norm_apply_le_two FR hζ_ball
  rw [hFR_ζ] at hker
  have h1_sub_pos : 0 < 1 - (r / R) ^ 2 := by nlinarith [div_nonneg hr0 hR0.le, hrR_div]
  have h1_sub_le : 1 - (r / R) ^ 2 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [_root_.norm_nonneg ζ, hζ_norm]
  have hrpow_le : (1 - ‖ζ‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - (r / R) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg h1_sub_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1_sub_pos _)
      (Real.rpow_le_rpow h1_sub_pos.le h1_sub_le (by positivity))
  have hnorm_FR : ‖FR‖ ≤ Real.sqrt (2 * harmonicRadialMean 2 u R) := by
    rw [← Real.sqrt_sq (norm_nonneg FR)]
    exact Real.sqrt_le_sqrt
      (by linarith [norm_sq_harmonicLiftDilateH2 hu hR0.le hR1, sq_nonneg (u 0)])
  calc |harmonicConjugate u z|
      = |(harmonicLift u hu z).im| := by rw [harmonicConjugate_eq_im_harmonicLift hu z]
    _ ≤ ‖harmonicLift u hu z‖ := Complex.abs_im_le_norm _
    _ ≤ (1 - ‖ζ‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖FR‖ := hker
    _ ≤ (1 - (r / R) ^ 2) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * harmonicRadialMean 2 u R) :=
        mul_le_mul hrpow_le hnorm_FR (norm_nonneg FR) (by positivity)

/-- **Locally uniform continuity of `harmonicConjugate` (Route 2, concentric $h^2$ Parseval
isometry)**: proved purely from the concentric $h^2$ isometry
`harmonicRadialMean_two_harmonicConjugate_add_sq` and the $H^2$ reproducing-kernel interior bound
`abs_harmonicConjugate_le_of_harmonicRadialMean_two`, without Borel--Carathéodory. -/
theorem tendstoLocallyUniformlyOn_harmonicConjugate_via_h2 {ι : Type*} {l : Filter ι}
    {u : ι → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ᶠ i in l, InnerProductSpace.HarmonicOnNhd (u i) (Metric.ball (0 : ℂ) 1))
    (hv : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (huv : TendstoLocallyUniformlyOn u v l (Metric.ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn (fun i ↦ harmonicConjugate (u i)) (harmonicConjugate v) l
      (Metric.ball (0 : ℂ) 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2
  set R : ℝ := (r + 1) / 2
  have hz₀_r : ‖z₀‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz₀]
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz₀]
  have hr0 : 0 ≤ r := le_trans (_root_.norm_nonneg z₀) hz₀_r.le
  have hrR : r < R := by dsimp [R]; linarith
  have hR0 : 0 ≤ R := hr0.trans hrR.le
  have hR1 : R < 1 := by dsimp [R]; linarith
  set K : ℝ := (1 - (r / R) ^ 2) ^ (-(1 / 2 : ℝ))
  have hK_pos : 0 < K := by
    dsimp [K]
    have hdiv : r / R < 1 := (div_lt_one (hr0.trans_lt hrR)).mpr hrR
    exact Real.rpow_pos_of_pos (by nlinarith [div_nonneg hr0 (hr0.trans_lt hrR).le]) _
  set δ : ℝ := ε / (4 * (K + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hunif_R : TendstoUniformlyOn u v l (Metric.closedBall (0 : ℂ) R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp huv
      (Metric.closedBall (0 : ℂ) R) (Metric.closedBall_subset_ball hR1)
      (isCompact_closedBall (0 : ℂ) R)
  refine ⟨Metric.ball (0 : ℂ) r,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_r)), ?_⟩
  filter_upwards [hu, (Metric.tendstoUniformlyOn_iff.mp hunif_R) δ hδ_pos] with i hui hδi z hz
  have hmean_le : harmonicRadialMean 2 (u i - v) R ≤ δ ^ 2 := by
    rw [harmonicRadialMean_def]
    calc ∫ θ, |(u i - v) ((R : ℂ) * PolydiscHardyCore.circleChar θ)| ^ (2 : ℝ)
            ∂PolydiscHardyCore.unitCircleMeasure
        ≤ ∫ _ : AddCircle (1 : ℝ), δ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure :=
          MeasureTheory.integral_mono
            (integrable_abs_sq_radial (hui.sub hv).continuousOn ⟨hR0, hR1⟩)
            (integrable_const _) fun θ ↦ by
              have hmem : (R : ℂ) * PolydiscHardyCore.circleChar θ ∈
                  Metric.closedBall (0 : ℂ) R := by
                rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0,
                  PolydiscHardyCore.norm_circleChar, mul_one]
              have hdist := hδi _ hmem
              rw [Real.dist_eq, abs_sub_comm] at hdist; rw [Real.rpow_two]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (by simpa only [Pi.sub_apply] using hdist.le) 2
      _ = δ ^ 2 := by simp [MeasureTheory.probReal_univ]
  have hbd := abs_harmonicConjugate_le_of_harmonicRadialMean_two (hui.sub hv) hr0 hrR hR1
    (Metric.ball_subset_closedBall hz)
  have hsqrt_le : Real.sqrt (2 * harmonicRadialMean 2 (u i - v) R) ≤ 2 * δ := by
    rw [← Real.sqrt_sq (mul_nonneg zero_le_two hδ_pos.le)]
    exact Real.sqrt_le_sqrt (by nlinarith [hmean_le, sq_nonneg δ])
  rw [harmonicConjugate_sub hui hv z] at hbd; rw [Real.dist_eq, abs_sub_comm]
  calc |harmonicConjugate (u i) z - harmonicConjugate v z|
      ≤ K * Real.sqrt (2 * harmonicRadialMean 2 (u i - v) R) := hbd
    _ ≤ (K + 1) * (2 * δ) := mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    _ = ε / 2 := by dsimp [δ]; field_simp [show K + 1 ≠ 0 by linarith]; norm_num
    _ < ε := half_lt_self hε

end Complex
