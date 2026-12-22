module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiLp
public import TauCeti.Analysis.Complex.Pompeiu.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.Local.Morrey
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Cauchy Transform on `L^p_c(ℂ)` and Principal `L^p` Beltrami Representation

This module establishes the `L^p` mapping and Sobolev properties of the planar Cauchy transform on
compactly supported data, and derives the principal `L^p` Cauchy representation of every compact
Beltrami solution:

1. **Cauchy transform on `L^p_c(ℂ)`** (`Complex.exists_norm_cauchyTransform_le_of_memLp`,
   `Complex.continuous_cauchyTransform_of_memLp_sb`,
   `Complex.hasWeakFDerivOn_cauchyTransform_of_memLp`,
   `Complex.hasWeakConjWirtingerDerivOn_cauchyTransform_of_memLp`,
   `Complex.exists_dist_cauchyTransform_le_of_memLp`).
2. **Principal `L^p` representation of compact Beltrami solutions**
   (`Complex.IsCompactBeltramiSolution.exists_memLp_representation`): every compact Beltrami
   solution `ρ` has `∂̄ρ ∈ L^p(ℂ)` for some `2 < p < 4` with `k * ‖beurlingLp p‖ < 1`, belongs to
   `W^{1,p}_loc(ℂ)`, and satisfies `ρ z = z + cauchyTransform (∂̄ρ) z` everywhere and
   `∂̄ρ = μ * (1 + beurlingLp p (∂̄ρ))` almost everywhere.
-/

public section

noncomputable section

namespace Complex

open MeasureTheory Metric Set Filter TopologicalSpace Bornology
open scoped ComplexConjugate ContDiff Distributions ENNReal NNReal Real Topology
  Convolution FourierTransform SchwartzMap

/-! ### Section 1: Cauchy transform on compactly supported `L^p` data -/

section CauchyTransformLp

/-- Assemble the real-linear derivative `v ↦ a * v + b * conj v` from Wirtinger derivatives `a` and
`b`. -/
@[expose]
def wirtingerFDeriv (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ a) +
    (ContinuousLinearMap.mul ℝ ℂ b).comp Complex.conjCLE.toContinuousLinearMap

@[simp]
lemma wirtingerFDeriv_apply (a b v : ℂ) : wirtingerFDeriv a b v = a * v + b * conj v := rfl

private lemma wirtingerFDeriv_eq_wirtingerPartsCLM (a b : ℂ) :
    wirtingerFDeriv a b = TauCeti.wirtingerPartsCLM a b := by
  ext v
  simp [wirtingerFDeriv_apply, TauCeti.wirtingerPartsCLM_apply, mul_comm]

lemma wirtingerFDeriv_eq_fderiv (u : ℂ → ℂ) (z : ℂ) :
    wirtingerFDeriv (planarWirtingerDeriv u z) (planarWirtingerDerivBar u z) = fderiv ℝ u z := by
  rw [wirtingerFDeriv_eq_wirtingerPartsCLM, planarWirtingerDeriv_apply,
    planarWirtingerDerivBar_apply, TauCeti.fderiv_eq_wirtingerPartsCLM]

private lemma conjExponent_lt_two {p : ℝ≥0∞} (hp : 2 < p) : p.conjExponent < 2 := by
  have hp1 : 1 < p := ((by norm_num : (1 : ℝ≥0∞) < 2)).trans hp
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  rw [ENNReal.holderConjugate_iff] at hconj
  by_contra hge
  push Not at hge
  have h1 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
  have h2 : p.conjExponent⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 hge
  have hsum : p⁻¹ + p.conjExponent⁻¹ < (2 : ℝ≥0∞)⁻¹ + 2⁻¹ :=
    ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.2 (by positivity)) h1 h2
  rw [hconj, ENNReal.inv_two_add_inv_two] at hsum
  exact lt_irrefl 1 hsum

/-- A compactly supported `L^p` function (`1 ≤ p`) is integrable on `ℂ`. -/
lemma integrable_of_memLp_of_support_subset {p : ℝ≥0∞} (hp1 : 1 ≤ p) {h : ℂ → ℂ} {r : ℝ}
    (hh : MemLp h p volume) (hsupp : Function.support h ⊆ closedBall 0 r) :
    Integrable h volume := by
  let _ : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h1 : IntegrableOn h (closedBall 0 r) volume :=
    (hh.mono_measure Measure.restrict_le_self).integrable hp1
  refine (integrable_indicator_iff isClosed_closedBall.measurableSet).2 h1 |>.congr
    (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ closedBall 0 r
  · exact indicator_of_mem hz h
  · rw [indicator_of_notMem hz, Function.notMem_support.1 fun h' ↦ hz (hsupp h')]

/-- Uniform `L^∞` bound for the Cauchy transform of `L^p` data (`2 < p < ∞`) supported in
`closedBall 0 r`. -/
theorem exists_norm_cauchyTransform_le_of_memLp {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ → ℂ, MemLp h p volume → Function.support h ⊆ closedBall 0 r →
      ∀ w : ℂ, ‖TauCeti.cauchyTransform h w‖ ≤ C * (eLpNorm h p volume).toReal := by
  have hp1 : 1 < p := ((by norm_num : (1 : ℝ≥0∞) < 2)).trans hp
  have hq_lt2 : p.conjExponent < 2 := conjExponent_lt_two hp
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  set Kq : ℝ := (eLpNorm (TauCeti.truncatedCauchyKernel (3 * r)) p.conjExponent volume).toReal
  set Vq : ℝ := (volume (closedBall (0 : ℂ) r)).toReal ^ (1 - 1 / p.toReal)
  set C : ℝ := π⁻¹ * Kq + π⁻¹ * r⁻¹ * Vq + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun h hh hsupp w ↦ ?_⟩
  by_cases hw : ‖w‖ ≤ 2 * r
  · -- Inside `closedBall 0 (2 * r)`, use the fixed-disc pointwise bound.
    have hw_mem : w ∈ closedBall (0 : ℂ) (2 * r) := by simpa [mem_closedBall_zero_iff] using hw
    have hnorm_le := TauCeti.norm_cauchyTransform_le hq_lt2 hh hsupp hw_mem
    have hr3 : r + 2 * r = 3 * r := by ring
    rw [hr3] at hnorm_le
    calc ‖TauCeti.cauchyTransform h w‖
        ≤ π⁻¹ * Kq * (eLpNorm h p volume).toReal := hnorm_le
      _ ≤ C * (eLpNorm h p volume).toReal := by
          gcongr
          dsimp [C]
          have : 0 ≤ π⁻¹ * r⁻¹ * Vq := by positivity
          linarith
  · -- Outside `closedBall 0 (2 * r)`, use the `O(1 / ‖w‖)` decay bound and `L¹ ≤ Vq * L^p`.
    push Not at hw
    have hi : Integrable h volume := integrable_of_memLp_of_support_subset hp1.le hh hsupp
    have hdecay := TauCeti.norm_mul_norm_cauchyTransform_le hsupp hi hw.le
    have hw_pos : 0 < ‖w‖ := (by positivity : (0 : ℝ) < 2 * r).trans hw
    have hnorm_le : ‖TauCeti.cauchyTransform h w‖ ≤ π⁻¹ * r⁻¹ * ∫ z, ‖h z‖ := by
      have h1 : ‖TauCeti.cauchyTransform h w‖ ≤ (2 * π⁻¹ * ∫ z, ‖h z‖) / ‖w‖ :=
        (le_div_iff₀' hw_pos).2 hdecay
      have h2 : (2 * π⁻¹ * ∫ z, ‖h z‖) / ‖w‖ ≤ (2 * π⁻¹ * ∫ z, ‖h z‖) / (2 * r) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hw.le
      refine h1.trans (h2.trans_eq ?_)
      field_simp
    have hL1_le : ∫ z, ‖h z‖ ≤ Vq * (eLpNorm h p volume).toReal := by
      have hset : ∫ z, ‖h z‖ = ∫ z in closedBall (0 : ℂ) r, ‖h z‖ := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
        simp [Function.notMem_support.1 fun h' ↦ hz (hsupp h')]
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p)
        (μ := volume.restrict (closedBall (0 : ℂ) r)) hp1.le hh.aestronglyMeasurable.restrict
      have h1e : eLpNorm h 1 (volume.restrict (closedBall (0 : ℂ) r)) ≤
          eLpNorm h p volume * volume (closedBall (0 : ℂ) r) ^ (1 - 1 / p.toReal) := by
        refine hcomp.trans ?_
        simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one]
        gcongr
        exact Measure.restrict_le_self
      have hexp_nonneg : 0 ≤ 1 - 1 / p.toReal := by
        have hp_gt1 : (1 : ℝ) < p.toReal := by
          simpa using ENNReal.toReal_strict_mono hp_top hp1
        have : 1 / p.toReal ≤ 1 := (div_le_one (by linarith)).2 hp_gt1.le
        linarith
      have hfin : eLpNorm h p volume *
          volume (closedBall (0 : ℂ) r) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top hh.eLpNorm_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hexp_nonneg measure_closedBall_lt_top.ne)
      rw [hset, integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable.restrict,
        ← eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable.restrict]
      exact (ENNReal.toReal_mono hfin h1e).trans_eq (by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm])
    calc ‖TauCeti.cauchyTransform h w‖
        ≤ π⁻¹ * r⁻¹ * ∫ z, ‖h z‖ := hnorm_le
      _ ≤ π⁻¹ * r⁻¹ * (Vq * (eLpNorm h p volume).toReal) := by gcongr
      _ = (π⁻¹ * r⁻¹ * Vq) * (eLpNorm h p volume).toReal := by ring
      _ ≤ C * (eLpNorm h p volume).toReal := by
          gcongr
          dsimp [C]
          have : 0 ≤ π⁻¹ * Kq := by positivity
          linarith

/-- Smooth compactly supported mollifications approximating `h ∈ L^p` supported in
`closedBall 0 r` inside `closedBall 0 (max r 0 + 1)`. -/
theorem exists_smooth_approx_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {h : ℂ → ℂ} {r : ℝ} (hh : MemLp h p volume) (hsupp : Function.support h ⊆ closedBall 0 r) :
    ∃ hn : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ ∞ (hn n)) ∧
      (∀ n, Function.support (hn n) ⊆ closedBall 0 (max r 0 + 1)) ∧
      Tendsto (fun n ↦ eLpNorm (hn n - h) p volume) atTop (𝓝 0) := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hφ_rOut : ∀ n, (φ n).rOut ≤ 1 := fun n ↦ by
    dsimp [φ]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hφ_lim : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let hn : ℕ → ℂ → ℂ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  refine ⟨hn, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · exact (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed (hh.locallyIntegrable Fact.out)
  · intro w hw
    have hnot : w ∉ closedBall (0 : ℂ) (max r 0 + 1) → hn n w = 0 := fun hw' ↦ by
      dsimp only [hn, convolution_def, ContinuousLinearMap.lsmul_apply]
      refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [Pi.zero_apply]
      by_cases ht : t ∈ closedBall (0 : ℂ) ((φ n).rOut)
      · have hw_t : w - t ∉ closedBall (0 : ℂ) r := fun hwt ↦ by
          apply hw'
          rw [mem_closedBall_zero_iff] at ht hwt ⊢
          have htri : ‖w‖ ≤ ‖w - t‖ + ‖t‖ := by
            simpa using norm_add_le (w - t) t
          linarith [le_max_left r 0, hφ_rOut n]
        rw [Function.notMem_support.1 fun h' ↦ hw_t (hsupp h'), smul_zero]
      · have ht' : t ∉ tsupport ((φ n).normed volume) := by
          rwa [(φ n).tsupport_normed_eq]
        rw [image_eq_zero_of_notMem_tsupport ht', zero_smul]
    by_contra hw'
    exact hw (hnot hw')
  · have hlim := TauCeti.tendsto_normedBumpLp (mu := volume) (p := p) hp_top hφ_lim (hh.toLp h)
    have hlim_enorm : Tendsto (fun n ↦
        ‖TauCeti.normedBumpLp hp_top (φ n) volume (hh.toLp h) - hh.toLp h‖ₑ) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦
          TauCeti.normedBumpLp hp_top (φ n) volume (hh.toLp h) - hh.toLp h) atTop (𝓝 0) := by
        simpa [sub_self] using hlim.sub (tendsto_const_nhds (x := hh.toLp h))
      have hcont := (continuous_eNorm (E := Lp ℂ p (volume : Measure ℂ))).tendsto 0
      simpa [Function.comp_def] using hcont.comp hsub
    refine hlim_enorm.congr fun n ↦ ?_
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.normedBumpLp hp_top (φ n) volume (hh.toLp h)) (hh.toLp h),
      TauCeti.normedBumpLp_ae_eq_convolution hp_top (φ n) hh, hh.coeFn_toLp] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    rfl

/-- For `2 < p < ∞`, the Cauchy transform of a compactly supported `L^p` function is continuous on
`ℂ`. -/
theorem continuous_cauchyTransform_of_memLp_sb {p : ℝ≥0∞} (hp : 2 < p) (_hp_top : p ≠ ⊤)
    {h : ℂ → ℂ} {r : ℝ} (hh : MemLp h p volume) (hsupp : Function.support h ⊆ closedBall 0 r) :
    Continuous (TauCeti.cauchyTransform h) := by
  have hp1 : 1 < p := ((by norm_num : (1 : ℝ≥0∞) < 2)).trans hp
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  exact TauCeti.continuous_cauchyTransform_of_memLp (conjExponent_lt_two hp) hh hsupp

/-- For any `1 < p < ∞` and compactly supported `h ∈ L^p(ℂ)`, `cauchyTransform h` has weak Fréchet
derivative `wirtingerFDeriv (beurlingLp p h ·) (h ·)` on `ℂ`. -/
theorem hasWeakFDerivOn_cauchyTransform_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {h : ℂ → ℂ} {r : ℝ} (hh : MemLp h p volume)
    (hsupp : Function.support h ⊆ closedBall 0 r) :
    TauCeti.HasWeakFDerivOn volume ⊤ (TauCeti.cauchyTransform h)
      (fun z ↦ wirtingerFDeriv (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh.toLp h) z) (h z)) := by
  simpa only [wirtingerFDeriv_eq_wirtingerPartsCLM] using
    TauCeti.hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hp_top hh hsupp ⊤

/-- For any `1 < p < ∞` and compactly supported `h ∈ L^p(ℂ)`, `cauchyTransform h` satisfies
`∂̄ (cauchyTransform h) = h` weakly on `ℂ`. -/
theorem hasWeakConjWirtingerDerivOn_cauchyTransform_of_memLp {p : ℝ≥0∞}
    (hp1 : 1 < p) {h : ℂ → ℂ} {r : ℝ} (hh : MemLp h p volume)
    (hsupp : Function.support h ⊆ closedBall 0 r) :
    TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ (TauCeti.cauchyTransform h) h :=
  TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform
    (integrable_of_memLp_of_support_subset hp1.le hh hsupp) ⊤

/-- Radius-independent global Morrey Hölder estimate for `cauchyTransform h` (`2 < p < ∞`):
there exists `C > 0`, depending ONLY on `p`, such that for every compactly supported `h ∈ L^p(ℂ)`
and all `x, y ∈ ℂ`,
`dist (cauchyTransform h x) (cauchyTransform h y) ≤ C * ‖h‖_{L^p} * dist x y ^ (1 - 2 / p)`. -/
theorem exists_dist_cauchyTransform_le_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℂ → ℂ) (r : ℝ), MemLp h p volume →
      Function.support h ⊆ closedBall 0 r → ∀ x y : ℂ,
        dist (TauCeti.cauchyTransform h x) (TauCeti.cauchyTransform h y) ≤
          C * (eLpNorm h p volume).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  have hp1 : 1 < p := ((by norm_num : (1 : ℝ≥0∞) < 2)).trans hp
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  obtain ⟨C₀, hC₀, hmorrey⟩ :=
    TauCeti.MemWkpLoc.exists_dist_preciseRepresentative_le (F := ℂ) hp
  set Bnorm : ℝ := ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖
  refine ⟨C₀ * (Bnorm + 1), by positivity, fun h r hh hsupp x y ↦ ?_⟩
  have hcont : Continuous (TauCeti.cauchyTransform h) :=
    TauCeti.continuous_cauchyTransform_of_memLp (conjExponent_lt_two hp) hh hsupp
  have hwkp : TauCeti.MemWkpLoc p (⊤ : Opens ℂ) 1 (TauCeti.cauchyTransform h) :=
    TauCeti.memWkpLoc_one_cauchyTransform_of_memLp hp1 hp_top hh hsupp (⊤ : Opens ℂ)
  have hD := TauCeti.hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hp_top hh hsupp ⊤
  have hpr : ∀ z : ℂ, TauCeti.MeasureTheory.preciseRepresentative volume
      (TauCeti.cauchyTransform h) z = TauCeti.cauchyTransform h z := fun z ↦
    congrFun (TauCeti.MeasureTheory.preciseRepresentative_eq_self_of_continuous
      hcont.locallyIntegrable hcont) z
  have hstep := hmorrey hwkp hD (x := x) (y := y) (subset_univ _)
  rw [hpr x, hpr y] at hstep
  set D : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    TauCeti.wirtingerPartsCLM (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh.toLp h) z) (h z)
  have hD_eLp : eLpNorm D p volume ≤
      ((‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖₊ : ℝ≥0∞) + 1) * eLpNorm h p volume :=
    TauCeti.eLpNorm_wirtingerPartsCLM_beurlingLp_le hp1 hp_top hh
  have hD_fin : ((‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖₊ : ℝ≥0∞) + 1) *
      eLpNorm h p volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩)
      hh.eLpNorm_ne_top
  have hD_real : (eLpNorm D p (volume.restrict (ball x (2 * dist x y)))).toReal ≤
      (Bnorm + 1) * (eLpNorm h p volume).toReal := by
    have h1 := (eLpNorm_mono_measure D
      (Measure.restrict_le_self (s := ball x (2 * dist x y)))).trans hD_eLp
    exact (ENNReal.toReal_mono hD_fin h1).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top,
        ENNReal.coe_toReal, ENNReal.toReal_one, coe_nnNorm])
  calc dist (TauCeti.cauchyTransform h x) (TauCeti.cauchyTransform h y)
      ≤ C₀ * (eLpNorm D p (volume.restrict (ball x (2 * dist x y)))).toReal *
          dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := hstep
    _ ≤ C₀ * ((Bnorm + 1) * (eLpNorm h p volume).toReal) *
          dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by gcongr
    _ = C₀ * (Bnorm + 1) * (eLpNorm h p volume).toReal *
          dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by ring

end CauchyTransformLp

/-! ### Section 2: Principal `L^p` representation of compact Beltrami solutions -/

section CompactBeltramiLp

/-- Every `IsCompactBeltramiSolution k μ ρ` has `∂̄ρ ∈ L^p(ℂ)` for some `2 < p < 4` with
`k * ‖beurlingLp p‖ < 1`, belongs to `W^{1,p}_loc(ℂ)`, admits the exact Cauchy representation
`ρ z = z + cauchyTransform (∂̄ρ) z`, and satisfies the `L^p` Beltrami fixed-point equations
`∂̄ρ = μ * (1 + B_p (∂̄ρ))` and `∂ρ = 1 + B_p (∂̄ρ)` almost everywhere. -/
theorem IsCompactBeltramiSolution.exists_memLp_representation {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (hp1 : 1 < p) (hp_top : p ≠ ⊤),
      2 < p ∧ p < 4 ∧ k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1 ∧
      ∃ (hbar_Lp : MemLp (planarWirtingerDerivBar ρ) p volume),
        TauCeti.MemWkpLoc p ⊤ 1 ρ ∧
        (∀ z : ℂ, ρ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) z) ∧
        (∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ρ z =
          μ z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
            (hbar_Lp.toLp (planarWirtingerDerivBar ρ)) z)) ∧
        (∀ᵐ z : ℂ ∂volume, planarWirtingerDeriv ρ z =
          1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
            (hbar_Lp.toLp (planarWirtingerDerivBar ρ)) z) := by
  have hk0 : 0 ≤ k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff.nonneg
  have hk1 : k < 1 := hρ.isCompactBeltramiCoeff.isBeltramiCoeff.lt_one
  rcases hρ.isQuasiconformalHomeomorphOn with ⟨-, -, hacl, hgrad, hdiff, -, -⟩
  have hcont : ContinuousOn (fun z ↦ (ρ z : ℂ)) (⊤ : Opens ℂ) := ρ.continuous.continuousOn
  have hdiff_top : ∀ᵐ z : ℂ ∂volume.restrict (⊤ : Opens ℂ),
      DifferentiableAt ℝ (fun w ↦ (ρ w : ℂ)) z := by
    simpa using hdiff
  have hdiff_ae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (fun w ↦ (ρ w : ℂ)) z := by
    simpa using hdiff
  have hweak_ρ : TauCeti.HasWeakFDerivOn volume ⊤ (fun z ↦ (ρ z : ℂ))
      (fderiv ℝ (fun z ↦ (ρ z : ℂ))) :=
    hasWeakFDerivOn_of_isACLOn_sb hcont hacl hgrad hdiff_top
  have hbar_ρ : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ (fun z ↦ (ρ z : ℂ))
      (planarWirtingerDerivBar ρ) :=
    hasWeakConjWirtingerDerivOn_of_isACLOn hcont hacl hgrad hdiff_top
  -- Let `u z = ρ z - z`.
  let u : ℂ → ℂ := fun z ↦ ρ z - z
  have hu_cont : Continuous u := ρ.continuous.sub continuous_id
  have hu_weak_bar :
      TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ u (planarWirtingerDerivBar ρ) := by
    have hid : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ (id : ℂ → ℂ) 0 :=
      differentiableOn_id.hasWeakConjWirtingerDerivOn_zero
    have hsub := hbar_ρ.sub hid
    rw [sub_zero] at hsub
    exact hsub
  -- Outside `closedBall 0 R` containing `tsupport μ`, `∂̄ρ = 0`.
  obtain ⟨R₀, hR₀⟩ :=
    hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0 + 1
  have htsupp_R : tsupport μ ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (by dsimp [R]; linarith [le_max_left R₀ 0]))
  have hbar_zero_out : ∀ z ∉ closedBall 0 R, planarWirtingerDerivBar ρ z = 0 := fun z hz ↦ by
    have hz' : z ∉ tsupport μ := fun h' ↦ hz (htsupp_R h')
    have hdiff_c : DifferentiableAt ℂ (fun w ↦ (ρ w : ℂ)) z :=
      hρ.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport μ).isOpen_compl.mem_nhds hz')
    rw [planarWirtingerDerivBar_apply]
    simp [hdiff_c.conjWirtingerDeriv_eq_zero]
  have hbar_supp : Function.support (planarWirtingerDerivBar ρ) ⊆ closedBall 0 R := fun z hz ↦ by
    by_contra hnot
    exact hz (hbar_zero_out z hnot)
  have hbar_L2 : MemLp (planarWirtingerDerivBar ρ) 2 volume := by
    have hD_L2 : MemLp (fderiv ℝ (fun z ↦ (ρ z : ℂ))) 2 (volume.restrict (closedBall 0 R)) :=
      (memLp_two_iff_integrable_sq_norm (measurable_fderiv ℝ _).aestronglyMeasurable).2
        (hgrad.integrableOn_compact_subset (subset_univ _) (isCompact_closedBall 0 R))
    have hbar_on : MemLp (planarWirtingerDerivBar ρ) 2 (volume.restrict (closedBall 0 R)) := by
      have hm : AEStronglyMeasurable (planarWirtingerDerivBar ρ)
          (volume.restrict (closedBall 0 R)) := by
        have h1 : AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun w ↦ (ρ w : ℂ)) z 1)
            (volume.restrict (closedBall 0 R)) :=
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_aestronglyMeasurable
            hD_L2.aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun w ↦ (ρ w : ℂ)) z Complex.I)
            (volume.restrict (closedBall 0 R)) :=
          (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_aestronglyMeasurable
            hD_L2.aestronglyMeasurable
        have heq : (fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ (ρ w : ℂ)) z 1 +
            Complex.I • fderiv ℝ (fun w ↦ (ρ w : ℂ)) z Complex.I)) =
            planarWirtingerDerivBar ρ := funext fun z ↦ by
          rw [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_apply]
          simp
        rw [← heq]
        exact (h1.add (h2.const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)
      refine hD_L2.norm.mono' hm (ae_of_all _ fun z ↦ ?_)
      rw [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_apply]
      set L := fderiv ℝ (fun w ↦ (ρ w : ℂ)) z
      have h1 : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm (1 : ℂ)
      have hI : ‖L I‖ ≤ ‖L‖ := by simpa using L.le_opNorm I
      have hI1 : I • (1 : ℂ) = I := by simp
      rw [hI1]
      calc ‖(2 : ℂ)⁻¹ • (L 1 + I • L I)‖
          = (2 : ℝ)⁻¹ * ‖L 1 + I * L I‖ := by
            simp [smul_eq_mul, norm_inv]
        _ ≤ (2 : ℝ)⁻¹ * (‖L 1‖ + ‖I * L I‖) := by gcongr; exact norm_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ * (‖L‖ + ‖L‖) := by
            rw [norm_mul, Complex.norm_I, one_mul]; linarith
        _ = ‖L‖ := by ring
    rw [← memLp_indicator_iff_restrict
      isClosed_closedBall.measurableSet.nullMeasurableSet] at hbar_on
    exact hbar_on.ae_eq (ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ closedBall 0 R
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz, hbar_zero_out z hz])
  -- Show `u =ᵐ[volume] cauchyTransform (∂̄ρ)` via Weyl + Liouville.
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hbar_int : Integrable (planarWirtingerDerivBar ρ) volume :=
    integrable_of_memLp_of_support_subset one_le_two hbar_L2 hbar_supp
  have hTbar_weak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤
      (TauCeti.cauchyTransform (planarWirtingerDerivBar ρ)) (planarWirtingerDerivBar ρ) :=
    TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform hbar_int ⊤
  have hdiff_zero : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤
      (u - TauCeti.cauchyTransform (planarWirtingerDerivBar ρ)) 0 := by
    simpa [sub_self] using hu_weak_bar.sub hTbar_weak
  obtain ⟨f_ent, hf_ent, hfae⟩ := hdiff_zero.exists_differentiableOn_ae_eq
  have hf_diff : Differentiable ℂ f_ent := differentiableOn_univ.1 hf_ent
  -- Show `cauchyTransform (∂̄ρ)` is continuous outside `closedBall 0 R` and vanishes at `∞`.
  have hT_out_cont : ContinuousOn (TauCeti.cauchyTransform (planarWirtingerDerivBar ρ))
      (closedBall (0 : ℂ) R)ᶜ := by
    intro w hw
    have hdist : 0 < ‖w‖ - R := by
      have : R < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw
      linarith
    set δ : ℝ := (‖w‖ - R) / 2
    have hδ : 0 < δ := half_pos hdist
    have hcont_at : ContinuousAt (TauCeti.cauchyTransform (planarWirtingerDerivBar ρ)) w := by
      have h1 : ContinuousAt (fun x ↦ ∫ z, (x - z)⁻¹ * planarWirtingerDerivBar ρ z) w := by
        refine continuousAt_of_dominated
          (bound := fun z ↦ δ⁻¹ * ‖planarWirtingerDerivBar ρ z‖) ?_ ?_
          (hbar_int.norm.const_mul δ⁻¹) ?_
        · exact Eventually.of_forall fun x ↦
            ((Complex.locallyIntegrable_sub_inv x).aestronglyMeasurable).mul
              hbar_int.aestronglyMeasurable
        · filter_upwards [ball_mem_nhds w hδ] with x hx
          refine ae_of_all _ fun z ↦ ?_
          by_cases hz : z ∈ closedBall 0 R
          · rw [norm_mul, norm_inv]
            refine mul_le_mul_of_nonneg_right (inv_anti₀ hδ ?_) (norm_nonneg _)
            have hx_norm : ‖w - x‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hx
            have hz_norm : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
            have h1 : ‖w‖ ≤ ‖w - x‖ + ‖x - z‖ + ‖z‖ := by
              calc ‖w‖ = ‖(w - x) + (x - z) + z‖ := by ring_nf
                _ ≤ ‖(w - x) + (x - z)‖ + ‖z‖ := norm_add_le _ _
                _ ≤ ‖w - x‖ + ‖x - z‖ + ‖z‖ := by gcongr; exact norm_add_le _ _
            dsimp [δ] at hx_norm ⊢
            linarith
          · simp [hbar_zero_out z hz]
        · refine ae_of_all _ fun z ↦ ?_
          by_cases hz : z ∈ closedBall 0 R
          · have hwz : w - z ≠ 0 := sub_ne_zero.2 fun heq ↦ hw (heq ▸ hz)
            exact ((continuousAt_id.sub continuousAt_const).inv₀ hwz).mul continuousAt_const
          · simp [hbar_zero_out z hz, continuousAt_const]
      have heq : TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) =
          fun x ↦ (π : ℂ)⁻¹ * ∫ z, (x - z)⁻¹ * planarWirtingerDerivBar ρ z :=
        funext fun x ↦ by simp [TauCeti.cauchyTransform_apply, smul_eq_mul]
      rw [heq]
      exact h1.const_mul ((π : ℂ)⁻¹)
    exact hcont_at.continuousWithinAt
  have hf_eq_out : EqOn (u - TauCeti.cauchyTransform (planarWirtingerDerivBar ρ)) f_ent
      (closedBall (0 : ℂ) R)ᶜ := by
    refine Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset (subset_univ _) hfae)
      isClosed_closedBall.isOpen_compl
      (hu_cont.continuousOn.sub hT_out_cont) hf_diff.continuous.continuousOn
  have hf_tendsto : Tendsto f_ent (cobounded ℂ) (𝓝 0) := by
    have hu_lim : Tendsto u (cobounded ℂ) (𝓝 0) := by
      simpa [u, Metric.cobounded_eq_cocompact] using hρ.tendsto_sub_cocompact
    have hT_lim : Tendsto (TauCeti.cauchyTransform (planarWirtingerDerivBar ρ))
        (cobounded ℂ) (𝓝 0) :=
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
        hbar_supp).tendsto_cauchyTransform_cobounded hbar_int
    have hsub_lim : Tendsto
        (fun w ↦ u w - TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) w)
        (cobounded ℂ) (𝓝 0) := by
      simpa using hu_lim.sub hT_lim
    refine hsub_lim.congr' ?_
    filter_upwards [Metric.cobounded_eq_cocompact (α := ℂ) ▸
      (isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with w hw
    exact hf_eq_out hw
  have hf_zero : ∀ z : ℂ, f_ent z = 0 := by
    have hbdd : Bornology.IsBounded (range f_ent) := by
      have hev : ∀ᶠ w in cobounded ℂ, ‖f_ent w‖ < 1 := by
        simpa [mem_ball_zero_iff] using hf_tendsto.eventually (ball_mem_nhds (0 : ℂ) one_pos)
      obtain ⟨r₁, -, hr₁⟩ :=
        (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hev
      obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn
        hf_diff.continuous.continuousOn
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max M₁ 1, ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_cases hw : ‖w‖ ≤ r₁
      · exact (hM₁ w (mem_closedBall_zero_iff.2 hw)).trans (le_max_left _ _)
      · exact (hr₁ (by simpa [mem_closedBall_zero_iff] using not_le.1 hw)).le.trans
          (le_max_right _ _)
    have hconst := hf_diff.apply_eq_apply_of_bounded hbdd
    intro z
    have hlim_const : Tendsto (fun _ : ℂ ↦ f_ent z) (cobounded ℂ) (𝓝 0) :=
      hf_tendsto.congr fun w ↦ hconst w z
    exact tendsto_nhds_unique tendsto_const_nhds hlim_const
  have hu_ae_eq : u =ᵐ[volume] TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) := by
    have hfae' : (u - TauCeti.cauchyTransform (planarWirtingerDerivBar ρ)) =ᵐ[volume] f_ent := by
      simpa using hfae
    filter_upwards [hfae'] with z hz
    rw [Pi.sub_apply, hf_zero z, sub_eq_zero] at hz
    exact hz
  -- Therefore `fderiv ℝ u = fderiv ℝ (cauchyTransform (∂̄ρ))` a.e., so `∂ρ - 1 = B₂ (∂̄ρ)` a.e.
  have hu_weak_D : TauCeti.HasWeakFDerivOn volume ⊤ u
      (fun z ↦ fderiv ℝ (fun w ↦ (ρ w : ℂ)) z - ContinuousLinearMap.id ℝ ℂ) := by
    have hid : TauCeti.HasWeakFDerivOn volume ⊤ (id : ℂ → ℂ)
        (fun _ ↦ ContinuousLinearMap.id ℝ ℂ) := by
      have h := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
        (locallyIntegrableOn_const (ContinuousLinearMap.id ℝ ℂ) |>.congr
          (ae_of_all _ fun z ↦ fderiv_id.symm)) (fun z _ ↦ differentiableAt_id)
      exact h.congr_ae_deriv (ae_of_all _ fun z ↦ fderiv_id)
    exact hweak_ρ.sub hid
  have hT_weak_D := TauCeti.hasWeakFDerivOn_cauchyTransform_of_memLp (p := 2) h12
    ENNReal.ofNat_ne_top hbar_L2 hbar_supp ⊤
  have hD_ae : (fun z ↦ fderiv ℝ (fun w ↦ (ρ w : ℂ)) z - ContinuousLinearMap.id ℝ ℂ) =ᵐ[volume]
      fun z ↦ TauCeti.wirtingerPartsCLM
        (TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)) z)
        (planarWirtingerDerivBar ρ z) := by
    have h := (hu_weak_D.congr_ae (ae_restrict_of_ae hu_ae_eq)).ae_eq hT_weak_D
    have hBeq := beurlingLp_ae_eq_beurlingL2 (p := 2) h12 ENNReal.ofNat_ne_top hbar_L2 hbar_L2
    have h' : (fun z ↦ fderiv ℝ (fun w ↦ (ρ w : ℂ)) z - ContinuousLinearMap.id ℝ ℂ) =ᵐ[volume]
        fun z ↦ TauCeti.wirtingerPartsCLM
          (TauCeti.beurlingLp (F := ℂ) 2 h12 ENNReal.ofNat_ne_top
            (hbar_L2.toLp (planarWirtingerDerivBar ρ)) z)
          (planarWirtingerDerivBar ρ z) := by
      simpa using h
    filter_upwards [h', hBeq] with z hz hBz
    rw [hz, hBz]
  have hpart_ae : (fun z ↦ planarWirtingerDeriv ρ z - 1) =ᵐ[volume]
      TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)) := by
    filter_upwards [hD_ae, hdiff_ae] with z hz _
    have h1 := ContinuousLinearMap.ext_iff.1 hz 1
    have hI := ContinuousLinearMap.ext_iff.1 hz I
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      TauCeti.wirtingerPartsCLM_apply, smul_eq_mul, map_one, Complex.conj_I] at h1 hI
    have hcomb : (2 : ℂ)⁻¹ * ((fderiv ℝ (fun w ↦ (ρ w : ℂ)) z 1 - 1) -
        I * (fderiv ℝ (fun w ↦ (ρ w : ℂ)) z I - I)) =
        TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)) z := by
      rw [h1, hI]
      ring_nf
      simp
      ring
    rw [← hcomb, planarWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one]
    ring_nf
    simp
    ring
  -- Pick `2 < p < 4` with `k * ‖beurlingLp p‖ < 1` and solve `h = μ + μ * B_p h` in `L^p`.
  obtain ⟨p, hfact, hp1, hp_top, hp_gt2, hp_lt4, hcontract⟩ :=
    exists_beurlingLp_mul_lt_one_sb hk0 hk1
  have hμ_mem_p : MemLp μ p volume := by
    have hbound : MemLp ((closedBall (0 : ℂ) R).indicator fun _ ↦ k) p volume :=
      memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet k
        (.inr measure_closedBall_lt_top.ne)
    refine hbound.mono' hρ.isCompactBeltramiCoeff.aestronglyMeasurable ?_
    filter_upwards [hρ.isCompactBeltramiCoeff.ae_norm_le] with z hz
    by_cases hzm : z ∈ closedBall 0 R
    · simpa [hzm] using hz
    · have hz0 : μ z = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hzm (htsupp_R h')
      simp [hz0, hzm]
  have hμ_top : MemLp μ ∞ volume :=
    memLp_top_of_bound hρ.isCompactBeltramiCoeff.aestronglyMeasurable k
      hρ.isCompactBeltramiCoeff.ae_norm_le
  set μ_inf : Lp ℂ ∞ (volume : Measure ℂ) := hμ_top.toLp μ
  have hμ_inf_norm : ‖μ_inf‖ ≤ k := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal hk0 ?_
    rw [eLpNorm_exponent_top hρ.isCompactBeltramiCoeff.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hρ.isCompactBeltramiCoeff.ae_norm_le
  set mul_p : Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ p p μ_inf
  set K_p : ℝ≥0 := ⟨k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖, by positivity⟩
  have hKp_lt : K_p < 1 := by exact_mod_cast hcontract
  let Φ : Lp ℂ p (volume : Measure ℂ) → Lp ℂ p (volume : Measure ℂ) :=
    fun v ↦ hμ_mem_p.toLp μ + mul_p (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top v)
  have hΦ_contr : ContractingWith K_p Φ := by
    refine ⟨hKp_lt, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ v₁ - Φ v₂ =
        mul_p (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)) := by
      simp [Φ, map_sub]
    rw [hsub]
    have hmul_le : ‖mul_p (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂))‖ ≤
        ‖μ_inf‖ * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)‖ := by
      have hcoe : (mul_p (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)) : ℂ → ℂ) =ᵐ[volume]
          (μ_inf • TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂) :
            Lp ℂ p (volume : Measure ℂ)) := by
        filter_upwards [
          (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p) μ_inf
            (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)),
          MeasureTheory.Lp.coeFn_lpSMul (r := p) μ_inf
            (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂))] with z h1 h2
        dsimp only [mul_p]
        rw [ContinuousLinearMap.holderL_apply_apply, h1, h2]
        rfl
      have hEq : mul_p (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)) =
          (μ_inf • TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂) :
            Lp ℂ p (volume : Measure ℂ)) := Lp.ext hcoe
      rw [hEq]
      exact MeasureTheory.Lp.norm_smul_le μ_inf _
    calc ‖mul_p (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂))‖
        ≤ ‖μ_inf‖ * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)‖ := hmul_le
      _ ≤ k * (‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ * ‖v₁ - v₂‖) := by
          gcongr
          exact (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm _
      _ = (K_p : ℝ) * ‖v₁ - v₂‖ := by
          change k * (‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ * ‖v₁ - v₂‖) =
            (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) * ‖v₁ - v₂‖
          ring
  set v_fix : Lp ℂ p (volume : Measure ℂ) := hΦ_contr.fixedPoint Φ
  have hv_fix : Φ v_fix = v_fix := hΦ_contr.fixedPoint_isFixedPt
  -- `v_fix` vanishes a.e. outside `closedBall 0 R`, hence lies in `L²(ℂ)`.
  have hv_ae_eq : (v_fix : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ μ z + μ z * TauCeti.beurlingLp (F := ℂ) p hp1 hp_top v_fix z := by
    have h1 : (Φ v_fix : ℂ → ℂ) =ᵐ[volume] v_fix := by rw [hv_fix]
    filter_upwards [h1,
      Lp.coeFn_add (hμ_mem_p.toLp μ) (mul_p (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top v_fix)),
      hμ_mem_p.coeFn_toLp,
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p) μ_inf
        (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top v_fix),
      hμ_top.coeFn_toLp] with z h1 h2 h3 h4 h5
    rw [← h1, h2, Pi.add_apply, h3]
    dsimp only [mul_p]
    rw [ContinuousLinearMap.holderL_apply_apply, h4, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, h5]
  have hv_L2 : MemLp (v_fix : ℂ → ℂ) 2 volume := by
    let _ : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have hv_on : MemLp (v_fix : ℂ → ℂ) 2 (volume.restrict (closedBall 0 R)) :=
      (Lp.memLp v_fix).mono_measure Measure.restrict_le_self |>.mono_exponent hp_gt2.le
    rw [← memLp_indicator_iff_restrict isClosed_closedBall.measurableSet.nullMeasurableSet] at hv_on
    refine hv_on.ae_eq ?_
    filter_upwards [hv_ae_eq] with z hz
    by_cases hzm : z ∈ closedBall 0 R
    · exact indicator_of_mem hzm _
    · rw [indicator_of_notMem hzm, hz]
      have hz0 : μ z = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hzm (htsupp_R h')
      simp [hz0]
  -- Compare `v_fix` and `∂̄ρ` as fixed points of `w ↦ μ + μ * B₂ w` in `L²(ℂ)`.
  have hv_fix_L2 : (v_fix : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ μ z + μ z * TauCeti.beurlingL2 ℂ (hv_L2.toLp v_fix) z := by
    have hB_eq := beurlingLp_ae_eq_beurlingL2 hp1 hp_top hv_L2 (Lp.memLp v_fix)
    have hto : (Lp.memLp v_fix).toLp (v_fix : ℂ → ℂ) = v_fix := Lp.toLp_coeFn v_fix (Lp.memLp v_fix)
    rw [hto] at hB_eq
    filter_upwards [hv_ae_eq, hB_eq] with z hz hBz
    rw [hz, hBz]
  have hbar_fix_L2 : (planarWirtingerDerivBar ρ) =ᵐ[volume]
      fun z ↦ μ z + μ z * TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)) z := by
    filter_upwards [hρ.ae_planarWirtingerDerivBar_eq, hpart_ae] with z hbel hpart
    have hdz : planarWirtingerDeriv ρ z =
        1 + TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)) z := by
      have : planarWirtingerDeriv ρ z - 1 =
          TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)) z := hpart
      linear_combination this
    rw [hbel, hdz]
    ring
  have hdiff_L2_zero :
      hbar_L2.toLp (planarWirtingerDerivBar ρ) - hv_L2.toLp (v_fix : ℂ → ℂ) = 0 := by
    set d : Lp ℂ 2 (volume : Measure ℂ) :=
      hbar_L2.toLp (planarWirtingerDerivBar ρ) - hv_L2.toLp (v_fix : ℂ → ℂ)
    have hd_eq : d = (μ_inf • TauCeti.beurlingL2 ℂ d : Lp ℂ 2 (volume : Measure ℂ)) := by
      apply Lp.ext
      have hBsub : TauCeti.beurlingL2 ℂ d =
          TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)) -
            TauCeti.beurlingL2 ℂ (hv_L2.toLp (v_fix : ℂ → ℂ)) := map_sub _ _ _
      filter_upwards [Lp.coeFn_sub (hbar_L2.toLp (planarWirtingerDerivBar ρ))
          (hv_L2.toLp (v_fix : ℂ → ℂ)),
        hbar_L2.coeFn_toLp, hv_L2.coeFn_toLp, hbar_fix_L2, hv_fix_L2,
        MeasureTheory.Lp.coeFn_lpSMul (r := 2) μ_inf (TauCeti.beurlingL2 ℂ d),
        hμ_top.coeFn_toLp,
        hBsub ▸ Lp.coeFn_sub (TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)))
          (TauCeti.beurlingL2 ℂ (hv_L2.toLp (v_fix : ℂ → ℂ)))] with z h1 h2 h3 h4 h5 h6 h7 h8
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, h6, Pi.smul_apply', h7, smul_eq_mul, h8, Pi.sub_apply]
      ring
    have hnorm_le : ‖d‖ ≤ k * ‖d‖ := by
      calc ‖d‖ = ‖(μ_inf • TauCeti.beurlingL2 ℂ d : Lp ℂ 2 (volume : Measure ℂ))‖ := by
            rw [← hd_eq]
        _ ≤ ‖μ_inf‖ * ‖TauCeti.beurlingL2 ℂ d‖ := MeasureTheory.Lp.norm_smul_le _ _
        _ ≤ k * (1 * ‖d‖) := by
            gcongr
            exact (TauCeti.beurlingL2 ℂ).le_of_opNorm_le TauCeti.norm_beurlingL2_le d
        _ = k * ‖d‖ := by rw [one_mul]
    have hnorm0 : ‖d‖ = 0 := by nlinarith [norm_nonneg d]
    exact norm_eq_zero.1 hnorm0
  have hbar_ae_v : planarWirtingerDerivBar ρ =ᵐ[volume] (v_fix : ℂ → ℂ) := by
    have h0 : hbar_L2.toLp (planarWirtingerDerivBar ρ) = hv_L2.toLp (v_fix : ℂ → ℂ) :=
      sub_eq_zero.1 hdiff_L2_zero
    filter_upwards [hbar_L2.coeFn_toLp, hv_L2.coeFn_toLp] with z h1 h2
    rw [← h1, h0, h2]
  have hbar_Lp : MemLp (planarWirtingerDerivBar ρ) p volume :=
    (Lp.memLp v_fix).ae_eq hbar_ae_v.symm
  -- Continuity of `cauchyTransform (∂̄ρ)` upgrades `u =ᵐ cauchyTransform (∂̄ρ)` to pointwise eq.
  have hT_cont : Continuous (TauCeti.cauchyTransform (planarWirtingerDerivBar ρ)) := by
    have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
    exact TauCeti.continuous_cauchyTransform_of_memLp (conjExponent_lt_two hp_gt2) hbar_Lp hbar_supp
  have hu_eq : ∀ z : ℂ, u z = TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) z :=
    congrFun ((Continuous.ae_eq_iff_eq volume hu_cont hT_cont).1 hu_ae_eq)
  have hρ_eq : ∀ z : ℂ, ρ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) z :=
    fun z ↦ by
    have := hu_eq z
    dsimp [u] at this
    linear_combination this
  have hρ_wkp : TauCeti.MemWkpLoc p ⊤ 1 (fun z ↦ (ρ z : ℂ)) := by
    have hid_wkp : TauCeti.MemWkpLoc p ⊤ 1 (id : ℂ → ℂ) := by
      change TauCeti.MemWkpLoc p ((⊤ : Opens ℂ) : Set ℂ) (0 + 1) (id : ℂ → ℂ)
      rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
      refine ⟨TauCeti.memLpLoc_iff.2 fun K _ hK ↦
          continuous_id.continuousOn.memLp_restrict_of_subset_isCompact hK hK.measurableSet
            subset_rfl p,
        fun _ ↦ ContinuousLinearMap.id ℝ ℂ, ?_,
        TauCeti.memWkpLoc_zero_iff.2 (TauCeti.memLpLoc_iff.2 fun K _ hK ↦
          continuousOn_const.memLp_restrict_of_subset_isCompact hK hK.measurableSet
            subset_rfl p)⟩
      have h := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
        (locallyIntegrableOn_const (ContinuousLinearMap.id ℝ ℂ) |>.congr
          (ae_of_all _ fun z ↦ fderiv_id.symm)) (fun z _ ↦ differentiableAt_id)
      exact h.congr_ae_deriv (ae_of_all _ fun z ↦ fderiv_id)
    have hsum := hid_wkp.add
      (TauCeti.memWkpLoc_one_cauchyTransform_of_memLp hp1 hp_top hbar_Lp hbar_supp (⊤ : Opens ℂ))
    have hfun : (fun z : ℂ ↦ (ρ z : ℂ)) =
        (id : ℂ → ℂ) + TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) :=
      funext hρ_eq
    rwa [hfun]
  have hto_v : hbar_Lp.toLp (planarWirtingerDerivBar ρ) = v_fix :=
    Lp.ext (hbar_Lp.coeFn_toLp.trans hbar_ae_v)
  have hbar_beltrami_p : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar ρ z =
        μ z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
          (hbar_Lp.toLp (planarWirtingerDerivBar ρ)) z) := by
    rw [hto_v]
    filter_upwards [hbar_ae_v, hv_ae_eq] with z h1 h2
    rw [h1, h2]; ring
  have hpart_p : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDeriv ρ z =
        1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
          (hbar_Lp.toLp (planarWirtingerDerivBar ρ)) z := by
    have hBeq := beurlingLp_ae_eq_beurlingL2 hp1 hp_top hbar_L2 hbar_Lp
    filter_upwards [hpart_ae, hBeq] with z h1 h2
    have h1' : planarWirtingerDeriv ρ z - 1 =
        TauCeti.beurlingL2 ℂ (hbar_L2.toLp (planarWirtingerDerivBar ρ)) z := h1
    rw [h2]
    linear_combination h1'
  exact ⟨p, hfact, hp1, hp_top, hp_gt2, hp_lt4, hcontract, hbar_Lp, hρ_wkp, hρ_eq,
    hbar_beltrami_p, hpart_p⟩

end CompactBeltramiLp

end Complex
