module

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
public import TauCeti.Analysis.Complex.Pompeiu.Weak
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
public import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Beurling Operator `Lᵖ` Norm, Beltrami Resolvent, and Cauchy Transform Regularity

This module provides the foundational `Lᵖ` and Calderón–Zygmund estimates for the measurable
Riemann mapping existence theorem:

1. **Riesz–Thorin interpolation for the Beurling operator**: interpolating `TauCeti.beurlingL2`
   between `L²` (norm `≤ 1`) and `L⁴` (bounded by `TauCeti.exists_eLpNorm_beurlingL2_le`) proves
   that `‖TauCeti.beurlingLp p‖ → 1` as `p → 2⁺`, so for every `0 ≤ k < 1` there exists
   `p ∈ (2, 4)` with `k * ‖TauCeti.beurlingLp p‖ < 1`.
2. **Translation equivariance** of `TauCeti.beurlingLp` on `Lᵖ(ℂ)`.
3. **Beltrami multiplication & resolvent** `(I - μ B)⁻¹` on `Lᵖ(ℂ)` for `‖μ‖_∞ ≤ k`, solving
   `h = μ (1 + B h)` for compactly supported `μ` with uniform `Lᵖ` norm and stability bounds.
4. **Cauchy transform `T h` for compactly supported `h ∈ Lᵖ(ℂ)` (`p > 2`)**: global uniform bound,
   continuity, weak Fréchet derivative `D(T h) = mrWirtCLM (B h) h`, and Calderón–Zygmund a.e.
   classical differentiability of `W^{1,p}_loc` maps for `p > 2`.
-/

@[expose] public section

namespace Complex

open MeasureTheory Metric Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal ComplexConjugate ContDiff Convolution Distributions Pointwise

noncomputable section

/-! ### Part 1: Riesz–Thorin interpolation for the Beurling operator -/

private theorem exists_simpleFunc_linearMap_beurlingL2 :
    ∃ U : SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ),
      ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
        U s = TauCeti.beurlingL2 ℂ (hs.toLp s) := by
  let S : Submodule ℂ (SimpleFunc ℂ ℂ) :=
    { carrier := {s | MemLp s 2 volume}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (ℂ →ₘ[volume] ℂ) :=
    { toFun := fun s ↦ (TauCeti.beurlingL2 ℂ (s.property.toLp s) : ℂ →ₘ[volume] ℂ)
      map_add' := fun a b ↦ by
        have h : TauCeti.beurlingL2 ℂ ((a + b).property.toLp (↑(a + b) : SimpleFunc ℂ ℂ)) =
            TauCeti.beurlingL2 ℂ (a.property.toLp a) +
              TauCeti.beurlingL2 ℂ (b.property.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℂ →ₘ[volume] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : TauCeti.beurlingL2 ℂ ((c • a).property.toLp (↑(c • a) : SimpleFunc ℂ ℂ)) =
            c • TauCeti.beurlingL2 ℂ (a.property.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℂ →ₘ[volume] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

private theorem norm_beurlingLp_le_rpow {C₄ : ℝ≥0} (hC₄_ge : 1 ≤ C₄)
    (hC₄ : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ C₄ * eLpNorm u 4 volume)
    {p : ℝ≥0} (hp2 : 2 < p) (hp4 : p < 4) :
    have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast (le_trans one_le_two hp2.le)⟩
    have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by
      exact_mod_cast (lt_trans one_lt_two hp2)
    ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top‖ ≤
      ((C₄ ^ (2 - 4 / (p : ℝ)) : ℝ≥0) : ℝ) := by
  have hp1_le : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by
    exact_mod_cast (le_trans one_le_two hp2.le)
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨hp1_le⟩
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by
    exact_mod_cast (lt_trans one_lt_two hp2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp2_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp4_r : (p : ℝ) < 4 := by exact_mod_cast hp4
  set θ : ℝ := 2 - 4 / (p : ℝ)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · simp only [θ]
      have : 4 / (p : ℝ) < 2 := (div_lt_iff₀ hp_pos).2 (by linarith)
      linarith
    · simp only [θ]
      have : 1 < 4 / (p : ℝ) := (lt_div_iff₀ hp_pos).2 (by linarith)
      linarith
  have hp_inv : ((p : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
    have h1 : (p : ℝ)⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * (4 : ℝ)⁻¹ := by
      simp only [θ]; field_simp; ring
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
    have hp' : ((p : ℝ≥0∞))⁻¹ = ENNReal.ofReal (p : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_coe_nnreal]
    rw [hp', h2, h4, ← ENNReal.ofReal_mul (by linarith [hθ.2]),
      ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (by nlinarith [hθ.2]) (by nlinarith [hθ.1]), h1]
  have hM₀_le : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 2 volume ≤ (1 : ℝ≥0) * eLpNorm u 2 volume := by
    intro u
    exact ContinuousLinearMap.eLpNorm_apply_le_of_norm_le (TauCeti.beurlingL2 ℂ)
      (by simpa using TauCeti.norm_beurlingL2_le (F := ℂ) :
        ‖TauCeti.beurlingL2 ℂ‖ ≤ ((1 : ℝ≥0) : ℝ)) u
  have hC₄_ne : C₄ ≠ 0 := (zero_lt_one.trans_le hC₄_ge).ne'
  obtain ⟨U, hU⟩ := exists_simpleFunc_linearMap_beurlingL2
  have hsimple : ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
      eLpNorm (TauCeti.beurlingL2 ℂ (hs.toLp s)) (p : ℝ≥0∞) volume ≤
        ↑((1 : ℝ≥0) ^ (1 - θ) * C₄ ^ θ) * eLpNorm s (p : ℝ≥0∞) volume := by
    intro s hs
    have hkey := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U) (μ := volume)
      (ν := volume) (p₀ := 2) (p₁ := 4) (q₀ := 2) (q₁ := 4) (p := (p : ℝ≥0∞)) (q := (p : ℝ≥0∞))
      (by norm_num) (by norm_num) hθ hp_inv hp_inv ENNReal.coe_ne_top (M₀ := 1) (M₁ := C₄)
      (fun g ↦ by
        by_cases hg : MemLp g 2 volume
        · rw [hU g hg]
          exact (hM₀_le (hg.toLp g)).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
        · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hg,
            ENNReal.coe_one, one_mul]
          exact le_top)
      (fun g ↦ by
        by_cases hg : MemLp g 2 volume
        · rw [hU g hg]
          exact (hC₄ (hg.toLp g)).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
        · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp (by norm_num) (by norm_num) hg,
            ENNReal.mul_top (by exact_mod_cast hC₄_ne)]
          exact le_top) s
    rwa [hU s hs] at hkey
  have hC_eq : (1 : ℝ≥0) ^ (1 - θ) * C₄ ^ θ = C₄ ^ θ := by simp
  apply TauCeti.norm_beurlingLp_le (F := ℂ) hp1 ENNReal.coe_ne_top (C := C₄ ^ θ)
  exact (TauCeti.beurlingL2 ℂ).continuous.eLpNorm_apply_le_of_forall_simpleFunc
    ENNReal.ofNat_ne_top (fun g hg ↦ by simpa only [hC_eq] using hsimple g hg)

/-- **Riesz–Thorin exponent selection for the Beurling operator**: for every `0 ≤ k < 1`, there
exists `p ∈ (2, 4)` such that `k * ‖TauCeti.beurlingLp p‖ < 1`. -/
theorem exists_beurlingLp_norm_mul_lt_one {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) :
    ∃ p : ℝ≥0, 2 < p ∧ p < 4 ∧
      ∀ [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (1 : ℝ≥0∞) < (p : ℝ≥0∞))
        (hptop : (p : ℝ≥0∞) ≠ ⊤),
        k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp hptop‖ < 1 := by
  obtain ⟨C₄, hC₄⟩ := TauCeti.exists_eLpNorm_beurlingL2_le (F := ℂ) (p := 4)
    (by norm_num) (by norm_num)
  set M : ℝ≥0 := max C₄ 1
  have hM_ge : 1 ≤ M := le_max_right C₄ 1
  have hM : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ M * eLpNorm u 4 volume := fun u ↦
    (hC₄ u).trans (by gcongr; exact le_max_left C₄ 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM_ge)
  have hlim : Tendsto (fun t : ℝ ↦ k * (M : ℝ) ^ (2 - 4 / t)) (𝓝[>] 2) (𝓝 (k * 1)) := by
    have ht1 : Tendsto (fun t : ℝ ↦ 2 - 4 / t) (𝓝[>] 2) (𝓝 (2 - 4 / (2 : ℝ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div tendsto_id (by norm_num))
    have ht0 : Tendsto (fun t : ℝ ↦ 2 - 4 / t) (𝓝[>] 2) (𝓝 0) := by
      simpa [show (2 : ℝ) - 4 / 2 = 0 by norm_num] using ht1
    have hrpow : Tendsto (fun t : ℝ ↦ (M : ℝ) ^ (2 - 4 / t)) (𝓝[>] 2) (𝓝 ((M : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hM_pos.ne').tendsto.comp ht0
    simpa [Real.rpow_zero] using tendsto_const_nhds.mul hrpow
  rw [mul_one] at hlim
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 2, k * (M : ℝ) ^ (2 - 4 / t) < 1 :=
    hlim.eventually (Iio_mem_nhds hk1)
  have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] 2, t < 4 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually
      (Iio_mem_nhds (by norm_num : (2 : ℝ) < 4))
  have hev_gt : ∀ᶠ t : ℝ in 𝓝[>] 2, (2 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht_gt, ht_lt, hkt⟩ := (hev_gt.and (hev_lt.and hev)).exists
  have ht_pos : 0 ≤ t := by linarith
  let p₀ : ℝ≥0 := ⟨t, ht_pos⟩
  refine ⟨p₀, by exact_mod_cast ht_gt, by exact_mod_cast ht_lt, fun hp hptop ↦ ?_⟩
  have hnorm := norm_beurlingLp_le_rpow hM_ge hM (p := p₀)
    (by exact_mod_cast ht_gt) (by exact_mod_cast ht_lt)
  have hnorm' : ‖TauCeti.beurlingLp (F := ℂ) (p₀ : ℝ≥0∞) hp hptop‖ ≤ (M : ℝ) ^ (2 - 4 / t) := by
    have hcoe : (p₀ : ℝ) = t := rfl
    rw [← hcoe]
    exact hnorm
  calc k * ‖TauCeti.beurlingLp (F := ℂ) (p₀ : ℝ≥0∞) hp hptop‖
      ≤ k * (M : ℝ) ^ (2 - 4 / t) := mul_le_mul_of_nonneg_left hnorm' hk
    _ < 1 := hkt

/-! ### Part 2: Translation equivariance of the Beurling operator -/

private theorem cauchyTransform_comp_add_right (f : ℂ → ℂ) (v w : ℂ) :
    TauCeti.cauchyTransform (fun z ↦ f (z + v)) w = TauCeti.cauchyTransform f (w + v) := by
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
  congr 1
  have h := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℂ))
    (fun z : ℂ ↦ (w + v - z)⁻¹ • f z) v
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have : w + v - (z + v) = w - z := by ring
  rw [this]

private theorem wirtingerDeriv_cauchyTransform_comp_add_right {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (v w : ℂ) :
    TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (fun z ↦ f (z + v))) w 1 =
      TauCeti.wirtingerDeriv (TauCeti.cauchyTransform f) (w + v) 1 := by
  have heq : TauCeti.cauchyTransform (fun z ↦ f (z + v)) =
      fun z ↦ TauCeti.cauchyTransform f (z + v) :=
    funext (cauchyTransform_comp_add_right f v)
  rw [heq]
  have hd : DifferentiableAt ℝ (TauCeti.cauchyTransform f) (w + v) :=
    (hfc.hasFDerivAt_cauchyTransform hf (w + v)).differentiableAt
  have hcomp : HasFDerivAt (fun z ↦ TauCeti.cauchyTransform f (z + v))
      (fderiv ℝ (TauCeti.cauchyTransform f) (w + v)) w := by
    have hshift : HasFDerivAt (fun z : ℂ ↦ z + v) (ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).add_const v
    simpa [Function.comp_def] using hd.hasFDerivAt.comp w hshift
  simp [TauCeti.wirtingerDeriv_apply, hcomp.fderiv]

/-- The Beurling operator on `Lᵖ(ℂ)` (`1 < p < ∞`) commutes with translations. -/
theorem mr_beurlingLp_transLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤)
    (v : ℂ) (f : Lp ℂ p (volume : Measure ℂ)) :
    TauCeti.beurlingLp (F := ℂ) p hp hptop (Measure.translateLp volume p v f) =
      Measure.translateLp volume p v (TauCeti.beurlingLp (F := ℂ) p hp hptop f) := by
  let L₁ : Lp ℂ p (volume : Measure ℂ) →L[ℝ] Lp ℂ p (volume : Measure ℂ) :=
    ((TauCeti.beurlingLp (F := ℂ) p hp hptop).restrictScalars ℝ).comp
      (Measure.translateLp volume p v).toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ : Lp ℂ p (volume : Measure ℂ) →L[ℝ] Lp ℂ p (volume : Measure ℂ) :=
    (Measure.translateLp volume p v).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((TauCeti.beurlingLp (F := ℂ) p hp hptop).restrictScalars ℝ)
  suffices h : L₁ f = L₂ f from h
  have hagree : ∀ (φ : ℂ → ℂ) (hφ_cd : ContDiff ℝ (∞ : ℕ∞ω) φ) (hφ_cs : HasCompactSupport φ),
      let hφ_mem : MemLp φ p volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs
      L₁ (hφ_mem.toLp φ) = L₂ (hφ_mem.toLp φ) := by
    intro φ hφ_cd hφ_cs hφ_mem
    apply Lp.ext
    let ψ : ℂ → ℂ := fun z ↦ φ (z + v)
    have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ := hφ_cd.comp (contDiff_id.add contDiff_const)
    have hψ_cs : HasCompactSupport ψ := hφ_cs.comp_homeomorph (Homeomorph.addRight v)
    have hψ_mem : MemLp ψ p volume := hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs
    have htr_eq : Measure.translateLp volume p v (hφ_mem.toLp φ) = hψ_mem.toLp ψ := by
      apply Lp.ext
      filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) v (hφ_mem.toLp φ),
        (measurePreserving_add_right (volume : Measure ℂ) v).quasiMeasurePreserving.ae_eq_comp
          hφ_mem.coeFn_toLp,
        hψ_mem.coeFn_toLp] with z h1 h2 h3
      rw [h1, h2, h3]
      rfl
    have hBφ := hφ_cs.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hφ_cd hp hptop
    have hBψ := hψ_cs.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hψ_cd hp hptop
    change (TauCeti.beurlingLp p hp hptop (Measure.translateLp volume p v (hφ_mem.toLp φ)) :
        ℂ → ℂ) =ᵐ[volume]
      (Measure.translateLp volume p v (TauCeti.beurlingLp p hp hptop (hφ_mem.toLp φ)) : ℂ → ℂ)
    rw [htr_eq]
    filter_upwards [hBψ,
      Measure.coeFn_translateLp (mu := (volume : Measure ℂ)) v
        (TauCeti.beurlingLp p hp hptop (hφ_mem.toLp φ)),
      (measurePreserving_add_right (volume : Measure ℂ) v).quasiMeasurePreserving.ae_eq_comp hBφ]
      with z hzψ htr hzφ
    rw [htr, ← hzφ, ← hzψ]
    exact wirtingerDeriv_cauchyTransform_comp_add_right (hφ_cd.of_le (by simp)) hφ_cs v z
  -- Approximate `f` in `Lᵖ(ℂ)` by smooth compactly supported functions via mollification.
  have hdense : ∀ ε : ℝ, 0 < ε → ∃ u : Lp ℂ p (volume : Measure ℂ),
      L₁ u = L₂ u ∧ dist f u < ε := by
    intro ε hε
    have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
    obtain ⟨g, hg_cs, hfg, hgc, hg_mem⟩ :=
      (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hptop hε2
    let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
      ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
    have hφ_lim : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    let gₙ : ℕ → ℂ → ℂ := fun n ↦
      (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    have hlim : Tendsto (fun n ↦ eLpNorm (gₙ n - g) p volume) atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_normed_convolution_sub hptop hφ_lim hg_mem
    have hev := hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))
    rcases hev.exists with ⟨n, hn⟩
    have hcd : ContDiff ℝ (∞ : ℕ∞ω) (gₙ n) :=
      ((φ n).hasCompactSupport_normed).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ((φ n).contDiff_normed) hgc.locallyIntegrable
    have hcs : HasCompactSupport (gₙ n) :=
      HasCompactSupport.of_support_subset_isCompact
        ((φ n).hasCompactSupport_normed.isCompact.add hg_cs.isCompact)
        ((support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans
          (Set.add_subset_add (subset_tsupport _) (subset_tsupport _)))
    have hmem : MemLp (gₙ n) p volume := hcd.continuous.memLp_of_hasCompactSupport hcs
    refine ⟨hmem.toLp (gₙ n), hagree (gₙ n) hcd hcs, ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hed : eLpNorm ((f - hmem.toLp (gₙ n) : Lp ℂ p volume) : ℂ → ℂ) p volume <
        ENNReal.ofReal ε := by
      have heq : eLpNorm ((f - hmem.toLp (gₙ n) : Lp ℂ p volume) : ℂ → ℂ) p volume =
          eLpNorm (fun z ↦ (f z - g z) + (g z - gₙ n z)) p volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f (hmem.toLp (gₙ n)), hmem.coeFn_toLp] with z h1 h2
        rw [h1, Pi.sub_apply, h2]; ring
      rw [heq]
      have htri : eLpNorm (fun z ↦ (f z - g z) + (g z - gₙ n z)) p volume ≤
          eLpNorm (fun z ↦ f z - g z) p volume + eLpNorm (fun z ↦ g z - gₙ n z) p volume :=
        eLpNorm_add_le hp.le
      have hneg : eLpNorm (fun z ↦ g z - gₙ n z) p volume = eLpNorm (gₙ n - g) p volume := by
        rw [← eLpNorm_neg (gₙ n - g) p volume]
        congr 1; funext z; simp [Pi.sub_apply]
      calc eLpNorm (fun z ↦ (f z - g z) + (g z - gₙ n z)) p volume
          ≤ eLpNorm (fun z ↦ f z - g z) p volume + eLpNorm (fun z ↦ g z - gₙ n z) p volume := htri
        _ = eLpNorm (⇑f - g) p volume + eLpNorm (gₙ n - g) p volume := by rw [hneg]; rfl
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add_of_le_of_lt (hfg.trans_lt ENNReal.ofReal_lt_top).ne hfg hn
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    exact (ENNReal.toReal_lt_of_lt_ofReal hed)
  have hclosed : IsClosed {u : Lp ℂ p (volume : Measure ℂ) | L₁ u = L₂ u} :=
    isClosed_eq L₁.continuous L₂.continuous
  have hfmem : f ∈ closure {u : Lp ℂ p (volume : Measure ℂ) | L₁ u = L₂ u} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu, hdist⟩ := hdense ε hε
    exact ⟨u, hu, hdist⟩
  rw [hclosed.closure_eq] at hfmem
  exact hfmem

/-! ### Part 3: Pointwise multiplication on `Lᵖ(ℂ)` and the Beltrami resolvent -/

/-- Pointwise multiplication by an essentially bounded function preserves `MemLp`. -/
theorem memLp_beltramiMul {p : ℝ≥0∞} {k : ℝ} {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (f : Lp ℂ p (volume : Measure ℂ)) :
    MemLp (fun z ↦ μ z * f z) p volume :=
  MemLp.of_le_mul (Lp.memLp f) (c := k) (hμm.mul (Lp.aestronglyMeasurable f))
    (hμb.mono fun z hz ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))

/-- Pointwise multiplication by an essentially bounded measurable complex function `μ` on `Lᵖ`. -/
def beltramiMulLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℝ} {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_beltramiMul hμm hμb f).toLp (fun z ↦ μ z * f z)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with z hz
        dsimp only [Pi.add_apply]
        rw [hz, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with z hz
        simp [hz, smul_eq_mul, mul_left_comm] }
    k fun f ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_beltramiMul hμm hμb f).coeFn_toLp, hμb] with z hz hμz
      change ‖((memLp_beltramiMul hμm hμb f).toLp (fun z ↦ μ z * f z) : ℂ → ℂ) z‖ ≤ k * ‖f z‖
      rw [hz, norm_mul]
      exact mul_le_mul_of_nonneg_right hμz (norm_nonneg _)

/-- `beltramiMulLp` acts pointwise almost everywhere as multiplication by `μ`. -/
theorem coeFn_beltramiMulLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℝ} {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (f : Lp ℂ p (volume : Measure ℂ)) :
    (beltramiMulLp p hμm hμb f : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z * f z :=
  (memLp_beltramiMul hμm hμb f).coeFn_toLp

/-- The operator norm of `beltramiMulLp` is at most `k`. -/
theorem norm_beltramiMulLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℝ} (hk : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    ‖beltramiMulLp p hμm hμb‖ ≤ k :=
  LinearMap.mkContinuous_norm_le _ hk _

/-- Invertibility of `I - μ B` on `Lᵖ(ℂ)` whenever `k * ‖B‖_{Lᵖ} < 1`, together with the explicit
Neumann-series norm bound `‖(I - μ B)⁻¹‖ ≤ (1 - k * ‖B‖_{Lᵖ})⁻¹`. -/
theorem exists_beltramiResolvent {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤)
    {k : ℝ} (hk : 0 ≤ k) {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖ < 1) :
    ∃ E : Lp ℂ p (volume : Measure ℂ) ≃L[ℂ] Lp ℂ p (volume : Measure ℂ),
      (∀ f, E f = f - beltramiMulLp p hμm hμb (TauCeti.beurlingLp p hp hptop f)) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤
        (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖)⁻¹ := by
  let A : Lp ℂ p volume →L[ℂ] Lp ℂ p volume :=
    (beltramiMulLp p hμm hμb).comp (TauCeti.beurlingLp p hp hptop)
  have hAnorm : ‖A‖ ≤ k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_beltramiMulLp_le hk hμm hμb) (norm_nonneg _))
  have hAlt : ‖A‖ < 1 := hAnorm.trans_lt hcontr
  let I : Lp ℂ p (volume : Measure ℂ) ≃L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
    ContinuousLinearEquiv.refl ℂ (Lp ℂ p volume)
  have hsub : ‖(ContinuousLinearMap.id ℂ (Lp ℂ p volume) - A) - I.toContinuousLinearMap‖₊ <
      ‖I.symm.toContinuousLinearMap‖₊⁻¹ := by
    have hnorm_sub :
        ‖(ContinuousLinearMap.id ℂ (Lp ℂ p volume) - A) - I.toContinuousLinearMap‖ = ‖A‖ := by
      have : (ContinuousLinearMap.id ℂ (Lp ℂ p volume) - A) - I.toContinuousLinearMap = -A := by
        ext f; simp [I]
      rw [this, norm_neg]
    have hrefl_le : ‖I.symm.toContinuousLinearMap‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      change ‖ContinuousLinearMap.id ℂ (Lp ℂ p (volume : Measure ℂ))‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    rw [← NNReal.coe_lt_coe, coe_nnNorm, hnorm_sub]
    rcases eq_or_ne ‖I.symm.toContinuousLinearMap‖₊ 0 with h0 | hne
    · exfalso
      have htriv : ∀ x : Lp ℂ p volume, x = 0 := fun x ↦ by
        have hx := I.symm.toContinuousLinearMap.le_opNorm x
        have h0' : ‖I.symm.toContinuousLinearMap‖ = 0 := by rw [← coe_nnNorm, h0, NNReal.coe_zero]
        rw [h0', zero_mul] at hx
        have hx0 : ‖x‖ ≤ 0 := by simpa [I] using hx
        exact norm_eq_zero.1 (le_antisymm hx0 (norm_nonneg x))
      have hball : MemLp ((closedBall (0 : ℂ) 1).indicator (fun _ : ℂ ↦ (1 : ℂ))) p volume :=
        memLp_indicator_const p (measurableSet_closedBall (x := (0 : ℂ))).nullMeasurableSet (1 : ℂ)
          (Or.inr (measure_closedBall_lt_top (x := (0 : ℂ)) (r := 1)).ne)
      have hnz : hball.toLp _ ≠ 0 := by
        intro heq
        have hae : (closedBall (0 : ℂ) 1).indicator (fun _ : ℂ ↦ (1 : ℂ)) =ᵐ[volume] 0 :=
          (hball.coeFn_toLp.symm.trans (by rw [heq]; exact Lp.coeFn_zero ℂ p volume))
        have hzero : volume (closedBall (0 : ℂ) 1) = 0 := by
          have hsub : closedBall (0 : ℂ) 1 ⊆
              {z | (closedBall (0 : ℂ) 1).indicator (fun _ : ℂ ↦ (1 : ℂ)) z ≠ 0} := fun z hz ↦ by
            rw [Set.mem_ofPred_eq, indicator_of_mem hz]
            exact one_ne_zero
          exact measure_mono_null hsub (ae_iff.mp hae)
        exact (measure_closedBall_pos volume (0 : ℂ) one_pos).ne' hzero
      exact hnz (htriv _)
    · have h1le : (1 : ℝ) ≤ ((‖I.symm.toContinuousLinearMap‖₊⁻¹ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_inv, one_le_inv₀ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hne))]
        exact_mod_cast hrefl_le
      exact hAlt.trans_le h1le
  obtain ⟨E, hE⟩ := ContinuousLinearMap.isInvertible_of_norm_sub_lt I hsub
  have hE_apply : ∀ f, E f = f - beltramiMulLp p hμm hμb (TauCeti.beurlingLp p hp hptop f) := by
    intro f
    have := congrArg (fun T : Lp ℂ p volume →L[ℂ] Lp ℂ p volume ↦ T f) hE
    simpa [A] using this
  have hden_pos : 0 < 1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖ := sub_pos.2 hcontr
  refine ⟨E, hE_apply, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hden_pos.le) fun g ↦ ?_⟩
  set u := E.symm g
  have hug : u - A u = g := by
    have := E.apply_symm_apply g
    rwa [hE_apply u] at this
  have h1 : ‖u‖ ≤ ‖g‖ + ‖A‖ * ‖u‖ := by
    have hu_eq : u = g + A u := by rw [← hug]; abel
    calc ‖u‖ = ‖g + A u‖ := congrArg norm hu_eq
      _ ≤ ‖g‖ + ‖A u‖ := norm_add_le _ _
      _ ≤ ‖g‖ + ‖A‖ * ‖u‖ := by gcongr; exact A.le_opNorm u
  have h2 : (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖) * ‖u‖ ≤ ‖g‖ := by
    nlinarith [norm_nonneg u]
  rw [inv_mul_eq_div, le_div_iff₀' hden_pos]
  exact h2

/-- Solve the compactly supported Beltrami equation `h = μ (1 + B h)` in `Lᵖ(ℂ)`. -/
theorem exists_compactBeltrami_source {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk : 0 ≤ k) {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume)
    (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (hμsupp : Function.support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖ < 1) :
    ∃ h : Lp ℂ p (volume : Measure ℂ),
      (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ μ z * (1 + TauCeti.beurlingLp p hp hptop h z)) ∧
      (∀ᵐ z ∂volume, z ∉ closedBall 0 R → h z = 0) ∧
      ‖h‖ ≤ (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖)⁻¹ *
        (eLpNorm μ p volume).toReal := by
  have hμp : MemLp μ p volume := by
    have hle : ∀ᵐ z ∂volume,
        ‖μ z‖ ≤ ‖(closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ (k : ℂ)) z‖ := by
      filter_upwards [hμb] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) R
      · simpa [indicator_of_mem hmem, abs_of_nonneg hk] using hz
      · have h0 : μ z = 0 := by
          by_contra hne
          exact hmem (hμsupp hne)
        simp [h0]
    have hind : MemLp ((closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ (k : ℂ))) p volume :=
      memLp_indicator_const p (measurableSet_closedBall (x := (0 : ℂ))).nullMeasurableSet (k : ℂ)
        (Or.inr (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R)).ne)
    exact hind.mono hμm hle
  obtain ⟨E, hE, hEnorm⟩ := exists_beltramiResolvent hp hptop hk hμm hμb hcontr
  let h : Lp ℂ p (volume : Measure ℂ) := E.symm (hμp.toLp μ)
  have hfix : h - beltramiMulLp p hμm hμb (TauCeti.beurlingLp p hp hptop h) = hμp.toLp μ := by
    have := E.apply_symm_apply (hμp.toLp μ)
    rwa [hE h] at this
  have hae : (h : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z * (1 + TauCeti.beurlingLp p hp hptop h z) := by
    have h1 :
        ((h - beltramiMulLp p hμm hμb (TauCeti.beurlingLp p hp hptop h) :
            Lp ℂ p volume) : ℂ → ℂ) =ᵐ[volume]
          (hμp.toLp μ : ℂ → ℂ) := by
      rw [hfix]
    filter_upwards [h1,
      Lp.coeFn_sub h (beltramiMulLp p hμm hμb (TauCeti.beurlingLp p hp hptop h)),
      coeFn_beltramiMulLp hμm hμb (TauCeti.beurlingLp p hp hptop h), hμp.coeFn_toLp]
      with z h1z hsub hmul hμz
    rw [hsub, Pi.sub_apply, hmul, hμz] at h1z
    linear_combination h1z
  refine ⟨h, hae, ?_, ?_⟩
  · filter_upwards [hae] with z hz hnot
    rw [hz]
    have hμ0 : μ z = 0 := by
      by_contra hne
      exact hnot (hμsupp hne)
    rw [hμ0, zero_mul]
  · calc ‖h‖ = ‖E.symm.toContinuousLinearMap (hμp.toLp μ)‖ := rfl
      _ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖hμp.toLp μ‖ :=
          E.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖)⁻¹ * ‖hμp.toLp μ‖ :=
          mul_le_mul_of_nonneg_right hEnorm (norm_nonneg _)
      _ = (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖)⁻¹ * (eLpNorm μ p volume).toReal := by
          rw [Lp.norm_toLp]

/-- Stability estimate for two Beltrami sources `h₁, h₂ ∈ Lᵖ(ℂ)` with coefficients `μ₁, μ₂`
bounded by `k`. -/
theorem norm_sub_le_of_beltrami_source {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤)
    {k : ℝ} (hk : 0 ≤ k) {μ₁ μ₂ : ℂ → ℂ}
    (hμ₁m : AEStronglyMeasurable μ₁ volume) (hμ₁b : ∀ᵐ z ∂volume, ‖μ₁ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖ < 1)
    {h₁ h₂ : Lp ℂ p (volume : Measure ℂ)}
    (hh₁ : (h₁ : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ₁ z * (1 + TauCeti.beurlingLp p hp hptop h₁ z))
    (hh₂ : (h₂ : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ₂ z * (1 + TauCeti.beurlingLp p hp hptop h₂ z))
    (hrhs : MemLp (fun z ↦ (μ₁ z - μ₂ z) * (1 + TauCeti.beurlingLp p hp hptop h₂ z)) p volume) :
    ‖h₁ - h₂‖ ≤ (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖)⁻¹ *
      (eLpNorm (fun z ↦ (μ₁ z - μ₂ z) * (1 + TauCeti.beurlingLp p hp hptop h₂ z))
        p volume).toReal := by
  obtain ⟨E, hE, hEnorm⟩ := exists_beltramiResolvent hp hptop hk hμ₁m hμ₁b hcontr
  have hEeq : E (h₁ - h₂) = hrhs.toLp _ := by
    rw [hE]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (h₁ - h₂)
        (beltramiMulLp p hμ₁m hμ₁b (TauCeti.beurlingLp p hp hptop (h₁ - h₂))),
      Lp.coeFn_sub h₁ h₂,
      coeFn_beltramiMulLp hμ₁m hμ₁b (TauCeti.beurlingLp p hp hptop (h₁ - h₂)),
      Lp.coeFn_sub (TauCeti.beurlingLp p hp hptop h₁) (TauCeti.beurlingLp p hp hptop h₂),
      hh₁, hh₂, hrhs.coeFn_toLp] with z hsub1 hsub2 hmul hBsub h1z h2z hr
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hmul, map_sub, hBsub, Pi.sub_apply, h1z, h2z, hr]
    ring
  have hsymm : h₁ - h₂ = E.symm (hrhs.toLp _) := by
    rw [← hEeq, E.symm_apply_apply]
  calc ‖h₁ - h₂‖ = ‖E.symm.toContinuousLinearMap (hrhs.toLp _)‖ := by rw [hsymm]; rfl
    _ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖hrhs.toLp _‖ :=
        E.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖)⁻¹ * ‖hrhs.toLp _‖ :=
        mul_le_mul_of_nonneg_right hEnorm (norm_nonneg _)
    _ = (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp hptop‖)⁻¹ *
        (eLpNorm (fun z ↦ (μ₁ z - μ₂ z) * (1 + TauCeti.beurlingLp p hp hptop h₂ z))
          p volume).toReal := by
        rw [Lp.norm_toLp]

/-! ### Part 4: Wirtinger linear-map reconstruction and Cauchy transform `W^{1,p}` regularity -/

/-- The `ℝ`-linear map `v ↦ a * v + b * conj v` with Wirtinger derivatives `a` and `b`. -/
def mrWirtCLM (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • Complex.conjCLE.toContinuousLinearMap

@[simp]
theorem mr_wirtCLM_apply (a b v : ℂ) : mrWirtCLM a b v = a * v + b * conj v := rfl

/-- The operator norm of `mrWirtCLM a b` is at most `‖a‖ + ‖b‖`. -/
theorem mr_norm_wirtCLM_le (a b : ℂ) : ‖mrWirtCLM a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [mr_wirtCLM_apply]
  calc ‖a * v + b * conj v‖ ≤ ‖a * v‖ + ‖b * conj v‖ := norm_add_le _ _
    _ = ‖a‖ * ‖v‖ + ‖b‖ * ‖v‖ := by simp
    _ = (‖a‖ + ‖b‖) * ‖v‖ := by ring

/-- `mrWirtCLM` is `ℝ`-linear (in fact additive and `ℝ`-homogeneous) in `(a, b)`. -/
theorem wirtingerCLM_sub (a₁ b₁ a₂ b₂ : ℂ) :
    mrWirtCLM a₁ b₁ - mrWirtCLM a₂ b₂ = mrWirtCLM (a₁ - a₂) (b₁ - b₂) := by
  ext v; simp [mr_wirtCLM_apply]; ring

/-- At any point, `fderiv ℝ f z = mrWirtCLM (∂f z) (∂̄f z)`. -/
theorem beurling_fderiv_wirt (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ f z = mrWirtCLM (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z) := by
  ext v
  rw [mr_wirtCLM_apply, fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]

/-- The real determinant of `mrWirtCLM a b` is `‖a‖ ^ 2 - ‖b‖ ^ 2`. -/
theorem b_det_wirtCLM (a b : ℂ) :
    (mrWirtCLM a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI]
  have hmat :
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (mrWirtCLM a b).toLinearMap =
      !![a.re + b.re, -a.im + b.im; a.im + b.im, a.re - b.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        mr_wirtCLM_apply, sub_eq_add_neg, add_comm]
  rw [hmat, Matrix.det_fin_two_of, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- At any point, `(fderiv ℝ f z).det = complexJacobian f z`. -/
theorem mr_det_fderiv_eq_cJac (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  rw [beurling_fderiv_wirt, b_det_wirtCLM, complexJacobian_apply]

/-- Recovering `a` and `b` from `mrWirtCLM a b`: its Wirtinger components are `a` and `b`. -/
theorem beurling_wirtingerDeriv_of_hasFDerivAt {f : ℂ → ℂ} {z a b : ℂ}
    (hf : HasFDerivAt f (mrWirtCLM a b) z) :
    planarWirtingerDeriv f z = a ∧ planarWirtingerDerivBar f z = b := by
  have h1 : fderiv ℝ f z 1 = a + b := by simp [hf.fderiv]
  have hI : fderiv ℝ f z I = a * I - b * I := by simp [hf.fderiv]; ring
  constructor
  · rw [planarWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, h1, hI]
    ring_nf; simp [Complex.I_sq]; ring
  · rw [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, h1, hI]
    ring_nf; simp [Complex.I_sq]; ring

/-- **Global uniform bound for the Cauchy transform** of compactly supported `Lᵖ` data (`p > 2`):
there exists `C(p, R)` such that `‖cauchyTransform h w‖ ≤ C * ‖h‖_{Lᵖ}` for every `w ∈ ℂ`. -/
theorem exists_norm_cauchyTransform_le_global {p : ℝ≥0∞} (hp2 : 2 < p) (hptop : p ≠ ⊤) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℂ → ℂ}, MemLp h p volume → Function.support h ⊆ closedBall 0 R →
      ∀ w : ℂ, ‖TauCeti.cauchyTransform h w‖ ≤ C * (eLpNorm h p volume).toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp2.le
  have hp1_real : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).2 hp1
  set q : ℝ≥0∞ := p.conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1
  have hq2 : q < 2 := by
    have hinv : p⁻¹ + q⁻¹ = 1 := this.inv_add_inv_eq_one
    have hp_inv_lt : p⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.2 hp2
    have hq_inv_gt : (2 : ℝ≥0∞)⁻¹ < q⁻¹ := by
      have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      by_contra hle
      push Not at hle
      have : p⁻¹ + q⁻¹ < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by norm_num) hle) hp_inv_lt hle
      rw [hinv, h2] at this
      exact lt_irrefl 1 this
    exact ENNReal.inv_lt_inv.1 hq_inv_gt
  set R₀ : ℝ := max (2 * max R 0) 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR_le : R ≤ max R 0 := le_max_left R 0
  set C₁ : ℝ := Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (max R 0 + R₀)) q volume).toReal
  set C₂ : ℝ := 2 * Real.pi⁻¹ * (volume (closedBall (0 : ℂ) (max R 0)) ^ (1 - 1 / p.toReal)).toReal
  refine ⟨max C₁ C₂, le_trans (by positivity : 0 ≤ C₁) (le_max_left _ _),
    fun {h} hh hsupp w ↦ ?_⟩
  have hsupp' : Function.support h ⊆ closedBall 0 (max R 0) :=
    hsupp.trans (closedBall_subset_closedBall hR_le)
  by_cases hw : w ∈ closedBall (0 : ℂ) R₀
  · have hb := TauCeti.norm_cauchyTransform_le (p := p) (q := q) hq2 hh hsupp' hw
    calc ‖TauCeti.cauchyTransform h w‖ ≤ C₁ * (eLpNorm h p volume).toReal := hb
      _ ≤ max C₁ C₂ * (eLpNorm h p volume).toReal :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg
  · have hwnorm : R₀ < ‖w‖ := by
      simpa [mem_closedBall, dist_zero_right] using hw
    have hw_ge : 2 * max R 0 ≤ ‖w‖ := (le_max_left _ _).trans hwnorm.le
    have hw_ge1 : 1 ≤ ‖w‖ := (le_max_right _ _).trans hwnorm.le
    have hint : Integrable h volume := by
      have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) (max R 0))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      have h1 : IntegrableOn h (closedBall 0 (max R 0)) volume :=
        (hh.mono_measure Measure.restrict_le_self).integrable hp1
      rw [← integrable_indicator_iff measurableSet_closedBall] at h1
      refine h1.congr (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ closedBall (0 : ℂ) (max R 0)
      · simp [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz]
        symm; by_contra hne; exact hz (hsupp' hne)
    have hmul := TauCeti.norm_mul_norm_cauchyTransform_le hsupp' hint hw_ge
    have hL1 : ∫ z, ‖h z‖ ≤
        (volume (closedBall (0 : ℂ) (max R 0)) ^ (1 - 1 / p.toReal)).toReal *
          (eLpNorm h p volume).toReal := by
      have hset : ∫ z, ‖h z‖ = ∫ z in closedBall (0 : ℂ) (max R 0), ‖h z‖ := by
        rw [← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ closedBall (0 : ℂ) (max R 0)
        · simp [indicator_of_mem hz]
        · have : h z = 0 := by by_contra hne; exact hz (hsupp' hne)
          simp [indicator_of_notMem hz, this]
      rw [hset]
      have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1
        (hh.aestronglyMeasurable.restrict (s := closedBall 0 (max R 0)))
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hholder
      have hfin : eLpNorm h p (volume.restrict (closedBall 0 (max R 0))) *
          volume (closedBall (0 : ℂ) (max R 0)) ^ (1 - 1 / p.toReal) ≠ ⊤ := by
        have h1 : eLpNorm h p (volume.restrict (closedBall 0 (max R 0))) ≠ ⊤ :=
          ((eLpNorm_mono_measure h Measure.restrict_le_self).trans_lt hh.eLpNorm_lt_top).ne
        have h2 : volume (closedBall (0 : ℂ) (max R 0)) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg
            (sub_nonneg.2 (div_le_one_of_le₀ hp1_real ENNReal.toReal_nonneg))
            measure_closedBall_lt_top.ne
        exact ENNReal.mul_ne_top h1 h2
      calc ∫ z in closedBall (0 : ℂ) (max R 0), ‖h z‖
          = (eLpNorm h 1 (volume.restrict (closedBall 0 (max R 0)))).toReal := by
              rw [integral_norm_eq_lintegral_eNorm hh.aestronglyMeasurable.restrict,
                eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable.restrict]
        _ ≤ (eLpNorm h p (volume.restrict (closedBall 0 (max R 0))) *
              volume (closedBall (0 : ℂ) (max R 0)) ^ (1 - 1 / p.toReal)).toReal :=
            ENNReal.toReal_mono hfin hholder
        _ = (eLpNorm h p (volume.restrict (closedBall 0 (max R 0)))).toReal *
              (volume (closedBall (0 : ℂ) (max R 0)) ^ (1 - 1 / p.toReal)).toReal :=
            ENNReal.toReal_mul
        _ ≤ (eLpNorm h p volume).toReal *
              (volume (closedBall (0 : ℂ) (max R 0)) ^ (1 - 1 / p.toReal)).toReal :=
            mul_le_mul_of_nonneg_right
              (ENNReal.toReal_mono hh.eLpNorm_lt_top.ne
                (eLpNorm_mono_measure h Measure.restrict_le_self))
              ENNReal.toReal_nonneg
        _ = _ := mul_comm _ _
    have hnorm_le : ‖TauCeti.cauchyTransform h w‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖h z‖ := by
      have : 1 * ‖TauCeti.cauchyTransform h w‖ ≤ ‖w‖ * ‖TauCeti.cauchyTransform h w‖ :=
        mul_le_mul_of_nonneg_right hw_ge1 (norm_nonneg _)
      linarith
    calc ‖TauCeti.cauchyTransform h w‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖h z‖ := hnorm_le
      _ ≤ C₂ * (eLpNorm h p volume).toReal := by
          simp only [C₂, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hL1 (by positivity)) (by positivity)
      _ ≤ max C₁ C₂ * (eLpNorm h p volume).toReal :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg

/-- Smooth compactly supported mollification of compactly supported `h ∈ Lᵖ(ℂ)` (`2 < p < ∞`)
gives uniform convergence of Cauchy transforms and `Lᵖ` convergence of weak derivatives. -/
theorem cauchyTransform_hasWeakFDerivOn_and_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {R : ℝ} {h : ℂ → ℂ} (hh : MemLp h p volume)
    (hsupp : Function.support h ⊆ closedBall 0 R) :
    Continuous (TauCeti.cauchyTransform h) ∧
      TauCeti.HasWeakFDerivOn volume ⊤ (TauCeti.cauchyTransform h)
        (fun z ↦ mrWirtCLM
          (TauCeti.beurlingLp (F := ℂ) p (lt_trans (by norm_num) hp2) hptop (hh.toLp h) z)
          (h z)) := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp2
  have hp1_real : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).2 hp1.le
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hφ_lim : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let hₙ : ℕ → ℂ → ℂ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hsupp_n : ∀ n, Function.support (hₙ n) ⊆ closedBall 0 (max R 0 + 1) := by
    intro n z hz
    have hmem : z ∈ tsupport ((φ n).normed volume) + tsupport h :=
      Set.add_subset_add (subset_tsupport _) (subset_tsupport _)
        (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hz)
    rcases Set.mem_add.1 hmem with ⟨x, hx, y, hy, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by
      rw [(φ n).tsupport_normed_eq] at hx
      have hxb := mem_closedBall_zero_iff.1 hx
      have hle1 : (φ n).rOut ≤ 1 := by
        change 1 / ((n : ℝ) + 1) ≤ 1
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      exact hxb.trans hle1
    have hy' : ‖y‖ ≤ max R 0 := by
      have hts : tsupport h ⊆ closedBall 0 (max R 0) :=
        closure_minimal (hsupp.trans (closedBall_subset_closedBall (le_max_left R 0)))
          isClosed_closedBall
      exact mem_closedBall_zero_iff.1 (hts hy)
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le x y).trans (by linarith)
  have hcd_n : ∀ n, ContDiff ℝ (∞ : ℕ∞ω) (hₙ n) := fun n ↦ by
    have hhi : Integrable h volume := by
      have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) (max R 0))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      have h1 : IntegrableOn h (closedBall 0 (max R 0)) volume :=
        (hh.mono_measure Measure.restrict_le_self).integrable hp1.le
      rw [← integrable_indicator_iff measurableSet_closedBall] at h1
      refine h1.congr (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ closedBall (0 : ℂ) (max R 0)
      · simp [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz]; symm
        by_contra hne; exact hz (hsupp.trans (closedBall_subset_closedBall (le_max_left R 0)) hne)
    exact ((φ n).hasCompactSupport_normed).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed) hhi.locallyIntegrable
  have hcs_n : ∀ n, HasCompactSupport (hₙ n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _) (hsupp_n n)
  have hmem_n : ∀ n, MemLp (hₙ n) p volume := fun n ↦
    (hcd_n n).continuous.memLp_of_hasCompactSupport (hcs_n n)
  have hLp_conv : Tendsto (fun n ↦ eLpNorm (hₙ n - h) p volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub hptop hφ_lim hh
  have hLp_toLp : Tendsto (fun n ↦ (hmem_n n).toLp (hₙ n)) atTop (𝓝 (hh.toLp h)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hto : Tendsto (fun n ↦ (eLpNorm (hₙ n - h) p volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp_conv
    refine hto.congr fun n ↦ ?_
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      ((hmem_n n).coeFn_toLp.sub hh.coeFn_toLp)).symm
  -- Global uniform convergence `T (hₙ n) → T h`.
  obtain ⟨C, hC_nonneg, hC⟩ := exists_norm_cauchyTransform_le_global hp2 hptop (max R 0 + 1)
  have hunif : TendstoUniformly (fun n ↦ TauCeti.cauchyTransform (hₙ n))
      (TauCeti.cauchyTransform h) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim' : Tendsto (fun n ↦ C * (eLpNorm (hₙ n - h) p volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_const_nhds.mul
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp_conv)
    filter_upwards [hlim'.eventually (Iio_mem_nhds hε)] with n hn w
    have hdiff_mem : MemLp (hₙ n - h) p volume := (hmem_n n).sub hh
    have hdiff_supp : Function.support (hₙ n - h) ⊆ closedBall 0 (max R 0 + 1) := by
      intro z hz
      simp only [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hz
      by_cases h1 : hₙ n z ≠ 0
      · exact hsupp_n n h1
      · push Not at h1
        have h2 : h z ≠ 0 := by intro h0; exact hz (h1.trans h0.symm)
        exact closedBall_subset_closedBall (by linarith [le_max_left R 0]) (hsupp h2)
    have hTsub : TauCeti.cauchyTransform h w - TauCeti.cauchyTransform (hₙ n) w =
        -TauCeti.cauchyTransform (hₙ n - h) w := by
      have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
      have hq2 : p.conjExponent < 2 := by
        have hinv := this.inv_add_inv_eq_one
        have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
          rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        have hp_lt : p⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.2 hp2
        refine ENNReal.inv_lt_inv.1 ?_
        by_contra hle; push Not at hle
        have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by norm_num) hle) hp_lt hle
        rw [hinv, h2] at this; exact lt_irrefl 1 this
      have hi1 : Integrable (fun z ↦ (w - z)⁻¹ • hₙ n z) volume :=
        TauCeti.integrable_sub_inv_smul_of_memLp hq2 (hmem_n n) (hsupp_n n) w
      have hi2 : Integrable (fun z ↦ (w - z)⁻¹ • h z) volume :=
        TauCeti.integrable_sub_inv_smul_of_memLp hq2 hh hsupp w
      simp only [TauCeti.cauchyTransform_apply, Pi.sub_apply, smul_sub]
      rw [integral_sub hi1 hi2, smul_sub, neg_sub]
    rw [dist_eq_norm, hTsub, norm_neg]
    exact (hC hdiff_mem hdiff_supp w).trans_lt hn
  have hT_cont : Continuous (TauCeti.cauchyTransform h) :=
    hunif.continuous (Eventually.frequently (Eventually.of_forall fun n ↦
      ((hcs_n n).contDiff_cauchyTransform (hcd_n n)).continuous))
  refine ⟨hT_cont, ?_⟩
  -- Weak Fréchet derivative on every ball `ball 0 M`, then pass to `⊤`.
  set W : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    mrWirtCLM (TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z) (h z)
  have hW_mem : MemLp W p volume := by
    have h1 : MemLp (fun z ↦ TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z) p volume :=
      Lp.memLp _
    have hsm : AEStronglyMeasurable W volume := by
      have ha : AEStronglyMeasurable
          (fun z ↦ (TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z) •
            ContinuousLinearMap.id ℝ ℂ) volume :=
        h1.aestronglyMeasurable.smul_const _
      have hb : AEStronglyMeasurable
          (fun z ↦ (h z) • Complex.conjCLE.toContinuousLinearMap) volume :=
        hh.aestronglyMeasurable.smul_const _
      exact ha.add hb
    refine (h1.norm.add hh.norm).mono hsm (Eventually.of_forall fun z ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mr_norm_wirtCLM_le _ _
  have hW_loc : ∀ v : ℂ, LocallyIntegrableOn (fun z ↦ W z v) (⊤ : Opens ℂ) volume := fun v ↦ by
    have hv : MemLp (fun z ↦ W z v) p volume :=
      (ContinuousLinearMap.apply ℝ ℂ v).comp_memLp' hW_mem
    exact (hv.locallyIntegrable hp1.le).locallyIntegrableOn _
  -- Show `HasWeakFDerivOn` on every open ball `ball 0 M`, then pass to `⊤`.
  have hball : ∀ M : ℝ, TauCeti.HasWeakFDerivOn volume ⟨ball 0 M, isOpen_ball⟩
      (TauCeti.cauchyTransform h) W := by
    intro M
    let ΩM : Opens ℂ := ⟨ball 0 M, isOpen_ball⟩
    let Wₙ : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n z ↦
      mrWirtCLM (TauCeti.beurlingLp (F := ℂ) p hp1 hptop ((hmem_n n).toLp (hₙ n)) z) (hₙ n z)
    have hweak_n :
        ∀ n, TauCeti.HasWeakFDerivOn volume ΩM (TauCeti.cauchyTransform (hₙ n)) (Wₙ n) := by
      intro n
      have hcdT : ContDiff ℝ 1 (TauCeti.cauchyTransform (hₙ n)) :=
        ((hcs_n n).contDiff_cauchyTransform (hcd_n n)).of_le (by simp)
      have hcl : TauCeti.HasWeakFDerivOn volume ΩM (TauCeti.cauchyTransform (hₙ n))
          (fderiv ℝ (TauCeti.cauchyTransform (hₙ n))) :=
        TauCeti.hasWeakFDerivOn_of_differentiableOn
          ((hcdT.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
          (fun z _ ↦ hcdT.differentiable one_ne_zero z)
      refine hcl.congr_ae_deriv ?_
      have hBn := (hcs_n n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp (hcd_n n) hp1 hptop
      filter_upwards [ae_restrict_of_ae hBn] with z hz
      rw [beurling_fderiv_wirt]
      have hbar : planarWirtingerDerivBar (TauCeti.cauchyTransform (hₙ n)) z = hₙ n z :=
        (hcs_n n).conjWirtingerDeriv_cauchyTransform ((hcd_n n).of_le (by simp)) z
      have hdz : planarWirtingerDeriv (TauCeti.cauchyTransform (hₙ n)) z =
          TauCeti.beurlingLp p hp1 hptop ((hmem_n n).toLp (hₙ n)) z := by
        simpa [planarWirtingerDeriv_apply] using hz
      rw [hdz, hbar]
    have hconv_u : Tendsto (fun n ↦ ∫⁻ z in (ΩM : Set ℂ),
        ‖TauCeti.cauchyTransform (hₙ n) z - TauCeti.cauchyTransform h z‖ₑ ∂volume) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      have hvol_lt : volume (ball (0 : ℂ) M) < ⊤ := measure_ball_lt_top
      obtain ⟨δ, hδpos, hδ⟩ :
          ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * volume (ball (0 : ℂ) M) ≤ ε := by
        rcases eq_or_ne (volume (ball (0 : ℂ) M)) 0 with h0 | hne
        · exact ⟨1, one_pos, by simp [h0]⟩
        · rcases eq_or_ne ε ⊤ with rfl | hεtop
          · exact ⟨1, one_pos, le_top⟩
          · refine ⟨(ε / volume (ball (0 : ℂ) M)).toReal,
              ENNReal.toReal_pos (ENNReal.div_pos hε.ne' hvol_lt.ne).ne'
                (ENNReal.div_ne_top hεtop hne), ?_⟩
            rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hεtop hne),
              ENNReal.div_mul_cancel hne hvol_lt.ne]
      rw [← Filter.eventually_atTop]
      filter_upwards [(Metric.tendstoUniformly_iff.1 hunif) δ hδpos] with n hn
      calc ∫⁻ z in (ΩM : Set ℂ), ‖TauCeti.cauchyTransform (hₙ n) z - TauCeti.cauchyTransform h z‖ₑ
          ≤ ∫⁻ _ in (ΩM : Set ℂ), ENNReal.ofReal δ :=
            setLIntegral_mono_ae' isOpen_ball.measurableSet (Eventually.of_forall fun z _ ↦ by
              rw [← ofReal_norm, ← dist_eq_norm, dist_comm]
              exact ENNReal.ofReal_le_ofReal (hn z).le)
        _ = ENNReal.ofReal δ * volume (ball (0 : ℂ) M) := by
            rw [setLIntegral_const]; rfl
        _ ≤ ε := hδ
    have hconv_W : Tendsto (fun n ↦ ∫⁻ z in (ΩM : Set ℂ), ‖Wₙ n z - W z‖ₑ ∂volume) atTop (𝓝 0) := by
      have hBconv : Tendsto (fun n ↦
          eLpNorm (fun z ↦ TauCeti.beurlingLp (F := ℂ) p hp1 hptop ((hmem_n n).toLp (hₙ n)) z -
            TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z) p volume) atTop (𝓝 0) := by
        have hBt := ((TauCeti.beurlingLp (F := ℂ) p hp1 hptop).continuous.tendsto _).comp hLp_toLp
        rw [tendsto_iff_norm_sub_tendsto_zero] at hBt
        have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hBt
        simp only [ENNReal.ofReal_zero] at h0
        refine h0.congr fun n ↦ ?_
        rw [Function.comp_apply, ofReal_norm, MeasureTheory.Lp.eNorm_def]
        exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
      have hWp : Tendsto (fun n ↦ eLpNorm (fun z ↦ Wₙ n z - W z) p volume) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hBconv.add hLp_conv) (fun _ ↦ bot_le) fun n ↦ ?_
        have hW_meas : AEStronglyMeasurable (fun z ↦ Wₙ n z - W z) volume :=
          (((Lp.aestronglyMeasurable _).smul_const _).add
            ((hmem_n n).aestronglyMeasurable.smul_const _)).sub hW_mem.aestronglyMeasurable
        calc eLpNorm (fun z ↦ Wₙ n z - W z) p volume
            ≤ eLpNorm ((fun z ↦
                ‖TauCeti.beurlingLp (F := ℂ) p hp1 hptop ((hmem_n n).toLp (hₙ n)) z -
                  TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z‖) +
                (fun z ↦ ‖hₙ n z - h z‖)) p volume :=
              eLpNorm_mono_ae_real hW_meas (Eventually.of_forall fun z ↦ by
                dsimp only [Wₙ, W, Pi.add_apply]
                rw [wirtingerCLM_sub]
                exact mr_norm_wirtCLM_le _ _)
          _ ≤ eLpNorm (fun z ↦
                ‖TauCeti.beurlingLp (F := ℂ) p hp1 hptop ((hmem_n n).toLp (hₙ n)) z -
                  TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z‖) p volume +
              eLpNorm (fun z ↦ ‖hₙ n z - h z‖) p volume :=
              eLpNorm_add_le hp1.le
          _ = eLpNorm (fun z ↦
                TauCeti.beurlingLp (F := ℂ) p hp1 hptop ((hmem_n n).toLp (hₙ n)) z -
                  TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z) p volume +
              eLpNorm (hₙ n - h) p volume := by
              rw [eLpNorm_norm, eLpNorm_norm]
              · rfl
              · exact (hmem_n n).aestronglyMeasurable.sub hh.aestronglyMeasurable
              · exact (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
      have hfactor_ne : volume (ball (0 : ℂ) M) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg
          (sub_nonneg.2 (div_le_one_of_le₀ hp1_real ENNReal.toReal_nonneg))
          measure_ball_lt_top.ne
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          rw [← zero_mul (volume (ball (0 : ℂ) M) ^ (1 - 1 / p.toReal))]
          exact ENNReal.Tendsto.mul_const hWp (Or.inr hfactor_ne))
        (fun _ ↦ bot_le) fun n ↦ ?_
      have hmeas_n : AEStronglyMeasurable (fun z ↦ Wₙ n z - W z) (volume.restrict ΩM) := by
        have h1 : AEStronglyMeasurable (Wₙ n) volume :=
          ((Lp.aestronglyMeasurable _).smul_const _).add
            ((hmem_n n).aestronglyMeasurable.smul_const _)
        exact (h1.sub hW_mem.aestronglyMeasurable).restrict
      rw [← eLpNorm_one_eq_lintegral_eNorm hmeas_n]
      have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1.le hmeas_n
      rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hhol
      exact hhol.trans
        (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le)
    exact TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
      (hT_cont.locallyIntegrable.locallyIntegrableOn _)
      (fun v ↦ (hW_loc v).mono_set (subset_univ _))
      hweak_n hconv_u hconv_W
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hT_cont.locallyIntegrable.locallyIntegrableOn _, hW_loc v, fun φ ↦ ?_⟩
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  have hM' : tsupport (φ : ℂ → ℝ) ⊆ ball (0 : ℂ) M := hM
  let φM : 𝓓(⟨ball (0 : ℂ) M, isOpen_ball⟩, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, hM'⟩
  exact (TauCeti.hasWeakFDerivOn_iff.1 (hball M) v).integral_lineDeriv_smul_eq_neg_integral_smul φM

/-! ### Part 5: Calderón–Zygmund a.e. differentiability for `W^{1,p}_loc` (`p > 2`) -/

private theorem ae_hasFDerivAt_real_of_hasWeakFDerivOn_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {u : ℂ → ℝ} {U : ℂ → ℂ →L[ℝ] ℝ}
    (hu_cont : Continuous u) (hweak : TauCeti.HasWeakFDerivOn volume ⊤ u U)
    (hU_loc : ∀ R : ℝ, MemLp U p (volume.restrict (ball 0 R))) :
    ∀ᵐ z ∂volume, HasFDerivAt u (U z) z := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp2.le
  have hp_fin : 2 < p.toReal := by
    have := ENNReal.toReal_strict_mono hptop hp2
    simpa using this
  have hp_pos : 0 < p.toReal := by linarith
  have hdim : (Module.finrank ℝ ℂ : ℝ≥0∞) < p := by
    simpa [Complex.finrank_real_complex] using hp2
  -- Cover `ℂ` by open balls `ball 0 (N + 1)` and prove a.e. differentiability on each ball.
  suffices hball : ∀ N : ℕ, ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) (N + 1)), HasFDerivAt u (U z) z by
    have hcov : (⋃ N : ℕ, ball (0 : ℂ) ((N : ℝ) + 1)) = Set.univ := by
      ext z; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      exact ⟨N, by linarith⟩
    rw [← Measure.restrict_univ (μ := (volume : Measure ℂ)), ← hcov]
    exact (ae_restrict_iUnion_iff _ _).2 hball
  intro N
  set R : ℝ := (N : ℝ) + 2
  let Ω : Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
  have hsub : ball (0 : ℂ) ((N : ℝ) + 1) ⊆ Ω := ball_subset_ball (by linarith)
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℂ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hu_mem : MemLp u p (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hu_cont.continuousOn
    refine (memLp_const M).mono' hu_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    exact hM z (ball_subset_closedBall hz)
  obtain ⟨w, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_mem (hU_loc R) (hweak.mono le_top)
  -- Pick a countable dense subset `D` of `ℂ` to get `Lᵖ`-Lebesgue points of `∇w`.
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hleb_D : ∀ q ∈ D, ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun r ↦ ⨍ y in closedBall z r, ‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal ∂volume)
        (𝓝[>] 0) (𝓝 (‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal)) := by
    intro q _
    let g : ℂ → ℝ := (ball (0 : ℂ) R).indicator fun y ↦ ‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal
    have hg_int : Integrable g volume := by
      rw [integrable_indicator_iff isOpen_ball.measurableSet]
      have hgrad_p : MemLp (fun y ↦ TauCeti.W1p.gradient w y - q) p (volume.restrict Ω) :=
        (Lp.memLp (TauCeti.W1p.gradient w)).sub (memLp_const q)
      exact hgrad_p.integrable_norm_rpow (by positivity) hptop
    have havg := Besicovitch.ae_tendsto_average_closedBall (volume : Measure ℂ)
      hg_int.locallyIntegrable
    filter_upwards [ae_restrict_of_ae havg, ae_restrict_mem isOpen_ball.measurableSet] with z hz hzΩ
    have hz_ball : z ∈ ball (0 : ℂ) R := hzΩ
    have hball_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall z r ⊆ Ω := by
      obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 isOpen_ball z hzΩ
      filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨_, hrδ⟩
      exact (closedBall_subset_ball hrδ).trans hδΩ
    simp only [g, indicator_of_mem hz_ball] at hz
    refine hz.congr' ?_
    filter_upwards [hball_ev] with r hr
    refine setAverage_congr_fun measurableSet_closedBall (Eventually.of_forall fun y hy ↦ ?_)
    have hy_ball : y ∈ ball (0 : ℂ) R := hr hy
    simp [indicator_of_mem hy_ball]
  have hleb_all : ∀ᵐ z ∂volume.restrict Ω, ∀ q ∈ D,
      Tendsto (fun r ↦ ⨍ y in closedBall z r, ‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal ∂volume)
        (𝓝[>] 0) (𝓝 (‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal)) :=
    (ae_ball_iff hD_cnt).2 hleb_D
  obtain ⟨C₀, hC₀_pos, hMorrey⟩ :=
    TauCeti.W1p.exists_dist_preciseRepresentative_le (mu := (volume : Measure ℂ)) hdim
  -- Restrict to `ball 0 (N + 1) ⊆ Ω`.
  have hgood : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) ((N : ℝ) + 1)),
      z ∈ ball (0 : ℂ) ((N : ℝ) + 1) ∧
      TauCeti.W1p.gradient w z = (InnerProductSpace.toDual ℝ ℂ).symm (U z) ∧
      ∀ q ∈ D, Tendsto
        (fun r ↦ ⨍ y in closedBall z r, ‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal ∂volume)
        (𝓝[>] 0) (𝓝 (‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal)) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsub hw_grad,
      ae_restrict_of_ae_restrict_of_subset hsub hleb_all] with z hz hgrad hleb
    exact ⟨hz, hgrad, hleb⟩
  filter_upwards [hgood] with z ⟨hz_ball, hz_grad, hz_leb⟩
  have hzΩ : z ∈ (Ω : Set ℂ) := hsub hz_ball
  -- Step 1: `z` is an `Lᵖ`-Lebesgue point of `∇w`.
  have hlim_z : Tendsto
      (fun r ↦ ⨍ y in closedBall z r,
        ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow0 : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ p.toReal * (2 * t ^ p.toReal)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ p.toReal) (𝓝 0) (𝓝 ((0 : ℝ) ^ p.toReal)) :=
        (Real.continuous_rpow_const hp_pos.le).tendsto 0
      rw [Real.zero_rpow hp_pos.ne'] at h1
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul h1)
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hpow0 (ε / 2) (half_pos hε))
    have hδ_lt : ∃ q ∈ D, dist q (TauCeti.W1p.gradient w z) < δ := by
      obtain ⟨q, hqb, hqD⟩ :=
        hD_dense.inter_open_nonempty (ball (TauCeti.W1p.gradient w z) δ) isOpen_ball
          ⟨_, mem_ball_self hδpos⟩
      exact ⟨q, hqD, hqb⟩
    rcases hδ_lt with ⟨q, hqD, hqdist⟩
    have hq_small :
        (2 : ℝ) ^ p.toReal * (2 * ‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal) < ε / 2 := by
      have hd : dist ‖TauCeti.W1p.gradient w z - q‖ 0 < δ := by
        rw [dist_comm, dist_eq_norm] at hqdist
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact hqdist
      have hbound := hδ hd
      have hnn : 0 ≤ (2 : ℝ) ^ p.toReal * (2 * ‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal) := by
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hbound
      exact hbound
    have h2p_pos : 0 < (2 : ℝ) ^ p.toReal := Real.rpow_pos_of_pos two_pos _
    have hε' : 0 < ε / (2 * (2 : ℝ) ^ p.toReal) := by positivity
    have hball_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall z r ⊆ Ω := by
      obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.isOpen_iff.1 isOpen_ball z hzΩ
      filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hrr₀⟩
      exact (closedBall_subset_ball hrr₀).trans hr₀Ω
    filter_upwards [self_mem_nhdsWithin, hball_ev,
      (Metric.tendsto_nhds.1 (hz_leb q hqD)) (ε / (2 * (2 : ℝ) ^ p.toReal)) hε']
      with r hrpos hrΩ hrq
    have : IsFiniteMeasure (volume.restrict (closedBall z r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have havg_nn : 0 ≤ ⨍ y in closedBall z r,
        ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have hint1 : IntegrableOn
        (fun y ↦ ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal)
        (closedBall z r) volume := by
      have hmem : MemLp (fun y ↦ TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z) p
          (volume.restrict (closedBall z r)) :=
        ((Lp.memLp (TauCeti.W1p.gradient w)).mono_measure (Measure.restrict_mono hrΩ le_rfl)).sub
          (memLp_const _)
      exact hmem.integrable_norm_rpow (by positivity) hptop
    have hint2 : IntegrableOn (fun y ↦ (2 : ℝ) ^ p.toReal *
        (‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal + ‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal))
        (closedBall z r) volume := by
      have hmem : MemLp (fun y ↦ TauCeti.W1p.gradient w y - q) p
          (volume.restrict (closedBall z r)) :=
        ((Lp.memLp (TauCeti.W1p.gradient w)).mono_measure (Measure.restrict_mono hrΩ le_rfl)).sub
          (memLp_const _)
      have hiq : IntegrableOn (fun y ↦ ‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal)
          (closedBall z r) volume := hmem.integrable_norm_rpow (by positivity) hptop
      exact (hiq.add (integrableOn_const (hs := measure_closedBall_lt_top.ne))).const_mul _
    have hpt : ∀ y, ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal ≤
        (2 : ℝ) ^ p.toReal *
          (‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal +
            ‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal) := by
      intro y
      set a := ‖TauCeti.W1p.gradient w y - q‖
      set b := ‖TauCeti.W1p.gradient w z - q‖
      have htri : ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ≤ 2 * max a b := by
        have h1 : ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ≤ a + b := by
          calc ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖
              = ‖(TauCeti.W1p.gradient w y - q) - (TauCeti.W1p.gradient w z - q)‖ := by abel_nf
            _ ≤ a + b := norm_sub_le _ _
        linarith [le_max_left a b, le_max_right a b]
      have hmax : (max a b) ^ p.toReal ≤ a ^ p.toReal + b ^ p.toReal := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]
          linarith [Real.rpow_nonneg (norm_nonneg (TauCeti.W1p.gradient w y - q)) p.toReal]
        · rw [max_eq_left hba]
          linarith [Real.rpow_nonneg (norm_nonneg (TauCeti.W1p.gradient w z - q)) p.toReal]
      calc ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal
          ≤ (2 * max a b) ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
        _ = (2 : ℝ) ^ p.toReal * (max a b) ^ p.toReal :=
            Real.mul_rpow two_pos.le (le_trans (norm_nonneg _) (le_max_left a b))
        _ ≤ (2 : ℝ) ^ p.toReal * (a ^ p.toReal + b ^ p.toReal) :=
            mul_le_mul_of_nonneg_left hmax h2p_pos.le
    have hvol_pos : 0 < volume.real (closedBall z r) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume z hrpos).ne' measure_closedBall_lt_top.ne
    have havg_le : ⨍ y in closedBall z r,
          ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume ≤
        (2 : ℝ) ^ p.toReal *
          ((⨍ y in closedBall z r, ‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal ∂volume) +
            ‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal) := by
      have hmono : ⨍ y in closedBall z r,
            ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume ≤
          ⨍ y in closedBall z r, (2 : ℝ) ^ p.toReal *
            (‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal + ‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal)
            ∂volume := by
        simp only [setAverage_eq, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono hint1 hint2 hpt) (by positivity)
      refine hmono.trans_eq ?_
      have hiq : IntegrableOn (fun y ↦ ‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal)
          (closedBall z r) volume := by
        have hmem : MemLp (fun y ↦ TauCeti.W1p.gradient w y - q) p
            (volume.restrict (closedBall z r)) :=
          ((Lp.memLp (TauCeti.W1p.gradient w)).mono_measure (Measure.restrict_mono hrΩ le_rfl)).sub
            (memLp_const _)
        exact hmem.integrable_norm_rpow (by positivity) hptop
      simp only [setAverage_eq, smul_eq_mul]
      rw [integral_const_mul, integral_add hiq
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)), setIntegral_const, smul_eq_mul]
      field_simp [hvol_pos.ne']
    have hrq' : ⨍ y in closedBall z r, ‖TauCeti.W1p.gradient w y - q‖ ^ p.toReal ∂volume <
        ‖TauCeti.W1p.gradient w z - q‖ ^ p.toReal + ε / (2 * (2 : ℝ) ^ p.toReal) := by
      have := (Real.dist_eq _ _).symm ▸ hrq
      linarith [(abs_lt.1 this).2]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn]
    have hmul_eq : (2 : ℝ) ^ p.toReal * (ε / (2 * (2 : ℝ) ^ p.toReal)) = ε / 2 := by
      field_simp [h2p_pos.ne']
    nlinarith
  -- Step 2: Subtract the linear map `U z` inside `W^{1,p}(Ω)`.
  obtain ⟨vℓ, hvℓ_val, hvℓ_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := (volume : Measure ℂ))
      (Omega := Ω) (p := p) isBounded_ball (U z)
  let wd : TauCeti.W1p (volume : Measure ℂ) Ω p := w - vℓ
  have hwd_val : ∀ y ∈ (Ω : Set ℂ),
      TauCeti.MeasureTheory.preciseRepresentative (volume : Measure ℂ) (TauCeti.W1p.value wd) y =
        u y - U z y := by
    have hcont1 : ContinuousOn
        (TauCeti.MeasureTheory.preciseRepresentative (volume : Measure ℂ)
          (TauCeti.W1p.value wd)) Ω :=
      TauCeti.W1p.continuousOn_preciseRepresentative hdim wd
    have hcont2 : ContinuousOn (fun y ↦ u y - U z y) Ω :=
      (hu_cont.sub (U z).continuous).continuousOn
    have hae_eq : TauCeti.MeasureTheory.preciseRepresentative (volume : Measure ℂ)
        (TauCeti.W1p.value wd) =ᵐ[volume.restrict Ω] fun y ↦ u y - U z y := by
      filter_upwards [(TauCeti.W1p.ae_eq_preciseRepresentative wd).symm,
        TauCeti.W1p.value_sub_ae w vℓ, hw_val, hvℓ_val] with y hp hsub hu hv
      rw [hp, hsub, Pi.sub_apply, hu, hv]
    intro y hy
    by_contra hne
    let S : Set ℂ := {x ∈ (Ω : Set ℂ) |
      TauCeti.MeasureTheory.preciseRepresentative (volume : Measure ℂ) (TauCeti.W1p.value wd) x ≠
        u x - U z x}
    have hS_open : IsOpen S := by
      have h1 : IsOpen {x : Ω |
          TauCeti.MeasureTheory.preciseRepresentative (volume : Measure ℂ)
            (TauCeti.W1p.value wd) x ≠ u x - U z x} :=
        isOpen_ne_fun hcont1.domRestrict hcont2.domRestrict
      rw [isOpen_induced_iff] at h1
      rcases h1 with ⟨V, hV, hVeq⟩
      have hSV : S = V ∩ (Ω : Set ℂ) := by
        ext x
        constructor
        · intro ⟨hxΩ, hxne⟩
          have : (⟨x, hxΩ⟩ : Ω) ∈ Subtype.val ⁻¹' V := by
            rw [hVeq]; exact hxne
          exact ⟨this, hxΩ⟩
        · intro ⟨hxV, hxΩ⟩
          have : (⟨x, hxΩ⟩ : Ω) ∈ Subtype.val ⁻¹' V := hxV
          rw [hVeq] at this
          exact ⟨hxΩ, this⟩
      rw [hSV]
      exact hV.inter isOpen_ball
    have hS_pos : 0 < volume S := hS_open.measure_pos volume ⟨y, hy, hne⟩
    have hS_zero : volume S = 0 := by
      have hsubS : S ⊆ {x | TauCeti.MeasureTheory.preciseRepresentative (volume : Measure ℂ)
          (TauCeti.W1p.value wd) x ≠ u x - U z x} := fun _ hx ↦ hx.2
      have h1 : (volume.restrict Ω) S = 0 := measure_mono_null hsubS (ae_iff.1 hae_eq)
      rwa [Measure.restrict_apply hS_open.measurableSet,
        inter_eq_left.2 (show S ⊆ (Ω : Set ℂ) from fun _ hx ↦ hx.1)] at h1
    exact hS_pos.ne' hS_zero
  have hwd_grad : TauCeti.W1p.gradient wd =ᵐ[volume.restrict Ω]
      fun y ↦ TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z := by
    filter_upwards [TauCeti.W1p.gradient_sub_ae w vℓ, hvℓ_grad] with y hsub hv
    rw [hsub, Pi.sub_apply, hv, hz_grad]
  -- Step 3: Deduce `HasFDerivAt u (U z) z` from the local Morrey inequality on `wd`.
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := C₀ * (Real.pi * 4) ^ (1 / p.toReal)
  have hK_pos : 0 < K := by positivity
  have hpow_lim : Tendsto
      (fun r ↦ (⨍ y in closedBall z r,
        ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume) ^ (1 / p.toReal))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p.toReal)).tendsto 0
    rw [Real.zero_rpow (by positivity)] at h1
    exact h1.comp hlim_z
  have hsmall_r : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (⨍ y in closedBall z r,
        ‖TauCeti.W1p.gradient w y - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume) ^ (1 / p.toReal) <
        c / K :=
    hpow_lim.eventually (Iio_mem_nhds (div_pos hc hK_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsmall_r
  rcases hsmall_r with ⟨η, hηpos, hη⟩
  have hdist_mem : ball z (min (1 / 2) (η / 2)) ∈ 𝓝 z :=
    ball_mem_nhds z (lt_min (by norm_num) (half_pos hηpos))
  filter_upwards [hdist_mem] with y hy
  by_cases hyz : y = z
  · subst hyz; simp
  set d : ℝ := dist z y
  have hd_pos : 0 < d := dist_pos.2 (Ne.symm hyz)
  have hd_lt_half : d < 1 / 2 := by
    rw [mem_ball, dist_comm] at hy
    exact hy.trans_le (min_le_left _ _)
  have h2d_lt_eta : 2 * d < η := by
    rw [mem_ball, dist_comm] at hy
    have : d < η / 2 := hy.trans_le (min_le_right _ _)
    linarith
  have hcb_sub : closedBall z (2 * d) ⊆ Ω := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have hz_norm : ‖z‖ < (N : ℝ) + 1 := by simpa [mem_ball, dist_zero_right] using hz_ball
    change x ∈ ball (0 : ℂ) R
    rw [mem_ball, dist_zero_right]
    have : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - z) z
    linarith
  have hmor := hMorrey wd (x := z) (y := y) hcb_sub
  have hdist_eq : dist (TauCeti.MeasureTheory.preciseRepresentative (volume : Measure ℂ)
        (TauCeti.W1p.value wd) z)
      (TauCeti.MeasureTheory.preciseRepresentative (volume : Measure ℂ)
        (TauCeti.W1p.value wd) y) = ‖u y - u z - U z (y - z)‖ := by
    have hyΩ : y ∈ (Ω : Set ℂ) := hcb_sub (by
      rw [mem_closedBall, dist_comm]; linarith)
    rw [hwd_val z hzΩ, hwd_val y hyΩ, dist_comm, Real.dist_eq, map_sub]
    congr 1; ring
  have hexp_eq : (((1 : ℝ≥0∞) - (Module.finrank ℝ ℂ : ℝ≥0∞) / p).toNNReal : ℝ) =
      1 - 2 / p.toReal := by
    have hdiv_le : (Module.finrank ℝ ℂ : ℝ≥0∞) / p ≤ 1 :=
      ENNReal.div_le_of_le_mul (by simpa using hdim.le)
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_natCast, Complex.finrank_real_complex]
    norm_num
  have hgrad_bound : (eLpNorm (TauCeti.W1p.gradient wd) p
        (volume.restrict (ball z (2 * d)))).toReal ≤
      (Real.pi * 4) ^ (1 / p.toReal) * d ^ (2 / p.toReal) *
        (⨍ x in closedBall z (2 * d),
          ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume) ^
            (1 / p.toReal) := by
    have hae_cb : TauCeti.W1p.gradient wd =ᵐ[volume.restrict (closedBall z (2 * d))]
        fun x ↦ TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z :=
      ae_restrict_of_ae_restrict_of_subset hcb_sub hwd_grad
    have hmono1 : eLpNorm (TauCeti.W1p.gradient wd) p (volume.restrict (ball z (2 * d))) ≤
        eLpNorm (fun x ↦ TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z) p
          (volume.restrict (closedBall z (2 * d))) := by
      calc eLpNorm (TauCeti.W1p.gradient wd) p (volume.restrict (ball z (2 * d)))
          ≤ eLpNorm (TauCeti.W1p.gradient wd) p (volume.restrict (closedBall z (2 * d))) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)
        _ = eLpNorm (fun x ↦ TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z) p
              (volume.restrict (closedBall z (2 * d))) :=
            eLpNorm_congr_ae hae_cb
    have : IsFiniteMeasure (volume.restrict (closedBall z (2 * d))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hmem_cb : MemLp (fun x ↦ TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z) p
        (volume.restrict (closedBall z (2 * d))) :=
      ((Lp.memLp (TauCeti.W1p.gradient w)).mono_measure (Measure.restrict_mono hcb_sub le_rfl)).sub
        (memLp_const _)
    have htoReal_le : (eLpNorm (TauCeti.W1p.gradient wd) p
          (volume.restrict (ball z (2 * d)))).toReal ≤
        (eLpNorm (fun x ↦ TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z) p
          (volume.restrict (closedBall z (2 * d)))).toReal :=
      ENNReal.toReal_mono hmem_cb.eLpNorm_lt_top.ne hmono1
    refine htoReal_le.trans_eq ?_
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hlin_eq : (∫⁻ x in closedBall z (2 * d),
          ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z‖ₑ ^ p.toReal ∂volume).toReal =
        ∫ x in closedBall z (2 * d),
          ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        ((Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
          hmem_cb.aestronglyMeasurable.norm)]
      congr 1
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmem_cb.aestronglyMeasurable,
      ← ENNReal.toReal_rpow, hlin_eq]
    have hvol_cb : volume.real (closedBall z (2 * d)) = Real.pi * 4 * d ^ 2 := by
      rw [measureReal_def, Complex.volume_closedBall]
      have h2d_nn : 0 ≤ 2 * d := by positivity
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h2d_nn,
        ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    have hvol_pos : 0 < volume.real (closedBall z (2 * d)) := by
      rw [hvol_cb]; positivity
    have hset_int : ∫ x in closedBall z (2 * d),
          ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume =
        (Real.pi * 4) * d ^ 2 *
          ⨍ x in closedBall z (2 * d),
            ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume := by
      rw [setAverage_eq, smul_eq_mul, ← mul_assoc, ← hvol_cb, mul_inv_cancel₀ hvol_pos.ne', one_mul]
    have havg_nn2 : 0 ≤ ⨍ x in closedBall z (2 * d),
        ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    rw [hset_int, Real.mul_rpow (by positivity) havg_nn2,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast d 2,
      ← Real.rpow_mul hd_pos.le, mul_one_div, Nat.cast_ofNat]
  have havg_lt : (⨍ x in closedBall z (2 * d),
        ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume) ^ (1 / p.toReal) <
      c / K := by
    refine hη ?_ (by positivity : (0 : ℝ) < 2 * d)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact h2d_lt_eta
  rw [hdist_eq, hexp_eq] at hmor
  have hd_comb : d ^ (2 / p.toReal) * d ^ (1 - 2 / p.toReal) = d := by
    rw [← Real.rpow_add hd_pos]
    ring_nf
    exact Real.rpow_one d
  have hdn : ‖y - z‖ = d := by rw [← dist_eq_norm, dist_comm]
  rw [hdn]
  set A : ℝ := (⨍ x in closedBall z (2 * d),
    ‖TauCeti.W1p.gradient w x - TauCeti.W1p.gradient w z‖ ^ p.toReal ∂volume) ^ (1 / p.toReal)
  calc ‖u y - u z - U z (y - z)‖
      ≤ C₀ * (eLpNorm (TauCeti.W1p.gradient wd) p (volume.restrict (ball z (2 * d)))).toReal *
          d ^ (1 - 2 / p.toReal) := hmor
    _ ≤ C₀ * ((Real.pi * 4) ^ (1 / p.toReal) * d ^ (2 / p.toReal) * A) *
          d ^ (1 - 2 / p.toReal) := by
        gcongr
    _ = K * A * (d ^ (2 / p.toReal) * d ^ (1 - 2 / p.toReal)) := by
        simp only [K]; ring
    _ = K * A * d := by rw [hd_comb]
    _ ≤ K * (c / K) * d := by gcongr
    _ = c * d := by field_simp [hK_pos.ne']

/-- **Calderón–Zygmund a.e. differentiability for `ℂ`-valued `W^{1,p}_loc` maps (`2 < p < ∞`)**:
every continuous map `u : ℂ → ℂ` with weak Fréchet derivative `U ∈ Lᵖ_loc(ℂ)` is classically
`ℝ`-differentiable at almost every `z ∈ ℂ` with `HasFDerivAt u (U z) z`. -/
theorem ae_hasFDerivAt_of_hasWeakFDerivOn_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {u : ℂ → ℂ} {U : ℂ → ℂ →L[ℝ] ℂ}
    (hu_cont : Continuous u) (hweak : TauCeti.HasWeakFDerivOn volume ⊤ u U)
    (hU_loc : ∀ R : ℝ, MemLp U p (volume.restrict (ball 0 R))) :
    ∀ᵐ z ∂volume, HasFDerivAt u (U z) z := by
  have hre : ∀ᵐ z ∂volume,
      HasFDerivAt (fun x ↦ Complex.reCLM (u x)) (Complex.reCLM.comp (U z)) z := by
    refine ae_hasFDerivAt_real_of_hasWeakFDerivOn_memLp hp2 hptop
      (Complex.reCLM.continuous.comp hu_cont) (hweak.clm_comp Complex.reCLM) fun R ↦ ?_
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp_memLp' (hU_loc R)
  have him : ∀ᵐ z ∂volume,
      HasFDerivAt (fun x ↦ Complex.imCLM (u x)) (Complex.imCLM.comp (U z)) z := by
    refine ae_hasFDerivAt_real_of_hasWeakFDerivOn_memLp hp2 hptop
      (Complex.imCLM.continuous.comp hu_cont) (hweak.clm_comp Complex.imCLM) fun R ↦ ?_
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp_memLp' (hU_loc R)
  filter_upwards [hre, him] with z hrez himz
  have hcomb : HasFDerivAt
      (fun x ↦ Complex.equivRealProdCLM.symm (Complex.reCLM (u x), Complex.imCLM (u x)))
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        ((Complex.reCLM.comp (U z)).prod (Complex.imCLM.comp (U z)))) z :=
    (Complex.equivRealProdCLM.symm.hasFDerivAt).comp z (hrez.prodMk himz)
  have hfun : (fun x ↦ Complex.equivRealProdCLM.symm
      (Complex.reCLM (u x), Complex.imCLM (u x))) = u := by
    funext x
    exact Complex.equivRealProdCLM.symm_apply_apply (u x)
  have hlin : Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((Complex.reCLM.comp (U z)).prod (Complex.imCLM.comp (U z))) = U z := by
    ext v
    exact Complex.equivRealProdCLM.symm_apply_apply (U z v)
  rwa [hfun, hlin] at hcomb

/-- For compactly supported `h ∈ Lᵖ(ℂ)` (`2 < p < ∞`), the Cauchy transform `T h` is classically
`ℝ`-differentiable a.e. with Wirtinger derivatives `∂(T h) = B h` and `∂̄(T h) = h` a.e. -/
theorem cauchyTransform_ae_hasFDerivAt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {R : ℝ} {h : ℂ → ℂ} (hh : MemLp h p volume)
    (hsupp : Function.support h ⊆ closedBall 0 R) :
    ∀ᵐ z ∂volume, HasFDerivAt (TauCeti.cauchyTransform h)
      (mrWirtCLM
        (TauCeti.beurlingLp (F := ℂ) p (lt_trans (by norm_num) hp2) hptop (hh.toLp h) z)
        (h z)) z := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp2
  obtain ⟨hcont, hweak⟩ := cauchyTransform_hasWeakFDerivOn_and_continuous hp2 hptop hh hsupp
  refine ae_hasFDerivAt_of_hasWeakFDerivOn_memLp hp2 hptop hcont hweak fun M ↦ ?_
  have h1 : MemLp (fun z ↦ TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z) p volume :=
    Lp.memLp _
  have hsm : AEStronglyMeasurable
      (fun z ↦ mrWirtCLM (TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z) (h z))
      volume :=
    (h1.aestronglyMeasurable.smul_const _).add (hh.aestronglyMeasurable.smul_const _)
  have hW : MemLp
      (fun z ↦ mrWirtCLM (TauCeti.beurlingLp (F := ℂ) p hp1 hptop (hh.toLp h) z) (h z))
      p volume := by
    refine (h1.norm.add hh.norm).mono hsm (Eventually.of_forall fun z ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mr_norm_wirtCLM_le _ _
  exact hW.mono_measure Measure.restrict_le_self

end

end Complex
