/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Conjecture
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Projection
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.SmallCapGeometry

import PaperLib.Analysis.Fourier.HyperbolicParaboloid.LocalSynthesis
import PaperLib.Analysis.Fourier.HyperbolicParaboloid.PlanarRestriction
import PaperLib.Analysis.Fourier.HyperbolicParaboloid.SlabExtension
import PaperLib.Analysis.HarmonicAnalysis.MultilinearRestriction.CubeProjection
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Small-Cap $\ell^p(L^p)$ Decoupling for the Truncated Hyperbolic Paraboloid

Under the open Hyperbolic Paraboloid Restriction Conjecture
(`MeasureTheory.HyperbolicParaboloidRestrictionConjectureFor`), we prove the sharp isotropic
small-cap $\ell^p(L^p)$ decoupling inequality on `EuclideanSpace ℝ (Fin (m + 1))` (`1 ≤ m`) for
`2 ≤ p ≤ 2 + 2 / m` and every `ε > 0`: for any `R ≥ 1` and `F ∈ L²(ℝ^{m + 1})` with Fourier
support in `hpNbhd v R⁻¹`, decomposing into the `R⁻¹`-cube small caps
`hpGridCollection v (hpSmallCapExp m) R` yields

`‖F‖_{L^p} ≤ C_{m, v, p, ε} R^{m (1 / 2 - 1 / p) + ε} (∑ γ, ‖freqProj γ F‖_{L^p}^p)^{1 / p}`.

At the planar dimension `m = 1` (`d = 2`), combining this conditional theorem with Fefferman's
unconditional planar restriction theorem
(`MeasureTheory.hyperbolicParaboloidRestrictionConjectureAt_one`) yields unconditional small-cap
decoupling for `2 ≤ p ≤ 4`.

## Main declarations

* `MeasureTheory.hp_smallCap_decoupling_of_restriction`,
  `MeasureTheory.hp_smallCap_decoupling_of_restriction_toReal`: conditional small-cap
  $\ell^p(L^p)$ decoupling for `2 ≤ p ≤ 2 + 2 / m` from the restriction conjecture.
* `MeasureTheory.hp_smallCap_decoupling_d2`,
  `MeasureTheory.hp_smallCap_decoupling_d2_toReal`: unconditional planar (`d = 2`, `2 ≤ p ≤ 4`)
  small-cap decoupling.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Pointwise SchwartzMap

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Synthesis `L²` bound, Riesz–Thorin interpolation, and evaluation -/

section SmallCapSynthesis

private theorem lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    (⇑(∑ i ∈ s, f i) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private theorem aestronglyMeasurable_fin_prod {d k : ℕ}
    {f : Fin k × EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ∀ j : Fin k, AEStronglyMeasurable (fun x ↦ f (j, x)) volume) :
    AEStronglyMeasurable f (Measure.count.prod volume) := by
  rw [show f = fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin k, (({j} : Set (Fin k)) ×ˢ Set.univ).indicator (fun w ↦ f (j, w.2)) z from
    funext fun ⟨j, x⟩ ↦ by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Set.indicator, hij.symm])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ((hf j).comp_snd).indicator
    ((MeasurableSet.of_discrete (s := ({j} : Set (Fin k)))).prod MeasurableSet.univ)

private theorem exists_linearMap_eq_toLp_synth {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    ∃ U : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ),
      ∀ (s : SimpleFunc α ℂ) (hs : MemLp s 2 μ), U s = T (hs.toLp s) := by
  let S : Submodule ℂ (SimpleFunc α ℂ) :=
    { carrier := {s | MemLp s 2 μ}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
    { toFun := fun s ↦ (T (s.property.toLp s) : β →ₘ[ν] ℂ)
      map_add' := fun a b ↦ by
        have hsum : ((a + b : S).property.toLp (a + b : S).val) =
            a.property.toLp a.val + b.property.toLp b.val :=
          (MemLp.toLp_congr _ _ (ae_of_all _ fun _ ↦ rfl)).trans
            (MemLp.toLp_add a.property b.property)
        have hadd := map_add T (a.property.toLp a.val) (b.property.toLp b.val)
        rw [← hsum] at hadd; exact congrArg (fun u : Lp ℂ 2 ν ↦ (u : β →ₘ[ν] ℂ)) hadd
      map_smul' := fun c a ↦ by
        have hsm : ((c • a : S).property.toLp (c • a : S).val) = c • a.property.toLp a.val :=
          (MemLp.toLp_congr _ _ (ae_of_all _ fun _ ↦ rfl)).trans
            (MemLp.toLp_const_smul c a.property)
        have hsmul := map_smul T c (a.property.toLp a.val)
        rw [← hsm] at hsmul; exact congrArg (fun u : Lp ℂ 2 ν ↦ (u : β →ₘ[ν] ℂ)) hsmul }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

private theorem eLpNorm_two_sq_eq_lintegral_fourier {d : ℕ}
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm w 2 volume ^ (2 : ℝ) =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖(𝓕 w : Lp ℂ 2 volume) ξ‖ₑ ^ (2 : ℝ) := by
  rw [show eLpNorm w 2 volume = eLpNorm (𝓕 w : Lp ℂ 2 volume) 2 volume by
      rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq],
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, one_div,
    ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]

private theorem synthesis_L2_bound {m k : ℕ} {v : Fin m → ℝ} {cOf : Fin k → Fin m → ℤ}
    (hc_inj : Function.Injective cOf) {R K : ℝ} (hR_pos : 0 < R) (hr : 0 < K * R⁻¹)
    (u : Lp ℂ 2 ((Measure.count : Measure (Fin k)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))) :
    eLpNorm (hpSmallCapSynthCLM v hr cOf u) 2 volume ≤
      (((Real.sqrt (hpOverlapCount m ((3 / 2) * K) : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞) *
        eLpNorm u 2 ((Measure.count : Measure (Fin k)).prod volume) := by
  let a (j : Fin k) : EuclideanSpace ℝ (Fin (m + 1)) := hpSmallCapCenter v R (cOf j)
  have ha_coord : ∀ (j : Fin k) (i : Fin m), a j i.castSucc = ((cOf j i : ℝ) + 1 / 2) * R⁻¹ :=
    fun j i ↦ by simp [a]
  let η (j : Fin k) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) := smoothCubeSymbol (a j) hr
  let B₀ : ℝ≥0 := (hpOverlapCount m ((3 / 2) * K) : ℝ≥0)
  let M₀ : ℝ≥0 := (Real.sqrt (B₀ : ℝ)).toNNReal
  have hM0sq : ((M₀ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) = (B₀ : ℝ≥0∞) := by
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    congr 1; ext; simp [M₀, Real.sq_sqrt B₀.coe_nonneg]
  rw [← ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    show (((((Real.sqrt (hpOverlapCount m ((3 / 2) * K) : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ))) =
      (B₀ : ℝ≥0∞) from hM0sq,
    eLpNorm_two_sq_eq_lintegral_fourier (hpSmallCapSynthCLM v hr cOf u)]
  have hFT : ⇑(𝓕 (hpSmallCapSynthCLM v hr cOf u) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ∑ j : Fin k, η j ξ * ⇑(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ := by
    have hmap : (𝓕 (hpSmallCapSynthCLM v hr cOf u) : Lp ℂ 2 volume) =
        ∑ j : Fin k,
          (𝓕 ((Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume)) (hpFinSliceCLM j u)) :
            Lp ℂ 2 volume) := by
      have hm := map_sum
        (FourierTransform.fourierCLM ℂ
          (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))))
        (fun j : Fin k ↦ Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume) (hpFinSliceCLM j u))
        Finset.univ
      rw [hpSmallCapSynthCLM_def, sum_apply]
      simpa only [ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply] using hm
    rw [hmap]
    have hsum_coe := lp_coeFn_finset_sum Finset.univ fun j : Fin k ↦
      (𝓕 (Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume) (hpFinSliceCLM j u)) : Lp ℂ 2 volume)
    have hall : ∀ᵐ ξ ∂volume, ∀ j : Fin k,
        ⇑(𝓕 (Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume) (hpFinSliceCLM j u)) :
          Lp ℂ 2 volume) ξ = η j ξ * ⇑(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ := by
      rw [eventually_all]; intro j; rw [Lp.fourier_fourierMultiplierCLM]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) ((η j).toLp ∞ volume) (𝓕 (hpFinSliceCLM j u)),
        SchwartzMap.coeFn_toLp (η j) ENNReal.top_ne_zero volume] with ξ h1 h2
      rw [h1, Pi.smul_apply', h2, smul_eq_mul]
    filter_upwards [hsum_coe, hall] with ξ h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hcs_ae : ∀ᵐ ξ ∂volume, ‖(𝓕 (hpSmallCapSynthCLM v hr cOf u) : Lp ℂ 2 volume) ξ‖ₑ ^ (2 : ℝ) ≤
      (B₀ : ℝ≥0∞) * ∑ j : Fin k, ‖(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hFT] with ξ hξ; rw [hξ]
    have h1 : ‖∑ j : Fin k, η j ξ * (𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ ≤
        Real.sqrt (∑ j : Fin k, ‖η j ξ‖ ^ 2) *
          Real.sqrt (∑ j : Fin k, ‖(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ ^ 2) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul]).trans
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun j : Fin k ↦ ‖η j ξ‖)
          (fun j : Fin k ↦ ‖(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖))
    have hsq : ‖∑ j : Fin k, η j ξ * (𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
        (B₀ : ℝ) * ∑ j : Fin k, ‖(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ ^ 2 := by
      have hp2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hp2
      exact hp2.trans (mul_le_mul_of_nonneg_right
        (sum_norm_smoothCubeSymbol_sq_le_overlap hc_inj hR_pos ha_coord hr ξ)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have henn := ENNReal.ofReal_le_ofReal hsq
    have hsq_enorm : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ (2 : ℝ) := fun z ↦ by
      rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) zero_le_two, ofReal_norm]
    rw [hsq_enorm, ENNReal.ofReal_mul B₀.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at henn
    exact henn.trans_eq (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ hsq_enorm _))
  have hstep1 :
      (∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        ‖(𝓕 (hpSmallCapSynthCLM v hr cOf u) : Lp ℂ 2 volume) ξ‖ₑ ^ (2 : ℝ)) ≤
      ∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)), (B₀ : ℝ≥0∞) *
        ∑ j : Fin k, ‖(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ₑ ^ (2 : ℝ) :=
    lintegral_mono_ae hcs_ae
  have hstep2 :
      (∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)), (B₀ : ℝ≥0∞) *
        ∑ j : Fin k, ‖(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ₑ ^ (2 : ℝ)) =
      (B₀ : ℝ≥0∞) * ∑ j : Fin k, ∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        ‖(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_finsetSum' _ fun j _ ↦
      ((Lp.aestronglyMeasurable (𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume)).eNorm.pow_const 2)]
  have hslice_j : ∀ j : Fin k,
      (∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        ‖(𝓕 (hpFinSliceCLM j u) : Lp ℂ 2 volume) ξ‖ₑ ^ (2 : ℝ)) =
        eLpNorm (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ u (j, y)) 2 volume ^ (2 : ℝ) := by
    intro j
    rw [← eLpNorm_two_sq_eq_lintegral_fourier (hpFinSliceCLM j u),
      eLpNorm_congr_ae (coeFn_hpFinSliceCLM (d := m + 1) (k := k) j u)]
  refine (hstep1.trans_eq hstep2).trans_eq ?_
  rw [Finset.sum_congr rfl fun j _ ↦ hslice_j j, ← eLpNorm_finCount_prod_two_sq u]

private theorem synthesis_Lp_simple_bound {m k : ℕ} {v : Fin m → ℝ}
    {q C₁ : ℝ} (hq1 : 1 ≤ q) (hq0 : 0 < q) (hC₁ : 0 < C₁)
    {p θ R : ℝ} (_hp2 : 2 < p) (hR : 1 ≤ R) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * (ENNReal.ofReal q)⁻¹)
    {cOf : Fin k → Fin m → ℤ} (hc_inj : Function.Injective cOf)
    (hLq : let hr : 0 < hpSmallCapRadiusConst m * R⁻¹ :=
        mul_pos (hpSmallCapRadiusConst_pos m) (inv_pos.mpr (zero_lt_one.trans_le hR))
      ∀ (s : SimpleFunc (Fin k × EuclideanSpace ℝ (Fin (m + 1))) ℂ)
        (hs : MemLp s 2 ((Measure.count : Measure (Fin k)).prod volume)),
        eLpNorm (hpSmallCapSynthCLM v hr cOf (hs.toLp s)) (ENNReal.ofReal q) volume ≤
          (((C₁ * R ^ ((m : ℝ) - (2 * (m : ℝ) + 1) / q)).toNNReal : ℝ≥0) : ℝ≥0∞) *
            eLpNorm s (ENNReal.ofReal q) ((Measure.count : Measure (Fin k)).prod volume)) :
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let K := hpSmallCapRadiusConst m
    let B₀ : ℝ≥0 := (hpOverlapCount m ((3 / 2) * K) : ℝ≥0)
    let M₀ : ℝ≥0 := (Real.sqrt B₀).toNNReal
    let α_q := (m : ℝ) - (2 * (m : ℝ) + 1) / q
    let M₁ : ℝ≥0 := (C₁ * R ^ α_q).toNNReal
    let hr : 0 < K * R⁻¹ :=
      mul_pos (hpSmallCapRadiusConst_pos m) (inv_pos.mpr (zero_lt_one.trans_le hR))
    let μX : Measure (Fin k × E) := Measure.count.prod volume
    ∀ (s : SimpleFunc (Fin k × E) ℂ) (hs : MemLp s 2 μX),
      eLpNorm (hpSmallCapSynthCLM v hr cOf (hs.toLp s)) (ENNReal.ofReal p) volume ≤
        ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm s (ENNReal.ofReal p) μX := by
  intro E K B₀ M₀ α_q M₁ hr μX s hs
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hM₀_pos : 0 < M₀ := by
    rw [Real.toNNReal_pos]; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpOverlapCount_pos m _))
  have hM₁_pos : 0 < M₁ := by
    rw [Real.toNNReal_pos]; exact mul_pos hC₁ (Real.rpow_pos_of_pos hR_pos _)
  obtain ⟨U, hU⟩ := exists_linearMap_eq_toLp_synth (μ := μX) (hpSmallCapSynthCLM v hr cOf)
  have key := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U)
    (μ := μX) (ν := volume) one_le_two (ENNReal.one_le_ofReal.mpr hq1)
    hθ hpθ hpθ ENNReal.ofReal_ne_top (M₀ := M₀) (M₁ := M₁)
    (fun g ↦ by
      by_cases hg : MemLp g 2 μX
      · rw [hU g hg]
        exact (synthesis_L2_bound hc_inj hR_pos hr (hg.toLp g)).trans_eq
          (by rw [eLpNorm_congr_ae hg.coeFn_toLp]; rfl)
      · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hg,
          ENNReal.mul_top (by exact_mod_cast hM₀_pos.ne')]; exact le_top)
    (fun g ↦ by
      by_cases hg : MemLp g 2 μX
      · rw [hU g hg]; exact hLq g hg
      · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp
          (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hg,
          ENNReal.mul_top (by exact_mod_cast hM₁_pos.ne')]; exact le_top) s
  rwa [hU s hs] at key

private theorem synthesis_eval_eq_F {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {R : ℝ} (hR : 1 ≤ R) (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))
    (hF_supp : HasFourierSupport (hpNbhd v R⁻¹) F)
    (cOf : Fin (hpGridCollection v (hpSmallCapExp m) R).card → Fin m → ℤ)
    (e : Fin (hpGridCollection v (hpSmallCapExp m) R).card ≃
      ↥(hpGridCollection v (hpSmallCapExp m) R))
    (hcOf : ∀ j, (hpGridPiece v (hpSmallCapExp m) R (cOf j)).Nonempty ∧
      (e j).val = hpGridPiece v (hpSmallCapExp m) R (cOf j))
    (u : Lp ℂ 2 ((Measure.count : Measure (Fin (hpGridCollection v (hpSmallCapExp m) R).card)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))))
    (hu : ⇑u =ᵐ[Measure.count.prod volume] fun z ↦
      ⇑(freqProj (e z.1).val (measurableSet_of_mem_hpGridCollection (e z.1).property) F) z.2) :
    let hr : 0 < hpSmallCapRadiusConst m * R⁻¹ :=
      mul_pos (hpSmallCapRadiusConst_pos m) (inv_pos.mpr (zero_lt_one.trans_le hR))
    hpSmallCapSynthCLM v hr cOf u = F := by
  intro hr
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let η j : 𝓢(E, ℂ) := smoothCubeSymbol (hpSmallCapCenter v R (cOf j)) hr
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hslice_j : ∀ j, hpFinSliceCLM j u =
      freqProj (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F := fun j ↦
    Lp.ext <| (coeFn_hpFinSliceCLM j u).trans
      (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hu) j)
  have hmult_j : ∀ j, Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume)
        (freqProj (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F) =
      freqProj (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F := fun j ↦ by
    refine (Lp.fourierTransformₗᵢ E ℂ).injective (Lp.ext ?_)
    change ⇑(𝓕 ((Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume)) (freqProj (e j).val
          (measurableSet_of_mem_hpGridCollection (e j).property) F)) : Lp ℂ 2 volume) =ᵐ[volume]
      ⇑(𝓕 (freqProj (e j).val
        (measurableSet_of_mem_hpGridCollection (e j).property) F) : Lp ℂ 2 volume)
    rw [Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((η j).toLp ∞ volume)
        (𝓕 (freqProj (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F)),
      SchwartzMap.coeFn_toLp (η j) ENNReal.top_ne_zero volume,
      fourier_freqProj_ae (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F]
      with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul]
    by_cases hξ : ξ ∈ (e j).val
    · have hsub : (e j).val ⊆ closedCube (hpSmallCapCenter v R (cOf j))
          (hpSmallCapRadiusConst m * R⁻¹) := by
        rw [(hcOf j).2]; exact hpGridPiece_subset_closedCube hv hR (hcOf j).1
      rw [Set.indicator_of_mem hξ, smoothCubeSymbol_eq_one_of_mem_closedCube hr (hsub hξ), one_mul]
    · simp [hξ]
  let heqv : Fin (hpGridCollection v (hpSmallCapExp m) R).card ≃
      ↥(hpGridCollection v (hpSmallCapExp m) R).attach :=
    e.trans
      { toFun := fun x ↦ ⟨x, Finset.mem_attach _ x⟩
        invFun := fun y ↦ y.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hsum_eqv : (∑ j,
        freqProj (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F) =
      ∑ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
        freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F := by
    rw [← Finset.sum_coe_sort (hpGridCollection v (hpSmallCapExp m) R).attach]
    exact Equiv.sum_comp heqv (fun y : ↥(hpGridCollection v (hpSmallCapExp m) R).attach ↦
      freqProj y.val.val (measurableSet_of_mem_hpGridCollection y.val.property) F)
  calc hpSmallCapSynthCLM v hr cOf u
      = ∑ j, Lp.fourierMultiplierCLM ℂ ((η j).toLp ∞ volume) (hpFinSliceCLM j u) := by
          rw [hpSmallCapSynthCLM_def, sum_apply]; rfl
    _ = ∑ j, freqProj (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hslice_j j, hmult_j j]
    _ = ∑ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
          freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F := hsum_eqv
    _ = F := (freqProj_hpGridCollection_sum v (hpSmallCapExp m) hR_pos hF_supp).symm

private theorem synthesis_memLp_fin_prod {d k : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞)
    (h : Fin k → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmem : ∀ j : Fin k, MemLp (h j) r volume) :
    MemLp (fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦ ⇑(h z.1) z.2) r
      ((Measure.count : Measure (Fin k)).prod volume) := by
  have hasm := aestronglyMeasurable_fin_prod (f := fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦
    ⇑(h z.1) z.2) fun j ↦ Lp.aestronglyMeasurable (h j)
  refine (memLp_iff_eLpNorm_of_ne_zero hr0).mpr ?_
  rw [eLpNorm_finCount_prod_eq hr0 hr_top hasm]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.sum_lt_top.mpr fun j _ ↦
      ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (hmem j).eLpNorm_lt_top.ne).ne

private theorem hp_synthesis_lp_bound {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} (hv : IsSignVec v)
    {q : ℝ} (hq_lo : 2 + 2 / (m : ℝ) < q) {C_rest : ℝ≥0}
    (hExt : ∀ g : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn g (hpUnitCube m) volume →
      eLpNorm (hpExt v g) (ENNReal.ofReal q) volume ≤
        (C_rest : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) (volume.restrict (hpUnitCube m)))
    {p θ : ℝ} (hp2 : 2 < p) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * (ENNReal.ofReal q)⁻¹) :
    ∃ C_syn : ℝ, 0 < C_syn ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
          eLpNorm F (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C_syn * R ^ (θ * ((m : ℝ) - (2 * (m : ℝ) + 1) / q))) *
              (∑ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
                eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
                  (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  classical
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq2 : 2 < q := by linarith [show (0 : ℝ) < 2 / m by positivity]
  have hp0 : 0 < p := by linarith
  let Cr : ℝ≥0 := C_rest + 1
  have hCr_pos : 0 < (Cr : ℝ) := by dsimp [Cr]; positivity
  have hExt' : ∀ g : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn g (hpUnitCube m) volume →
      eLpNorm (hpExt v g) (ENNReal.ofReal q) volume ≤
        (Cr : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) (volume.restrict (hpUnitCube m)) :=
    fun g hg ↦ (hExt g hg).trans (by gcongr; exact le_self_add)
  let K : ℝ := hpSmallCapRadiusConst m
  let B₀ : ℝ≥0 := (hpOverlapCount m ((3 / 2) * K) : ℝ≥0)
  let M₀ : ℝ≥0 := (Real.sqrt B₀).toNNReal
  obtain ⟨C₁, hC₁_pos, hLq⟩ := exists_eLpNorm_hpSmallCapSynthCLM_Lq_le hv hq2 hCr_pos hExt'
  let α_q : ℝ := (m : ℝ) - (2 * (m : ℝ) + 1) / q
  refine ⟨(M₀ : ℝ) ^ (1 - θ) * C₁ ^ θ, ?_, fun {R} hR F hF_supp ↦ ?_⟩
  · have hM₀_pos : 0 < M₀ := by
      rw [Real.toNNReal_pos]; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpOverlapCount_pos m _))
    positivity
  · have hR_pos : 0 < R := zero_lt_one.trans_le hR
    let Γ := hpGridCollection v (hpSmallCapExp m) R
    let k : ℕ := Γ.card
    let e : Fin k ≃ ↥Γ := Γ.equivFin.symm
    let cOf (j : Fin k) : Fin m → ℤ :=
      ((mem_hpGridCollection_iff hR_pos).mp (e j).property).choose
    have hcOf_spec : ∀ j : Fin k, (hpGridPiece v (hpSmallCapExp m) R (cOf j)).Nonempty ∧
        (e j).val = hpGridPiece v (hpSmallCapExp m) R (cOf j) :=
      fun j ↦ ((mem_hpGridCollection_iff hR_pos).mp (e j).property).choose_spec
    have hc_inj : Function.Injective cOf := fun j₁ j₂ hEq ↦ e.injective <| Subtype.ext <| by
      rw [(hcOf_spec j₁).2, hEq, ← (hcOf_spec j₂).2]
    have hr : 0 < K * R⁻¹ := mul_pos (hpSmallCapRadiusConst_pos m) (inv_pos.mpr hR_pos)
    let μX : Measure (Fin k × E) := Measure.count.prod volume
    let T_L2 : Lp ℂ 2 μX →L[ℂ] Lp ℂ 2 volume := hpSmallCapSynthCLM v hr cOf
    let hSlice (j : Fin k) : Lp ℂ 2 (volume : Measure E) :=
      freqProj (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F
    let u_raw (z : Fin k × E) : ℂ := ⇑(hSlice z.1) z.2
    have hu_asm : AEStronglyMeasurable u_raw μX :=
      aestronglyMeasurable_fin_prod (f := u_raw) fun j ↦ Lp.aestronglyMeasurable (hSlice j)
    have hu_mem2 : MemLp u_raw 2 μX :=
      synthesis_memLp_fin_prod two_ne_zero ENNReal.ofNat_ne_top hSlice fun j ↦ Lp.memLp (hSlice j)
    have hTu_eq_F : T_L2 (hu_mem2.toLp u_raw) = F :=
      synthesis_eval_eq_F hv hR F hF_supp cOf e hcOf_spec (hu_mem2.toLp u_raw) hu_mem2.coeFn_toLp
    have hLq_R : let hr' : 0 < hpSmallCapRadiusConst m * R⁻¹ :=
          mul_pos (hpSmallCapRadiusConst_pos m) (inv_pos.mpr hR_pos)
        ∀ (s : SimpleFunc (Fin k × E) ℂ) (hs : MemLp s 2 μX),
          eLpNorm (hpSmallCapSynthCLM v hr' cOf (hs.toLp s)) (ENNReal.ofReal q) volume ≤
            (((C₁ * R ^ ((m : ℝ) - (2 * (m : ℝ) + 1) / q)).toNNReal : ℝ≥0) : ℝ≥0∞) *
              eLpNorm s (ENNReal.ofReal q) μX :=
      hLq hR hc_inj (fun j ↦ (hcOf_spec j).1)
    have hext := T_L2.continuous.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top
      (synthesis_Lp_simple_bound (by linarith : 1 ≤ q) (by linarith : 0 < q) hC₁_pos hp2 hR
        hθ hpθ hc_inj hLq_R)
      (hu_mem2.toLp u_raw)
    rw [hTu_eq_F, eLpNorm_congr_ae hu_mem2.coeFn_toLp,
      eLpNorm_finCount_prod_eq (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hu_asm,
      ENNReal.toReal_ofReal hp0.le] at hext
    refine hext.trans_eq ?_
    let heqv : Fin k ≃ ↥Γ.attach := e.trans
      { toFun := fun x ↦ ⟨x, Finset.mem_attach _ x⟩
        invFun := fun y ↦ y.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    congr 1
    · rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hR_pos.le _)),
        Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le, mul_comm α_q θ, ← mul_assoc]
      rfl
    · congr 1; rw [← Finset.sum_coe_sort Γ.attach]
      let g_sum : ↥Γ.attach → ℝ≥0∞ := fun y ↦
        eLpNorm (freqProj y.val.val (measurableSet_of_mem_hpGridCollection y.val.property) F)
          (ENNReal.ofReal p) volume ^ p
      have h1 : (∑ j : Fin k, eLpNorm (fun y ↦ u_raw (j, y)) (ENNReal.ofReal p) volume ^ p) =
          ∑ j : Fin k, g_sum (heqv j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change eLpNorm (fun y ↦ (hSlice j) y) (ENNReal.ofReal p) volume ^ p =
          eLpNorm ⇑(freqProj (e j).val (measurableSet_of_mem_hpGridCollection (e j).property) F)
            (ENNReal.ofReal p) volume ^ p
        rfl
      exact h1.trans (Equiv.sum_comp heqv g_sum)

end SmallCapSynthesis

/-! ### Main theorems: conditional small-cap decoupling and unconditional `d = 2` corollary -/

section SmallCapDecoupling

/-- **Conditional Small-Cap $\ell^p(L^p)$ Decoupling from the Restriction Conjecture:**
for `1 ≤ m`, any sign vector `v : Fin m → ℝ`, `2 ≤ p ≤ 2 + 2 / m`, and `ε > 0`, assuming
`HyperbolicParaboloidRestrictionConjectureFor m v`, every `F ∈ L²(ℝ^{m + 1})` with Fourier support
in `hpNbhd v R⁻¹` (`R ≥ 1`) satisfies the sharp isotropic `R⁻¹`-cube small-cap $\ell^p(L^p)$
decoupling inequality with scale factor `R ^ (m (1 / 2 - 1 / p) + ε)`. -/
theorem hp_smallCap_decoupling_of_restriction {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ}
    (hv : IsSignVec v) (hConj : HyperbolicParaboloidRestrictionConjectureFor m v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 2 / (m : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
          eLpNorm F (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * R ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε)) *
              (∑ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
                eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
                  (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · refine ⟨1, zero_lt_one, fun {R} hR F hF ↦ ?_⟩
    have hsq := norm_sq_eq_sum_freqProj_hpGridCollection v (hpSmallCapExp m)
      (zero_lt_one.trans_le hR) hF
    have hto2 : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        eLpNorm u (ENNReal.ofReal 2) volume = ENNReal.ofReal ‖u‖ := fun u ↦ by
      rw [ENNReal.ofReal_ofNat, ← Lp.eNorm_def, ofReal_norm]
    have hsum_enn : (∑ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
        eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
          (ENNReal.ofReal 2) volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ENNReal.ofReal ‖F‖ := by
      simp_rw [hto2]
      have hrw : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) :=
        fun r hr ↦ by rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg hr zero_le_two]
      rw [Finset.sum_congr rfl fun γ _ ↦ hrw _ (norm_nonneg _),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ← hsq,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel (by norm_num), Real.rpow_one]
    rw [hto2 F, hsum_enn]
    have h1_le : (1 : ℝ) ≤ 1 * R ^ ((m : ℝ) * (1 / 2 - 1 / (2 : ℝ)) + ε) := by
      rw [sub_self, mul_zero, zero_add, one_mul]; exact Real.one_le_rpow hR hε.le
    calc ENNReal.ofReal ‖F‖ = 1 * ENNReal.ofReal ‖F‖ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (1 * R ^ ((m : ℝ) * (1 / 2 - 1 / (2 : ℝ)) + ε)) * ENNReal.ofReal ‖F‖ := by
          gcongr; exact ENNReal.one_le_ofReal.mpr h1_le
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let δ : ℝ := ε / ((m : ℝ) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    let q : ℝ := 2 + 2 / (m : ℝ) + δ
    have hq_gt : 2 + 2 / (m : ℝ) < q := by dsimp [q]; linarith
    have hq_enn : 2 + (2 : ℝ≥0∞) / m < ENNReal.ofReal q := by
      rw [show (2 : ℝ≥0∞) + (2 : ℝ≥0∞) / m = ENNReal.ofReal (2 + 2 / (m : ℝ)) by
        rw [ENNReal.ofReal_add zero_le_two (by positivity), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hq_gt
    obtain ⟨C_rest, hC_rest⟩ := (hyperbolicParaboloidRestrictionConjectureFor_iff m v).mp
      hConj hm hv (ENNReal.ofReal q) hq_enn
    have hp_enn : ENNReal.ofReal p ∈ Set.Ioo (2 : ℝ≥0∞) (ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_ofNat]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hp2_lt,
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hp_hi.trans_lt hq_gt)⟩
    obtain ⟨θ, hθ, hpθ⟩ := TauCeti.exists_inv_eq_of_mem_Ioo two_ne_zero hp_enn
    obtain ⟨C_syn, hCsyn_pos, hsyn⟩ := hp_synthesis_lp_bound hm hv hq_gt hC_rest hp2_lt hθ hpθ
    have hq_pos : 0 < q := by linarith [show (0 : ℝ) < 2 / m by positivity]
    have hqm2 : 0 < q - 2 := by linarith [show (0 : ℝ) < 2 / m by positivity]
    have hp_pos : 0 < p := by linarith
    have hθ_val : θ = (1 / 2 - 1 / p) * (2 * q) / (q - 2) := by
      have hinv := TauCeti.inv_eq_ofReal_of_inv_eq two_ne_zero
        (ENNReal.ofReal_pos.mpr hq_pos).ne' (Set.Ioo_subset_Icc_self hθ) hpθ
      have h1 : ((ENNReal.ofReal p)⁻¹).toReal = (1 - θ) * (1 / 2) + θ * (1 / q) := by
        have hnn : 0 ≤ (1 - θ) * (2 : ℝ≥0∞)⁻¹.toReal + θ * (ENNReal.ofReal q)⁻¹.toReal := by
          have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
          have : 0 ≤ θ := hθ.1.le; positivity
        have := congrArg ENNReal.toReal hinv
        rw [ENNReal.toReal_ofReal hnn] at this
        simpa [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le, one_div] using this
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le] at h1
      field_simp [hp_pos.ne', hq_pos.ne', hqm2.ne'] at h1 ⊢; linarith
    have hexp_le : θ * ((m : ℝ) - (2 * (m : ℝ) + 1) / q) ≤ (m : ℝ) * (1 / 2 - 1 / p) + ε := by
      have hhalf_sub : 0 < 1 / 2 - 1 / p :=
        sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hp2_lt)
      have hhalf_le : 1 / 2 - 1 / p ≤ 1 / 2 := sub_le_self _ (by positivity)
      have hident : θ * ((m : ℝ) - (2 * (m : ℝ) + 1) / q) =
          (m : ℝ) * (1 / 2 - 1 / p) +
            (1 / 2 - 1 / p) * ((m : ℝ) ^ 2 * δ / (2 + (m : ℝ) * δ)) := by
        rw [hθ_val]
        have hq_val : q = (2 * (m : ℝ) + 2 + (m : ℝ) * δ) / (m : ℝ) := by
          dsimp [q]; field_simp [hm_pos.ne']
        have hqm2_val : q - 2 = (2 + (m : ℝ) * δ) / (m : ℝ) := by
          rw [hq_val]; field_simp [hm_pos.ne']; ring
        rw [hqm2_val, hq_val]
        have h1 : (2 * (m : ℝ) + 2 + (m : ℝ) * δ) ≠ 0 := by positivity
        have h2 : (2 + (m : ℝ) * δ) ≠ 0 := by positivity
        field_simp [hm_pos.ne', h1, h2]; ring
      rw [hident]
      have hfrac : (m : ℝ) ^ 2 * δ / (2 + (m : ℝ) * δ) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have hm2_eq : (m : ℝ) ^ 2 * δ = ε := by dsimp [δ]; field_simp [hm_pos.ne']
        nlinarith [mul_pos hε hm_pos, hδ_pos]
      nlinarith
    refine ⟨C_syn, hCsyn_pos, fun {R} hR F hF ↦ (hsyn hR F hF).trans ?_⟩
    gcongr

/-- Real-valued `.toReal` formulation of `hp_smallCap_decoupling_of_restriction` (exact, with no
`∞` truncation, since bounded Fourier support promotes `L²` to `L^p` for all `2 ≤ p < ∞`). -/
theorem hp_smallCap_decoupling_of_restriction_toReal {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ}
    (hv : IsSignVec v) (hConj : HyperbolicParaboloidRestrictionConjectureFor m v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 2 / (m : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
          (eLpNorm F (ENNReal.ofReal p) volume).toReal ≤
            C * R ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε) *
              (∑ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
                (eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
                  (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p) := by
  obtain ⟨C, hC, hdec⟩ := hp_smallCap_decoupling_of_restriction hm hv hConj hp2 hp_hi hε
  have hp0 : 0 < p := by linarith
  have hp_enn2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2
  refine ⟨C, hC, fun {R} hR F hF ↦ ?_⟩
  have hγ_ne : ∀ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
      eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
        (ENNReal.ofReal p) volume ≠ ∞ := fun γ _ ↦
    (memLp_of_hasFourierSupport_isBounded (measurableSet_of_mem_hpGridCollection γ.property)
      (isCompact_of_mem_hpGridCollection hv γ.property).isBounded hp_enn2
      (hasFourierSupport_freqProj _ _ F)).eLpNorm_lt_top.ne
  have hsum_ne : (∑ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
      eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
        (ENNReal.ofReal p) volume ^ p) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun γ hγ ↦ ENNReal.rpow_lt_top_of_nonneg hp0.le (hγ_ne γ hγ)).ne
  have hrhs_ne : ENNReal.ofReal (C * R ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε)) *
      (∑ γ ∈ (hpGridCollection v (hpSmallCapExp m) R).attach,
        eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
          (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hsum_ne).ne
  have htr := ENNReal.toReal_mono hrhs_ne (hdec hR F hF)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
    ENNReal.toReal_sum (fun γ hγ ↦ (ENNReal.rpow_lt_top_of_nonneg hp0.le (hγ_ne γ hγ)).ne)] at htr
  exact htr.trans_eq <| congrArg _ <| congrArg (· ^ (1 / p)) <|
    Finset.sum_congr rfl fun _ _ ↦ (ENNReal.toReal_rpow _ p).symm

/-- **Unconditional Planar (`d = 2`) Small-Cap $\ell^p(L^p)$ Decoupling (`2 ≤ p ≤ 4`):**
combining `hp_smallCap_decoupling_of_restriction` at `m = 1` with Fefferman's unconditional planar
restriction theorem `hyperbolicParaboloidRestrictionConjectureAt_one`. -/
theorem hp_smallCap_decoupling_d2 {v : Fin 1 → ℝ} (hv : IsSignVec v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
          eLpNorm F (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * R ^ ((1 / 2 - 1 / p) + ε)) *
              (∑ γ ∈ (hpGridCollection v (hpSmallCapExp 1) R).attach,
                eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
                  (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  have hp_hi : p ≤ 2 + 2 / ((1 : ℕ) : ℝ) := by norm_num; exact hp4
  simpa only [Nat.cast_one, one_mul] using
    hp_smallCap_decoupling_of_restriction le_rfl hv
      (hyperbolicParaboloidRestrictionConjectureAt_one v) hp2 hp_hi hε

/-- Real-valued `.toReal` formulation of unconditional planar (`d = 2`, `2 ≤ p ≤ 4`) small-cap
$\ell^p(L^p)$ decoupling. -/
theorem hp_smallCap_decoupling_d2_toReal {v : Fin 1 → ℝ} (hv : IsSignVec v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
          (eLpNorm F (ENNReal.ofReal p) volume).toReal ≤
            C * R ^ ((1 / 2 - 1 / p) + ε) *
              (∑ γ ∈ (hpGridCollection v (hpSmallCapExp 1) R).attach,
                (eLpNorm (freqProj γ.val (measurableSet_of_mem_hpGridCollection γ.property) F)
                  (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p) := by
  have hp_hi : p ≤ 2 + 2 / ((1 : ℕ) : ℝ) := by norm_num; exact hp4
  simpa only [Nat.cast_one, one_mul] using
    hp_smallCap_decoupling_of_restriction_toReal le_rfl hv
      (hyperbolicParaboloidRestrictionConjectureAt_one v) hp2 hp_hi hε

end SmallCapDecoupling

end MeasureTheory

end
