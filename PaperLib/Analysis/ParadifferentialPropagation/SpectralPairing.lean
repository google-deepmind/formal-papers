module

public import PaperLib.Analysis.FunctionalSpaces.BesselLift

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Spectral Minkowski Localization and Bony Paraproduct–Resonant Dyadic Blocks

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let
`F₁`, `F₂`, `F₃` be complex Banach spaces. This module proves spectral Minkowski localization for
Hölder-paired band-limited and annular-limited `Lᵖ` functions in `𝓢'(E, F₃)`, defines the canonical
dyadic separation offset `ContDiffBump.bonyOffset` (`M_φ ≥ 2`), introduces Bony's paraproduct blocks
`MeasureTheory.Lp.paraproductBlock` and near-diagonal resonant blocks
`MeasureTheory.Lp.resonantBlock`, establishes the exact finite partial-sum Bony telescoping
identity, and derives the annular/ball Fourier support bounds for each block family.

## Main declarations

* `TemperedDistribution.isVanishingOn_fourier_holderL_closedBall_compl`,
  `TemperedDistribution.isVanishingOn_fourier_holderL_ball`,
  `TemperedDistribution.isVanishingOn_fourier_holderL_annulus`: spectral Minkowski localization of
  Hölder-paired band-limited and annular-limited `Lᵖ` functions.
* `ContDiffBump.bonyOffset`, `ContDiffBump.two_le_bonyOffset`,
  `ContDiffBump.two_pow_sub_bonyOffset_mul_rOut_le`: canonical separation offset `M_φ ≥ 2` and
  dyadic radius separation inequality.
* `MeasureTheory.Lp.paraproductBlock`, `MeasureTheory.Lp.resonantBlock`,
  `MeasureTheory.Lp.sum_holderL_eq_paraproduct_add_resonant`: paraproduct and resonant block
  operators on dyadic `Lᵖ` sequences and exact finite partial-sum telescoping identity.
* `TemperedDistribution.isVanishingOn_fourier_paraproductBlock`,
  `TemperedDistribution.isVanishingOn_fourier_resonantBlock`: annular spectral localization of
  paraproduct blocks and ball spectral localization of resonant blocks.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric Set TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal NNReal SchwartzMap

/-! ### 1. Spectral Minkowski Localization of Band-Limited `Lᵖ` Pairings -/

namespace TemperedDistribution

section BandLimitedPairing

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isVanishingOn_of_forall_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {T : 𝓢'(E, F)} {U : Set E}
    (h : ∀ ψ : 𝓢(E, ℂ), HasCompactSupport ψ → tsupport ψ ⊆ U → T ψ = 0) :
    IsVanishingOn T U := by
  intro ψ hψ
  let φ₀ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : ℕ → E → ℂ := fun N ξ ↦ (φ₀ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)
  let ψseq : ℕ → 𝓢(E, ℂ) := fun N ↦ SchwartzMap.smulLeftCLM ℂ (g N) ψ
  have hlim : Tendsto (fun N ↦ T (ψseq N)) atTop (𝓝 (T ψ)) :=
    (T.continuous.tendsto ψ).comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) φ₀ ψ)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (.of_forall fun N ↦ ?_))
  have hgt : (g N).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      ((φ₀.hasCompactSupport.hasTemperateGrowth φ₀.contDiff).comp
        ((((2 : ℝ) ^ N)⁻¹) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
  have hcoe : (ψseq N : E → ℂ) = fun ξ ↦ g N ξ • ψ ξ :=
    funext fun ξ ↦ SchwartzMap.smulLeftCLM_apply_apply hgt ψ ξ
  have hcpt : HasCompactSupport (ψseq N) := by
    rw [show (ψseq N : E → ℂ) = fun ξ ↦ g N ξ • ψ ξ from hcoe]
    exact ((φ₀.hasCompactSupport.comp_smul
      (inv_ne_zero (pow_ne_zero N two_ne_zero))).comp_left Complex.ofReal_zero).smul_right
  have hts : tsupport (ψseq N) ⊆ U := by
    rw [show (ψseq N : E → ℂ) = fun ξ ↦ g N ξ • ψ ξ from hcoe]
    exact (tsupport_smul_subset_right _ _).trans hψ
  exact (h (ψseq N) hcpt hts).symm

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isVanishingOn_union_of_isOpen {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {T : 𝓢'(E, F)} {U₁ U₂ : Set E} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h₁ : IsVanishingOn T U₁) (h₂ : IsVanishingOn T U₂) :
    IsVanishingOn T (U₁ ∪ U₂) := by
  refine isVanishingOn_of_forall_hasCompactSupport fun ψ hcpt hψ ↦ ?_
  obtain ⟨η, hη_diff, -, hη_one, hη_cpt, hη_ts⟩ :=
    (hcpt.diff hU₂).exists_contDiff_cutoff hU₁ (fun ξ hξ ↦ (hψ hξ.1).resolve_right hξ.2)
  let ηC : E → ℂ := fun ξ ↦ (η ξ : ℂ)
  have hηt : ηC.HasTemperateGrowth :=
    (hη_cpt.comp_left Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp hη_diff)
  let ψ₁ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ ηC ψ
  let ψ₂ : 𝓢(E, ℂ) := ψ - ψ₁
  have hψ₁_coe : (ψ₁ : E → ℂ) = fun ξ ↦ ηC ξ • ψ ξ :=
    funext fun ξ ↦ SchwartzMap.smulLeftCLM_apply_apply hηt ψ ξ
  have hts₁ : tsupport ψ₁ ⊆ U₁ := by
    rw [show (ψ₁ : E → ℂ) = fun ξ ↦ ηC ξ • ψ ξ from hψ₁_coe]
    exact (tsupport_smul_subset_left _ _).trans
      ((tsupport_comp_subset Complex.ofReal_zero η).trans hη_ts)
  have hts₂ : tsupport ψ₂ ⊆ U₂ := by
    have hsupp₂ : Function.support (ψ₂ : E → ℂ) ⊆ tsupport ψ ∩ (interior (η ⁻¹' {1}))ᶜ := by
      intro ξ hξ
      have hψξ : ψ ξ ≠ 0 := fun h0 ↦ hξ (by simp [ψ₂, hψ₁_coe, h0])
      refine ⟨subset_tsupport _ hψξ, fun hint ↦ hξ ?_⟩
      have h1 : η ξ = 1 := interior_subset hint
      simp [ψ₂, hψ₁_coe, ηC, h1]
    refine (closure_minimal hsupp₂
      ((isClosed_tsupport ψ).inter isOpen_interior.isClosed_compl)).trans fun ξ hξ ↦ ?_
    by_contra hnotU₂
    exact hξ.2 (hη_one ⟨hξ.1, hnotU₂⟩)
  rw [show ψ = ψ₁ + ψ₂ by simp [ψ₂], map_add, h₁ ψ₁ hts₁, h₂ ψ₂ hts₂, add_zero]

private theorem conv_fourierInv_ae_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (χ : 𝓢(E, ℂ)) {u : E → F} (hu : Integrable u volume) :
    (𝓕⁻ (χ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] u) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ χ ξ • 𝓕 u ξ) := by
  have hχFu : Integrable (fun ξ ↦ χ ξ • 𝓕 u ξ) volume :=
    χ.integrable.smul_of_top_left
      (memLp_top_of_bound hu.continuous_fourier.aestronglyMeasurable (∫ y, ‖u y‖)
        (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm u ξ))
  obtain ⟨g, hg_dist, hg_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq χ (hu.toL1 u) (q := 1) (r := 1)
      le_rfl (by simp)
  have hFg : 𝓕 (g : 𝓢'(E, F)) = ((hχFu.toL1 _ : Lp F 1 volume) : 𝓢'(E, F)) := by
    rw [← hg_dist, fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    ext ψ
    rw [TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.fourier_toTemperedDistribution_apply (hu.toL1 u) hu hu.coeFn_toL1,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hχFu.coeFn_toL1.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, hξ, smul_eq_mul,
      mul_comm (χ ξ), mul_smul]
  have h1 : (𝓕⁻ (χ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (hu.toL1 u : E → F)) =
      𝓕⁻ (χ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] u :=
    convolution_congr (L := ContinuousLinearMap.lsmul ℂ ℂ) EventuallyEq.rfl hu.coeFn_toL1
  have h2 : 𝓕⁻ ((hχFu.toL1 _ : Lp F 1 volume) : E → F) = 𝓕⁻ (fun ξ ↦ χ ξ • 𝓕 u ξ) := by
    ext x; simp only [Real.fourierInv_eq]
    exact integral_congr_ae (hχFu.coeFn_toL1.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  exact h1 ▸ h2 ▸ (hg_ae.symm.trans (Lp.ae_eq_fourierInv_of_fourier_eq hFg))

private theorem exists_norm_schwartz_conv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (K : 𝓢(E, ℂ)) (f : Lp F p (volume : Measure E)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {u : E → F}, (∀ x, ‖u x‖ ≤ ‖(f : E → F) x‖) →
      ∀ x : E, ‖((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] u) x‖ ≤ M := by
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hqp : ENNReal.HolderTriple q p 1 :=
    ⟨by rw [inv_one, inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hp.out)]⟩
  set C : ℝ≥0∞ := eLpNorm (K : E → ℂ) q volume * eLpNorm f p volume
  have hCfin : C ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (K.eLpNorm_lt_top q volume).ne (Lp.eLpNorm_lt_top f).ne
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun {u} hu_le x ↦ ?_⟩
  have hfx : AEMeasurable (fun t ↦ ‖(f : E → F) (x - t)‖ₑ) volume :=
    (Lp.aestronglyMeasurable f).eNorm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hprod_meas : AEStronglyMeasurable (fun t ↦ ‖K t‖ₑ * ‖(f : E → F) (x - t)‖ₑ) volume :=
    (K.continuous.eNorm.aemeasurable.mul hfx).aestronglyMeasurable
  have henorm : ‖((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] u) x‖ₑ ≤ C := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    calc ‖∫ t, K t • u (x - t)‖ₑ
        ≤ ∫⁻ t, ‖K t • u (x - t)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ t, ‖K t‖ₑ * ‖(f : E → F) (x - t)‖ₑ := lintegral_mono fun t ↦ by
            rw [eNorm_smul]
            exact mul_le_mul_of_nonneg_left (eNorm_le_iff_norm_le.2 (hu_le (x - t))) bot_le
      _ = eLpNorm (fun t ↦ ‖K t‖ₑ * ‖(f : E → F) (x - t)‖ₑ) 1 volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm (f := fun t ↦ ‖K t‖ₑ * ‖(f : E → F) (x - t)‖ₑ)
            hprod_meas]; simp
      _ ≤ 1 * eLpNorm (fun t ↦ ‖K t‖ₑ) q volume *
            eLpNorm (fun t ↦ ‖(f : E → F) (x - t)‖ₑ) p volume :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (· * ·) 1
            (fun hf hg ↦ (hf.aemeasurable.mul hg.aemeasurable).aestronglyMeasurable)
            K.continuous.eNorm.aestronglyMeasurable hfx.aestronglyMeasurable
            (.of_forall fun _ ↦ by simp)
      _ = C := by
          have htr : eLpNorm (fun t ↦ ‖(f : E → F) (x - t)‖ₑ) p volume =
              eLpNorm (fun y ↦ ‖(f : E → F) y‖ₑ) p volume :=
            eLpNorm_comp_measurePreserving (p := p) (g := fun y ↦ ‖(f : E → F) y‖ₑ)
              (Lp.aestronglyMeasurable f).eNorm.aestronglyMeasurable
              (Measure.measurePreserving_sub_left volume x)
          rw [one_mul, eLpNorm_eNorm _ K.continuous.aestronglyMeasurable, htr,
            eLpNorm_eNorm _ (Lp.aestronglyMeasurable f)]
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hCfin henorm

private theorem tendsto_schwartz_conv_indicator_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (K : 𝓢(E, ℂ))
    (f : Lp F p (volume : Measure E)) (x : E) :
    Tendsto
      (fun n : ℕ ↦ ((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
        (closedBall (0 : E) n).indicator (f : E → F)) x)
      atTop (𝓝 (((K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (f : E → F)) x)) := by
  simp only [convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖K (x - y) • (f : E → F) y‖)
    (fun n ↦ (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable f).indicator measurableSet_closedBall))
    (K.integrable_sub_smul Fact.out (Lp.memLp f) x).norm
    (fun n ↦ .of_forall fun y ↦ by by_cases hy : y ∈ closedBall (0 : E) n <;> simp [hy])
    (.of_forall fun y ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hyn : y ∈ closedBall (0 : E) n :=
    mem_closedBall_zero_iff.2 (hN.trans (Nat.cast_le.2 hn))
  simp [hyn]

private theorem fourier_pairing_fourierMultiplier_eq_zero
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (χ₁ χ₂ ψ : 𝓢(E, ℂ))
    (f : Lp F₁ p₁ (volume : Measure E)) (g : Lp F₂ p₂ (volume : Measure E))
    (hf : f =ᵐ[volume] 𝓕⁻ (χ₁ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (f : E → F₁))
    (hg : g =ᵐ[volume] 𝓕⁻ (χ₂ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (g : E → F₂))
    (hsupp : ∀ ξ η : E, χ₁ ξ ≠ 0 → χ₂ η ≠ 0 → ψ (ξ + η) = 0) :
    (𝓕 ((B.holderL volume p₁ p₂ p f g : Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)) :
      𝓢'(E, F₃)) ψ = 0 := by
  have : IsFiniteMeasureOnCompacts (volume : Measure E) :=
    Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts volume
  set K₁ : 𝓢(E, ℂ) := 𝓕⁻ χ₁
  set K₂ : 𝓢(E, ℂ) := 𝓕⁻ χ₂
  have hK₁_coe : (K₁ : E → ℂ) = 𝓕⁻ (χ₁ : E → ℂ) := SchwartzMap.fourierInv_coe χ₁
  have hK₂_coe : (K₂ : E → ℂ) = 𝓕⁻ (χ₂ : E → ℂ) := SchwartzMap.fourierInv_coe χ₂
  set u : ℕ → E → F₁ := fun n ↦ (closedBall (0 : E) n).indicator (f : E → F₁)
  set v : ℕ → E → F₂ := fun n ↦ (closedBall (0 : E) n).indicator (g : E → F₂)
  have hu_int (n : ℕ) : Integrable (u n) volume :=
    ((Lp.memLp f).locallyIntegrable Fact.out).integrableOn_isCompact
      (isCompact_closedBall (0 : E) n) |>.integrable_indicator measurableSet_closedBall
  have hv_int (n : ℕ) : Integrable (v n) volume :=
    ((Lp.memLp g).locallyIntegrable Fact.out).integrableOn_isCompact
      (isCompact_closedBall (0 : E) n) |>.integrable_indicator measurableSet_closedBall
  have hzero (n : ℕ) :
      ∫ x : E, (𝓕 ψ : 𝓢(E, ℂ)) x •
        B (((K₁ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] u n) x)
          (((K₂ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] v n) x) = 0 := by
    set w₁ : E → F₁ := fun ξ ↦ χ₁ ξ • 𝓕 (u n) ξ
    set w₂ : E → F₂ := fun η ↦ χ₂ η • 𝓕 (v n) η
    have hw₁ : Integrable w₁ volume := χ₁.integrable.smul_of_top_left
      (memLp_top_of_bound (hu_int n).continuous_fourier.aestronglyMeasurable
        (∫ y, ‖u n y‖) (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm _ ξ))
    have hw₂ : Integrable w₂ volume := χ₂.integrable.smul_of_top_left
      (memLp_top_of_bound (hv_int n).continuous_fourier.aestronglyMeasurable
        (∫ y, ‖v n y‖) (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm _ ξ))
    have hW : Integrable (w₁ ⋆[B, volume] w₂) volume := hw₁.integrable_convolution B hw₂
    have hprod_ae :
        (fun x : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) x •
          B (((K₁ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] u n) x)
            (((K₂ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] v n) x)) =ᵐ[volume]
        (fun x : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) x • 𝓕⁻ (w₁ ⋆[B, volume] w₂) x) := by
      filter_upwards [hK₁_coe ▸ conv_fourierInv_ae_eq χ₁ (hu_int n),
        hK₂_coe ▸ conv_fourierInv_ae_eq χ₂ (hv_int n)] with x hx₁ hx₂
      rw [hx₁, hx₂, Real.fourierInv_eq_fourier_neg (w₁ ⋆[B, volume] w₂),
        Real.fourier_bilin_convolution_eq B hw₁ hw₂ (-x), ← Real.fourierInv_eq_fourier_neg,
        ← Real.fourierInv_eq_fourier_neg]
    rw [integral_congr_ae hprod_ae]
    have h := Lp.fourierInv_toTemperedDistribution_apply (hW.toL1 _) hW hW.coeFn_toL1 (𝓕 ψ)
    rw [TemperedDistribution.fourierInv_apply,
      show 𝓕⁻ (𝓕 ψ) = ψ from FourierTransform.fourierInv_fourier_eq ψ,
      Lp.toTemperedDistribution_apply] at h
    have hcoe_int : ∫ x : E, ψ x • (hW.toL1 (w₁ ⋆[B, volume] w₂) : E → F₃) x =
        ∫ x : E, ψ x • (w₁ ⋆[B, volume] w₂) x :=
      integral_congr_ae (hW.coeFn_toL1.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [← h, hcoe_int]
    refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hψξ : ψ ξ = 0
    · rw [hψξ, zero_smul]
    · have hconv0 : (w₁ ⋆[B, volume] w₂) ξ = 0 :=
        Function.notMem_support.1 fun hmem ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 (support_convolution_subset B hmem)
          exact hψξ (hab ▸ hsupp a b (fun h0 ↦ ha (by simp [w₁, h0]))
            (fun h0 ↦ hb (by simp [w₂, h0])))
      rw [hconv0, smul_zero]
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_schwartz_conv_le K₁ f
  obtain ⟨M₂, -, hM₂⟩ := exists_norm_schwartz_conv_le K₂ g
  have hlim : Tendsto
      (fun n ↦ ∫ x : E, (𝓕 ψ : 𝓢(E, ℂ)) x •
        B (((K₁ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] u n) x)
          (((K₂ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] v n) x))
      atTop
      (𝓝 (∫ x : E, (𝓕 ψ : 𝓢(E, ℂ)) x •
        B (((K₁ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (f : E → F₁)) x)
          (((K₂ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (g : E → F₂)) x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (‖B‖ * M₁ * M₂) * ‖(𝓕 ψ : 𝓢(E, ℂ)) x‖)
      (fun n ↦ (𝓕 ψ).continuous.aestronglyMeasurable.smul
        (B.continuous₂.comp_aestronglyMeasurable₂
          (K₁.continuous.aestronglyMeasurable.convolution _ (hu_int n).1)
          (K₂.continuous.aestronglyMeasurable.convolution _ (hv_int n).1)))
      ((𝓕 ψ).integrable.norm.const_mul _) (fun n ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ ?_)
    · rw [norm_smul]
      have hu_n (y : E) : ‖u n y‖ ≤ ‖(f : E → F₁) y‖ := by
        by_cases hy : y ∈ closedBall (0 : E) n <;> simp [u, hy]
      have hv_n (y : E) : ‖v n y‖ ≤ ‖(g : E → F₂) y‖ := by
        by_cases hy : y ∈ closedBall (0 : E) n <;> simp [v, hy]
      have hB2 := (B.le_opNorm₂ _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hM₁ hu_n x) (norm_nonneg B))
          (hM₂ hv_n x) (norm_nonneg _) (mul_nonneg (norm_nonneg B) hM₁0))
      exact (mul_le_mul_of_nonneg_left hB2 (norm_nonneg _)).trans_eq (mul_comm _ _)
    · exact ((B.continuous₂.tendsto _).comp
        ((tendsto_schwartz_conv_indicator_closedBall K₁ f x).prodMk_nhds
          (tendsto_schwartz_conv_indicator_closedBall K₂ g x))).const_smul ((𝓕 ψ : 𝓢(E, ℂ)) x)
  have hfinal :
      (𝓕 ((B.holderL volume p₁ p₂ p f g : Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)) :
        𝓢'(E, F₃)) ψ =
      ∫ x : E, (𝓕 ψ : 𝓢(E, ℂ)) x •
        B (((K₁ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (f : E → F₁)) x)
          (((K₂ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (g : E → F₂)) x) := by
    rw [ContinuousLinearMap.holderL_apply_apply, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [B.coeFn_holder (p := p₁) (q := p₂) (r := p) (μ := volume) f g,
      hf, hg] with x hB hx₁ hx₂
    rw [hB, hx₁, hx₂, hK₁_coe, hK₂_coe]
  rw [hfinal]
  exact tendsto_nhds_unique hlim (by simpa only [hzero] using tendsto_const_nhds)

private theorem ae_eq_conv_ball_cutoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {f : Lp F p (volume : Measure E)}
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R)ᶜ) :
    ∃ χ : 𝓢(E, ℂ), (∀ ξ, χ ξ ≠ 0 → ‖ξ‖ < R + 2 * ε) ∧
      f =ᵐ[volume] 𝓕⁻ (χ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (f : E → F) := by
  let b : ContDiffBump (0 : E) := ⟨R + ε, R + 2 * ε, by linarith, by linarith⟩
  let χ : 𝓢(E, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hχ_coe : (χ : E → ℂ) = fun ξ ↦ (b ξ : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hts : tsupport ((χ : E → ℂ) - 1) ⊆ (closedBall 0 R)ᶜ := by
    have hsupp : Function.support ((χ : E → ℂ) - 1) ⊆ (ball 0 (R + ε))ᶜ := fun ξ hξ hmem ↦ hξ <| by
      rw [Pi.sub_apply, congrFun hχ_coe ξ, b.one_of_mem_closedBall (ball_subset_closedBall hmem),
        Complex.ofReal_one, Pi.one_apply, sub_self]
    exact (closure_minimal hsupp isOpen_ball.isClosed_compl).trans
      (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith)))
  obtain ⟨f₁, hf₁_dist, hf₁_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq χ f (q := p) (r := 1) le_rfl
      (by rw [inv_one, add_comm])
  have hf₁_eq : f = f₁ := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, ← hf₁_dist,
      fourierMultiplierCLM_eq_self_of_isVanishingOn hf χ.hasTemperateGrowth hts]
  refine ⟨χ, fun ξ hξ ↦ ?_, hf₁_eq ▸ hf₁_ae⟩
  rw [congrFun hχ_coe ξ] at hξ
  exact lt_of_not_ge fun hge ↦
    hξ (by simp [b.zero_of_le_dist (by rwa [dist_zero_right])])

/-- **Ball-ball spectral Minkowski localization of band-limited `Lᵖ` pairings.**
If `f ∈ L^{p₁}(E; F₁)` and `g ∈ L^{p₂}(E; F₂)` (`p₁⁻¹ + p₂⁻¹ = p⁻¹`) have distributional Fourier
transforms vanishing outside `closedBall 0 R₁` and `closedBall 0 R₂` (`R₁, R₂ > 0`), then their
pointwise bilinear pairing `B.holderL volume p₁ p₂ p f g ∈ L^p(E; F₃)` has distributional Fourier
transform vanishing outside `closedBall 0 (R₁ + R₂)`. -/
theorem isVanishingOn_fourier_holderL_closedBall_compl
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {f : Lp F₁ p₁ (volume : Measure E)} {g : Lp F₂ p₂ (volume : Measure E)}
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(E, F₁)) : 𝓢'(E, F₁)) (closedBall 0 R₁)ᶜ)
    (hg : IsVanishingOn (𝓕 (g : 𝓢'(E, F₂)) : 𝓢'(E, F₂)) (closedBall 0 R₂)ᶜ) :
    IsVanishingOn
      (𝓕 ((B.holderL volume p₁ p₂ p f g : Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)) :
        𝓢'(E, F₃))
      (closedBall 0 (R₁ + R₂))ᶜ := by
  refine isVanishingOn_of_forall_hasCompactSupport fun ψ hcpt hψ ↦ ?_
  rcases (tsupport ψ).eq_empty_or_nonempty with hempty | hne
  · rw [show ψ = 0 from SchwartzMap.ext fun ξ ↦
      image_eq_zero_of_notMem_tsupport (by simp [hempty]), map_zero]
  obtain ⟨ξ₀, hξ₀K, hξ₀min⟩ := hcpt.exists_isMinOn hne continuous_norm.continuousOn
  have hR_lt : R₁ + R₂ < ‖ξ₀‖ := not_le.1 (mt mem_closedBall_zero_iff.2 (hψ hξ₀K))
  set ε : ℝ := (‖ξ₀‖ - (R₁ + R₂)) / 5
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨χ₁, hχ₁_supp, hf_ae⟩ := ae_eq_conv_ball_cutoff hR₁ hε hf
  obtain ⟨χ₂, hχ₂_supp, hg_ae⟩ := ae_eq_conv_ball_cutoff hR₂ hε hg
  refine fourier_pairing_fourierMultiplier_eq_zero B χ₁ χ₂ ψ f g hf_ae hg_ae
    fun ξ η hξ hη ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hle : ‖ξ₀‖ ≤ ‖ξ + η‖ := hξ₀min hmem
  have hlt : ‖ξ + η‖ < R₁ + R₂ + 4 * ε :=
    (norm_add_le ξ η).trans_lt (by linarith [hχ₁_supp ξ hξ, hχ₂_supp η hη])
  dsimp only [ε] at hlt; linarith

/-- **Ball-annulus spectral Minkowski localization of band-limited `Lᵖ` pairings.**
If `f ∈ L^{p₁}(E; F₁)` has Fourier transform vanishing outside `closedBall 0 R₁` (`R₁ > 0`) and
`g ∈ L^{p₂}(E; F₂)` has Fourier transform vanishing outside `closedBall 0 R₂` (`R₂ > 0`) as well
as inside `ball 0 R₀` (`R₁ < R₀`), then `B.holderL volume p₁ p₂ p f g ∈ L^p(E; F₃)` has Fourier
transform vanishing on `ball 0 (R₀ - R₁)`. -/
theorem isVanishingOn_fourier_holderL_ball
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {R₁ R₂ R₀ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₀ : R₁ < R₀)
    {f : Lp F₁ p₁ (volume : Measure E)} {g : Lp F₂ p₂ (volume : Measure E)}
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(E, F₁)) : 𝓢'(E, F₁)) (closedBall 0 R₁)ᶜ)
    (hg_out : IsVanishingOn (𝓕 (g : 𝓢'(E, F₂)) : 𝓢'(E, F₂)) (closedBall 0 R₂)ᶜ)
    (hg_in : IsVanishingOn (𝓕 (g : 𝓢'(E, F₂)) : 𝓢'(E, F₂)) (ball 0 R₀)) :
    IsVanishingOn
      (𝓕 ((B.holderL volume p₁ p₂ p f g : Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)) :
        𝓢'(E, F₃))
      (ball 0 (R₀ - R₁)) := by
  refine isVanishingOn_of_forall_hasCompactSupport fun ψ hcpt hψ ↦ ?_
  rcases (tsupport ψ).eq_empty_or_nonempty with hempty | hne
  · rw [show ψ = 0 from SchwartzMap.ext fun ξ ↦
      image_eq_zero_of_notMem_tsupport (by simp [hempty]), map_zero]
  obtain ⟨ξ₀, hξ₀K, hξ₀max⟩ := hcpt.exists_isMaxOn hne continuous_norm.continuousOn
  have hξ₀_lt : ‖ξ₀‖ < R₀ - R₁ := mem_ball_zero_iff.1 (hψ hξ₀K)
  set R₂' : ℝ := max R₂ R₀
  have hR₀' : 0 < R₀ := hR₁.trans hR₀
  set ε : ℝ := min ((R₀ - R₁ - ‖ξ₀‖) / 5) (R₀ / 4)
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_gap : ε ≤ (R₀ - R₁ - ‖ξ₀‖) / 5 := min_le_left _ _
  have hε_R₀ : ε ≤ R₀ / 4 := min_le_right _ _
  obtain ⟨χ₁, hχ₁_supp, hf_ae⟩ := ae_eq_conv_ball_cutoff hR₁ hε hf
  let b_out : ContDiffBump (0 : E) := ⟨R₂' + ε, R₂' + 2 * ε, by positivity, by linarith⟩
  let b_in : ContDiffBump (0 : E) := ⟨R₀ - 2 * ε, R₀ - ε, by linarith, by linarith⟩
  let χ₂ : 𝓢(E, ℂ) :=
    ((b_out.hasCompactSupport.sub b_in.hasCompactSupport).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (b_out.contDiff.sub b_in.contDiff))
  have hχ₂_coe : (χ₂ : E → ℂ) = fun η ↦ ((b_out η - b_in η : ℝ) : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hg_ann : IsVanishingOn (𝓕 (g : 𝓢'(E, F₂)) : 𝓢'(E, F₂))
      (ball 0 R₀ ∪ (closedBall 0 R₂')ᶜ) :=
    isVanishingOn_union_of_isOpen isOpen_ball isClosed_closedBall.isOpen_compl hg_in
      (hg_out.mono (Set.compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left _ _))))
  have hts₂ : tsupport ((χ₂ : E → ℂ) - 1) ⊆ ball 0 R₀ ∪ (closedBall 0 R₂')ᶜ := by
    have hsupp₂ : Function.support ((χ₂ : E → ℂ) - 1) ⊆
        closedBall 0 (R₀ - ε) ∪ (ball 0 (R₂' + ε))ᶜ := by
      intro η hη; by_contra hnot
      simp only [Set.mem_union, mem_closedBall_zero_iff, Set.mem_compl_iff, mem_ball_zero_iff,
        not_or, not_le, not_not] at hnot
      exact hη <| by
        rw [Pi.sub_apply, congrFun hχ₂_coe η,
          b_out.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hnot.2.le),
          b_in.zero_of_le_dist (by rw [dist_zero_right]; exact hnot.1.le),
          sub_zero, Complex.ofReal_one, Pi.one_apply, sub_self]
    exact (closure_minimal hsupp₂
      (isClosed_closedBall.union isOpen_ball.isClosed_compl)).trans
      (Set.union_subset_union (closedBall_subset_ball (by linarith))
        (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith))))
  obtain ⟨g₁, hg₁_dist, hg₁_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq χ₂ g (q := p₂) (r := 1) le_rfl
      (by rw [inv_one, add_comm])
  have hg₁_eq : g = g₁ := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, ← hg₁_dist,
      fourierMultiplierCLM_eq_self_of_isVanishingOn hg_ann χ₂.hasTemperateGrowth hts₂]
  refine fourier_pairing_fourierMultiplier_eq_zero B χ₁ χ₂ ψ f g hf_ae (hg₁_eq ▸ hg₁_ae)
    fun ξ η hξ hη ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hη_gt : R₀ - 2 * ε < ‖η‖ := by
    by_contra hle; push Not at hle
    have hR₀R₂ : R₀ ≤ R₂' := le_max_right R₂ R₀
    exact hη (by
      rw [congrFun hχ₂_coe η, b_in.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hle),
        b_out.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by linarith)),
        sub_self, Complex.ofReal_zero])
  have hle_max : ‖ξ + η‖ ≤ ‖ξ₀‖ := hξ₀max hmem
  have htri : ‖η‖ ≤ ‖ξ + η‖ + ‖ξ‖ := by simpa [add_sub_cancel_left] using norm_add_le (ξ + η) (-ξ)
  linarith [hχ₁_supp ξ hξ]

/-- **Combined annular spectral localization of band-limited `Lᵖ` pairings.**
Under the hypotheses of `isVanishingOn_fourier_holderL_ball`, the Fourier transform of
`B.holderL volume p₁ p₂ p f g` vanishes on `ball 0 (R₀ - R₁) ∪ (closedBall 0 (R₁ + R₂))ᶜ`. -/
theorem isVanishingOn_fourier_holderL_annulus
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {R₁ R₂ R₀ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₀ : R₁ < R₀)
    {f : Lp F₁ p₁ (volume : Measure E)} {g : Lp F₂ p₂ (volume : Measure E)}
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(E, F₁)) : 𝓢'(E, F₁)) (closedBall 0 R₁)ᶜ)
    (hg_out : IsVanishingOn (𝓕 (g : 𝓢'(E, F₂)) : 𝓢'(E, F₂)) (closedBall 0 R₂)ᶜ)
    (hg_in : IsVanishingOn (𝓕 (g : 𝓢'(E, F₂)) : 𝓢'(E, F₂)) (ball 0 R₀)) :
    IsVanishingOn
      (𝓕 ((B.holderL volume p₁ p₂ p f g : Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)) :
        𝓢'(E, F₃))
      (ball 0 (R₀ - R₁) ∪ (closedBall 0 (R₁ + R₂))ᶜ) :=
  isVanishingOn_union_of_isOpen isOpen_ball isClosed_closedBall.isOpen_compl
    (isVanishingOn_fourier_holderL_ball B hR₁ hR₂ hR₀ hf hg_out hg_in)
    (isVanishingOn_fourier_holderL_closedBall_compl B hR₁ hR₂ hf hg_out)

end BandLimitedPairing

end TemperedDistribution

/-! ### 2. Dyadic Separation Offset, Paraproduct Blocks, Resonant Blocks, and Telescoping -/

namespace ContDiffBump

section BonyOffset

variable {E : Type*} [NormedAddCommGroup E] (φ : ContDiffBump (0 : E))

/-- Canonical dyadic separation offset `M_φ ≥ 2` associated with an inhomogeneous bump function
`φ`, chosen so that `2 * φ.rOut ≤ 2 ^ (φ.bonyOffset - 2) * φ.rIn` and every low-high paraproduct
summand at scale `k ≥ φ.bonyOffset` has spectrum strictly separated from the origin. -/
def bonyOffset : ℕ :=
  Nat.clog 2 ⌈2 * φ.rOut / φ.rIn⌉₊ + 2

/-- Explicit formula for `ContDiffBump.bonyOffset`. -/
theorem bonyOffset_def : φ.bonyOffset = Nat.clog 2 ⌈2 * φ.rOut / φ.rIn⌉₊ + 2 := by rfl

/-- The dyadic separation offset satisfies `2 ≤ φ.bonyOffset`. -/
theorem two_le_bonyOffset : 2 ≤ φ.bonyOffset := Nat.le_add_left 2 _

/-- Separating ratio bound `2 * φ.rOut ≤ 2 ^ (φ.bonyOffset - 2) * φ.rIn`. -/
theorem two_mul_rOut_le_two_pow_bonyOffset_sub_two_mul_rIn :
    2 * φ.rOut ≤ (2 : ℝ) ^ (φ.bonyOffset - 2) * φ.rIn := by
  rw [bonyOffset_def, Nat.add_sub_cancel, ← div_le_iff₀ φ.rIn_pos]
  calc 2 * φ.rOut / φ.rIn
      ≤ (⌈2 * φ.rOut / φ.rIn⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ ((2 ^ Nat.clog 2 ⌈2 * φ.rOut / φ.rIn⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_pow_clog one_lt_two _
    _ = (2 : ℝ) ^ Nat.clog 2 ⌈2 * φ.rOut / φ.rIn⌉₊ := by push_cast; rfl

/-- For `k ≥ φ.bonyOffset`, low-frequency radius `2 ^ (k - φ.bonyOffset) * φ.rOut` is at most
one quarter of the inner high-frequency radius `2 ^ (k - 1) * φ.rIn`. -/
theorem two_pow_sub_bonyOffset_mul_rOut_le {k : ℕ} (hk : φ.bonyOffset ≤ k) :
    (2 : ℝ) ^ (k - φ.bonyOffset) * φ.rOut ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (k - 1) * φ.rIn) := by
  have hM2 : 2 ≤ φ.bonyOffset := φ.two_le_bonyOffset
  have hk_eq : k - 1 = (k - φ.bonyOffset) + (φ.bonyOffset - 2) + 1 := by omega
  rw [hk_eq, pow_add, pow_add, pow_one]
  calc (2 : ℝ) ^ (k - φ.bonyOffset) * φ.rOut
      = (1 / 2 : ℝ) * (2 : ℝ) ^ (k - φ.bonyOffset) * (2 * φ.rOut) := by ring
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (k - φ.bonyOffset) * ((2 : ℝ) ^ (φ.bonyOffset - 2) * φ.rIn) :=
        mul_le_mul_of_nonneg_left φ.two_mul_rOut_le_two_pow_bonyOffset_sub_two_mul_rIn
          (by positivity)
    _ = (1 / 4 : ℝ) *
          (((2 : ℝ) ^ (k - φ.bonyOffset) * (2 : ℝ) ^ (φ.bonyOffset - 2) * 2) * φ.rIn) := by ring

/-- Characterization of the near-diagonal index window `Finset.Ico (k + 1 - φ.bonyOffset)
(k + φ.bonyOffset)` as `{m : ℕ | |(m : ℤ) - (k : ℤ)| < φ.bonyOffset}`. -/
theorem mem_Ico_bonyOffset_iff {k m : ℕ} :
    m ∈ Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset) ↔
      |(m : ℤ) - (k : ℤ)| < (φ.bonyOffset : ℤ) := by
  have hM : 2 ≤ φ.bonyOffset := φ.two_le_bonyOffset
  rw [Finset.mem_Ico, abs_sub_lt_iff]; omega

end BonyOffset

end ContDiffBump

namespace MeasureTheory.Lp

section ParaproductAndResonantBlocks

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
  (φ : ContDiffBump (0 : E)) (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
  (p₁ p₂ p : ℝ≥0∞) [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]

/-- The `k`-th **Bony paraproduct block** `Π_B^{(k)}(f, g) ∈ L^p(E; F₃)`: zero for
`k < φ.bonyOffset`, and `B(∑_{m ≤ k - φ.bonyOffset} f m, g k)` for `k ≥ φ.bonyOffset`. -/
def paraproductBlock (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) : Lp F₃ p (volume : Measure E) :=
  if k < φ.bonyOffset then 0
  else B.holderL volume p₁ p₂ p (∑ m ∈ Finset.range (k - φ.bonyOffset + 1), f m) (g k)

/-- Explicit definition of `MeasureTheory.Lp.paraproductBlock`. -/
theorem paraproductBlock_def (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    paraproductBlock φ B p₁ p₂ p f g k =
      if k < φ.bonyOffset then 0
      else B.holderL volume p₁ p₂ p (∑ m ∈ Finset.range (k - φ.bonyOffset + 1), f m) (g k) := by
  rfl

/-- The `k`-th **Bony near-diagonal resonant block**
`ℛ_B^{(k)}(f, g) = ∑_{|m - k| < φ.bonyOffset} B(f k, g m) ∈ L^p(E; F₃)`. -/
def resonantBlock (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) : Lp F₃ p (volume : Measure E) :=
  ∑ m ∈ Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset),
    B.holderL volume p₁ p₂ p (f k) (g m)

variable {φ B p₁ p₂ p}

/-- Vanishing of `paraproductBlock` below the dyadic separation offset `k < φ.bonyOffset`. -/
@[simp, grind =]
theorem paraproductBlock_of_lt (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) {k : ℕ} (hk : k < φ.bonyOffset) :
    paraproductBlock φ B p₁ p₂ p f g k = 0 := by
  simp [paraproductBlock_def, hk]

/-- Evaluation of `paraproductBlock` for indices `k ≥ φ.bonyOffset` as the Hölder pairing of the
low-frequency partial sum `∑_{m ≤ k - φ.bonyOffset} f m` with `g k`. -/
@[simp, grind =]
theorem paraproductBlock_of_le (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) {k : ℕ} (hk : φ.bonyOffset ≤ k) :
    paraproductBlock φ B p₁ p₂ p f g k =
      B.holderL volume p₁ p₂ p (∑ m ∈ Finset.range (k - φ.bonyOffset + 1), f m) (g k) := by
  simp [paraproductBlock_def, not_lt.2 hk]

/-- Vanishing of the zeroth paraproduct block `paraproductBlock φ B p₁ p₂ p f g 0 = 0`. -/
@[simp]
theorem paraproductBlock_zero (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) :
    paraproductBlock φ B p₁ p₂ p f g 0 = 0 :=
  paraproductBlock_of_lt f g (Nat.zero_lt_of_lt φ.two_le_bonyOffset)

/-- Evaluation formula for `resonantBlock` as the near-diagonal sum over
`Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset)`. -/
@[simp, grind =]
theorem resonantBlock_apply (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    resonantBlock φ B p₁ p₂ p f g k =
      ∑ m ∈ Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset),
        B.holderL volume p₁ p₂ p (f k) (g m) := by
  rfl

/-- **Exact finite partial-sum Bony telescoping decomposition.**
For every cutoff `N ≥ φ.bonyOffset` (and in fact every `N : ℕ`), the bilinear pairing of the
partial sums `∑_{k < N} f k` and `∑_{m < N} g m` splits identically into low-high paraproduct
blocks, high-low flipped paraproduct blocks, and near-diagonal resonant pairs. -/
theorem sum_holderL_eq_paraproduct_add_resonant
    (f : ℕ → Lp F₁ p₁ (volume : Measure E)) (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (N : ℕ) :
    B.holderL volume p₁ p₂ p (∑ k ∈ Finset.range N, f k) (∑ m ∈ Finset.range N, g m) =
      ∑ k ∈ Finset.Ico φ.bonyOffset N, paraproductBlock φ B p₁ p₂ p f g k +
        ∑ m ∈ Finset.Ico φ.bonyOffset N, paraproductBlock φ B.flip p₂ p₁ p g f m +
        ∑ k ∈ Finset.range N,
          ∑ m ∈ (Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset)).filter (· < N),
            B.holderL volume p₁ p₂ p (f k) (g m) := by
  classical
  have hM : 2 ≤ φ.bonyOffset := φ.two_le_bonyOffset
  let pair : ℕ → ℕ → Lp F₃ p (volume : Measure E) :=
    fun k m ↦ B.holderL volume p₁ p₂ p (f k) (g m)
  have hflip (k m : ℕ) : B.flip.holderL volume p₂ p₁ p (g m) (f k) = pair k m := by
    dsimp only [pair]; refine Lp.ext ?_
    rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [B.flip.coeFn_holder (p := p₂) (q := p₁) (r := p) (μ := volume) (g m) (f k),
      B.coeFn_holder (p := p₁) (q := p₂) (r := p) (μ := volume) (f k) (g m)] with x h₁ h₂
    exact h₁.trans h₂.symm
  have hlhs :
      B.holderL volume p₁ p₂ p (∑ k ∈ Finset.range N, f k) (∑ m ∈ Finset.range N, g m) =
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, pair k m := by
    rw [map_sum (B.holderL volume p₁ p₂ p), _root_.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ map_sum _ _ _
  have htri (P : ℕ → ℕ → Lp F₃ p (volume : Measure E)) :
      ∑ k ∈ Finset.Ico φ.bonyOffset N, ∑ m ∈ Finset.range (k - φ.bonyOffset + 1), P k m =
        ∑ k ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (fun m ↦ m + φ.bonyOffset ≤ k),
          P k m := by
    calc ∑ k ∈ Finset.Ico φ.bonyOffset N, ∑ m ∈ Finset.range (k - φ.bonyOffset + 1), P k m
        = ∑ k ∈ (Finset.range N).filter (fun k ↦ φ.bonyOffset ≤ k),
            ∑ m ∈ Finset.range (k - φ.bonyOffset + 1), P k m := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ k ∈ Finset.range N,
            ∑ m ∈ (Finset.range N).filter (fun m ↦ m + φ.bonyOffset ≤ k), P k m := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkN : k < N := Finset.mem_range.1 hk
          split_ifs with hkle
          · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
          · symm
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have := (Finset.mem_filter.1 hm).2; omega
  have hlow_high :
      ∑ m ∈ Finset.Ico φ.bonyOffset N, paraproductBlock φ B p₁ p₂ p f g m =
        ∑ k ∈ Finset.range N,
          ∑ m ∈ (Finset.range N).filter (fun m ↦ k + φ.bonyOffset ≤ m), pair k m := by
    calc ∑ m ∈ Finset.Ico φ.bonyOffset N, paraproductBlock φ B p₁ p₂ p f g m
        = ∑ m ∈ Finset.Ico φ.bonyOffset N,
            ∑ k ∈ Finset.range (m - φ.bonyOffset + 1), pair k m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [paraproductBlock_of_le f g (Finset.mem_Ico.1 hm).1,
            map_sum (B.holderL volume p₁ p₂ p), _root_.sum_apply]
      _ = ∑ m ∈ Finset.range N,
            ∑ k ∈ (Finset.range N).filter (fun k ↦ k + φ.bonyOffset ≤ m), pair k m :=
          htri fun m k ↦ pair k m
      _ = ∑ k ∈ Finset.range N,
            ∑ m ∈ (Finset.range N).filter (fun m ↦ k + φ.bonyOffset ≤ m), pair k m := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  have hhigh_low :
      ∑ k ∈ Finset.Ico φ.bonyOffset N, paraproductBlock φ B.flip p₂ p₁ p g f k =
        ∑ k ∈ Finset.range N,
          ∑ m ∈ (Finset.range N).filter (fun m ↦ m + φ.bonyOffset ≤ k), pair k m := by
    calc ∑ k ∈ Finset.Ico φ.bonyOffset N, paraproductBlock φ B.flip p₂ p₁ p g f k
        = ∑ k ∈ Finset.Ico φ.bonyOffset N,
            ∑ m ∈ Finset.range (k - φ.bonyOffset + 1), pair k m := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [paraproductBlock_of_le g f (Finset.mem_Ico.1 hk).1,
            map_sum (B.flip.holderL volume p₂ p₁ p), _root_.sum_apply]
          exact Finset.sum_congr rfl fun m _ ↦ hflip k m
      _ = ∑ k ∈ Finset.range N,
            ∑ m ∈ (Finset.range N).filter (fun m ↦ m + φ.bonyOffset ≤ k), pair k m := htri pair
  rw [hlhs, hlow_high, hhigh_low, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpart1 :
      Disjoint ((Finset.range N).filter (fun m ↦ k + φ.bonyOffset ≤ m))
        ((Finset.range N).filter (fun m ↦ m + φ.bonyOffset ≤ k)) := by
    rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
  rw [← Finset.sum_union hpart1]
  have hpart2 :
      Disjoint
        ((Finset.range N).filter (fun m ↦ k + φ.bonyOffset ≤ m) ∪
          (Finset.range N).filter (fun m ↦ m + φ.bonyOffset ≤ k))
        ((Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset)).filter (· < N)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have hmIco := Finset.mem_Ico.1 (Finset.mem_filter.1 hm2).1
    rcases Finset.mem_union.1 hm1 with h | h <;> · have := (Finset.mem_filter.1 h).2; omega
  rw [← Finset.sum_union hpart2]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]; omega

end ParaproductAndResonantBlocks

end MeasureTheory.Lp

namespace TemperedDistribution

section BlockLocalization

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isVanishingOn_finsetSum {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Finset ι} {T : ι → 𝓢'(E, F)} {U : Set E}
    (h : ∀ i ∈ A, IsVanishingOn (T i) U) :
    IsVanishingOn (∑ i ∈ A, T i : 𝓢'(E, F)) U := by
  intro ψ hψ
  rw [_root_.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ h i hi ψ hψ

/-- **Annular spectral localization of Bony paraproduct blocks.**
If `f` and `g` represent the inhomogeneous Littlewood–Paley blocks of `u` and `v`, then for every
`k : ℕ`, `𝓕 (Lp.paraproductBlock φ B p₁ p₂ p f g k)` vanishes on
`ball 0 ((3 / 8) * φ.rIn * 2 ^ k) ∪ (closedBall 0 ((5 / 4) * φ.rOut * 2 ^ k))ᶜ`. -/
theorem isVanishingOn_fourier_paraproductBlock (φ : ContDiffBump (0 : E))
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {u : 𝓢'(E, F₁)} {v : 𝓢'(E, F₂)}
    {f : ℕ → Lp F₁ p₁ (volume : Measure E)} {g : ℕ → Lp F₂ p₂ (volume : Measure E)}
    (hf : ∀ m, (f m : 𝓢'(E, F₁)) = littlewoodPaleyBlock F₁ φ m u)
    (hg : ∀ k, (g k : 𝓢'(E, F₂)) = littlewoodPaleyBlock F₂ φ k v) (k : ℕ) :
    IsVanishingOn
      (𝓕 ((Lp.paraproductBlock φ B p₁ p₂ p f g k : Lp F₃ p (volume : Measure E)) :
        𝓢'(E, F₃)) : 𝓢'(E, F₃))
      (ball 0 ((3 / 8 : ℝ) * φ.rIn * 2 ^ k) ∪
        (closedBall 0 ((5 / 4 : ℝ) * φ.rOut * 2 ^ k))ᶜ) := by
  by_cases hk : k < φ.bonyOffset
  · rw [Lp.paraproductBlock_of_lt f g hk, Lp.toTemperedDistribution_zero,
      ← fourierCLM_apply (R := ℂ) (E := 𝓢'(E, F₃)) (F := 𝓢'(E, F₃)), map_zero]
    exact fun _ _ ↦ rfl
  have hkle : φ.bonyOffset ≤ k := not_lt.1 hk
  have hM2 : 2 ≤ φ.bonyOffset := φ.two_le_bonyOffset
  have hk1 : 1 ≤ k := by omega
  rw [Lp.paraproductBlock_of_le f g hkle]
  set R₁ : ℝ := 2 ^ (k - φ.bonyOffset) * φ.rOut
  set R₀ : ℝ := 2 ^ (k - 1) * φ.rIn
  set R₂ : ℝ := 2 ^ k * φ.rOut
  have hR₁_pos : 0 < R₁ := mul_pos (pow_pos two_pos _) φ.rOut_pos
  have hR₂_pos : 0 < R₂ := mul_pos (pow_pos two_pos _) φ.rOut_pos
  have hR₁_le : R₁ ≤ (1 / 4 : ℝ) * R₀ := φ.two_pow_sub_bonyOffset_mul_rOut_le hkle
  have hR₀_pos : 0 < R₀ := mul_pos (pow_pos two_pos _) φ.rIn_pos
  have hf_sum : IsVanishingOn
      (𝓕 ((∑ m ∈ Finset.range (k - φ.bonyOffset + 1), f m :
        Lp F₁ p₁ (volume : Measure E)) : 𝓢'(E, F₁)) : 𝓢'(E, F₁))
      (closedBall 0 R₁)ᶜ := by
    rw [Lp.toTemperedDistribution_sum,
      show (𝓕 (∑ m ∈ Finset.range (k - φ.bonyOffset + 1), (f m : 𝓢'(E, F₁))) : 𝓢'(E, F₁)) =
        ∑ m ∈ Finset.range (k - φ.bonyOffset + 1), (𝓕 (f m : 𝓢'(E, F₁)) : 𝓢'(E, F₁))
        from map_sum (fourierCLM ℂ 𝓢'(E, F₁)) _ _]
    refine isVanishingOn_finsetSum fun m hm ↦ ?_
    have hm_le : m ≤ k - φ.bonyOffset := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [hf m]
    exact (isVanishingOn_fourier_littlewoodPaleyBlock φ m u).mono
      (Set.compl_subset_compl.2 (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm_le) φ.rOut_pos.le)))
  have hg_succ : IsVanishingOn (𝓕 (g k : 𝓢'(E, F₂)) : 𝓢'(E, F₂))
      (ball 0 R₀ ∪ (closedBall 0 R₂)ᶜ) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_add_one.2 (by omega)
    rw [hg (j + 1)]
    refine (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ j v).mono fun _ hξ ↦ ?_
    simp only [R₀, R₂, Nat.add_sub_cancel, Set.mem_union, Set.mem_compl_iff,
      Set.mem_sdiff] at hξ ⊢
    tauto
  refine (isVanishingOn_fourier_holderL_annulus B hR₁_pos hR₂_pos (by linarith) hf_sum
    (hg_succ.mono Set.subset_union_right) (hg_succ.mono Set.subset_union_left)).mono
    (Set.union_subset_union (ball_subset_ball ?_)
      (Set.compl_subset_compl.2 (closedBall_subset_closedBall ?_)))
  · have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    change (3 / 8 : ℝ) * φ.rIn * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k - 1) * φ.rIn - R₁
    change R₁ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (k - 1) * φ.rIn) at hR₁_le
    nlinarith [φ.rIn_pos]
  · have hk2 : 2 ≤ k := by omega
    have hk_sub : (2 : ℝ) ^ (k - φ.bonyOffset) ≤ (1 / 4 : ℝ) * 2 ^ k :=
      (pow_le_pow_right₀ one_le_two (by omega : k - φ.bonyOffset ≤ k - 2)).trans_eq <| by
        conv_rhs => rw [← Nat.sub_add_cancel hk2, pow_add]
        ring
    dsimp only [R₁, R₂]; nlinarith [φ.rOut_pos]

/-- **Ball spectral localization of Bony resonant blocks.**
If `f` and `g` represent the inhomogeneous Littlewood–Paley blocks of `u` and `v`, then for every
`k : ℕ`, `𝓕 (Lp.resonantBlock φ B p₁ p₂ p f g k)` vanishes outside
`closedBall 0 ((1 + 2 ^ φ.bonyOffset) * 2 ^ k * φ.rOut)`. -/
theorem isVanishingOn_fourier_resonantBlock (φ : ContDiffBump (0 : E))
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {u : 𝓢'(E, F₁)} {v : 𝓢'(E, F₂)}
    {f : ℕ → Lp F₁ p₁ (volume : Measure E)} {g : ℕ → Lp F₂ p₂ (volume : Measure E)}
    (hf : ∀ k, (f k : 𝓢'(E, F₁)) = littlewoodPaleyBlock F₁ φ k u)
    (hg : ∀ m, (g m : 𝓢'(E, F₂)) = littlewoodPaleyBlock F₂ φ m v) (k : ℕ) :
    IsVanishingOn
      (𝓕 ((Lp.resonantBlock φ B p₁ p₂ p f g k : Lp F₃ p (volume : Measure E)) :
        𝓢'(E, F₃)) : 𝓢'(E, F₃))
      (closedBall 0 ((1 + 2 ^ φ.bonyOffset) * 2 ^ k * φ.rOut))ᶜ := by
  rw [Lp.resonantBlock_apply, Lp.toTemperedDistribution_sum,
    show (𝓕 (∑ m ∈ Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset),
        ((B.holderL volume p₁ p₂ p (f k) (g m) : Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃))) :
        𝓢'(E, F₃)) =
      ∑ m ∈ Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset),
        (𝓕 ((B.holderL volume p₁ p₂ p (f k) (g m) : Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)) :
          𝓢'(E, F₃))
      from map_sum (fourierCLM ℂ 𝓢'(E, F₃)) _ _]
  refine isVanishingOn_finsetSum fun m hm ↦ ?_
  have hm_lt : m ≤ k + φ.bonyOffset := (Finset.mem_Ico.1 hm).2.le
  have hf_k : IsVanishingOn (𝓕 (f k : 𝓢'(E, F₁)) : 𝓢'(E, F₁)) (closedBall 0 (2 ^ k * φ.rOut))ᶜ :=
    hf k ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ k u
  have hg_m : IsVanishingOn (𝓕 (g m : 𝓢'(E, F₂)) : 𝓢'(E, F₂))
      (closedBall 0 (2 ^ (k + φ.bonyOffset) * φ.rOut))ᶜ := by
    rw [hg m]
    exact (isVanishingOn_fourier_littlewoodPaleyBlock φ m v).mono
      (Set.compl_subset_compl.2 (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm_lt) φ.rOut_pos.le)))
  exact (isVanishingOn_fourier_holderL_closedBall_compl B
    (mul_pos (pow_pos (two_pos (α := ℝ)) k) φ.rOut_pos)
    (mul_pos (pow_pos two_pos (k + φ.bonyOffset)) φ.rOut_pos) hf_k hg_m).mono
    (Set.compl_subset_compl.2 (closedBall_subset_closedBall (le_of_eq (by rw [pow_add]; ring))))

end BlockLocalization

end TemperedDistribution

end
