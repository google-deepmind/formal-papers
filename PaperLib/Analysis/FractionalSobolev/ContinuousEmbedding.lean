module

public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Continuous Embeddings, Scale Inclusions, and Spatial Reflection on Fractional Sobolev Spaces

For a finite-dimensional real inner product space `E`, this module develops the canonical bridge
between `TemperedDistribution.realSobolevFunctions E s 2` and `PaperLib.RealFracSobolev E s`,
the continuous Sobolev scale inclusions `RealFracSobolev E s →L[ℝ] RealFracSobolev E r` for
`r ≤ s`, the isometric spatial reflection `x ↦ -x` (`reflectLI` and `reflectCLM`), and the
injective supercritical continuous Sobolev embedding `toZeroAtInfty : RealFracSobolev E s →L[ℝ]
C₀(E, ℝ)` whenever `Module.finrank ℝ E < 2 * s`, together with bounded pointwise evaluation
`evalCLM`, positive operator norm, and joint spacetime continuity along continuous paths.

## Main declarations

* `FractionalSobolev.eq_of_coe_ae_eq`, `FractionalSobolev.mem_realSobolevFunctions_coe`,
  `FractionalSobolev.mem_realSobolevFunctions_of_ae_eq_coe`,
  `FractionalSobolev.memSobolev_toLp_of_mem_realSobolevFunctions`,
  `FractionalSobolev.ofRealSobolevFunction`, `FractionalSobolev.ofRealSobolevFunction_def`,
  `FractionalSobolev.toLp_ofRealSobolevFunction`,
  `FractionalSobolev.coe_ofRealSobolevFunction`,
  `FractionalSobolev.ofRealSobolevFunction_coe_ae`,
  `FractionalSobolev.ofRealSobolevFunction_eq_iff`,
  `FractionalSobolev.ofRealSobolevFunction_coe`:
  almost-everywhere uniqueness and canonical equivalence with
  `TemperedDistribution.realSobolevFunctions E s 2`.
* `FractionalSobolev.inclusion`, `FractionalSobolev.inclusion_def`,
  `FractionalSobolev.toLp_inclusion`, `FractionalSobolev.coe_inclusion`,
  `FractionalSobolev.inclusion_apply`, `FractionalSobolev.toBessel_inclusion`,
  `FractionalSobolev.inclusion_self`, `FractionalSobolev.inclusion_inclusion`,
  `FractionalSobolev.inclusion_injective`, `FractionalSobolev.inclusion_ofCompactSupport`:
  continuous real-linear scale inclusion `RealFracSobolev E s →L[ℝ] RealFracSobolev E r`
  (`r ≤ s`).
* `FractionalSobolev.reflectLI`, `FractionalSobolev.reflectLI_symm`,
  `FractionalSobolev.reflectLI_reflectLI`, `FractionalSobolev.reflectCLM`,
  `FractionalSobolev.reflectCLM_def`, `FractionalSobolev.reflectCLM_coe_ae`,
  `FractionalSobolev.reflectCLM_symm`, `FractionalSobolev.reflectCLM_reflectCLM`,
  `FractionalSobolev.norm_reflectCLM`, `FractionalSobolev.fracSeminormSq_reflectCLM`,
  `FractionalSobolev.inclusion_reflectCLM`:
  isometric spatial reflection `x ↦ -x` on `RealFracSobolev E s`.
* `FractionalSobolev.toZeroAtInfty`, `FractionalSobolev.coe_ae_eq_toZeroAtInfty`,
  `FractionalSobolev.toZeroAtInfty_eq_iff`,
  `FractionalSobolev.toZeroAtInfty_apply_eq_of_continuous`,
  `FractionalSobolev.toZeroAtInfty_inclusion`, `FractionalSobolev.toZeroAtInfty_injective`,
  `FractionalSobolev.toZeroAtInfty_ofCompactSupport`,
  `FractionalSobolev.toZeroAtInfty_ofRealSobolevFunction`,
  `FractionalSobolev.toZeroAtInfty_reflectCLM_apply`, `FractionalSobolev.evalCLM`,
  `FractionalSobolev.evalCLM_def`, `FractionalSobolev.evalCLM_apply`,
  `FractionalSobolev.abs_toZeroAtInfty_apply_le_norm`,
  `FractionalSobolev.abs_toZeroAtInfty_apply_le_opNorm_mul_norm`,
  `FractionalSobolev.norm_toZeroAtInfty_pos`,
  `FractionalSobolev.continuousOn_uncurry_toZeroAtInfty`:
  injective continuous embedding `RealFracSobolev E s →L[ℝ] C₀(E, ℝ)` for `dim_ℝ E < 2 s`,
  pointwise evaluation functional, supremum norm estimates, positive operator norm, and joint
  continuity along continuous Sobolev paths.

## References

* Igor Leite Freire, *Persistence properties of a Camassa–Holm type equation with (n + 1)-order
  non-linearities*, arXiv:2012.12357 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Module PaperLib.RealFracSobolev Set TemperedDistribution
  TopologicalSpace
open PaperLib (RealFracSobolev)
open scoped BesselPotentialSpace ENNReal FourierTransform InnerProductSpace Real
  SchwartzMap Topology ZeroAtInfty

section InclusionAndReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two elements of `RealFracSobolev E s` whose pointwise representatives agree almost
everywhere with respect to Lebesgue measure are equal. -/
theorem eq_of_coe_ae_eq {s : ℝ} {u v : RealFracSobolev E s}
    (h : (u : E → ℝ) =ᵐ[volume] (v : E → ℝ)) : u = v :=
  toLp_injective (Lp.ext h)

/-- The pointwise coercion `(u : E → ℝ)` of `u : RealFracSobolev E s` belongs to
`TemperedDistribution.realSobolevFunctions E s 2`. -/
theorem mem_realSobolevFunctions_coe {s : ℝ} (u : RealFracSobolev E s) :
    (u : E → ℝ) ∈ TemperedDistribution.realSobolevFunctions E s 2 :=
  TemperedDistribution.coeFn_mem_realSobolevFunctions u.mem_realSobolevSubmodule

/-- Any function `f : E → ℝ` agreeing almost everywhere with `(u : E → ℝ)` belongs to
`TemperedDistribution.realSobolevFunctions E s 2`. -/
theorem mem_realSobolevFunctions_of_ae_eq_coe {s : ℝ} {u : RealFracSobolev E s} {f : E → ℝ}
    (hf : (u : E → ℝ) =ᵐ[volume] f) :
    f ∈ TemperedDistribution.realSobolevFunctions E s 2 :=
  TemperedDistribution.mem_realSobolevFunctions_of_ae_eq (mem_realSobolevFunctions_coe u) hf

/-- The canonical `L²` representative of any `f ∈ realSobolevFunctions E s 2` satisfies the
Sobolev distribution condition `TemperedDistribution.MemSobolev s 2`. -/
theorem memSobolev_toLp_of_mem_realSobolevFunctions {s : ℝ} {f : E → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
        ((TemperedDistribution.memLp_of_mem_realSobolevFunctions hf).toLp f))) := by
  obtain ⟨u, huf, hu⟩ := TemperedDistribution.mem_realSobolevFunctions.mp hf
  have heq : (TemperedDistribution.memLp_of_mem_realSobolevFunctions hf).toLp f = u :=
    Lp.ext <| (TemperedDistribution.memLp_of_mem_realSobolevFunctions hf).coeFn_toLp.trans
      huf.symm
  exact heq ▸ hu

/-- Construct an element of `RealFracSobolev E s` from a pointwise representative
`f ∈ TemperedDistribution.realSobolevFunctions E s 2`. -/
def ofRealSobolevFunction {s : ℝ} {f : E → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2) : RealFracSobolev E s where
  toLp := (TemperedDistribution.memLp_of_mem_realSobolevFunctions hf).toLp f
  mem_sobolev := memSobolev_toLp_of_mem_realSobolevFunctions hf

/-- Definitional structure formula for `ofRealSobolevFunction`. -/
theorem ofRealSobolevFunction_def {s : ℝ} {f : E → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2) :
    ofRealSobolevFunction hf =
      ⟨(TemperedDistribution.memLp_of_mem_realSobolevFunctions hf).toLp f,
        memSobolev_toLp_of_mem_realSobolevFunctions hf⟩ := by rfl

@[simp, grind =]
theorem toLp_ofRealSobolevFunction {s : ℝ} {f : E → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2) :
    (ofRealSobolevFunction hf).toLp =
      (TemperedDistribution.memLp_of_mem_realSobolevFunctions hf).toLp f := by rfl

/-- Pointwise coercion of `ofRealSobolevFunction hf` equals the `L²` representative of `f`. -/
theorem coe_ofRealSobolevFunction {s : ℝ} {f : E → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2) :
    (ofRealSobolevFunction hf : E → ℝ) =
      (TemperedDistribution.memLp_of_mem_realSobolevFunctions hf).toLp f := by rfl

/-- The pointwise coercion of `ofRealSobolevFunction hf` agrees almost everywhere with `f`. -/
theorem ofRealSobolevFunction_coe_ae {s : ℝ} {f : E → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2) :
    (ofRealSobolevFunction hf : E → ℝ) =ᵐ[volume] f :=
  (TemperedDistribution.memLp_of_mem_realSobolevFunctions hf).coeFn_toLp

/-- `ofRealSobolevFunction hf` is characterized by almost-everywhere agreement with `f`. -/
theorem ofRealSobolevFunction_eq_iff {s : ℝ} {f : E → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2) (u : RealFracSobolev E s) :
    ofRealSobolevFunction hf = u ↔ (u : E → ℝ) =ᵐ[volume] f :=
  ⟨fun h ↦ h ▸ ofRealSobolevFunction_coe_ae hf,
    fun h ↦ eq_of_coe_ae_eq ((ofRealSobolevFunction_coe_ae hf).trans h.symm)⟩

@[simp, grind =]
theorem ofRealSobolevFunction_coe {s : ℝ} (u : RealFracSobolev E s) :
    ofRealSobolevFunction (mem_realSobolevFunctions_coe u) = u :=
  (ofRealSobolevFunction_eq_iff _ u).mpr .rfl

private def inclusionLinear {r s : ℝ} (hrs : r ≤ s) :
    RealFracSobolev E s →ₗ[ℝ] RealFracSobolev E r where
  toFun u := ⟨u.toLp, u.mem_sobolev.mono hrs⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

private theorem toBessel_inclusionLinear {r s : ℝ} (hrs : r ≤ s) (u : RealFracSobolev E s) :
    (inclusionLinear hrs u).toBessel = BesselPotentialSpace.inclusion hrs u.toBessel :=
  BesselPotentialSpace.ext <| by
    rw [toDistr_toBessel, BesselPotentialSpace.toDistr_inclusion, toDistr_toBessel]
    rfl

/-- The continuous real-linear Sobolev inclusion
`RealFracSobolev E s →L[ℝ] RealFracSobolev E r` for `r ≤ s`, preserving the underlying `L²`
function. -/
def inclusion {r s : ℝ} (hrs : r ≤ s) : RealFracSobolev E s →L[ℝ] RealFracSobolev E r :=
  LinearMap.mkContinuous (inclusionLinear hrs)
    (if 0 ≤ r then Real.sqrt (1 + (2 * π) ^ (2 * r)) * 2 ^ (s / 2) else 1)
    (fun u ↦ by
      split_ifs with hr
      · have hs : 0 ≤ s := hr.trans hrs
        have hmul : (2 ^ (s / 2) : ℝ) * 2 ^ (-s / 2) = 1 := by
          rw [← Real.rpow_add two_pos, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
        have hub : ‖u.toBessel‖ ≤ 2 ^ (s / 2) * ‖u‖ := by
          calc ‖u.toBessel‖ = 2 ^ (s / 2) * (2 ^ (-s / 2) * ‖u.toBessel‖) := by
                rw [← mul_assoc, hmul, one_mul]
            _ ≤ 2 ^ (s / 2) * ‖u‖ :=
                mul_le_mul_of_nonneg_left (norm_toBessel_le hs u) (by positivity)
        calc ‖inclusionLinear hrs u‖
            ≤ Real.sqrt (1 + (2 * π) ^ (2 * r)) * ‖(inclusionLinear hrs u).toBessel‖ :=
              norm_le_norm_toBessel hr _
          _ = Real.sqrt (1 + (2 * π) ^ (2 * r)) *
              ‖BesselPotentialSpace.inclusion hrs u.toBessel‖ := by
              rw [toBessel_inclusionLinear]
          _ ≤ Real.sqrt (1 + (2 * π) ^ (2 * r)) * ‖u.toBessel‖ :=
              mul_le_mul_of_nonneg_left
                (BesselPotentialSpace.norm_inclusion_apply_le hrs _) (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (1 + (2 * π) ^ (2 * r)) * (2 ^ (s / 2) * ‖u‖) :=
              mul_le_mul_of_nonneg_left hub (Real.sqrt_nonneg _)
          _ = Real.sqrt (1 + (2 * π) ^ (2 * r)) * 2 ^ (s / 2) * ‖u‖ := by ring
      · have hr' : r < 0 := lt_of_not_ge hr
        have hsq := norm_sq_eq (inclusionLinear hrs u)
        rw [fracSeminormSq_eq_norm_sq, weightedFourier_of_neg hr', norm_zero,
          zero_pow two_ne_zero, zero_add] at hsq
        have hnorm : ‖inclusionLinear hrs u‖ = ‖u.toLp‖ := by
          change ‖inclusionLinear hrs u‖ ^ 2 = ‖u.toLp‖ ^ 2 at hsq
          nlinarith [norm_nonneg (inclusionLinear hrs u), norm_nonneg u.toLp]
        rw [one_mul, hnorm]
        exact norm_toLp_le u)

/-- Explicit structure formula for `FractionalSobolev.inclusion`. -/
theorem inclusion_def {r s : ℝ} (hrs : r ≤ s) (u : RealFracSobolev E s) :
    inclusion hrs u = ⟨u.toLp, u.mem_sobolev.mono hrs⟩ := by rfl

@[simp, grind =]
theorem toLp_inclusion {r s : ℝ} (hrs : r ≤ s) (u : RealFracSobolev E s) :
    (inclusion hrs u).toLp = u.toLp := by rfl

/-- Pointwise coercion of `inclusion hrs u` agrees with `u`. -/
theorem coe_inclusion {r s : ℝ} (hrs : r ≤ s) (u : RealFracSobolev E s) :
    (inclusion hrs u : E → ℝ) = u := by rfl

/-- Pointwise evaluation of `inclusion hrs u` agrees with `u`. -/
theorem inclusion_apply {r s : ℝ} (hrs : r ≤ s) (u : RealFracSobolev E s) (x : E) :
    inclusion hrs u x = u x := by rfl

@[simp, grind =]
theorem toBessel_inclusion {r s : ℝ} (hrs : r ≤ s) (u : RealFracSobolev E s) :
    (inclusion hrs u).toBessel = BesselPotentialSpace.inclusion hrs u.toBessel :=
  toBessel_inclusionLinear hrs u

@[simp, grind =]
theorem inclusion_self {s : ℝ} (u : RealFracSobolev E s) :
    inclusion le_rfl u = u := by rfl

@[simp, grind =]
theorem inclusion_inclusion {t r s : ℝ} (hrs : r ≤ s) (htr : t ≤ r) (u : RealFracSobolev E s) :
    inclusion htr (inclusion hrs u) = inclusion (htr.trans hrs) u := by rfl

/-- The Sobolev inclusion `RealFracSobolev E s →L[ℝ] RealFracSobolev E r` is injective. -/
theorem inclusion_injective {r s : ℝ} (hrs : r ≤ s) :
    Function.Injective (inclusion (E := E) hrs) :=
  fun _ _ h ↦ toLp_injective (by simpa only [toLp_inclusion] using congrArg toLp h)

@[simp, grind =]
theorem inclusion_ofCompactSupport {r s : ℝ} (hrs : r ≤ s) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    inclusion hrs (ofCompactSupport hf hc) = ofCompactSupport hf hc :=
  eq_of_coe_ae_eq <| (ofCompactSupport_toLp_ae hf hc).trans (ofCompactSupport_toLp_ae hf hc).symm

private def negLpLI (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 (volume : Measure E) →ₗᵢ[𝕜] Lp 𝕜 2 (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (Neg.neg : E → E) (Measure.measurePreserving_neg volume)

private theorem negLpLI_coe_ae {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 (volume : Measure E)) :
    (negLpLI 𝕜 f : E → 𝕜) =ᵐ[volume] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

private theorem negLpLI_involutive {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 (volume : Measure E)) :
    negLpLI 𝕜 (negLpLI 𝕜 f) = f := by
  refine Lp.ext ?_
  have hpull := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    |>.ae_eq_comp (negLpLI_coe_ae f)
  filter_upwards [negLpLI_coe_ae (negLpLI 𝕜 f), hpull] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2, neg_neg]

private theorem fourierInv_eq_negLpLI_fourier (g : Lp ℂ 2 (volume : Measure E)) :
    𝓕⁻ g = negLpLI ℂ (𝓕 g) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine congrFun (hd.equalizer (Lp.fourierTransformₗᵢ E ℂ).symm.continuous
    ((negLpLI ℂ).continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
    (funext fun φ ↦ ?_)) g
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  change 𝓕⁻ (φ.toLp 2) = negLpLI ℂ (𝓕 (φ.toLp 2))
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  have hpull := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    |>.ae_eq_comp ((𝓕 φ).coeFn_toLp (p := 2) (by norm_num) volume)
  filter_upwards [(𝓕⁻ φ).coeFn_toLp (p := 2) (by norm_num) volume,
    negLpLI_coe_ae ((𝓕 φ).toLp 2), hpull]
    with ξ h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg]

private theorem fourier_negLpLI (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (negLpLI ℂ f) = negLpLI ℂ (𝓕 f) := by
  have hff : ∀ h : Lp ℂ 2 (volume : Measure E), negLpLI ℂ h = 𝓕 (𝓕 h) := fun h ↦ by
    have h1 := fourierInv_eq_negLpLI_fourier (𝓕 h)
    rw [FourierTransform.fourierInv_fourier_eq] at h1
    simpa only [negLpLI_involutive] using congrArg (negLpLI ℂ) h1
  rw [hff f, hff (𝓕 f)]

private theorem ofReal_compLp_negLpLI (v : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (negLpLI ℝ v) = negLpLI ℂ (Complex.ofRealCLM.compLp v) := by
  refine Lp.ext ?_
  have hpull := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    |>.ae_eq_comp (Complex.ofRealCLM.coeFn_compLp v)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (negLpLI ℝ v), negLpLI_coe_ae v,
    negLpLI_coe_ae (Complex.ofRealCLM.compLp v), hpull] with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h4
  rw [h1, h3, h4, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, h2]

private theorem memSobolev_negLpLI {s : ℝ} (u : RealFracSobolev E s) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (negLpLI ℝ u.toLp))) := by
  rw [memSobolev_iff_memLp_japaneseBracket_smul_fourier, ofReal_compLp_negLpLI,
    fourier_negLpLI, ← fourierLp_def]
  have hjb := (memSobolev_iff_memLp_japaneseBracket_smul_fourier u.toLp).mp u.mem_sobolev
  rw [← fourierLp_def] at hjb
  refine (hjb.comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq ?_
  filter_upwards [negLpLI_coe_ae u.fourierLp] with ξ hξ
  simp only [Function.comp_apply, norm_neg, hξ]

private def reflectFun (s : ℝ) (u : RealFracSobolev E s) : RealFracSobolev E s :=
  ⟨negLpLI ℝ u.toLp, memSobolev_negLpLI u⟩

private theorem weightedFourier_reflectFun {s : ℝ} (u : RealFracSobolev E s) :
    (reflectFun s u).weightedFourier = negLpLI ℂ u.weightedFourier := by
  by_cases hs : 0 ≤ s
  · refine Lp.ext ?_
    have hf : (reflectFun s u).fourierLp = negLpLI ℂ u.fourierLp := by
      rw [fourierLp_def, fourierLp_def]
      exact (congrArg (Lp.fourierTransformₗᵢ E ℂ) (ofReal_compLp_negLpLI u.toLp)).trans
        (fourier_negLpLI _)
    have hpull := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
      |>.ae_eq_comp (weightedFourier_ae hs u)
    filter_upwards [weightedFourier_ae hs (reflectFun s u), hf ▸ negLpLI_coe_ae u.fourierLp,
      negLpLI_coe_ae u.weightedFourier, hpull] with ξ h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    rw [h1, h3, h4, norm_neg, h2]
  · have hs' : s < 0 := lt_of_not_ge hs
    rw [weightedFourier_of_neg hs', weightedFourier_of_neg hs', map_zero]

/-- Spatial reflection `x ↦ -x` as a real linear isometry equivalence on
`RealFracSobolev E s`. -/
def reflectLI (s : ℝ) : RealFracSobolev E s ≃ₗᵢ[ℝ] RealFracSobolev E s where
  toFun := reflectFun s
  invFun := reflectFun s
  left_inv u := toLp_injective (negLpLI_involutive u.toLp)
  right_inv u := toLp_injective (negLpLI_involutive u.toLp)
  map_add' u v := toLp_injective ((negLpLI ℝ).map_add u.toLp v.toLp)
  map_smul' c u := toLp_injective ((negLpLI ℝ).map_smul c u.toLp)
  norm_map' u := by
    change ‖reflectFun s u‖ = ‖u‖
    have hsq1 := norm_sq_eq (reflectFun s u)
    have hsq2 := norm_sq_eq u
    rw [fracSeminormSq_eq_norm_sq, weightedFourier_reflectFun, LinearIsometry.norm_map,
      ← fracSeminormSq_eq_norm_sq] at hsq1
    have hlp : ‖(reflectFun s u).toLp‖ = ‖u.toLp‖ := (negLpLI ℝ).norm_map u.toLp
    rw [hlp, ← hsq2] at hsq1
    nlinarith [norm_nonneg (reflectFun s u), norm_nonneg u]

@[simp, grind =]
theorem reflectLI_symm (s : ℝ) :
    (reflectLI (E := E) s).symm = reflectLI s := by rfl

@[simp, grind =]
theorem reflectLI_reflectLI (s : ℝ) (u : RealFracSobolev E s) :
    reflectLI s (reflectLI s u) = u :=
  (reflectLI s).left_inv u

/-- Spatial reflection `x ↦ -x` as a continuous real-linear equivalence on
`RealFracSobolev E s`. -/
def reflectCLM (s : ℝ) : RealFracSobolev E s ≃L[ℝ] RealFracSobolev E s :=
  (reflectLI s).toContinuousLinearEquiv

/-- Definitional relation between `reflectCLM` and `reflectLI`. -/
theorem reflectCLM_def (s : ℝ) :
    reflectCLM (E := E) s = (reflectLI s).toContinuousLinearEquiv := by rfl

/-- The pointwise representative of `reflectCLM s u` agrees almost everywhere with
`x ↦ u (-x)`. -/
theorem reflectCLM_coe_ae (s : ℝ) (u : RealFracSobolev E s) :
    (reflectCLM s u : E → ℝ) =ᵐ[volume] fun x ↦ u (-x) :=
  negLpLI_coe_ae u.toLp

@[simp, grind =]
theorem reflectCLM_symm (s : ℝ) :
    (reflectCLM (E := E) s).symm = reflectCLM s := by rfl

@[simp, grind =]
theorem reflectCLM_reflectCLM (s : ℝ) (u : RealFracSobolev E s) :
    reflectCLM s (reflectCLM s u) = u :=
  (reflectLI s).left_inv u

@[simp, grind =]
theorem norm_reflectCLM (s : ℝ) (u : RealFracSobolev E s) :
    ‖reflectCLM s u‖ = ‖u‖ :=
  (reflectLI s).norm_map u

@[simp, grind =]
theorem fracSeminormSq_reflectCLM (s : ℝ) (u : RealFracSobolev E s) :
    fracSeminormSq (reflectCLM s u) = fracSeminormSq u := by
  rw [fracSeminormSq_eq_norm_sq, fracSeminormSq_eq_norm_sq]
  change ‖(reflectFun s u).weightedFourier‖ ^ 2 = ‖u.weightedFourier‖ ^ 2
  rw [weightedFourier_reflectFun, LinearIsometry.norm_map]

@[simp, grind =]
theorem inclusion_reflectCLM {r s : ℝ} (hrs : r ≤ s) (u : RealFracSobolev E s) :
    inclusion hrs (reflectCLM s u) = reflectCLM r (inclusion hrs u) := by rfl

end InclusionAndReflection

section ZeroAtInftyEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem exists_zeroAtInfty_ae_eq {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) : ∃ g : C₀(E, ℝ), (u : E → ℝ) =ᵐ[volume] g := by
  obtain ⟨g, hg⟩ := u.mem_sobolev.exists_zeroAtInftyContinuousMap_ae_eq hs
  refine ⟨⟨⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩, by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp g.zero_at_infty'⟩, ?_⟩
  filter_upwards [hg, Complex.ofRealCLM.coeFn_compLp u.toLp] with x hgx hx
  simp [← hgx, hx]

private theorem eq_of_coe_ae_eq_zeroAtInfty {s : ℝ} {u : RealFracSobolev E s} {g g' : C₀(E, ℝ)}
    (hg : (u : E → ℝ) =ᵐ[volume] g) (hg' : (u : E → ℝ) =ᵐ[volume] g') : g = g' :=
  ZeroAtInftyContinuousMap.ext <| congrFun <|
    (g.continuous.ae_eq_iff_eq (volume : Measure E) g'.continuous).mp (hg.symm.trans hg')

private def toZeroAtInftyLinear {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s) :
    RealFracSobolev E s →ₗ[ℝ] C₀(E, ℝ) where
  toFun u := (exists_zeroAtInfty_ae_eq hs u).choose
  map_add' u v := by
    refine eq_of_coe_ae_eq_zeroAtInfty (u := u + v)
      (exists_zeroAtInfty_ae_eq hs (u + v)).choose_spec ?_
    filter_upwards [(exists_zeroAtInfty_ae_eq hs u).choose_spec,
      (exists_zeroAtInfty_ae_eq hs v).choose_spec, Lp.coeFn_add u.toLp v.toLp] with x hu hv hadd
    rw [coe_apply, toLp_add, hadd, Pi.add_apply, ← coe_apply, ← coe_apply, hu, hv]
    rfl
  map_smul' c u := by
    refine eq_of_coe_ae_eq_zeroAtInfty (u := c • u)
      (exists_zeroAtInfty_ae_eq hs (c • u)).choose_spec ?_
    filter_upwards [(exists_zeroAtInfty_ae_eq hs u).choose_spec, Lp.coeFn_smul c u.toLp]
      with x hu hsmul
    rw [coe_apply, toLp_smul, hsmul, Pi.smul_apply, ← coe_apply, hu, RingHom.id_apply]
    rfl

private theorem coe_ae_eq_toZeroAtInftyLinear {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) : (u : E → ℝ) =ᵐ[volume] toZeroAtInftyLinear hs u :=
  (exists_zeroAtInfty_ae_eq hs u).choose_spec

private theorem toZeroAtInftyLinear_closedGraph {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    (u : ℕ → RealFracSobolev E s) (w : RealFracSobolev E s) (g : C₀(E, ℝ))
    (hu : Tendsto u atTop (𝓝 w)) (hg : Tendsto (toZeroAtInftyLinear hs ∘ u) atTop (𝓝 g)) :
    g = toZeroAtInftyLinear hs w := by
  refine eq_of_coe_ae_eq_zeroAtInfty (u := w) ?_ (coe_ae_eq_toZeroAtInftyLinear hs w)
  have hlp : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 w.toLp) := by
    simpa only [Function.comp_def, toLpCLM_apply] using (toLpCLM.continuous.tendsto w).comp hu
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlp).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂(volume : Measure E), ∀ i,
      (u (ns i)).toLp x = toZeroAtInftyLinear hs (u (ns i)) x :=
    ae_all_iff.mpr fun i ↦ coe_ae_eq_toZeroAtInftyLinear hs (u (ns i))
  filter_upwards [hns, hrep] with x hx hxrep
  have heval : Tendsto (fun i ↦ toZeroAtInftyLinear hs (u (ns i)) x) atTop (𝓝 (g x)) :=
    (((continuous_apply x).comp (BoundedContinuousFunction.continuous_coe.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous)).tendsto g).comp
        (hg.comp hmono.tendsto_atTop)
  exact tendsto_nhds_unique (hx.congr hxrep) heval

/-- Continuous linear Sobolev embedding `RealFracSobolev E s →L[ℝ] C₀(E, ℝ)` for
`dim_ℝ E < 2 s`, sending every Sobolev element to its unique continuous representative vanishing
at infinity. -/
def toZeroAtInfty {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s) :
    RealFracSobolev E s →L[ℝ] C₀(E, ℝ) :=
  .ofSeqClosedGraph (g := toZeroAtInftyLinear hs) (toZeroAtInftyLinear_closedGraph hs)

/-- Every element `u : RealFracSobolev E s` (`dim_ℝ E < 2 s`) agrees almost everywhere with its
continuous `C₀(E, ℝ)` representative `toZeroAtInfty hs u`. -/
theorem coe_ae_eq_toZeroAtInfty {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) : (u : E → ℝ) =ᵐ[volume] toZeroAtInfty hs u :=
  coe_ae_eq_toZeroAtInftyLinear hs u

/-- `toZeroAtInfty hs u` is the unique element of `C₀(E, ℝ)` agreeing almost everywhere with
`u`. -/
theorem toZeroAtInfty_eq_iff {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) (g : C₀(E, ℝ)) :
    toZeroAtInfty hs u = g ↔ (u : E → ℝ) =ᵐ[volume] g :=
  ⟨fun h ↦ h ▸ coe_ae_eq_toZeroAtInfty hs u,
    fun h ↦ eq_of_coe_ae_eq_zeroAtInfty (coe_ae_eq_toZeroAtInfty hs u) h⟩

/-- If a continuous function `f : E → ℝ` agrees almost everywhere with `u : RealFracSobolev E s`
(`dim_ℝ E < 2 s`), then `toZeroAtInfty hs u` evaluates to `f` at every point `x : E`. -/
theorem toZeroAtInfty_apply_eq_of_continuous {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    {u : RealFracSobolev E s} {f : E → ℝ} (hf : Continuous f)
    (hae : (u : E → ℝ) =ᵐ[volume] f) (x : E) : toZeroAtInfty hs u x = f x :=
  congrFun (((toZeroAtInfty hs u).continuous.ae_eq_iff_eq (volume : Measure E) hf).mp
    ((coe_ae_eq_toZeroAtInfty hs u).symm.trans hae)) x

@[simp, grind =]
theorem toZeroAtInfty_inclusion {r s : ℝ} (hr : (finrank ℝ E : ℝ) < 2 * r) (hrs : r ≤ s)
    (u : RealFracSobolev E s) :
    toZeroAtInfty hr (inclusion hrs u) = toZeroAtInfty (lt_of_lt_of_le hr (by linarith)) u :=
  (toZeroAtInfty_eq_iff hr (inclusion hrs u) _).mpr (coe_ae_eq_toZeroAtInfty _ u)

/-- The `C₀(E, ℝ)` Sobolev embedding `toZeroAtInfty` is injective. -/
theorem toZeroAtInfty_injective {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s) :
    Function.Injective (toZeroAtInfty (E := E) hs) := fun u v huv ↦
  eq_of_coe_ae_eq <| (coe_ae_eq_toZeroAtInfty hs u).trans <|
    huv ▸ (coe_ae_eq_toZeroAtInfty hs v).symm

@[simp, grind =]
theorem toZeroAtInfty_ofCompactSupport {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (x : E) :
    toZeroAtInfty hs (ofCompactSupport hf hc) x = f x :=
  toZeroAtInfty_apply_eq_of_continuous hs hf.continuous (ofCompactSupport_toLp_ae hf hc) x

@[simp, grind =]
theorem toZeroAtInfty_ofRealSobolevFunction {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    {f : E → ℝ} (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2)
    (hc : Continuous f) (x : E) :
    toZeroAtInfty hs (ofRealSobolevFunction hf) x = f x :=
  toZeroAtInfty_apply_eq_of_continuous hs hc (ofRealSobolevFunction_coe_ae hf) x

@[simp, grind =]
theorem toZeroAtInfty_reflectCLM_apply {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) (x : E) :
    toZeroAtInfty hs (reflectCLM s u) x = toZeroAtInfty hs u (-x) := by
  have hpull := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    |>.ae_eq_comp (coe_ae_eq_toZeroAtInfty hs u)
  exact toZeroAtInfty_apply_eq_of_continuous hs
    ((toZeroAtInfty hs u).continuous.comp continuous_neg)
    ((reflectCLM_coe_ae s u).trans hpull) x

/-- Pointwise evaluation at `x : E` on `RealFracSobolev E s` (`dim_ℝ E < 2 s`) as a continuous
linear functional. -/
def evalCLM {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s) (x : E) : RealFracSobolev E s →L[ℝ] ℝ :=
  (LinearMap.mkContinuous
    { toFun := fun g : C₀(E, ℝ) ↦ g x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun g ↦ by simpa using BoundedContinuousFunction.norm_coe_le_norm g.toBCF x)).comp
      (toZeroAtInfty hs)

/-- Definitional formula for `FractionalSobolev.evalCLM`. -/
theorem evalCLM_def {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s) (x : E) :
    evalCLM hs x =
      (LinearMap.mkContinuous
        { toFun := fun g : C₀(E, ℝ) ↦ g x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 (fun g ↦ by simpa using BoundedContinuousFunction.norm_coe_le_norm g.toBCF x)).comp
          (toZeroAtInfty hs) := by rfl

@[simp, grind =]
theorem evalCLM_apply {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s) (x : E)
    (u : RealFracSobolev E s) : evalCLM hs x u = toZeroAtInfty hs u x := by rfl

/-- Uniform supremum bound: `|toZeroAtInfty hs u x| ≤ ‖toZeroAtInfty hs u‖`. -/
theorem abs_toZeroAtInfty_apply_le_norm {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) (x : E) :
    |toZeroAtInfty hs u x| ≤ ‖toZeroAtInfty hs u‖ := by
  simpa only [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    ZeroAtInftyContinuousMap.toBCF_apply] using
    BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInfty hs u).toBCF x

/-- Quantitative Sobolev `L^∞` bound:
`|toZeroAtInfty hs u x| ≤ ‖toZeroAtInfty hs‖ * ‖u‖`. -/
theorem abs_toZeroAtInfty_apply_le_opNorm_mul_norm {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s)
    (u : RealFracSobolev E s) (x : E) :
    |toZeroAtInfty hs u x| ≤ ‖toZeroAtInfty hs‖ * ‖u‖ :=
  (abs_toZeroAtInfty_apply_le_norm hs u x).trans ((toZeroAtInfty hs).le_opNorm u)

/-- The operator norm of `toZeroAtInfty hs` is strictly positive. -/
theorem norm_toZeroAtInfty_pos {s : ℝ} (hs : (finrank ℝ E : ℝ) < 2 * s) :
    0 < ‖toZeroAtInfty (E := E) hs‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  obtain ⟨u, v, huv⟩ := exists_pair_ne (RealFracSobolev E s)
  exact huv <| toZeroAtInfty_injective hs <| by simp [h0]

private theorem continuous_eval_zeroAtInfty {X : Type*} [PseudoMetricSpace X] :
    Continuous fun q : C₀(X, ℝ) × X ↦ q.1 q.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨g₀, x₀⟩ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hg₀⟩ :=
    Metric.continuousAt_iff.mp (g₀.continuous.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁, fun ⟨g, x⟩ hdist ↦ ?_⟩
  obtain ⟨hdg, hdx⟩ := max_lt_iff.mp (Prod.dist_eq (x := (g, x)) (y := (g₀, x₀)) ▸ hdist)
  have h1 : dist (g x) (g₀ x) ≤ ‖g - g₀‖ := by
    rw [Real.dist_eq]
    have hsub : g x - g₀ x = (g - g₀) x := rfl
    rw [hsub]
    simpa only [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      ZeroAtInftyContinuousMap.toBCF_apply] using
      BoundedContinuousFunction.norm_coe_le_norm (g - g₀).toBCF x
  have h2 : ‖g - g₀‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hdg.trans_le (min_le_left _ _)
  have h3 : dist (g₀ x) (g₀ x₀) < ε / 2 := hg₀ (hdx.trans_le (min_le_right _ _))
  dsimp only
  linarith [dist_triangle (g x) (g₀ x) (g₀ x₀)]

/-- Joint continuity on `I ×ˢ univ` of `(t, x) ↦ toZeroAtInfty hs (U t) x` along any path
`U : T → RealFracSobolev E s` continuous on `I`. -/
theorem continuousOn_uncurry_toZeroAtInfty {T : Type*} [TopologicalSpace T] {s : ℝ}
    (hs : (finrank ℝ E : ℝ) < 2 * s) {I : Set T} {U : T → RealFracSobolev E s}
    (hU : ContinuousOn U I) :
    ContinuousOn (fun p : T × E ↦ toZeroAtInfty hs (U p.1) p.2) (I ×ˢ univ) := by
  have h1 : ContinuousOn (fun p : T × E ↦ toZeroAtInfty hs (U p.1)) (I ×ˢ univ) :=
    ((toZeroAtInfty hs).continuous.comp_continuousOn hU).comp continuousOn_fst fun _ hp ↦ hp.1
  exact continuous_eval_zeroAtInfty.comp_continuousOn (h1.prodMk continuousOn_snd)

end ZeroAtInftyEmbedding

end FractionalSobolev
