module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Real
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Fourier Mollifiers, Closure Lemmas, and Sobolev Algebra Operations for Kato–Majda

This module builds the foundational Fourier-analytic and Bessel-potential operator infrastructure
used in the proof of the Kato–Majda local well-posedness theorem for quasilinear symmetric
hyperbolic systems:

* Standard radial dyadic bump `kmBump E : ContDiffBump (0 : E)` with `rIn = 1`, `rOut = 2`,
  together with the mollifier symbol `kmMollSymbol ε ξ = kmBump E (ε • ξ)`.
* Fourier-side characterization of `BesselPotentialSpace` inclusions (`fourier_inclusion_toLp_ae_eq`
  and `exists_bessel_of_memLp_weight_fourier`), yielding:
  - the mollifier CLMs `kmMollCLM : H^s →L[ℂ] H^s` (contractive, self-adjoint on `L²`, commuting
    with inclusions and directional derivatives, strongly convergent to the identity as `ε → 0`,
    and with quantitative `L²` approximation rate `‖u - J_ε u‖_{L²} ≤ ε^θ ‖u‖_{H^θ}`),
  - the regularizing lift `kmMollLiftCLM : H^{s - 1} →L[ℂ] H^s` for `ε > 0`,
  - the Fourier-side Fatou closure lemma (`exists_bessel_of_tendsto_l2_norm_le`),
  - the `L²`-interval-integral closure lemma (`exists_bessel_of_intervalIntegral_l2`),
  - `H^s` norm interpolation (`norm_inclusion_le_rpow_mul_rpow`),
  - complex conjugation isometry `besselConj : H^s → H^s`,
  - bundled continuous bilinear product `besselMul : H^r →L[ℂ] H^r →L[ℂ] H^r` for `dim E < 2 r`.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution BesselPotentialSpace
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace LineDeriv ContDiff Topology

namespace TauCeti

/-! ### Standard Littlewood–Paley bump and mollifier symbol -/

section BumpSymbol

/-- Canonical smooth radial bump function on `E` equal to `1` on `closedBall 0 1` and vanishing
outside `ball 0 2`. -/
def kmBump (E : Type*) [Zero E] :
    ContDiffBump (0 : E) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- Definitional unfolding of `kmBump`. -/
theorem kmBump_def {E : Type*} [Zero E] : kmBump E = ⟨1, 2, one_pos, one_lt_two⟩ := by rfl

/-- Inner radius of `kmBump E` is `1`. -/
@[simp]
theorem kmBump_rIn {E : Type*} [Zero E] : (kmBump E).rIn = 1 := by rfl

/-- Outer radius of `kmBump E` is `2`. -/
@[simp]
theorem kmBump_rOut {E : Type*} [Zero E] : (kmBump E).rOut = 2 := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mollifier symbol `φ(ε ξ)` viewed as a complex-valued function on frequency space. At `ε = 0`,
it is identically `1`. -/
def kmMollSymbol (ε : ℝ) (ξ : E) : ℂ := ((kmBump E (ε • ξ) : ℝ) : ℂ)

/-- Definitional unfolding of `kmMollSymbol`. -/
theorem kmMollSymbol_def (ε : ℝ) :
    kmMollSymbol (E := E) ε = fun ξ ↦ ((kmBump E (ε • ξ) : ℝ) : ℂ) := by rfl

/-- Evaluation of `kmMollSymbol`. -/
@[simp]
theorem kmMollSymbol_apply (ε : ℝ) (ξ : E) :
    kmMollSymbol ε ξ = ((kmBump E (ε • ξ) : ℝ) : ℂ) := by rfl

/-- At `ε = 0`, the mollifier symbol is identically `1`. -/
theorem kmMollSymbol_zero (ξ : E) : kmMollSymbol (0 : ℝ) ξ = 1 := by
  simp [kmMollSymbol, (kmBump E).one_of_mem_closedBall]

/-- The mollifier symbol is real-valued in `[0, 1]`, hence has norm at most `1`. -/
theorem norm_kmMollSymbol_le_one (ε : ℝ) (ξ : E) : ‖kmMollSymbol ε ξ‖ ≤ 1 := by
  rw [kmMollSymbol_apply, Complex.norm_real, Real.norm_of_nonneg (kmBump E).nonneg]
  exact (kmBump E).le_one

/-- The mollifier symbol has temperate growth for every `ε : ℝ`. -/
theorem hasTemperateGrowth_kmMollSymbol [FiniteDimensional ℝ E] (ε : ℝ) :
    (kmMollSymbol (E := E) ε).HasTemperateGrowth := by
  have hφ : (kmBump E : E → ℝ).HasTemperateGrowth :=
    (kmBump E).hasCompactSupport.hasTemperateGrowth (kmBump E).contDiff
  have hreal : (fun ξ : E ↦ kmBump E (ε • ξ)).HasTemperateGrowth := by
    have hcomp := hφ.comp (ε • ContinuousLinearMap.id ℝ E).hasTemperateGrowth
    simpa [Function.comp_def] using hcomp
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

end BumpSymbol

/-! ### Fourier-side Sobolev characterization -/

section FourierSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `L²` norm comparison with a nonnegative scalar multiple from an a.e. pointwise bound. -/
private lemma lp_norm_le_mul_of_ae_le {f g : Lp ℂ 2 (volume : Measure E)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ ξ ∂(volume : Measure E), ‖(f : E → ℂ) ξ‖ ≤ C * ‖(g : E → ℂ) ξ‖) :
    ‖f‖ ≤ C * ‖g‖ := by
  have h1 : eLpNorm (f : E → ℂ) 2 volume ≤ ENNReal.ofReal C * eLpNorm (g : E → ℂ) 2 volume := by
    calc eLpNorm (f : E → ℂ) 2 volume
        ≤ eLpNorm (fun ξ ↦ C • (g : E → ℂ) ξ) 2 volume :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable f) (h.mono fun ξ hξ ↦ by
            simpa [norm_smul, Real.norm_of_nonneg hC] using hξ)
      _ = ‖C‖ₑ * eLpNorm (g : E → ℂ) 2 volume := eLpNorm_const_smul C (g : E → ℂ) 2 volume
      _ = ENNReal.ofReal C * eLpNorm (g : E → ℂ) 2 volume := by
          rw [Real.eNorm_eq_ofReal hC]
  rw [Lp.norm_def, Lp.norm_def]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h2

/-- Squared `L²` norm of `g : Lp ℂ 2 volume` equals `∫ ξ, ‖g ξ‖ ^ 2`. -/
private lemma lp_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ ξ : E, ‖(g : E → ℂ) ξ‖ ^ 2 := by
  have hre := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g)
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  rw [← hre, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((g : E → ℂ) ξ))
  simpa only [RCLike.re_eq_complex_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.ofReal_re] using h

/-- `L²` membership of `w * g` for bounded measurable `w` and `g ∈ L²`. -/
private lemma memLp_lpMul (w : E → ℂ) (hw : AEStronglyMeasurable w volume) {C : ℝ}
    (hw_le : ∀ ξ : E, ‖w ξ‖ ≤ C) (g : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ξ ↦ w ξ * (g : E → ℂ) ξ) 2 volume :=
  (Lp.memLp g).of_le_mul (hw.mul (Lp.aestronglyMeasurable g))
    (.of_forall fun ξ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw_le ξ) (norm_nonneg _))

/-- Pointwise multiplication on `L²` by a measurable bounded function `w : E → ℂ` as a CLM. -/
private def lpMulCLM (w : E → ℂ) (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : 0 ≤ C)
    (hw_le : ∀ ξ : E, ‖w ξ‖ ≤ C) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun g := (memLp_lpMul w hw hw_le g).toLp
      map_add' g₁ g₂ := Lp.ext <| by
        filter_upwards [(memLp_lpMul w hw hw_le (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add (memLp_lpMul w hw hw_le g₁).toLp (memLp_lpMul w hw hw_le g₂).toLp,
          (memLp_lpMul w hw hw_le g₁).coeFn_toLp, (memLp_lpMul w hw hw_le g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with ξ h1 h2 h3 h4 h5
        change ((memLp_lpMul w hw hw_le (g₁ + g₂)).toLp : E → ℂ) ξ =
          (((memLp_lpMul w hw hw_le g₁).toLp + (memLp_lpMul w hw hw_le g₂).toLp :
            Lp ℂ 2 volume) : E → ℂ) ξ
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' c g := Lp.ext <| by
        filter_upwards [(memLp_lpMul w hw hw_le (c • g)).coeFn_toLp,
          Lp.coeFn_smul c (memLp_lpMul w hw hw_le g).toLp,
          (memLp_lpMul w hw hw_le g).coeFn_toLp, Lp.coeFn_smul c g] with ξ h1 h2 h3 h4
        change ((memLp_lpMul w hw hw_le (c • g)).toLp : E → ℂ) ξ =
          ((c • (memLp_lpMul w hw hw_le g).toLp : Lp ℂ 2 volume) : E → ℂ) ξ
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    C fun g ↦ lp_norm_le_mul_of_ae_le hC ((memLp_lpMul w hw hw_le g).coeFn_toLp.mono fun ξ hξ ↦ by
      change ‖((memLp_lpMul w hw hw_le g).toLp : E → ℂ) ξ‖ ≤ C * ‖(g : E → ℂ) ξ‖
      rw [hξ, norm_mul]
      exact mul_le_mul_of_nonneg_right (hw_le ξ) (norm_nonneg _))

/-- Pointwise a.e. evaluation of `lpMulCLM`. -/
private lemma coeFn_lpMulCLM (w : E → ℂ) (hw : AEStronglyMeasurable w volume) {C : ℝ} (hC : 0 ≤ C)
    (hw_le : ∀ ξ : E, ‖w ξ‖ ≤ C) (g : Lp ℂ 2 (volume : Measure E)) :
    ((lpMulCLM w hw hC hw_le g : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ w ξ * (g : E → ℂ) ξ :=
  (memLp_lpMul w hw hw_le g).coeFn_toLp

/-- On `L²`, `Lp.toTemperedDistribution` is injective. -/
private lemma lp_eq_of_toDistr_eq {g₁ g₂ : Lp ℂ 2 (volume : Measure E)}
    (h : (g₁ : 𝓢'(E, ℂ)) = (g₂ : 𝓢'(E, ℂ))) : g₁ = g₂ :=
  LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) (by
      simpa [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h)

/-- The `L²` representative of `inclusion hr u` (`0 ≤ r`) represents `u.toDistr`. -/
theorem toTemperedDistribution_inclusion_toLp {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(E, ℂ)) :
    (((inclusion hr u).toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.toDistr := by
  rw [← (inclusion hr u).bessel_toDistr_eq_toLp, besselPotential_zero,
    ContinuousLinearMap.id_apply, toDistr_inclusion]

/-- Helper turning a pointwise multiplication on `L²` by a temperate-growth symbol into
`TemperedDistribution.smulLeftCLM`. -/
private lemma toDistr_memLp_smul_eq {w : E → ℂ} (hw : w.HasTemperateGrowth)
    {g : Lp ℂ 2 (volume : Measure E)} (hm : MemLp (fun ξ ↦ w ξ * (g : E → ℂ) ξ) 2 volume) :
    (hm.toLp : 𝓢'(E, ℂ)) = TemperedDistribution.smulLeftCLM ℂ w (g : 𝓢'(E, ℂ)) := by
  ext φ
  rw [Lp.toTemperedDistribution_apply, Lp.smulLeftCLM_toTemperedDistribution_apply hw]
  exact integral_congr_ae (hm.coeFn_toLp.mono fun ξ hξ ↦ by simp only [hξ, smul_eq_mul])

/-- **Fourier-side identity for Sobolev inclusions.** For `r ≤ s` and `u ∈ H^s`, the weighted
Fourier transform of `inclusion h u` equals `(1 + ‖ξ‖²) ^ ((r - s) / 2)` times that of `u` a.e. -/
theorem fourier_inclusion_toLp_ae_eq {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, ℂ)) :
    ((𝓕 (inclusion h u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) *
        ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ :=
  coeFn_fourier_toLp_inclusion h u

/-- For `0 ≤ s` and `u ∈ H^s`, `𝓕 u.toLp = ⟨ξ⟩^s * 𝓕 ((inclusion h0 u).toLp)` almost everywhere. -/
theorem fourier_toLp_ae_eq_weight_mul_fourier_inclusion {s : ℝ} (h0 : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((𝓕 (inclusion h0 u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  filter_upwards [fourier_inclusion_toLp_ae_eq h0 u] with ξ hξ
  rw [hξ, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
  have hexp : s / 2 + (0 - s) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- **Constructing an `H^r` element from an `L²` function with weighted Fourier transform in `L²`.**
If `r ≥ 0`, `v ∈ L²`, and `⟨ξ⟩^r 𝓕 v ∈ L²`, there exists `u ∈ H^r` with `(inclusion hr u).toLp = v`
and `‖u‖ = ‖(⟨·⟩^r 𝓕 v).toLp‖`. -/
theorem exists_bessel_of_memLp_weight_fourier {r : ℝ} (hr : 0 ≤ r)
    (v : Lp ℂ 2 (volume : Measure E))
    (hm : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
      ((𝓕 v : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) 2 volume) :
    ∃ u : H^{r}(E, ℂ), (inclusion hr u).toLp = v ∧ ‖u‖ = ‖hm.toLp‖ := by
  have hw : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hsmul : TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) (𝓕 (v : 𝓢'(E, ℂ))) =
      (hm.toLp : 𝓢'(E, ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq, ← toDistr_memLp_smul_eq hw hm]
  have hmemSob : MemSobolev r 2 (v : 𝓢'(E, ℂ)) :=
    memSobolev_iff_exists_smulLeftCLM_fourier.mpr ⟨hm.toLp, hsmul⟩
  refine ⟨hmemSob.toBesselPotentialSpace, ?_, ?_⟩
  · refine lp_eq_of_toDistr_eq ?_
    rw [toTemperedDistribution_inclusion_toLp hr, MemSobolev.toBesselPotentialSpace_toDistr]
  · refine norm_eq_of_smulLeftCLM_fourier_eq ?_
    rwa [MemSobolev.toBesselPotentialSpace_toDistr]

/-- Generic Fourier multiplier builder on `H^s(E, ℂ) →L[ℂ] H^r(E, ℂ)` from a bounded smooth symbol
`m` satisfying `‖m ξ‖ * ⟨ξ⟩^(r - s) ≤ C`. -/
def fourierMultBesselCLM (s r : ℝ) (m : E → ℂ) (hm : m.HasTemperateGrowth) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ξ : E, ‖m ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) ≤ C) :
    H^{s}(E, ℂ) →L[ℂ] H^{r}(E, ℂ) :=
  let w : E → ℂ := fun ξ ↦ m ξ * (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)
  have hw_cont : Continuous w := hm.1.continuous.mul
    (Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'))
  have hw_le (ξ : E) : ‖w ξ‖ ≤ C := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hbound ξ
  (toLpₗᵢ E ℂ r 2).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    lpMulCLM w hw_cont.aestronglyMeasurable hC hw_le ∘L
    (Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (toLpₗᵢ E ℂ s 2).toContinuousLinearEquiv.toContinuousLinearMap

/-- Fourier-side action of `fourierMultBesselCLM`. -/
theorem fourier_toLp_fourierMultBesselCLM_ae_eq (s r : ℝ) (m : E → ℂ) (hm : m.HasTemperateGrowth)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ ξ : E, ‖m ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) ≤ C)
    (u : H^{s}(E, ℂ)) :
    ((𝓕 (fourierMultBesselCLM s r m hm hC hbound u).toLp :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) *
        ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  let w : E → ℂ := fun ξ ↦ m ξ * (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)
  have hw_cont : Continuous w := hm.1.continuous.mul
    (Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'))
  have hw_le (ξ : E) : ‖w ξ‖ ≤ C := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hbound ξ
  have h1 : 𝓕 (fourierMultBesselCLM s r m hm hC hbound u).toLp =
      lpMulCLM w hw_cont.aestronglyMeasurable hC hw_le (𝓕 u.toLp) := by
    have h2 : (fourierMultBesselCLM s r m hm hC hbound u).toLp =
        𝓕⁻ (lpMulCLM w hw_cont.aestronglyMeasurable hC hw_le (𝓕 u.toLp)) := by
      simp [fourierMultBesselCLM]
      rfl
    rw [h2, FourierTransform.fourier_fourierInv_eq]
  rw [h1]
  exact coeFn_lpMulCLM w hw_cont.aestronglyMeasurable hC hw_le (𝓕 u.toLp)

/-- Operator norm bound for `fourierMultBesselCLM`. -/
theorem norm_fourierMultBesselCLM_le (s r : ℝ) (m : E → ℂ) (hm : m.HasTemperateGrowth)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ ξ : E, ‖m ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) ≤ C) :
    ‖fourierMultBesselCLM s r m hm hC hbound‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  rw [← norm_fourier_toLp_eq, ← norm_fourier_toLp_eq u]
  refine lp_norm_le_mul_of_ae_le hC
    ((fourier_toLp_fourierMultBesselCLM_ae_eq s r m hm hC hbound u).mono fun ξ hξ ↦ ?_)
  rw [hξ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hbound ξ) (norm_nonneg _)

/-- Equality in `H^s(E, ℂ)` from a.e. equality of weighted Fourier transforms. -/
private lemma eq_of_fourier_toLp_ae_eq {s : ℝ} {u v : H^{s}(E, ℂ)}
    (h : ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      ((𝓕 v.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ)) : u = v := by
  refine (toLpₗᵢ E ℂ s 2).injective <| (Lp.fourierTransformₗᵢ E ℂ).injective ?_
  rw [toLpₗᵢ_apply, toLpₗᵢ_apply]
  exact Lp.ext h

/-- Action of `fourierMultBesselCLM` on Schwartz functions: it agrees with
`SchwartzMap.fourierMultiplierCLM ℂ m`. -/
theorem fourierMultBesselCLM_toBesselPotentialSpaceCLM (s r : ℝ) (m : E → ℂ)
    (hm : m.HasTemperateGrowth) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ξ : E, ‖m ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) ≤ C) (u : 𝓢(E, ℂ)) :
    fourierMultBesselCLM s r m hm hC hbound (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (SchwartzMap.fourierMultiplierCLM ℂ m u) := by
  refine eq_of_fourier_toLp_ae_eq ?_
  have hlhs := fourier_toLp_fourierMultBesselCLM_ae_eq s r m hm hC hbound
    (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
  have hts : ((𝓕 (SchwartzMap.toBesselPotentialSpaceCLM s 2 u).toLp : Lp ℂ 2 volume) : E → ℂ)
      =ᵐ[volume] fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (𝓕 u : 𝓢(E, ℂ)) ξ := by
    rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 (SchwartzMap.fourierMultiplierCLM ℂ
      (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u)).coeFn_toLp two_ne_zero volume]
      with ξ hξ
    rw [hξ, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]
  have htr : ((𝓕 (SchwartzMap.toBesselPotentialSpaceCLM r 2
        (SchwartzMap.fourierMultiplierCLM ℂ m u)).toLp : Lp ℂ 2 volume) : E → ℂ)
      =ᵐ[volume] fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * (m ξ * (𝓕 u : 𝓢(E, ℂ)) ξ) := by
    rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 (SchwartzMap.fourierMultiplierCLM ℂ
      (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (SchwartzMap.fourierMultiplierCLM ℂ m u))).coeFn_toLp two_ne_zero volume] with ξ hξ
    rw [hξ, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hm,
      smul_eq_mul, smul_eq_mul]
  filter_upwards [hlhs, hts, htr] with ξ h1 h2 h3
  rw [h1, h2, h3]
  have hpow : (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) *
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) = (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
    congr 2; ring
  calc m ξ * (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) *
        ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (𝓕 u : 𝓢(E, ℂ)) ξ)
      = m ξ * ((((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) *
          (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * (𝓕 u : 𝓢(E, ℂ)) ξ := by ring
    _ = (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * (m ξ * (𝓕 u : 𝓢(E, ℂ)) ξ) := by
        rw [hpow]; ring

/-! ### Frequency mollifiers `J_ε` on `H^s` and `H^{s-1} → H^s` -/

/-- The Friedrichs frequency mollifier `J_ε : H^s(E, ℂ) →L[ℂ] H^s(E, ℂ)` with symbol
`kmMollSymbol ε ξ = kmBump E (ε • ξ)`. At `ε = 0`, `kmMollCLM s 0 = id`. -/
def kmMollCLM (s ε : ℝ) : H^{s}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) :=
  fourierMultBesselCLM s s (kmMollSymbol ε) (hasTemperateGrowth_kmMollSymbol ε) zero_le_one
    (fun ξ ↦ by
      rw [sub_self, zero_div, Real.rpow_zero, mul_one]
      exact norm_kmMollSymbol_le_one ε ξ)

/-- `kmMollCLM s ε` has operator norm at most `1`. -/
theorem norm_kmMollCLM_le (s ε : ℝ) : ‖kmMollCLM (E := E) s ε‖ ≤ 1 :=
  norm_fourierMultBesselCLM_le _ _ _ _ _ _

/-- `‖kmMollCLM s ε u‖ ≤ ‖u‖`. -/
theorem norm_kmMollCLM_apply_le (s ε : ℝ) (u : H^{s}(E, ℂ)) : ‖kmMollCLM s ε u‖ ≤ ‖u‖ := by
  simpa using (kmMollCLM s ε).le_of_opNorm_le (norm_kmMollCLM_le s ε) u

/-- Fourier-side action of `kmMollCLM s ε`. -/
theorem fourier_toLp_kmMollCLM_ae_eq (s ε : ℝ) (u : H^{s}(E, ℂ)) :
    ((𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ kmMollSymbol ε ξ * ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  filter_upwards [fourier_toLp_fourierMultBesselCLM_ae_eq s s (kmMollSymbol ε)
    (hasTemperateGrowth_kmMollSymbol ε) zero_le_one _ u] with ξ hξ
  simpa [kmMollCLM, sub_self] using hξ

/-- At `ε = 0`, `kmMollCLM s 0` is the identity operator. -/
@[simp]
theorem kmMollCLM_zero (s : ℝ) : kmMollCLM (E := E) s 0 = ContinuousLinearMap.id ℂ _ := by
  ext1 u
  refine eq_of_fourier_toLp_ae_eq ?_
  filter_upwards [fourier_toLp_kmMollCLM_ae_eq s 0 u] with ξ hξ
  rw [hξ, kmMollSymbol_zero, one_mul]
  rfl

/-- Action of `kmMollCLM s ε` on Schwartz functions. -/
@[simp]
theorem kmMollCLM_toBesselPotentialSpaceCLM (s ε : ℝ) (u : 𝓢(E, ℂ)) :
    kmMollCLM s ε (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.fourierMultiplierCLM ℂ (kmMollSymbol ε) u) :=
  fourierMultBesselCLM_toBesselPotentialSpaceCLM _ _ _ _ _ _ u

/-- `kmMollCLM` commutes with Sobolev inclusions. -/
theorem inclusion_kmMollCLM {r s : ℝ} (h : r ≤ s) (ε : ℝ) (u : H^{s}(E, ℂ)) :
    inclusion h (kmMollCLM s ε u) = kmMollCLM r ε (inclusion h u) := by
  refine eq_of_fourier_toLp_ae_eq ?_
  filter_upwards [fourier_inclusion_toLp_ae_eq h (kmMollCLM s ε u),
    fourier_toLp_kmMollCLM_ae_eq s ε u, fourier_toLp_kmMollCLM_ae_eq r ε (inclusion h u),
    fourier_inclusion_toLp_ae_eq h u] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- `kmMollCLM` commutes with `besselLineDerivCLM`. -/
theorem besselLineDerivCLM_kmMollCLM (s : ℝ) (v : E) (ε : ℝ) (u : H^{s}(E, ℂ)) :
    besselLineDerivCLM s v (kmMollCLM s ε u) = kmMollCLM (s - 1) ε (besselLineDerivCLM s v u) := by
  have hclm : besselLineDerivCLM (E := E) (F := ℂ) s v ∘L kmMollCLM s ε =
      kmMollCLM (s - 1) ε ∘L besselLineDerivCLM s v := by
    refine BesselPotentialSpace.continuousLinearMap_ext (E := E) (F := ℂ)
      ENNReal.ofNat_ne_top fun φ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, kmMollCLM_toBesselPotentialSpaceCLM,
      besselLineDerivCLM_toBesselPotentialSpaceCLM]
    congr 1
    apply (FourierTransform.fourierEquiv ℂ 𝓢(E, ℂ)).injective
    ext ξ
    have hv : (fun x : E ↦ inner ℝ x v).HasTemperateGrowth := by fun_prop
    simp [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourierMultiplierCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_kmMollSymbol ε),
      SchwartzMap.smulLeftCLM_apply_apply hv, smul_eq_mul]
    ring
  exact DFunLike.congr_fun hclm u

/-- `kmMollCLM` on `H^s` is self-adjoint in the `L²` inner product after `toLp`. -/
theorem inner_toLp_kmMollCLM (s ε : ℝ) (u v : H^{s}(E, ℂ)) :
    inner ℂ (kmMollCLM s ε u).toLp v.toLp = inner ℂ u.toLp (kmMollCLM s ε v).toLp := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq u.toLp, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toLp_kmMollCLM_ae_eq s ε u,
    fourier_toLp_kmMollCLM_ae_eq s ε v] with ξ hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply, kmMollSymbol_apply, map_mul,
    Complex.conj_ofReal]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Auxiliary bound for `kmMollLiftCLM`. -/
private lemma kmMollLift_symbol_bound (s ε : ℝ) (hε : 0 < ε) (ξ : E) :
    ‖kmMollSymbol ε ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - (s - 1)) / 2) ≤ Real.sqrt (1 + (2 / ε) ^ 2) := by
  by_cases hξ : ‖ξ‖ ≤ 2 / ε
  · have hr : (s - (s - 1)) / 2 = 1 / 2 := by ring
    rw [hr, ← Real.sqrt_eq_rpow]
    calc ‖kmMollSymbol ε ξ‖ * Real.sqrt (1 + ‖ξ‖ ^ 2)
        ≤ 1 * Real.sqrt (1 + ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (norm_kmMollSymbol_le_one ε ξ) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 + ‖ξ‖ ^ 2) := one_mul _
      _ ≤ Real.sqrt (1 + (2 / ε) ^ 2) := Real.sqrt_le_sqrt (by gcongr)
  · push Not at hξ
    have hzero : kmBump E (ε • ξ) = 0 := (kmBump E).zero_of_le_dist <| by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le, kmBump_rOut]
      exact ((div_lt_iff₀' hε).mp hξ).le
    simp [kmMollSymbol, hzero, Real.sqrt_nonneg]

/-- For `ε > 0`, `kmMollCLM` lifts regularity by `1`: `J_ε : H^{s - 1} →L[ℂ] H^s`, since
`φ(ε ξ) = 0` for `‖ξ‖ ≥ 2 / ε`. -/
def kmMollLiftCLM (s ε : ℝ) (hε : 0 < ε) : H^{s - 1}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) :=
  fourierMultBesselCLM (s - 1) s (kmMollSymbol ε) (hasTemperateGrowth_kmMollSymbol ε)
    (Real.sqrt_nonneg (1 + (2 / ε) ^ 2)) (kmMollLift_symbol_bound s ε hε)

/-- Compatibility of `kmMollLiftCLM` with `kmMollCLM` on `H^s`:
`kmMollLiftCLM s ε hε (inclusion _ u) = kmMollCLM s ε u`. -/
theorem kmMollLiftCLM_inclusion (s ε : ℝ) (hε : 0 < ε) (u : H^{s}(E, ℂ)) :
    kmMollLiftCLM s ε hε (inclusion (sub_le_self s zero_le_one) u) = kmMollCLM s ε u := by
  refine eq_of_fourier_toLp_ae_eq ?_
  filter_upwards [fourier_toLp_fourierMultBesselCLM_ae_eq (s - 1) s (kmMollSymbol ε)
    (hasTemperateGrowth_kmMollSymbol ε) (Real.sqrt_nonneg _) (kmMollLift_symbol_bound s ε hε)
    (inclusion (sub_le_self s zero_le_one) u),
    fourier_inclusion_toLp_ae_eq (sub_le_self s zero_le_one) u,
    fourier_toLp_kmMollCLM_ae_eq s ε u] with ξ h1 h2 h3
  rw [show ((𝓕 (kmMollLiftCLM s ε hε (inclusion (sub_le_self s zero_le_one) u)).toLp :
      Lp ℂ 2 volume) : E → ℂ) ξ = _ from h1, h2, h3]
  have hpow : (((1 + ‖ξ‖ ^ 2) ^ ((s - (s - 1)) / 2) : ℝ) : ℂ) *
      (((1 + ‖ξ‖ ^ 2) ^ ((s - 1 - s) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
    have hexp : (s - (s - 1)) / 2 + (s - 1 - s) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, Complex.ofReal_one]
  calc kmMollSymbol ε ξ * (((1 + ‖ξ‖ ^ 2) ^ ((s - (s - 1)) / 2) : ℝ) : ℂ) *
        ((((1 + ‖ξ‖ ^ 2) ^ ((s - 1 - s) / 2) : ℝ) : ℂ) *
          ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ)
      = kmMollSymbol ε ξ * ((((1 + ‖ξ‖ ^ 2) ^ ((s - (s - 1)) / 2) : ℝ) : ℂ) *
          (((1 + ‖ξ‖ ^ 2) ^ ((s - 1 - s) / 2) : ℝ) : ℂ)) *
          ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ := by ring
    _ = kmMollSymbol ε ξ * ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ := by rw [hpow, mul_one]

/-- Compatibility of `inclusion` after `kmMollLiftCLM`:
`inclusion _ (kmMollLiftCLM s ε hε u) = kmMollCLM (s - 1) ε u`. -/
theorem inclusion_kmMollLiftCLM (s ε : ℝ) (hε : 0 < ε) (u : H^{s - 1}(E, ℂ)) :
    inclusion (sub_le_self s zero_le_one) (kmMollLiftCLM s ε hε u) = kmMollCLM (s - 1) ε u := by
  have hclm : inclusion (sub_le_self s zero_le_one) ∘L kmMollLiftCLM (E := E) s ε hε =
      kmMollCLM (s - 1) ε := by
    refine BesselPotentialSpace.continuousLinearMap_ext (E := E) (F := ℂ)
      ENNReal.ofNat_ne_top fun φ ↦ ?_
    simp [kmMollLiftCLM, fourierMultBesselCLM_toBesselPotentialSpaceCLM,
      kmMollCLM_toBesselPotentialSpaceCLM]
  exact DFunLike.congr_fun hclm u

/-- Action of `kmMollLiftCLM` on Schwartz functions. -/
@[simp]
theorem kmMollLiftCLM_toBesselPotentialSpaceCLM (s ε : ℝ) (hε : 0 < ε) (u : 𝓢(E, ℂ)) :
    kmMollLiftCLM s ε hε (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.fourierMultiplierCLM ℂ (kmMollSymbol ε) u) :=
  fourierMultBesselCLM_toBesselPotentialSpaceCLM _ _ _ _ _ _ u

/-- **Strong convergence of the frequency mollifiers**: `kmMollCLM s ε u → u` in `H^s` as
`ε → 0`. -/
theorem tendsto_kmMollCLM (s : ℝ) (u : H^{s}(E, ℂ)) :
    Tendsto (fun ε : ℝ ↦ kmMollCLM s ε u) (𝓝 0) (𝓝 u) := by
  let Fu : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hsq : Tendsto (fun ε : ℝ ↦ ∫ ξ : E, ‖(kmMollSymbol ε ξ - 1) * (Fu : E → ℂ) ξ‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
    suffices Tendsto (fun ε : ℝ ↦ ∫ ξ : E, ‖(kmMollSymbol ε ξ - 1) * (Fu : E → ℂ) ξ‖ ^ 2)
        (𝓝 0) (𝓝 (∫ _ξ : E, (0 : ℝ))) by
      simpa using this
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ : E ↦ 4 * ‖(Fu : E → ℂ) ξ‖ ^ 2) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      exact (((hasTemperateGrowth_kmMollSymbol ε).1.continuous.sub
        continuous_const).aestronglyMeasurable.mul (Lp.aestronglyMeasurable Fu)).norm.pow 2
    · refine Eventually.of_forall fun ε ↦ .of_forall fun ξ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hle : ‖kmMollSymbol ε ξ - 1‖ ≤ 2 := by
        calc ‖kmMollSymbol ε ξ - 1‖ ≤ ‖kmMollSymbol ε ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_kmMollSymbol_le_one ε ξ) (by simp)
          _ = 2 := by norm_num
      have hsq2 : ‖kmMollSymbol ε ξ - 1‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (kmMollSymbol ε ξ - 1)]
      exact mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _)
    · exact ((Lp.memLp Fu).norm.integrable_sq).const_mul 4
    · refine .of_forall fun ξ ↦ ?_
      have hcont : Continuous (fun ε : ℝ ↦ kmMollSymbol ε ξ) :=
        Complex.continuous_ofReal.comp ((kmBump E).continuous.comp
          (continuous_id.smul continuous_const))
      have ht : Tendsto (fun ε : ℝ ↦ ‖(kmMollSymbol ε ξ - 1) * (Fu : E → ℂ) ξ‖ ^ 2)
          (𝓝 0) (𝓝 (‖(kmMollSymbol 0 ξ - 1) * (Fu : E → ℂ) ξ‖ ^ 2)) :=
        (((hcont.sub continuous_const).mul continuous_const).norm.pow 2).tendsto 0
      rw [kmMollSymbol_zero, sub_self, zero_mul, norm_zero, zero_pow two_ne_zero] at ht
      exact ht
  filter_upwards [Metric.tendsto_nhds.mp hsq (δ ^ 2) (sq_pos_of_pos hδ)] with ε hε
  rw [dist_eq_norm]
  have hnorm_sq : ‖kmMollCLM s ε u - u‖ ^ 2 =
      ∫ ξ : E, ‖(kmMollSymbol ε ξ - 1) * (Fu : E → ℂ) ξ‖ ^ 2 := by
    rw [← norm_fourier_toLp_eq, toLp_sub,
      show 𝓕 ((kmMollCLM s ε u).toLp - u.toLp) = 𝓕 (kmMollCLM s ε u).toLp - Fu from
        (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _,
      lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (𝓕 (kmMollCLM s ε u).toLp) Fu,
      fourier_toLp_kmMollCLM_ae_eq s ε u] with ξ hsub hm
    rw [hsub, Pi.sub_apply, hm, sub_mul, one_mul]
  have hlt : ‖kmMollCLM s ε u - u‖ ^ 2 < δ ^ 2 := by
    rw [hnorm_sq]
    have hnonneg : 0 ≤ ∫ ξ : E, ‖(kmMollSymbol ε ξ - 1) * (Fu : E → ℂ) ξ‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hε
    exact hε
  nlinarith [norm_nonneg (kmMollCLM s ε u - u)]

/-- **Quantitative `L²` approximation rate for `J_ε`**: for `0 ≤ θ ≤ 1`, `ε ≥ 0`, and `u ∈ H^θ`,
`‖inclusion hθ u - J_ε (inclusion hθ u)‖_{H^0} ≤ ε ^ θ * ‖u‖_{H^θ}`. -/
theorem norm_sub_kmMollCLM_zero_le {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hε : 0 ≤ ε)
    (u : H^{θ}(E, ℂ)) :
    ‖inclusion hθ0 u - kmMollCLM 0 ε (inclusion hθ0 u)‖ ≤ ε ^ θ * ‖u‖ := by
  have _ := hθ1
  rw [← norm_fourier_toLp_eq, ← norm_fourier_toLp_eq u, toLp_sub,
    show 𝓕 ((inclusion hθ0 u).toLp - (kmMollCLM 0 ε (inclusion hθ0 u)).toLp) =
      𝓕 (inclusion hθ0 u).toLp - 𝓕 (kmMollCLM 0 ε (inclusion hθ0 u)).toLp from
      (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
  refine lp_norm_le_mul_of_ae_le (Real.rpow_nonneg hε θ) ?_
  filter_upwards [Lp.coeFn_sub (𝓕 (inclusion hθ0 u).toLp)
      (𝓕 (kmMollCLM 0 ε (inclusion hθ0 u)).toLp),
    fourier_toLp_kmMollCLM_ae_eq 0 ε (inclusion hθ0 u),
    fourier_inclusion_toLp_ae_eq hθ0 u] with ξ hsub hm hinc
  rw [hsub, Pi.sub_apply, hm, hinc]
  have hrew : (((1 + ‖ξ‖ ^ 2) ^ ((0 - θ) / 2) : ℝ) : ℂ) * ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ -
      kmMollSymbol ε ξ * ((((1 + ‖ξ‖ ^ 2) ^ ((0 - θ) / 2) : ℝ) : ℂ) *
        ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ) =
      ((1 - kmMollSymbol ε ξ) * (((1 + ‖ξ‖ ^ 2) ^ ((0 - θ) / 2) : ℝ) : ℂ)) *
        ((𝓕 u.toLp : Lp ℂ 2 volume) : E → ℂ) ξ := by ring
  rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hball : ‖ε • ξ‖ ≤ 1
  · have h1 : kmBump E (ε • ξ) = 1 :=
      (kmBump E).one_of_mem_closedBall
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hball)
    simp [kmMollSymbol, h1, Real.rpow_nonneg hε]
  · push Not at hball
    have hεξ : 1 < ε * ‖ξ‖ := by
      simpa [norm_smul, Real.norm_of_nonneg hε] using hball
    have hdiff : ‖(1 : ℂ) - kmMollSymbol ε ξ‖ ≤ 1 := by
      rw [kmMollSymbol_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (kmBump E).le_one)]
      linarith [(kmBump E).nonneg (x := ε • ξ)]
    have hbr : (1 + ‖ξ‖ ^ 2) ^ ((0 - θ) / 2) ≤ ε ^ θ := by
      have hεpos : 0 < ε := by
        by_contra h0
        have : ε = 0 := le_antisymm (not_lt.mp h0) hε
        simp [this] at hεξ
        linarith
      have hinv : ε⁻¹ ≤ ‖ξ‖ := (inv_le_iff_one_le_mul₀' hεpos).mpr hεξ.le
      have hsq : ε⁻¹ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [inv_nonneg.mpr hε]
      have hpow : (ε⁻¹ ^ 2) ^ (θ / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (θ / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) hsq (div_nonneg hθ0 zero_le_two)
      have hsimp : (ε⁻¹ ^ 2) ^ (θ / 2) = (ε ^ θ)⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_mul (inv_nonneg.mpr hε)]
        have : (2 : ℝ) * (θ / 2) = θ := by ring
        rw [this, Real.inv_rpow hε]
      rw [hsimp] at hpow
      have hneg : (0 - θ) / 2 = -(θ / 2) := by ring
      rw [hneg, Real.rpow_neg (by positivity)]
      exact (inv_le_comm₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos hεpos _)).mpr hpow
    calc ‖1 - kmMollSymbol ε ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((0 - θ) / 2)
        ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ ((0 - θ) / 2) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = (1 + ‖ξ‖ ^ 2) ^ ((0 - θ) / 2) := one_mul _
      _ ≤ ε ^ θ := hbr

/-! ### Closure lemmas (`L²` limit, `L²` Bochner integral) and `H^s` interpolation -/

/-- Helper extracting an `H^r` element of norm `≤ M` from a `lintegral` bound on
`‖⟨ξ⟩^r 𝓕 v(ξ)‖ₑ ^ 2`. -/
private lemma exists_bessel_of_lintegral_weight_fourier_le {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (v : Lp ℂ 2 (volume : Measure E))
    (hle : ∫⁻ ξ : E, (‖(((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
        ((𝓕 v : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ‖ₑ) ^ 2 ≤ ENNReal.ofReal (M ^ 2)) :
    ∃ u : H^{r}(E, ℂ), (inclusion hr u).toLp = v ∧ ‖u‖ ≤ M := by
  let Fv : Lp ℂ 2 (volume : Measure E) := 𝓕 v
  have hw_cont : Continuous (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
  have hmeas : AEStronglyMeasurable (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * (Fv : E → ℂ) ξ)
      volume :=
    hw_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Fv)
  have hmem : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * (Fv : E → ℂ) ξ) 2 volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  obtain ⟨u, hu_lp, hu_norm⟩ := exists_bessel_of_memLp_weight_fourier hr v hmem
  refine ⟨u, hu_lp, ?_⟩
  rw [hu_norm]
  have hsq_le : ‖hmem.toLp‖ ^ 2 ≤ M ^ 2 := by
    have h1 : ENNReal.ofReal (‖hmem.toLp‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
      refine le_trans ?_ hle
      rw [lp_norm_sq_eq_integral,
        ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp hmem.toLp).norm.integrable_sq) (.of_forall fun _ ↦ sq_nonneg _)]
      refine le_of_eq (lintegral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ ?_))
      dsimp only
      rw [hξ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp h1
  nlinarith [norm_nonneg hmem.toLp]

/-- **Fourier-side Fatou closure lemma.** If `r ≥ 0`, `u : ℕ → H^r` satisfies `‖u n‖ ≤ M` for all
`n`, and `(inclusion hr (u n)).toLp → v` in `L²`, then `v` comes from a unique `u₀ ∈ H^r` with
`‖u₀‖ ≤ M`. -/
theorem exists_bessel_of_tendsto_l2_norm_le {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (u : ℕ → H^{r}(E, ℂ)) (hbound : ∀ n, ‖u n‖ ≤ M) (v : Lp ℂ 2 (volume : Measure E))
    (htend : Tendsto (fun n ↦ (inclusion hr (u n)).toLp) atTop (𝓝 v)) :
    ∃ u₀ : H^{r}(E, ℂ), (inclusion hr u₀).toLp = v ∧ ‖u₀‖ ≤ M := by
  let Fv : Lp ℂ 2 (volume : Measure E) := 𝓕 v
  let Fu : ℕ → Lp ℂ 2 (volume : Measure E) := fun n ↦ 𝓕 (inclusion hr (u n)).toLp
  have hFtend : Tendsto Fu atTop (𝓝 Fv) :=
    ((Lp.fourierTransformₗᵢ E ℂ).continuous.tendsto v).comp htend
  have heLp_tend :
      Tendsto (fun n ↦ eLpNorm ((Fu n : E → ℂ) - (Fv : E → ℂ)) 2 volume) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ENNReal.ofReal ‖Fu n - Fv‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hFtend)
    rw [ENNReal.ofReal_zero] at hnorm
    refine hnorm.congr fun n ↦ ?_
    rw [ofReal_norm, MeasureTheory.Lp.eNorm_def]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (Fu n) Fv)
  obtain ⟨φ, -, hφ_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      heLp_tend).exists_seq_tendsto_ae
  let w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)
  have hw_cont : Continuous w :=
    Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
  refine exists_bessel_of_lintegral_weight_fourier_le hr hM v ?_
  have hae_lim : ∀ᵐ ξ ∂(volume : Measure E),
      (‖w ξ * (Fv : E → ℂ) ξ‖ₑ) ^ 2 =
        liminf (fun n ↦ (‖w ξ * (Fu (φ n) : E → ℂ) ξ‖ₑ) ^ 2) atTop := by
    filter_upwards [hφ_ae] with ξ hξ
    have hcont : Continuous (fun z : ℂ ↦ (‖w ξ * z‖ₑ) ^ 2) := by
      have h : (fun z : ℂ ↦ (‖w ξ * z‖ₑ) ^ 2) = fun z : ℂ ↦ ENNReal.ofReal (‖w ξ * z‖ ^ 2) := by
        ext z
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [h]
      exact ENNReal.continuous_ofReal.comp (((continuous_const.mul continuous_id).norm).pow 2)
    have ht : Tendsto (fun n ↦ (‖w ξ * (Fu (φ n) : E → ℂ) ξ‖ₑ) ^ 2)
        atTop (𝓝 ((‖w ξ * (Fv : E → ℂ) ξ‖ₑ) ^ 2)) :=
      (hcont.tendsto _).comp hξ
    exact ht.liminf_eq.symm
  rw [lintegral_congr_ae hae_lim]
  refine (lintegral_liminf_le' fun n ↦
    ((hw_cont.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (Fu (φ n)))).eNorm.pow_const 2)).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
  have heq : ∫⁻ ξ : E, (‖w ξ * (Fu (φ n) : E → ℂ) ξ‖ₑ) ^ 2 =
      ENNReal.ofReal (‖u (φ n)‖ ^ 2) := by
    have hae_u := fourier_toLp_ae_eq_weight_mul_fourier_inclusion hr (u (φ n))
    calc ∫⁻ ξ : E, (‖w ξ * (Fu (φ n) : E → ℂ) ξ‖ₑ) ^ 2
        = ∫⁻ ξ : E, (‖((𝓕 (u (φ n)).toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ) ^ 2 :=
          lintegral_congr_ae (hae_u.mono fun ξ hξ ↦ by dsimp only [w, Fu] at hξ ⊢; rw [← hξ])
      _ = ∫⁻ ξ : E, ENNReal.ofReal (‖((𝓕 (u (φ n)).toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2) :=
          lintegral_congr_ae (.of_forall fun ξ ↦ by
            dsimp only
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])
      _ = ENNReal.ofReal (∫ ξ : E, ‖((𝓕 (u (φ n)).toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((Lp.memLp (𝓕 (u (φ n)).toLp)).norm.integrable_sq)
            (.of_forall fun _ ↦ sq_nonneg _)).symm
      _ = ENNReal.ofReal (‖u (φ n)‖ ^ 2) := by
          rw [← lp_norm_sq_eq_integral, norm_fourier_toLp_eq]
  change ∫⁻ ξ : E, (‖w ξ * (Fu (φ n) : E → ℂ) ξ‖ₑ) ^ 2 ≤ ENNReal.ofReal (M ^ 2)
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbound (φ n)) 2)

/-- **`L²`-interval-integral `H^r` closure lemma.** If `r ≥ 0`, `a ≤ b`, `F : ℝ → H^r` has
`IntervalIntegrable` `L²` inclusion on `[a, b]` and uniform `H^r` bound `‖F t‖ ≤ M` for
`t ∈ Icc a b`, then the `L²` Bochner integral `∫ t in a..b, (inclusion hr (F t)).toLp` comes from
a unique `u ∈ H^r` with `‖u‖ ≤ M * (b - a)`. -/
theorem exists_bessel_of_intervalIntegral_l2 {r M a b : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (hab : a ≤ b)
    (F : ℝ → H^{r}(E, ℂ))
    (hint : IntervalIntegrable (fun t ↦ (inclusion hr (F t)).toLp) volume a b)
    (hbound : ∀ t ∈ Set.Icc a b, ‖F t‖ ≤ M) :
    ∃ u : H^{r}(E, ℂ),
      (inclusion hr u).toLp = ∫ t in a..b, (inclusion hr (F t)).toLp ∧ ‖u‖ ≤ M * (b - a) := by
  let v : Lp ℂ 2 (volume : Measure E) := ∫ t in a..b, (inclusion hr (F t)).toLp
  let Fv : Lp ℂ 2 (volume : Measure E) := 𝓕 v
  let w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)
  have hw_cont : Continuous w :=
    Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
  have hball_bound : ∀ N : ℕ,
      ∫⁻ ξ : E, Set.indicator (Metric.closedBall (0 : E) (N : ℝ))
        (fun ξ ↦ (‖w ξ * (Fv : E → ℂ) ξ‖ₑ) ^ 2) ξ ≤
      ENNReal.ofReal ((M * (b - a)) ^ 2) := by
    intro N
    let χN : E → ℂ := Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) w
    let cN : ℝ := (1 + (N : ℝ) ^ 2) ^ (r / 2)
    have hχN_le (ξ : E) : ‖χN ξ‖ ≤ cN := by
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E) (N : ℝ)
      · change ‖Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) w ξ‖ ≤ cN
        rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg hr zero_le_two)
        have hle : ‖ξ‖ ≤ (N : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
        nlinarith [norm_nonneg ξ]
      · change ‖Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) w ξ‖ ≤ cN
        rw [Set.indicator_of_notMem hξ, norm_zero]
        positivity
    have hχN_meas : AEStronglyMeasurable χN volume :=
      hw_cont.aestronglyMeasurable.indicator measurableSet_closedBall
    let MN := lpMulCLM χN hχN_meas (by positivity) hχN_le
    let TN : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
      MN ∘L (Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    have hTN_v : TN v = ∫ t in a..b, TN ((inclusion hr (F t)).toLp) :=
      (TN.intervalIntegral_comp_comm hint).symm
    have hTN_norm_t : ∀ t ∈ Set.Icc a b, ‖TN ((inclusion hr (F t)).toLp)‖ ≤ M := by
      intro t ht
      refine le_trans ?_ (hbound t ht)
      rw [← norm_fourier_toLp_eq (F t)]
      refine (lp_norm_le_mul_of_ae_le (f := TN ((inclusion hr (F t)).toLp))
        (g := 𝓕 (F t).toLp) zero_le_one ?_).trans_eq (one_mul _)
      filter_upwards [coeFn_lpMulCLM χN hχN_meas (by positivity) hχN_le
          (𝓕 (inclusion hr (F t)).toLp),
        fourier_toLp_ae_eq_weight_mul_fourier_inclusion hr (F t)] with ξ h1 h2
      change ‖((MN (𝓕 (inclusion hr (F t)).toLp) : Lp ℂ 2 volume) : E → ℂ) ξ‖ ≤
        1 * ‖((𝓕 (F t).toLp : Lp ℂ 2 volume) : E → ℂ) ξ‖
      rw [one_mul, h1, h2]
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E) (N : ℝ)
      · change ‖Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) w ξ * _‖ ≤ _
        rw [Set.indicator_of_mem hξ]
      · change ‖Set.indicator (Metric.closedBall (0 : E) (N : ℝ)) w ξ * _‖ ≤ _
        rw [Set.indicator_of_notMem hξ, zero_mul, norm_zero]
        exact norm_nonneg _
    have hTN_v_le : ‖TN v‖ ≤ M * (b - a) := by
      rw [hTN_v]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
        fun t ht ↦ by
          rw [Set.uIoc_of_le hab] at ht
          exact hTN_norm_t t ⟨ht.1.le, ht.2⟩
      simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hle
    have hTN_sq : ∫⁻ ξ : E, Set.indicator (Metric.closedBall (0 : E) (N : ℝ))
        (fun ξ ↦ (‖w ξ * (Fv : E → ℂ) ξ‖ₑ) ^ 2) ξ = ENNReal.ofReal (‖TN v‖ ^ 2) := by
      rw [lp_norm_sq_eq_integral,
        ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (TN v)).norm.integrable_sq)
          (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae ((coeFn_lpMulCLM χN hχN_meas (by positivity) hχN_le Fv).mono
        fun ξ hξ ↦ ?_)
      change Set.indicator (Metric.closedBall (0 : E) (N : ℝ))
          (fun ξ ↦ (‖w ξ * (Fv : E → ℂ) ξ‖ₑ) ^ 2) ξ =
        ENNReal.ofReal (‖((MN Fv : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2)
      rw [hξ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      by_cases hmem : ξ ∈ Metric.closedBall (0 : E) (N : ℝ)
      · simp [χN, hmem]
      · simp [χN, hmem]
    rw [hTN_sq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hTN_v_le 2)
  refine exists_bessel_of_lintegral_weight_fourier_le hr (mul_nonneg hM (sub_nonneg.mpr hab)) v ?_
  let g : ℕ → E → ℝ≥0∞ := fun N ↦ Set.indicator (Metric.closedBall (0 : E) (N : ℝ))
    (fun ξ ↦ (‖w ξ * (Fv : E → ℂ) ξ‖ₑ) ^ 2)
  have hmono : ∀ ξ : E, Monotone (fun N ↦ g N ξ) := fun ξ N₁ N₂ hN ↦ by
    by_cases h1 : ξ ∈ Metric.closedBall (0 : E) (N₁ : ℝ)
    · have h2 : ξ ∈ Metric.closedBall (0 : E) (N₂ : ℝ) := by
        simp only [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
        exact h1.trans (Nat.cast_le.mpr hN)
      simp [g, h1, h2]
    · simp [g, h1]
  have hsup : (fun ξ ↦ (‖w ξ * (Fv : E → ℂ) ξ‖ₑ) ^ 2) = fun ξ ↦ ⨆ N, g N ξ := by
    ext ξ
    refine le_antisymm ?_ (iSup_le fun N ↦ Set.indicator_le_self _ _ ξ)
    obtain ⟨N, hN⟩ := exists_nat_ge ‖ξ‖
    refine le_iSup_of_le N ?_
    have hmem : ξ ∈ Metric.closedBall (0 : E) (N : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hN
    simp [g, hmem]
  have hg_meas : ∀ N, AEMeasurable (g N) volume := fun N ↦
    ((hw_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Fv)).eNorm.pow_const 2).indicator
      measurableSet_closedBall
  rw [show (fun ξ ↦ (‖(((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * (Fv : E → ℂ) ξ‖ₑ) ^ 2) =
      fun ξ ↦ ⨆ N, g N ξ from hsup]
  rw [lintegral_iSup' hg_meas (.of_forall hmono)]
  exact iSup_le hball_bound

/-- **`H^s` Sobolev norm interpolation**: for `0 ≤ r ≤ s` with `0 < s`,
`‖inclusion hrs u‖ ≤ ‖inclusion h0 u‖ ^ (1 - r / s) * ‖u‖ ^ (r / s)`. -/
theorem norm_inclusion_le_rpow_mul_rpow {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s)
    (u : H^{s}(E, ℂ)) :
    ‖inclusion hrs u‖ ≤
      ‖inclusion (hr0.trans hrs) u‖ ^ (1 - r / s) * ‖u‖ ^ (r / s) := by
  have hθ : r / s ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hr0 hs.le, (div_le_one hs).mpr hrs⟩
  rw [← norm_fourier_toLp_eq (inclusion hrs u),
    ← norm_fourier_toLp_eq (inclusion (hr0.trans hrs) u), ← norm_fourier_toLp_eq u]
  refine Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_le hθ ?_ ?_
  · rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 hθ.2) hθ.1, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  filter_upwards [coeFn_fourier_toLp_inclusion hrs u,
    coeFn_fourier_toLp_inclusion (hr0.trans hrs) u] with ξ h₁ h₂
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [h₁, h₂, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hpos.le, mul_assoc,
    ← Real.rpow_add' (norm_nonneg _) (by norm_num), sub_add_cancel, Real.rpow_one]
  refine le_of_eq ?_
  congr 2
  field_simp
  ring

/-! ### Complex conjugation isometry and bundled Sobolev algebra product -/

/-- Complex conjugation on `H^s(E, ℂ)` (`s ≥ 0`), defined on `L²` representatives and preserving
the `H^s` norm. -/
def besselConj {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) : H^{s}(E, ℂ) :=
  conjCLM E hs u

/-- `L²` inclusion of `besselConj`:
`(inclusion hs (besselConj hs u)).toLp =ᵐ star (inclusion hs u).toLp`. -/
theorem ae_eq_toLp_inclusion_besselConj {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    ((inclusion hs (besselConj hs u)).toLp : E → ℂ) =ᵐ[volume]
      fun x ↦ star (((inclusion hs u).toLp : E → ℂ) x) := by
  have hEq (v : H^{s}(E, ℂ)) : (inclusion hs v).toLp = inclusionLp hs v := by
    rw [← inclusionLp_zero, inclusionLp_inclusion]
  rw [hEq (besselConj hs u), hEq u]
  exact coeFn_inclusionLp_conjCLM (E := E) (h := hs) u

/-- `besselConj` preserves the `H^s` norm. -/
theorem norm_besselConj {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    ‖besselConj hs u‖ = ‖u‖ :=
  norm_conjCLM (E := E) (h := hs) u

/-- Bundled continuous bilinear pointwise multiplication on the Sobolev algebra `H^r(E, ℂ)`
for `dim E < 2 r`. -/
def besselMul {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) :
    H^{r}(E, ℂ) →L[ℂ] H^{r}(E, ℂ) →L[ℂ] H^{r}(E, ℂ) :=
  BesselPotentialSpace.mulCLM hr

/-- Almost-everywhere `L²` identity for `besselMul`. -/
theorem ae_eq_toLp_inclusion_besselMul {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u v : H^{r}(E, ℂ)) :
    let hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
    ((inclusion hr0 (besselMul hr u v)).toLp : E → ℂ) =ᵐ[volume]
      fun x ↦ ((inclusion hr0 u).toLp : E → ℂ) x * ((inclusion hr0 v).toLp : E → ℂ) x :=
  BesselPotentialSpace.coeFn_toLp_inclusion_mulCLM hr _ u v

/-- Pointwise evaluation of `toZeroAtInftyCLM` on `besselMul`: it is the pointwise product. -/
@[simp]
theorem toZeroAtInftyCLM_besselMul_apply {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u v : H^{r}(E, ℂ)) (x : E) :
    toZeroAtInftyCLM hr (besselMul hr u v) x =
      toZeroAtInftyCLM hr u x * toZeroAtInftyCLM hr v x := by
  have heq : (toZeroAtInftyCLM hr (besselMul hr u v) : E → ℂ) =
      fun y ↦ toZeroAtInftyCLM hr u y * toZeroAtInftyCLM hr v y := by
    refine (Continuous.ae_eq_iff_eq (volume : Measure E)
      (toZeroAtInftyCLM hr (besselMul hr u v)).continuous
      ((toZeroAtInftyCLM hr u).continuous.mul (toZeroAtInftyCLM hr v).continuous)).mp ?_
    filter_upwards [ae_eq_toZeroAtInftyCLM hr (besselMul hr u v),
      ae_eq_toLp_inclusion_besselMul hr u v,
      ae_eq_toZeroAtInftyCLM hr u, ae_eq_toZeroAtInftyCLM hr v] with y h1 h2 h3 h4
    change toZeroAtInftyCLM hr (besselMul hr u v) y =
      toZeroAtInftyCLM hr u y * toZeroAtInftyCLM hr v y
    rw [← h1, h2, h3, h4]
  exact congrFun heq x

/-- On Schwartz functions, `besselMul` agrees with pointwise multiplication. -/
@[simp]
theorem besselMul_toBesselPotentialSpaceCLM {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u v : 𝓢(E, ℂ)) :
    besselMul hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 u)
      (SchwartzMap.toBesselPotentialSpaceCLM r 2 v) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u v) := by
  refine toZeroAtInftyCLM_injective hr (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  simp [SchwartzMap.pairing_apply_apply]

/-- `besselMul` is commutative. -/
theorem besselMul_comm {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u v : H^{r}(E, ℂ)) :
    besselMul hr u v = besselMul hr v u :=
  BesselPotentialSpace.mulCLM_comm hr u v

/-- `besselMul` commutes with Sobolev inclusions (`dim E < 2 r ≤ 2 s`). -/
theorem inclusion_besselMul {r s : ℝ} (hr : Module.finrank ℝ E < 2 * r) (hrs : r ≤ s)
    (u v : H^{s}(E, ℂ)) :
    inclusion hrs (besselMul (by linarith) u v) =
      besselMul hr (inclusion hrs u) (inclusion hrs v) := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine eq_of_inclusion_toLp_ae_eq hr0 ?_
  rw [inclusion_inclusion]
  filter_upwards [ae_eq_toLp_inclusion_besselMul (by linarith : Module.finrank ℝ E < 2 * s) u v,
    ae_eq_toLp_inclusion_besselMul hr (inclusion hrs u) (inclusion hrs v)] with x h1 h2
  simp only [inclusion_inclusion] at h2
  exact h1.trans h2.symm

end FourierSobolev

end TauCeti
