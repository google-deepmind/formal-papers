/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.WholeSpaceSchrodinger.RellichPotential

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction

/-!
# Self-Adjointness and Essential Spectrum of Whole-Space Schrödinger Operators

This file constructs the complexified unbounded Schrödinger operator `TauCeti.schrodingerPMap δ V`
for `-Δ + δ + V` on `Lp ℂ 2 (volume : Measure E)` (`δ : ℝ`, `V ∈ C₀(E, ℝ)`), proves its
self-adjointness and essential spectrum `σ_ess(-Δ + δ + V) = [δ, +∞)` via Weyl's theorem, and
bridges its kernel back to the real `H²(E)` Fredholm theory.

* **Free operator (`TauCeti.freeSchrodingerPMap δ`)**: unitary Fourier conjugation of real
  multiplication by `(2π)² ‖ξ‖² + δ`, giving self-adjointness, domain `MemSobolev 2 2`, and the
  distributional action `-Δ u + δ • u`.
* **Perturbed operator (`TauCeti.schrodingerPMap δ V`)**: bounded self-adjoint perturbation by
  `TauCeti.mulC0ComplexLpCLM V`, with free essential spectrum `[δ, +∞)` for `[Nontrivial E]`
  because spheres have Haar measure zero (`Measure.addHaar_sphere`).
* **Weyl's theorem and kernel bridge**: factoring the resolvent difference via the second resolvent
  identity and lifting `(freeSchrodingerPMap δ).resolvent Complex.I` into `LaplacianH2Space E` shows
  compactness via `LaplacianH2Space.isCompactOperator_mulC0CLM V`, yielding
  `(schrodingerPMap δ V).realNonDiscreteSpectrum = Set.Ici δ`,
  `injective_realSchrodingerOp_iff_ker_schrodingerPMap_eq_bot`, `realSchrodingerCLEOfEssentialGap`,
  and the `δ = 0` vs `δ > 0` threshold witnesses.

## Main declarations

* `TauCeti.freeSchrodingerPMap`, `TauCeti.freeSchrodingerPMap_def`,
  `TauCeti.isSelfAdjoint_freeSchrodingerPMap`, `TauCeti.mem_freeSchrodingerPMap_domain_iff`,
  `TauCeti.freeSchrodingerPMap_toTemperedDistribution_apply`: free shifted Laplacian on `L²(E, ℂ)`.
* `TauCeti.mulC0ComplexLpCLM`, `TauCeti.mulC0ComplexLpCLM_ae`,
  `TauCeti.opNorm_mulC0ComplexLpCLM_le`, `TauCeti.isSelfAdjoint_mulC0ComplexLpCLM`: bounded
  self-adjoint complex multiplication by `V ∈ C₀(E, ℝ)`.
* `TauCeti.schrodingerPMap`, `TauCeti.schrodingerPMap_def`, `TauCeti.schrodingerPMap_zero`,
  `TauCeti.schrodingerPMap_domain_eq`, `TauCeti.mem_schrodingerPMap_domain_iff`,
  `TauCeti.isSelfAdjoint_schrodingerPMap`, `TauCeti.schrodingerPMap_toTemperedDistribution_apply`:
  self-adjoint perturbed Schrödinger operator `-Δ + δ + V`.
* `TauCeti.nonDiscreteSpectrum_freeSchrodingerPMap`,
  `TauCeti.realNonDiscreteSpectrum_freeSchrodingerPMap`: free essential spectrum `[δ, +∞)`.
* `TauCeti.isCompactOperator_resolvent_I_sub_freeSchrodingerPMap`,
  `TauCeti.nonDiscreteSpectrum_schrodingerPMap`,
  `TauCeti.realNonDiscreteSpectrum_schrodingerPMap`: compact resolvent difference and Weyl's
  essential spectrum theorem.
* `TauCeti.LaplacianH2Space.injective_realSchrodingerOp_iff_ker_schrodingerPMap_eq_bot`,
  `TauCeti.LaplacianH2Space.realSchrodingerCLEOfEssentialGap`: kernel bridge and Fredholm
  invertibility from essential spectral gap.
* `TauCeti.zero_mem_realNonDiscreteSpectrum_schrodingerPMap_zero`,
  `TauCeti.zero_notMem_realNonDiscreteSpectrum_schrodingerPMap_of_pos`: `δ = 0` vs `δ > 0`
  threshold witnesses.

## References

* Vitali Vougalter, *Persistence of pulses for certain reaction-diffusion equations in
  dimensions two and three*, arXiv:2412.16831 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal FourierTransform Laplacian LinearPMap Real SchwartzMap ZeroAtInfty

namespace TauCeti

private theorem volume_restrict_top (E : Type*) [MeasurableSpace E] [TopologicalSpace E]
    (μ : Measure E) : μ.restrict ((⊤ : Opens E) : Set E) = μ := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ofReal_compLp_eq {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : Lp ℝ 2 μ) :
    Complex.ofRealCLM.compLp f = (Complex.ofRealCLM.compLpL 2 μ) f := rfl

/-! ### 1. Free Shifted Laplacian on `Lp ℂ 2 (volume : Measure E)` -/

section FreeSchrodinger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def freeSymbol (δ : ℝ) (ξ : E) : ℝ := (2 * π) ^ 2 * ‖ξ‖ ^ 2 + δ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_freeSymbol (δ : ℝ) : Continuous (freeSymbol (E := E) δ) := by
  unfold freeSymbol; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_ofReal_freeSymbol (δ : ℝ) :
    (fun ξ : E => (freeSymbol δ ξ : ℂ)).HasTemperateGrowth := by
  unfold freeSymbol; fun_prop

/-- The free shifted Laplacian `-Δ + δ` as an unbounded self-adjoint operator on
`Lp ℂ 2 (volume : Measure E)`, defined via unitary Fourier conjugation of multiplication by
`(2π)² ‖ξ‖² + δ`. -/
def freeSchrodingerPMap (δ : ℝ) :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearPMap.conj (mulRealLp (volume : Measure E) (fun ξ : E => (2 * π) ^ 2 * ‖ξ‖ ^ 2 + δ))
    (Lp.fourierTransformₗᵢ E ℂ).symm.toLinearEquiv

/-- Defining Fourier-conjugation formula for `TauCeti.freeSchrodingerPMap`. -/
theorem freeSchrodingerPMap_def (δ : ℝ) : freeSchrodingerPMap (E := E) δ =
    LinearPMap.conj (mulRealLp (volume : Measure E) (fun ξ : E => (2 * π) ^ 2 * ‖ξ‖ ^ 2 + δ))
      (Lp.fourierTransformₗᵢ E ℂ).symm.toLinearEquiv := by rfl

/-- `TauCeti.freeSchrodingerPMap δ` is self-adjoint on `Lp ℂ 2 (volume : Measure E)`. -/
theorem isSelfAdjoint_freeSchrodingerPMap (δ : ℝ) :
    IsSelfAdjoint (freeSchrodingerPMap (E := E) δ) := by
  rw [freeSchrodingerPMap_def]
  exact (isSelfAdjoint_mulRealLp (volume : Measure E) _ (continuous_freeSymbol δ).aemeasurable).conj
    (Lp.fourierTransformₗᵢ E ℂ).symm

private theorem memLp_freeSymbol_iff_memLp_one_add_norm_sq (δ : ℝ)
    (g : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ξ : E => ((freeSymbol δ ξ : ℝ) : ℂ) * g ξ) 2 volume ↔
      MemLp (fun ξ : E => (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ) 2 volume := by
  let a : ℝ := (2 * π) ^ 2
  have ha : a ≠ 0 := by positivity
  have h1c (ξ : E) : (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((1 - a⁻¹ * δ : ℝ) : ℂ) + (a⁻¹ : ℂ) * ((freeSymbol δ ξ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; dsimp only [freeSymbol, a]; field_simp [ha]; ring
  have h2c (ξ : E) : ((freeSymbol δ ξ : ℝ) : ℂ) =
      ((δ - a : ℝ) : ℂ) + (a : ℂ) * (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1; dsimp only [freeSymbol, a]; ring
  have h1 : (fun ξ : E => (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ) =
      fun ξ => ((1 - a⁻¹ * δ : ℝ) : ℂ) * g ξ +
        (a⁻¹ : ℂ) * (((freeSymbol δ ξ : ℝ) : ℂ) * g ξ) := by ext ξ; rw [h1c ξ, add_mul, mul_assoc]
  have h2 : (fun ξ : E => ((freeSymbol δ ξ : ℝ) : ℂ) * g ξ) =
      fun ξ => ((δ - a : ℝ) : ℂ) * g ξ + (a : ℂ) * ((((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ) := by
    ext ξ; rw [h2c ξ, add_mul, mul_assoc]
  refine ⟨fun hmem => ?_, fun hmem => ?_⟩
  · rw [h1]; exact ((Lp.memLp g).const_mul _).add (hmem.const_mul _)
  · rw [h2]; exact ((Lp.memLp g).const_mul _).add (hmem.const_mul _)

/-- Domain characterization of `TauCeti.freeSchrodingerPMap δ`: `u` lies in its domain if and
only if `(u : 𝓢'(E, ℂ))` belongs to the Bessel-potential Sobolev space `H²(E, ℂ)`. -/
theorem mem_freeSchrodingerPMap_domain_iff (δ : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (freeSchrodingerPMap (E := E) δ).domain ↔
      TemperedDistribution.MemSobolev 2 2 (u : 𝓢'(E, ℂ)) := by
  rw [freeSchrodingerPMap_def, LinearPMap.mem_conj_domain_iff, mem_mulRealLp_domain_iff]
  change MemLp (fun ξ : E => ((freeSymbol δ ξ : ℝ) : ℂ) * ((𝓕 u : Lp ℂ 2 volume) : E → ℂ) ξ)
      2 volume ↔ _
  rw [memLp_freeSymbol_iff_memLp_one_add_norm_sq δ (𝓕 u),
    TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    Lp.fourier_toTemperedDistribution_eq u]
  let w : E → ℂ := fun ξ => (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ))
  have hw_temp : w.HasTemperateGrowth := by dsimp [w]; fun_prop
  have hw_eq : (fun ξ : E => ((((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ))) = w := by
    ext ξ; norm_num [w]
  simp only [hw_eq]
  constructor
  · intro hmem
    refine ⟨hmem.toLp _, ?_⟩; ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw_temp, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with ξ hξ; rw [hξ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  · rintro ⟨f', hf'⟩
    have hloc : LocallyIntegrable (fun ξ : E => w ξ * ((𝓕 u : Lp ℂ 2 volume) : E → ℂ) ξ)
        volume :=
      ((Lp.memLp (𝓕 u)).locallyIntegrable one_le_two).continuous_mul (by dsimp [w]; fun_prop)
    have hae : (f' : E → ℂ) =ᵐ[volume]
        fun ξ : E => w ξ * ((𝓕 u : Lp ℂ 2 volume) : E → ℂ) ξ := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hloc fun φ => ?_
      rw [congrArg (fun T : 𝓢'(E, ℂ) => T φ) hf'.symm,
        Lp.smulLeftCLM_toTemperedDistribution_apply hw_temp]
      simp only [smul_eq_mul]
    exact (Lp.memLp f').ae_eq hae

/-- Distributional PDE action of `TauCeti.freeSchrodingerPMap δ`: on its domain, it acts on
tempered distributions as `-Δ u + δ • u`. -/
theorem freeSchrodingerPMap_toTemperedDistribution_apply {δ : ℝ}
    {u : Lp ℂ 2 (volume : Measure E)} (hu : u ∈ (freeSchrodingerPMap (E := E) δ).domain) :
    ((freeSchrodingerPMap δ ⟨u, hu⟩ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      -Δ (u : 𝓢'(E, ℂ)) + δ • (u : 𝓢'(E, ℂ)) := by
  have hu' : (Lp.fourierTransformₗᵢ E ℂ) u ∈
      (mulRealLp (volume : Measure E) (freeSymbol δ)).domain := by
    rw [freeSchrodingerPMap_def, LinearPMap.mem_conj_domain_iff] at hu; exact hu
  let v : Lp ℂ 2 (volume : Measure E) :=
    mulRealLp (volume : Measure E) (freeSymbol δ) ⟨(Lp.fourierTransformₗᵢ E ℂ) u, hu'⟩
  have hfree : freeSchrodingerPMap δ ⟨u, hu⟩ = (Lp.fourierTransformₗᵢ E ℂ).symm v := by
    change LinearPMap.conj (mulRealLp (volume : Measure E) (freeSymbol δ))
      (Lp.fourierTransformₗᵢ E ℂ).symm.toLinearEquiv ⟨u, hu⟩ = _
    rw [LinearPMap.conj_apply]; rfl
  have hfv : 𝓕 (freeSchrodingerPMap δ ⟨u, hu⟩) = v := by
    change (Lp.fourierTransformₗᵢ E ℂ) (freeSchrodingerPMap δ ⟨u, hu⟩) = v
    rw [hfree, LinearIsometryEquiv.apply_symm_apply]
  have hv_smul : (v : 𝓢'(E, ℂ)) = TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : E => (freeSymbol δ ξ : ℂ)) (𝓕 (u : 𝓢'(E, ℂ))) := by
    rw [Lp.fourier_toTemperedDistribution_eq u]; ext φ
    rw [Lp.toTemperedDistribution_apply,
      Lp.smulLeftCLM_toTemperedDistribution_apply (hasTemperateGrowth_ofReal_freeSymbol δ)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulRealLp_apply (volume : Measure E) (freeSymbol δ)
      ⟨(Lp.fourierTransformₗᵢ E ℂ) u, hu'⟩] with ξ hξ
    rw [hξ, smul_eq_mul, smul_eq_mul, smul_eq_mul]; rfl
  calc ((freeSchrodingerPMap δ ⟨u, hu⟩ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))
      = 𝓕⁻ (𝓕 (freeSchrodingerPMap δ ⟨u, hu⟩ : 𝓢'(E, ℂ))) :=
          (FourierTransform.fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ ((v : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
          rw [Lp.fourier_toTemperedDistribution_eq, hfv]
    _ = TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ : E => (freeSymbol δ ξ : ℂ))
          (u : 𝓢'(E, ℂ)) := by rw [hv_smul, TemperedDistribution.fourierMultiplierCLM_apply]
    _ = -Δ (u : 𝓢'(E, ℂ)) + δ • (u : 𝓢'(E, ℂ)) :=
          (TemperedDistribution.neg_laplacian_add_smul_eq_fourierMultiplierCLM δ _).symm

end FreeSchrodinger

/-! ### 2. Complex Potential Multiplication and Perturbed Schrödinger Operator -/

section ComplexSchrodinger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_c0_coe_le (V : C₀(E, ℝ)) (x : E) : ‖V x‖ ≤ ‖V‖ := by
  simpa only [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ZeroAtInftyContinuousMap.toBCF_apply]
    using V.toBCF.norm_coe_le_norm x

private lemma memLp_mulC0Complex (V : C₀(E, ℝ)) (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun x : E => (V x : ℂ) * f x) 2 (volume : Measure E) := by
  have hmeas : AEStronglyMeasurable (fun x : E => (V x : ℂ) * f x) (volume : Measure E) :=
    (Complex.continuous_ofReal.comp V.continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  refine ((Lp.memLp f).norm.const_mul ‖V‖).mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_c0_coe_le V x) (norm_nonneg _)

private lemma norm_toLp_mulC0Complex_le (V : C₀(E, ℝ)) (f : Lp ℂ 2 (volume : Measure E)) :
    ‖(memLp_mulC0Complex V f).toLp (fun x : E => (V x : ℂ) * f x)‖ ≤ ‖V‖ * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg V), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) ?_
  have hmeas : AEStronglyMeasurable (fun x : E => (V x : ℂ) * f x) (volume : Measure E) :=
    (Complex.continuous_ofReal.comp V.continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  calc eLpNorm (fun x : E => (V x : ℂ) * f x) 2 (volume : Measure E)
      ≤ eLpNorm (fun x : E => (‖V‖ : ℂ) * f x) 2 (volume : Measure E) :=
        eLpNorm_mono_ae hmeas (Eventually.of_forall fun x => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg V)]
          exact mul_le_mul_of_nonneg_right (norm_c0_coe_le V x) (norm_nonneg _))
    _ = ENNReal.ofReal ‖V‖ * eLpNorm (f : E → ℂ) 2 (volume : Measure E) := by
        change eLpNorm ((‖V‖ : ℂ) • (f : E → ℂ)) 2 (volume : Measure E) = _
        rw [eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg (norm_nonneg V), ENNReal.ofReal_eq_coe_nnreal (norm_nonneg V)]

/-- Multiplication by a continuous potential `V : C₀(E, ℝ)` vanishing at infinity, viewed as a
bounded complex-linear operator on `Lp ℂ 2 (volume : Measure E)`. -/
def mulC0ComplexLpCLM (V : C₀(E, ℝ)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulC0Complex V f).toLp (fun x => (V x : ℂ) * f x)
      map_add' := fun f₁ f₂ => Lp.ext (by
        filter_upwards [(memLp_mulC0Complex V (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((memLp_mulC0Complex V f₁).toLp _) ((memLp_mulC0Complex V f₂).toLp _),
          (memLp_mulC0Complex V f₁).coeFn_toLp, (memLp_mulC0Complex V f₂).coeFn_toLp]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5])
      map_smul' := fun c f => Lp.ext (by
        filter_upwards [(memLp_mulC0Complex V (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mulC0Complex V f).toLp _), (memLp_mulC0Complex V f).coeFn_toLp]
          with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h3 ⊢
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]; ring) }
    ‖V‖ (norm_toLp_mulC0Complex_le V)

/-- Almost-everywhere evaluation formula for `TauCeti.mulC0ComplexLpCLM V`. -/
theorem mulC0ComplexLpCLM_ae (V : C₀(E, ℝ)) (f : Lp ℂ 2 (volume : Measure E)) :
    (mulC0ComplexLpCLM V f : E → ℂ) =ᵐ[volume] fun x => (V x : ℂ) * f x :=
  (memLp_mulC0Complex V f).coeFn_toLp

/-- The operator norm of `TauCeti.mulC0ComplexLpCLM V` is at most `‖V‖`. -/
theorem opNorm_mulC0ComplexLpCLM_le (V : C₀(E, ℝ)) : ‖mulC0ComplexLpCLM (E := E) V‖ ≤ ‖V‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg V) _

/-- Multiplication by the zero potential on `Lp ℂ 2 (volume : Measure E)` is `0`. -/
@[simp]
theorem mulC0ComplexLpCLM_zero : mulC0ComplexLpCLM (E := E) (0 : C₀(E, ℝ)) = 0 := by
  ext1 f; refine Lp.ext ?_
  filter_upwards [mulC0ComplexLpCLM_ae 0 f, Lp.coeFn_zero ℂ 2 (volume : Measure E)]
    with x hx h0
  rw [zero_apply, h0]; simp [hx]

/-- `TauCeti.mulC0ComplexLpCLM` is additive in the potential `V`. -/
@[simp]
theorem mulC0ComplexLpCLM_add (V W : C₀(E, ℝ)) :
    mulC0ComplexLpCLM (E := E) (V + W) = mulC0ComplexLpCLM V + mulC0ComplexLpCLM W := by
  ext1 f; refine Lp.ext ?_; rw [add_apply]
  filter_upwards [mulC0ComplexLpCLM_ae (V + W) f,
    Lp.coeFn_add (mulC0ComplexLpCLM V f) (mulC0ComplexLpCLM W f),
    mulC0ComplexLpCLM_ae V f, mulC0ComplexLpCLM_ae W f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, add_apply, Complex.ofReal_add]; ring

/-- `TauCeti.mulC0ComplexLpCLM` preserves subtraction in the potential `V`. -/
@[simp]
theorem mulC0ComplexLpCLM_sub (V W : C₀(E, ℝ)) :
    mulC0ComplexLpCLM (E := E) (V - W) = mulC0ComplexLpCLM V - mulC0ComplexLpCLM W := by
  ext1 f; refine Lp.ext ?_; rw [sub_apply]
  filter_upwards [mulC0ComplexLpCLM_ae (V - W) f,
    Lp.coeFn_sub (mulC0ComplexLpCLM V f) (mulC0ComplexLpCLM W f),
    mulC0ComplexLpCLM_ae V f, mulC0ComplexLpCLM_ae W f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, sub_apply, Complex.ofReal_sub]; ring

/-- `TauCeti.mulC0ComplexLpCLM` is homogeneous in the potential `V`. -/
@[simp]
theorem mulC0ComplexLpCLM_smul (c : ℝ) (V : C₀(E, ℝ)) :
    mulC0ComplexLpCLM (E := E) (c • V) = c • mulC0ComplexLpCLM V := by
  ext1 f; refine Lp.ext ?_; rw [smul_apply]
  filter_upwards [mulC0ComplexLpCLM_ae (c • V) f,
    Lp.coeFn_smul c (mulC0ComplexLpCLM V f), mulC0ComplexLpCLM_ae V f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  ring

/-- `TauCeti.mulC0ComplexLpCLM V` is a bounded self-adjoint operator on
`Lp ℂ 2 (volume : Measure E)`. -/
theorem isSelfAdjoint_mulC0ComplexLpCLM (V : C₀(E, ℝ)) :
    IsSelfAdjoint (mulC0ComplexLpCLM (E := E) V) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext1 f; refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulC0ComplexLpCLM_ae V f, mulC0ComplexLpCLM_ae V g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- The complexified self-adjoint whole-space Schrödinger operator `-Δ + δ + V` on
`Lp ℂ 2 (volume : Measure E)` with domain `H²(E, ℂ)`. -/
def schrodingerPMap (δ : ℝ) (V : C₀(E, ℝ)) :
    Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (mulC0ComplexLpCLM V).toLinearMap +ᵥ freeSchrodingerPMap δ

/-- Defining perturbation decomposition of `TauCeti.schrodingerPMap`. -/
theorem schrodingerPMap_def (δ : ℝ) (V : C₀(E, ℝ)) : schrodingerPMap (E := E) δ V =
    (mulC0ComplexLpCLM V).toLinearMap +ᵥ freeSchrodingerPMap δ := by rfl

/-- At zero potential `V = 0`, `TauCeti.schrodingerPMap δ 0` reduces to
`TauCeti.freeSchrodingerPMap δ`. -/
@[simp]
theorem schrodingerPMap_zero (δ : ℝ) :
    schrodingerPMap (E := E) δ (0 : C₀(E, ℝ)) = freeSchrodingerPMap δ := by
  rw [schrodingerPMap_def, mulC0ComplexLpCLM_zero]; exact zero_vadd _ _

/-- The domain of `TauCeti.schrodingerPMap δ V` coincides with the domain of
`TauCeti.freeSchrodingerPMap δ`. -/
@[simp]
theorem schrodingerPMap_domain_eq (δ : ℝ) (V : C₀(E, ℝ)) :
    (schrodingerPMap (E := E) δ V).domain = (freeSchrodingerPMap (E := E) δ).domain := by rfl

/-- Domain characterization of `TauCeti.schrodingerPMap δ V`: `u` lies in its domain if and only
if `(u : 𝓢'(E, ℂ))` belongs to `H²(E, ℂ)`. -/
theorem mem_schrodingerPMap_domain_iff (δ : ℝ) (V : C₀(E, ℝ)) (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (schrodingerPMap (E := E) δ V).domain ↔
      TemperedDistribution.MemSobolev 2 2 (u : 𝓢'(E, ℂ)) := by
  rw [schrodingerPMap_domain_eq, mem_freeSchrodingerPMap_domain_iff]

/-- Pointwise evaluation of `TauCeti.schrodingerPMap δ V` on its domain as the sum of the free
shifted Laplacian and multiplication by `V`. -/
theorem schrodingerPMap_apply {δ : ℝ} {V : C₀(E, ℝ)} {u : Lp ℂ 2 (volume : Measure E)}
    (hu : u ∈ (schrodingerPMap (E := E) δ V).domain) :
    schrodingerPMap δ V ⟨u, hu⟩ =
      freeSchrodingerPMap δ ⟨u, (schrodingerPMap_domain_eq δ V) ▸ hu⟩ + mulC0ComplexLpCLM V u := by
  let B : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (mulC0ComplexLpCLM V).toLinearMap +ᵥ freeSchrodingerPMap δ
  change B ⟨u, hu⟩ = _; exact (LinearPMap.vadd_apply _ _ _).trans (add_comm _ _)

/-- **Kato–Rellich self-adjointness.** For every `δ : ℝ` and `V ∈ C₀(E, ℝ)`,
`TauCeti.schrodingerPMap δ V` is self-adjoint on `Lp ℂ 2 (volume : Measure E)`. -/
theorem isSelfAdjoint_schrodingerPMap (δ : ℝ) (V : C₀(E, ℝ)) :
    IsSelfAdjoint (schrodingerPMap (E := E) δ V) :=
  LinearPMap.isSelfAdjoint_perturb_bounded (isSelfAdjoint_freeSchrodingerPMap δ)
    (isSelfAdjoint_mulC0ComplexLpCLM V)

/-- Distributional PDE action of `TauCeti.schrodingerPMap δ V`: on its domain, it acts on tempered
distributions as `-Δ u + δ • u + V u`. -/
theorem schrodingerPMap_toTemperedDistribution_apply {δ : ℝ} {V : C₀(E, ℝ)}
    {u : Lp ℂ 2 (volume : Measure E)} (hu : u ∈ (schrodingerPMap (E := E) δ V).domain) :
    ((schrodingerPMap δ V ⟨u, hu⟩ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      -Δ (u : 𝓢'(E, ℂ)) + δ • (u : 𝓢'(E, ℂ)) +
        ((mulC0ComplexLpCLM V u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  rw [schrodingerPMap_apply hu, Lp.toTemperedDistribution_add,
    freeSchrodingerPMap_toTemperedDistribution_apply]

end ComplexSchrodinger

/-! ### 3. Essential Spectrum `[δ, +∞)` of the Free Shifted Laplacian -/

section FreeEssentialSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem preimage_freeSymbol_eq_sphere (δ r : ℝ) (hr : δ ≤ r) :
    freeSymbol (E := E) δ ⁻¹' {r} = Metric.sphere (0 : E) (Real.sqrt (r - δ) / (2 * π)) := by
  ext ξ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right,
    freeSymbol]
  have hpi2 : (2 * π) ^ 2 ≠ 0 := by positivity
  refine ⟨fun h => (sq_eq_sq₀ (norm_nonneg ξ) (by positivity)).mp ?_, fun h => ?_⟩
  · rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hr)]; field_simp [hpi2]; linarith
  · have hsq := congrArg (· ^ 2) h
    rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hr)] at hsq; rw [hsq]; field_simp [hpi2]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem range_freeSymbol [Nontrivial E] (δ : ℝ) :
    Set.range (freeSymbol (E := E) δ) = Set.Ici δ := by
  ext r; simp only [Set.mem_range, Set.mem_Ici]
  constructor
  · rintro ⟨ξ, rfl⟩; unfold freeSymbol
    linarith [mul_nonneg (sq_nonneg (2 * π)) (sq_nonneg ‖ξ‖)]
  · intro hr
    obtain ⟨e₀, he₀⟩ := exists_ne (0 : E); have hne : ‖e₀‖ ≠ 0 := norm_ne_zero_iff.mpr he₀
    refine ⟨(Real.sqrt (r - δ) / (2 * π * ‖e₀‖)) • e₀, ?_⟩
    have hnorm : Real.sqrt (r - δ) / (2 * π * ‖e₀‖) * ‖e₀‖ = Real.sqrt (r - δ) / (2 * π) := by
      field_simp [hne]
    unfold freeSymbol; rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm, div_pow,
      Real.sq_sqrt (sub_nonneg.mpr hr)]
    have hpi2 : (2 * π) ^ 2 ≠ 0 := by positivity
    field_simp [hpi2]; ring

/-- **Essential spectrum of the free shifted Laplacian.** On any nontrivial finite-dimensional real
inner product space `E`,
`(freeSchrodingerPMap δ).nonDiscreteSpectrum = Complex.ofReal '' Set.Ici δ`. -/
theorem nonDiscreteSpectrum_freeSchrodingerPMap [Nontrivial E] (δ : ℝ) :
    (freeSchrodingerPMap (E := E) δ).nonDiscreteSpectrum = Complex.ofReal '' Set.Ici δ := by
  let M : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
    mulRealLp (volume : Measure E) (freeSymbol δ)
  have hM_spec : M.spectrum = Complex.ofReal '' Set.Ici δ := by
    rw [spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure E) (freeSymbol δ)
      (continuous_freeSymbol δ).aemeasurable]
    have hess : essentialRange (volume : Measure E) (freeSymbol δ) =
        closure (freeSymbol (E := E) δ '' Set.univ) :=
      essentialRange_eq_closure_image_of_continuousOn (volume : Measure E) isOpen_univ (by simp)
        (fun U hU _ hUne => (hU.measure_pos (volume : Measure E) hUne).ne')
        (continuous_freeSymbol δ).continuousOn
    rw [hess, Set.image_univ, range_freeSymbol δ, isClosed_Ici.closure_eq]
  have hM_pt : ∀ r : ℝ, (r : ℂ) ∉ M.pointSpectrum := by
    intro r hr
    rw [LinearPMap.mem_pointSpectrum_iff_exists] at hr
    rcases hr with ⟨g, hg0, hMg⟩
    have hnull : (volume : Measure E) (freeSymbol (E := E) δ ⁻¹' {r}) = 0 := by
      by_cases hr : δ ≤ r
      · rw [preimage_freeSymbol_eq_sphere δ r hr]
        exact Measure.addHaar_sphere (volume : Measure E) 0 _
      · have hemp : freeSymbol (E := E) δ ⁻¹' {r} = ∅ := by
          ext ξ
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          intro h; have hmem : r ∈ Set.Ici δ := by rw [← range_freeSymbol (E := E) δ]; exact ⟨ξ, h⟩
          exact hr hmem
        rw [hemp, measure_empty]
    exact hg0 (no_eigenvalue_of_measure_preimage_eq_zero (volume : Measure E) _ hnull g hMg)
  have hM_disc : M.discreteSpectrum = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    have hz_spec := LinearPMap.discreteSpectrum_subset_spectrum M hz
    rw [hM_spec] at hz_spec; rcases hz_spec with ⟨r, _, rfl⟩
    exact hM_pt r (LinearPMap.discreteSpectrum_subset_pointSpectrum M hz)
  have hM_ndisc : M.nonDiscreteSpectrum = Complex.ofReal '' Set.Ici δ := by
    rw [LinearPMap.nonDiscreteSpectrum_def, hM_disc, Set.sdiff_empty, hM_spec]
  rw [freeSchrodingerPMap_def]
  exact (LinearPMap.nonDiscreteSpectrum_unitaryConj
    (Lp.fourierTransformₗᵢ E ℂ).symm M).trans hM_ndisc

/-- **Real essential spectrum of the free shifted Laplacian.** On any nontrivial finite-dimensional
real inner product space `E`, `(freeSchrodingerPMap δ).realNonDiscreteSpectrum = Set.Ici δ`. -/
theorem realNonDiscreteSpectrum_freeSchrodingerPMap [Nontrivial E] (δ : ℝ) :
    (freeSchrodingerPMap (E := E) δ).realNonDiscreteSpectrum = Set.Ici δ := by
  ext r; rw [LinearPMap.mem_realNonDiscreteSpectrum_iff, nonDiscreteSpectrum_freeSchrodingerPMap]
  exact ⟨fun ⟨s, hs, hsr⟩ => (Complex.ofReal_injective hsr) ▸ hs, fun hr => ⟨r, hr, rfl⟩⟩

end FreeEssentialSpectrum

/-! ### 4. Compact Resolvent Difference and Weyl's Essential Spectrum Theorem -/

section WeylEssentialSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma laplacian_toTemperedDistribution_toL2CLM (w : LaplacianH2Space E) :
    let wL2 := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.toL2CLM w)
    let wLap := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.laplacianCLM w)
    Δ (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ)) =
      (Complex.ofRealCLM.compLp wLap : 𝓢'(E, ℂ)) := by
  intro wL2 wLap
  have hw_distr : (LaplacianH2Space.toBesselH2CLM w).toDistr =
      (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ)) := by
    rw [LaplacianH2Space.toDistr_toBesselH2CLM]
  have hw_lp : (LaplacianH2Space.toBesselH2CLM w).toLp =
      Complex.ofRealCLM.compLp wL2 -
        (((2 * π) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp wLap := by
    apply Lp.ext
    filter_upwards [LaplacianH2Space.toLp_toBesselH2CLM_ae w,
      Lp.coeFn_sub (Complex.ofRealCLM.compLp wL2)
        ((((2 * π) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp wLap),
      Lp.coeFn_smul (((2 * π) ^ 2)⁻¹ : ℝ) (Complex.ofRealCLM.compLp wLap),
      Complex.ofRealCLM.coeFn_compLp wL2, Complex.ofRealCLM.coeFn_compLp wLap]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, coeFn_castLpₗᵢ, coeFn_castLpₗᵢ, Complex.real_smul]; norm_cast
  have hbes := (LaplacianH2Space.toBesselH2CLM w).bessel_toDistr_eq_toLp
  rw [hw_distr, hw_lp, TemperedDistribution.besselPotential_two_eq_sub_laplacian,
    Lp.toTemperedDistribution_sub] at hbes
  have hsm : (((((2 * π) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp wLap : Lp ℂ 2 volume) :
      𝓢'(E, ℂ)) =
      (((2 * π) ^ 2)⁻¹ : ℝ) • (Complex.ofRealCLM.compLp wLap : 𝓢'(E, ℂ)) := by
    rw [← Lp.toTemperedDistributionCLM_apply,
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).map_smul_of_tower]; rfl
  rw [hsm] at hbes
  have hcancel := congrArg (fun T : 𝓢'(E, ℂ) => -((2 * π) ^ 2 : ℝ) • T)
    (congrArg Neg.neg (sub_right_inj.mp hbes))
  have hpi : ((2 * π) ^ 2 : ℝ) ≠ 0 := by positivity
  simpa [smul_smul, mul_inv_cancel₀ hpi] using hcancel

private lemma toTemperedDistribution_neg_laplacian_add_one_re (u h : Lp ℂ 2 (volume : Measure E))
    (huh : -Δ (u : 𝓢'(E, ℂ)) + (1 : ℝ) • (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ))) :
    -Δ (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) +
        (1 : ℝ) • (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) =
      (Complex.ofRealCLM.compLp (Complex.reCLM.compLp h) : 𝓢'(E, ℂ)) := by
  refine TemperedDistribution.ext_real fun φ _ => ?_
  let ψ : 𝓢(E, ℝ) := -Δ φ + (1 : ℝ) • φ
  have hψ_eval (Z : Lp ℂ 2 (volume : Measure E)) :
      (-Δ (Z : 𝓢'(E, ℂ)) + (1 : ℝ) • (Z : 𝓢'(E, ℂ))) (φ.postcompCLM Complex.ofRealCLM) =
        (Z : 𝓢'(E, ℂ)) (ψ.postcompCLM Complex.ofRealCLM) := by
    simp only [ψ, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
      TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hre_eval (Z : Lp ℂ 2 (volume : Measure E)) (χ : 𝓢(E, ℝ)) :
      ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp Z) : Lp ℂ 2 volume) : 𝓢'(E, ℂ))
          (χ.postcompCLM Complex.ofRealCLM) =
        ((Complex.re ((Z : 𝓢'(E, ℂ)) (χ.postcompCLM Complex.ofRealCLM)) : ℝ) : ℂ) := by
    rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    congr 1
    have hInt : Integrable (fun x : E => (χ x : ℂ) * Z x) (volume : Measure E) :=
      ((χ.memLp 2 two_ne_zero volume).ofReal).integrable_mul (Lp.memLp Z)
    simp only [Lp.toTemperedDistribution_apply, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    change _ = Complex.reCLM (∫ x : E, (χ x : ℂ) * Z x)
    rw [← Complex.reCLM.integral_comp_comm hInt]
    refine integral_congr_ae ?_
    filter_upwards [Complex.reCLM.coeFn_compLp Z] with x hx; simp [hx, Complex.mul_re]
  have heq_eval : (u : 𝓢'(E, ℂ)) (ψ.postcompCLM Complex.ofRealCLM) =
      (h : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM) := by rw [← hψ_eval u, huh]
  rw [hψ_eval, hre_eval u ψ, hre_eval h φ, heq_eval]

private lemma toL2CLM_symm_neg_laplacian_add_one_re (u h : Lp ℂ 2 (volume : Measure E))
    (huh : -Δ (u : 𝓢'(E, ℂ)) + (1 : ℝ) • (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ))) :
    LaplacianH2Space.toL2CLM ((LaplacianH2Space.negLaplacianAddConstCLE (E := E) zero_lt_one).symm
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.reCLM.compLp h))) =
      castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.reCLM.compLp u) := by
  let w : LaplacianH2Space E := (LaplacianH2Space.negLaplacianAddConstCLE (E := E) zero_lt_one).symm
    (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.reCLM.compLp h))
  let wL2 := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.toL2CLM w)
  let wLap := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.laplacianCLM w)
  have hw_neg_add : -Δ (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ)) +
      (1 : ℝ) • (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ)) =
      (Complex.ofRealCLM.compLp (Complex.reCLM.compLp h) : 𝓢'(E, ℂ)) := by
    have h1 : LaplacianH2Space.negLaplacianAddConstCLM 1 w =
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).symm (Complex.reCLM.compLp h) := by
      rw [castLpₗᵢ_symm]; exact LaplacianH2Space.negLaplacianAddConstCLE_apply_symm_apply _ _
    have h2 := congrArg (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)) h1
    rw [(castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).apply_symm_apply,
      LaplacianH2Space.negLaplacianAddConstCLM_apply, one_smul, map_add, map_neg] at h2
    have hsum : -wLap + wL2 = Complex.reCLM.compLp h := h2
    rw [laplacian_toTemperedDistribution_toL2CLM w, one_smul, ← hsum,
      ofReal_compLp_eq volume (-wLap + wL2), map_add, map_neg, Lp.toTemperedDistribution_add,
      Lp.toTemperedDistribution_neg]; rfl
  have hdiff : -Δ ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) -
        (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ))) +
      (1 : ℝ) • ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) -
        (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ))) = 0 := by
    have hΔsub : Δ ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) -
          (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ))) =
        Δ (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) -
          Δ (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ)) := by
      rw [← TemperedDistribution.laplacianCLM_apply, map_sub,
        TemperedDistribution.laplacianCLM_apply, TemperedDistribution.laplacianCLM_apply]
    have hrearr : -(Δ (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) -
          Δ (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ))) +
        ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) -
          (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ))) =
        (-Δ (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) +
          (1 : ℝ) • (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ))) -
        (-Δ (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ)) +
          (1 : ℝ) • (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ))) := by simp only [one_smul]; abel
    rw [hΔsub, one_smul, hrearr, toTemperedDistribution_neg_laplacian_add_one_re u h huh,
      hw_neg_add, sub_self]
  have hdistr : (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : 𝓢'(E, ℂ)) =
      (Complex.ofRealCLM.compLp wL2 : 𝓢'(E, ℂ)) := sub_eq_zero.mp
    (TemperedDistribution.eq_zero_of_neg_laplacian_add_smul_eq_zero zero_lt_one hdiff)
  have hcomp :
      Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) = Complex.ofRealCLM.compLp wL2 := by
    rw [← Lp.toTemperedDistributionCLM_apply, ← Lp.toTemperedDistributionCLM_apply] at hdistr
    exact LinearMap.ker_eq_bot.mp (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot) hdistr
  have hre : Complex.reCLM.compLp u = wL2 := by
    apply Lp.ext
    filter_upwards [Lp.ext_iff.mp hcomp, Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp u),
      Complex.ofRealCLM.coeFn_compLp wL2] with x h1 h2 h3
    rw [h2, h3] at h1; exact Complex.ofReal_injective h1
  have hcast := congrArg (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm) hre
  have hback : (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm) wL2 =
      LaplacianH2Space.toL2CLM w := by
    dsimp only [wL2]; rw [← castLpₗᵢ_symm (𝕜 := ℝ) (volume_restrict_top E volume)]
    exact (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).symm_apply_apply _
  exact (hcast.trans hback).symm

private lemma toL2CLM_symm_neg_laplacian_add_one_im (u h : Lp ℂ 2 (volume : Measure E))
    (huh : -Δ (u : 𝓢'(E, ℂ)) + (1 : ℝ) • (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ))) :
    LaplacianH2Space.toL2CLM ((LaplacianH2Space.negLaplacianAddConstCLE (E := E) zero_lt_one).symm
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.imCLM.compLp h))) =
      castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.imCLM.compLp u) := by
  have huh' : -Δ (u : 𝓢'(E, ℂ)) + (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ)) := by
    simpa only [one_smul] using huh
  have huhI : -Δ (((-Complex.I) • u : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) +
      (1 : ℝ) • (((-Complex.I) • u : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
      (((-Complex.I) • h : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_smul,
      ← TemperedDistribution.laplacianCLM_apply, map_smul,
      TemperedDistribution.laplacianCLM_apply, one_smul, ← smul_neg, ← smul_add, huh']
  have hre_im (Z : Lp ℂ 2 (volume : Measure E)) :
      Complex.reCLM.compLp ((-Complex.I) • Z) = Complex.imCLM.compLp Z := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp ((-Complex.I) • Z),
      Lp.coeFn_smul (-Complex.I) Z, Complex.imCLM.coeFn_compLp Z] with x h1 h2 h3
    rw [h1, h3, Complex.reCLM_apply, Complex.imCLM_apply, h2, Pi.smul_apply, smul_eq_mul]
    simp [Complex.mul_re]
  simpa only [hre_im u, hre_im h] using
    toL2CLM_symm_neg_laplacian_add_one_re ((-Complex.I) • u) ((-Complex.I) • h) huhI

private def h2LiftFreeResolvent (P : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (δ : ℝ) : Lp ℂ 2 (volume : Measure E) →L[ℝ] LaplacianH2Space E :=
  (LaplacianH2Space.negLaplacianAddConstCLE (E := E) zero_lt_one).symm.toContinuousLinearMap ∘L
    (castLpₗᵢ (𝕜 := ℝ)
      (volume_restrict_top E volume).symm).toContinuousLinearEquiv.toContinuousLinearMap ∘L P ∘L
    ((((Complex.I - (δ : ℂ) + 1) • (freeSchrodingerPMap (E := E) δ).resolvent Complex.I -
      ContinuousLinearMap.id ℂ _)).restrictScalars ℝ)

private lemma freeResolvent_neg_laplacian_add_one (δ : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    -Δ (((freeSchrodingerPMap (E := E) δ).resolvent Complex.I f : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) +
        (1 : ℝ) • (((freeSchrodingerPMap (E := E) δ).resolvent Complex.I f :
          Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
      (((Complex.I - (δ : ℂ) + 1) •
          (freeSchrodingerPMap (E := E) δ).resolvent Complex.I f - f : Lp ℂ 2 volume) :
        𝓢'(E, ℂ)) := by
  let u := (freeSchrodingerPMap (E := E) δ).resolvent Complex.I f
  have hres := (isSelfAdjoint_freeSchrodingerPMap (E := E) δ).I_mem_continuousResolventSet
  have hu_mem := LinearPMap.resolvent_mem_domain hres f
  have hfree : ((freeSchrodingerPMap δ ⟨u, hu_mem⟩ : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
      (Complex.I • u - f : Lp ℂ 2 volume) := by
    rw [sub_eq_of_eq_add (eq_add_of_sub_eq' (LinearPMap.smul_sub_apply_resolvent hres f))]
  rw [freeSchrodingerPMap_toTemperedDistribution_apply hu_mem, Lp.toTemperedDistribution_sub,
    Lp.toTemperedDistribution_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)] at hfree
  change -Δ (u : 𝓢'(E, ℂ)) + (1 : ℝ) • (u : 𝓢'(E, ℂ)) = _
  rw [eq_sub_of_add_eq hfree, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul]; module

private lemma second_resolvent_identity_I (δ : ℝ) (V : C₀(E, ℝ))
    (f : Lp ℂ 2 (volume : Measure E)) :
    ((schrodingerPMap (E := E) δ V).resolvent Complex.I -
        (freeSchrodingerPMap (E := E) δ).resolvent Complex.I) f =
      (schrodingerPMap (E := E) δ V).resolvent Complex.I
        (mulC0ComplexLpCLM V ((freeSchrodingerPMap (E := E) δ).resolvent Complex.I f)) := by
  have hresA := (isSelfAdjoint_freeSchrodingerPMap (E := E) δ).I_mem_continuousResolventSet
  have hresB := (isSelfAdjoint_schrodingerPMap (E := E) δ V).I_mem_continuousResolventSet
  let y := (freeSchrodingerPMap (E := E) δ).resolvent Complex.I f
  have hyA := LinearPMap.resolvent_mem_domain hresA f
  have hyB : y ∈ (schrodingerPMap (E := E) δ V).domain := (schrodingerPMap_domain_eq δ V).symm ▸ hyA
  have hBy : Complex.I • y - schrodingerPMap δ V ⟨y, hyB⟩ = f - mulC0ComplexLpCLM V y := by
    rw [schrodingerPMap_apply hyB]
    calc Complex.I • y - (freeSchrodingerPMap δ ⟨y, hyA⟩ + mulC0ComplexLpCLM V y)
        = (Complex.I • y - freeSchrodingerPMap δ ⟨y, hyA⟩) - mulC0ComplexLpCLM V y := by abel
      _ = f - mulC0ComplexLpCLM V y := by rw [LinearPMap.smul_sub_apply_resolvent hresA f]
  have hRB := LinearPMap.resolvent_smul_sub_apply hresB ⟨y, hyB⟩
  rw [hBy, map_sub] at hRB
  change (schrodingerPMap δ V).resolvent Complex.I f - y = _
  rw [show (⟨y, hyB⟩ : (schrodingerPMap δ V).domain).val = y from rfl] at hRB
  rw [← hRB]; abel

private lemma mulC0ComplexLpCLM_eq_split_mulC0CLM (δ : ℝ) (V : C₀(E, ℝ))
    (f : Lp ℂ 2 (volume : Measure E)) :
    let toC : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →
        Lp ℂ 2 (volume : Measure E) :=
      fun w => Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) w)
    let wRe := h2LiftFreeResolvent (Complex.reCLM.compLpL 2 (volume : Measure E)) δ f
    let wIm := h2LiftFreeResolvent (Complex.imCLM.compLpL 2 (volume : Measure E)) δ f
    mulC0ComplexLpCLM V ((freeSchrodingerPMap (E := E) δ).resolvent Complex.I f) =
      toC (LaplacianH2Space.mulC0CLM V wRe) +
        Complex.I • toC (LaplacianH2Space.mulC0CLM V wIm) := by
  intro toC wRe wIm
  let y := (freeSchrodingerPMap (E := E) δ).resolvent Complex.I f
  have hy_re : Complex.reCLM.compLp y =
      castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.toL2CLM wRe) := by
    rw [show LaplacianH2Space.toL2CLM wRe =
        castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.reCLM.compLp y) from
      toL2CLM_symm_neg_laplacian_add_one_re _ _ (freeResolvent_neg_laplacian_add_one δ f),
      ← castLpₗᵢ_symm (𝕜 := ℝ) (volume_restrict_top E volume),
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).apply_symm_apply]
  have hy_im : Complex.imCLM.compLp y =
      castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.toL2CLM wIm) := by
    rw [show LaplacianH2Space.toL2CLM wIm =
        castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.imCLM.compLp y) from
      toL2CLM_symm_neg_laplacian_add_one_im _ _ (freeResolvent_neg_laplacian_add_one δ f),
      ← castLpₗᵢ_symm (𝕜 := ℝ) (volume_restrict_top E volume),
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).apply_symm_apply]
  apply Lp.ext
  filter_upwards [mulC0ComplexLpCLM_ae V y, Lp.coeFn_add (toC (LaplacianH2Space.mulC0CLM V wRe))
      (Complex.I • toC (LaplacianH2Space.mulC0CLM V wIm)),
    Lp.coeFn_smul Complex.I (toC (LaplacianH2Space.mulC0CLM V wIm)),
    Complex.ofRealCLM.coeFn_compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.mulC0CLM V wRe)),
    Complex.ofRealCLM.coeFn_compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.mulC0CLM V wIm)),
    LaplacianH2Space.mulC0CLM_ae V wRe, LaplacianH2Space.mulC0CLM_ae V wIm,
    Lp.ext_iff.mp hy_re, Lp.ext_iff.mp hy_im, Complex.reCLM.coeFn_compLp y,
    Complex.imCLM.coeFn_compLp y] with x hm hadd hsm hc1 hc2 hm1 hm2 hre him hyr hyi
  rw [hm, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hc1, hc2, Complex.ofRealCLM_apply,
    Complex.ofRealCLM_apply, coeFn_castLpₗᵢ, coeFn_castLpₗᵢ, hm1, hm2]
  have hxr : (LaplacianH2Space.toL2CLM wRe : E → ℝ) x = (y x).re := by
    rw [← coeFn_castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.toL2CLM wRe) x,
      ← hre, hyr, Complex.reCLM_apply]
  have hxi : (LaplacianH2Space.toL2CLM wIm : E → ℝ) x = (y x).im := by
    rw [← coeFn_castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (LaplacianH2Space.toL2CLM wIm) x,
      ← him, hyi, Complex.imCLM_apply]
  rw [hxr, hxi]; push_cast; nth_rw 1 [← Complex.re_add_im (y x)]; ring

/-- **Compactness of the resolvent difference.** For every `δ : ℝ` and `V ∈ C₀(E, ℝ)`, the
difference `(schrodingerPMap δ V).resolvent Complex.I - (freeSchrodingerPMap δ).resolvent Complex.I`
is a compact operator on `Lp ℂ 2 (volume : Measure E)`. -/
theorem isCompactOperator_resolvent_I_sub_freeSchrodingerPMap (δ : ℝ) (V : C₀(E, ℝ)) :
    IsCompactOperator ((schrodingerPMap (E := E) δ V).resolvent Complex.I -
      (freeSchrodingerPMap (E := E) δ).resolvent Complex.I) := by
  let toC : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →
      Lp ℂ 2 (volume : Measure E) :=
    fun w => Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) w)
  have htoC_cont : Continuous toC :=
    (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).continuous.comp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).continuous
  have hK := LaplacianH2Space.isCompactOperator_mulC0CLM (E := E) V
  have hK_re : IsCompactOperator (fun f => toC (LaplacianH2Space.mulC0CLM V
      (h2LiftFreeResolvent (Complex.reCLM.compLpL 2 (volume : Measure E)) δ f))) :=
    (hK.comp_clm _).continuous_comp htoC_cont
  have hK_im : IsCompactOperator (fun f => Complex.I • toC (LaplacianH2Space.mulC0CLM V
      (h2LiftFreeResolvent (Complex.imCLM.compLpL 2 (volume : Measure E)) δ f))) :=
    ((hK.comp_clm _).continuous_comp htoC_cont).smul Complex.I
  have hK_mid : IsCompactOperator
      (fun f => mulC0ComplexLpCLM V ((freeSchrodingerPMap (E := E) δ).resolvent Complex.I f)) := by
    rw [show (fun f => mulC0ComplexLpCLM V
          ((freeSchrodingerPMap (E := E) δ).resolvent Complex.I f)) =
        (fun f => toC (LaplacianH2Space.mulC0CLM V
          (h2LiftFreeResolvent (Complex.reCLM.compLpL 2 (volume : Measure E)) δ f))) +
        (fun f => Complex.I • toC (LaplacianH2Space.mulC0CLM V
          (h2LiftFreeResolvent (Complex.imCLM.compLpL 2 (volume : Measure E)) δ f))) from
      funext (mulC0ComplexLpCLM_eq_split_mulC0CLM δ V)]
    exact hK_re.add hK_im
  rw [show ⇑((schrodingerPMap (E := E) δ V).resolvent Complex.I -
        (freeSchrodingerPMap (E := E) δ).resolvent Complex.I) =
      fun f => (schrodingerPMap (E := E) δ V).resolvent Complex.I
        (mulC0ComplexLpCLM V ((freeSchrodingerPMap (E := E) δ).resolvent Complex.I f)) from
    funext (second_resolvent_identity_I δ V)]
  exact hK_mid.continuous_comp ((schrodingerPMap (E := E) δ V).resolvent Complex.I).continuous

/-- **Weyl's essential spectrum theorem for whole-space Schrödinger operators.** For
`[Nontrivial E]`, `δ : ℝ`, and `V ∈ C₀(E, ℝ)`,
`(schrodingerPMap δ V).nonDiscreteSpectrum = Complex.ofReal '' Set.Ici δ`. -/
theorem nonDiscreteSpectrum_schrodingerPMap [Nontrivial E] (δ : ℝ) (V : C₀(E, ℝ)) :
    (schrodingerPMap (E := E) δ V).nonDiscreteSpectrum = Complex.ofReal '' Set.Ici δ := by
  have hSA1 := isSelfAdjoint_schrodingerPMap (E := E) δ V
  have hSA0 := isSelfAdjoint_freeSchrodingerPMap (E := E) δ
  rw [hSA1.nonDiscreteSpectrum_eq_of_isCompactOperator_resolvent_sub hSA0
      hSA1.I_mem_continuousResolventSet hSA0.I_mem_continuousResolventSet
      (isCompactOperator_resolvent_I_sub_freeSchrodingerPMap δ V),
    nonDiscreteSpectrum_freeSchrodingerPMap]

/-- **Real essential spectrum of whole-space Schrödinger operators.** For `[Nontrivial E]`,
`δ : ℝ`, and `V ∈ C₀(E, ℝ)`,
`(schrodingerPMap δ V).realNonDiscreteSpectrum = Set.Ici δ`. -/
theorem realNonDiscreteSpectrum_schrodingerPMap [Nontrivial E] (δ : ℝ) (V : C₀(E, ℝ)) :
    (schrodingerPMap (E := E) δ V).realNonDiscreteSpectrum = Set.Ici δ := by
  ext r; rw [LinearPMap.mem_realNonDiscreteSpectrum_iff, nonDiscreteSpectrum_schrodingerPMap]
  exact ⟨fun ⟨s, hs, hsr⟩ => (Complex.ofReal_injective hsr) ▸ hs, fun hr => ⟨r, hr, rfl⟩⟩

end WeylEssentialSpectrum

/-! ### 5. Kernel Bridge to `LaplacianH2Space.realSchrodingerOp` -/

namespace LaplacianH2Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma schrodingerPMap_ofReal_toL2CLM (δ : ℝ) (V : C₀(E, ℝ)) (w : LaplacianH2Space E) :
    let wℂ : Lp ℂ 2 (volume : Measure E) :=
      Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM w))
    ∃ hw : wℂ ∈ (schrodingerPMap (E := E) δ V).domain,
      schrodingerPMap (E := E) δ V ⟨wℂ, hw⟩ = Complex.ofRealCLM.compLp
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (realSchrodingerOp δ V w)) := by
  intro wℂ
  have hw_mem : wℂ ∈ (schrodingerPMap (E := E) δ V).domain := by
    rw [mem_schrodingerPMap_domain_iff, ← toDistr_toBesselH2CLM]
    exact (toBesselH2CLM w).memSobolev_toDistr
  refine ⟨hw_mem, ?_⟩
  let wL2 := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM w)
  let wLap := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (laplacianCLM w)
  have hw_mul : mulC0ComplexLpCLM V wℂ = Complex.ofRealCLM.compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (mulC0CLM V w)) := by
    apply Lp.ext
    filter_upwards [mulC0ComplexLpCLM_ae V wℂ,
      Complex.ofRealCLM.coeFn_compLp
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (mulC0CLM V w)),
      Complex.ofRealCLM.coeFn_compLp wL2, mulC0CLM_ae V w] with x h1 h2 h3 h4
    rw [h1, h2, Complex.ofRealCLM_apply, coeFn_castLpₗᵢ, h4, h3, Complex.ofRealCLM_apply,
      coeFn_castLpₗᵢ, Complex.ofReal_mul]
  have hrhs : Complex.ofRealCLM.compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (realSchrodingerOp δ V w)) =
      -Complex.ofRealCLM.compLp wLap + δ • wℂ + Complex.ofRealCLM.compLp
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (mulC0CLM V w)) := by
    rw [realSchrodingerOp_apply, negLaplacianAddConstCLM_apply, map_add, map_add, map_neg,
      map_smul, ofReal_compLp_eq volume, map_add, map_add, map_neg, map_smul]; rfl
  have hdistr_eq : ((schrodingerPMap (E := E) δ V ⟨wℂ, hw_mem⟩ :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)
        (realSchrodingerOp δ V w)) : 𝓢'(E, ℂ)) := by
    have hsm : ((δ • wℂ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = δ • (wℂ : 𝓢'(E, ℂ)) := by
      rw [← Lp.toTemperedDistributionCLM_apply,
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).map_smul_of_tower]; rfl
    rw [schrodingerPMap_toTemperedDistribution_apply hw_mem,
      laplacian_toTemperedDistribution_toL2CLM w, hw_mul, hrhs, Lp.toTemperedDistribution_add,
      Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_neg, hsm]
  rw [← Lp.toTemperedDistributionCLM_apply, ← Lp.toTemperedDistributionCLM_apply] at hdistr_eq
  exact LinearMap.ker_eq_bot.mp (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot) hdistr_eq

private lemma eq_zero_of_ofReal_add_I_smul_eq_zero
    {a b : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    (h : Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) a) +
      Complex.I • Complex.ofRealCLM.compLp
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) b) = 0) : a = 0 ∧ b = 0 := by
  let a' := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) a
  let b' := castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) b
  have hae : ∀ᵐ x ∂(volume : Measure E), a' x = 0 ∧ b' x = 0 := by
    filter_upwards [Lp.ext_iff.mp h,
      Lp.coeFn_add (Complex.ofRealCLM.compLp a') (Complex.I • Complex.ofRealCLM.compLp b'),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp b'),
      Complex.ofRealCLM.coeFn_compLp a', Complex.ofRealCLM.coeFn_compLp b',
      Lp.coeFn_zero ℂ 2 volume] with x hx hadd hsm hc1 hc2 hz
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hc1, hc2, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, hz, Pi.zero_apply] at hx
    have hre := congrArg Complex.re hx; have him := congrArg Complex.im hx
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im]
      at hre him
    exact ⟨by linarith, by linarith⟩
  have hproj (c : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
      (hc : ∀ᵐ x ∂(volume : Measure E),
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) c : E → ℝ) x = 0) : c = 0 := by
    refine (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).injective ?_; rw [map_zero]
    apply Lp.ext; filter_upwards [hc, Lp.coeFn_zero ℝ 2 volume] with x hx hz
    rw [hz, Pi.zero_apply]; exact hx
  exact ⟨hproj a (hae.mono fun _ h => h.1), hproj b (hae.mono fun _ h => h.2)⟩

/-- **Kernel bridge between real and complexified whole-space Schrödinger operators.**
`realSchrodingerOp δ V : LaplacianH2Space E →L[ℝ] L²(E)` is injective if and only if
`schrodingerPMap δ V` has trivial kernel on `Lp ℂ 2 (volume : Measure E)`. -/
theorem injective_realSchrodingerOp_iff_ker_schrodingerPMap_eq_bot (δ : ℝ) (V : C₀(E, ℝ)) :
    Function.Injective (realSchrodingerOp (E := E) δ V) ↔
      LinearPMap.ker (schrodingerPMap (E := E) δ V) = ⊥ := by
  constructor
  · intro hinj; rw [LinearPMap.ker_eq_bot']; intro ⟨u, hu⟩ hker
    have hu_free : u ∈ (freeSchrodingerPMap (E := E) δ).domain :=
      (schrodingerPMap_domain_eq δ V) ▸ hu
    let v : Lp ℂ 2 (volume : Measure E) := freeSchrodingerPMap δ ⟨u, hu_free⟩
    let h : Lp ℂ 2 (volume : Measure E) := v + ((1 - δ : ℝ) : ℂ) • u
    have huh : -Δ (u : 𝓢'(E, ℂ)) + (1 : ℝ) • (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ)) := by
      have hv_eq : (v : 𝓢'(E, ℂ)) = -Δ (u : 𝓢'(E, ℂ)) + δ • (u : 𝓢'(E, ℂ)) :=
        freeSchrodingerPMap_toTemperedDistribution_apply hu_free
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp only [h, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul, hv_eq,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; module
    let wRe := (negLaplacianAddConstCLE (E := E) zero_lt_one).symm
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.reCLM.compLp h))
    let wIm := (negLaplacianAddConstCLE (E := E) zero_lt_one).symm
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm (Complex.imCLM.compLp h))
    let wReℂ := Complex.ofRealCLM.compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM wRe))
    let wImℂ := Complex.ofRealCLM.compLp
      (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM wIm))
    have hu_split : u = wReℂ + Complex.I • wImℂ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add wReℂ (Complex.I • wImℂ), Lp.coeFn_smul Complex.I wImℂ,
        Complex.ofRealCLM.coeFn_compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM wRe)),
        Complex.ofRealCLM.coeFn_compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM wIm)),
        Complex.reCLM.coeFn_compLp u, Complex.imCLM.coeFn_compLp u] with x hadd hsm hc1 hc2 hre him
      have hxre : (toL2CLM wRe : E → ℝ) x = (u x).re := by
        rw [toL2CLM_symm_neg_laplacian_add_one_re u h huh, coeFn_castLpₗᵢ, hre, Complex.reCLM_apply]
      have hxim : (toL2CLM wIm : E → ℝ) x = (u x).im := by
        rw [toL2CLM_symm_neg_laplacian_add_one_im u h huh, coeFn_castLpₗᵢ, him, Complex.imCLM_apply]
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hc1, hc2, Complex.ofRealCLM_apply,
        Complex.ofRealCLM_apply, coeFn_castLpₗᵢ, coeFn_castLpₗᵢ, hxre, hxim, mul_comm Complex.I,
        Complex.re_add_im]
    obtain ⟨hwRe_mem, hwRe_eq⟩ := schrodingerPMap_ofReal_toL2CLM (E := E) δ V wRe
    obtain ⟨hwIm_mem, hwIm_eq⟩ := schrodingerPMap_ofReal_toL2CLM (E := E) δ V wIm
    have happly : Complex.ofRealCLM.compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (realSchrodingerOp δ V wRe)) +
        Complex.I • Complex.ofRealCLM.compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (realSchrodingerOp δ V wIm)) = 0 := by
      have hsub_dom : (⟨u, hu⟩ : (schrodingerPMap (E := E) δ V).domain) =
          ⟨wReℂ, hwRe_mem⟩ + Complex.I • ⟨wImℂ, hwIm_mem⟩ := Subtype.ext hu_split
      rw [← hwRe_eq, ← hwIm_eq, ← LinearPMap.map_smul, ← LinearPMap.map_add, ← hsub_dom, hker]
    obtain ⟨hre0, him0⟩ := eq_zero_of_ofReal_add_I_smul_eq_zero happly
    have hwRe0 : wRe = 0 := hinj (hre0.trans (map_zero (realSchrodingerOp δ V)).symm)
    have hwIm0 : wIm = 0 := hinj (him0.trans (map_zero (realSchrodingerOp δ V)).symm)
    refine Subtype.ext ?_; change u = 0; rw [hu_split]; dsimp only [wReℂ, wImℂ]
    rw [hwRe0, hwIm0, map_zero, map_zero, ofReal_compLp_eq volume 0, map_zero, smul_zero, add_zero]
  · intro hker u₁ u₂ hu
    obtain ⟨hw_mem, hw_eq⟩ := schrodingerPMap_ofReal_toL2CLM (E := E) δ V (u₁ - u₂)
    rw [show realSchrodingerOp δ V (u₁ - u₂) = 0 from by rw [map_sub, hu, sub_self],
      map_zero, ofReal_compLp_eq volume 0, map_zero] at hw_eq
    have hzero : (⟨Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)
        (toL2CLM (u₁ - u₂))), hw_mem⟩ : (schrodingerPMap δ V).domain) = 0 := by
      rw [LinearPMap.ker_eq_bot'] at hker; exact hker _ hw_eq
    have hL2_0 : Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)
        (toL2CLM (u₁ - u₂))) + Complex.I • Complex.ofRealCLM.compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) 0) = 0 := by
      rw [map_zero, ofReal_compLp_eq volume 0, map_zero, smul_zero, add_zero]
      exact congrArg Subtype.val hzero
    exact sub_eq_zero.mp (toL2CLM_injective ((eq_zero_of_ofReal_add_I_smul_eq_zero
      hL2_0).1.trans (map_zero toL2CLM).symm))

/-- **Fredholm invertibility from essential spectral gap.** Whenever `0 < δ`, `V ∈ C₀(E, ℝ)`, and
`LinearPMap.ker (schrodingerPMap δ V) = ⊥`, the real operator
`realSchrodingerOp δ V : LaplacianH2Space E →L[ℝ] L²(E)` is a continuous linear equivalence. -/
def realSchrodingerCLEOfEssentialGap {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hker : LinearPMap.ker (schrodingerPMap (E := E) δ V) = ⊥) :
    LaplacianH2Space E ≃L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  realSchrodingerCLEOfInjective hδ V
    ((injective_realSchrodingerOp_iff_ker_schrodingerPMap_eq_bot δ V).mpr hker)

/-- Coercing `TauCeti.LaplacianH2Space.realSchrodingerCLEOfEssentialGap` to a continuous linear
map recovers `realSchrodingerOp δ V`. -/
theorem coe_realSchrodingerCLEOfEssentialGap {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hker : LinearPMap.ker (schrodingerPMap (E := E) δ V) = ⊥) :
    (realSchrodingerCLEOfEssentialGap (E := E) hδ V hker : LaplacianH2Space E →L[ℝ] _) =
      realSchrodingerOp δ V :=
  coe_realSchrodingerCLEOfInjective hδ V _

/-- Applying `TauCeti.LaplacianH2Space.realSchrodingerCLEOfEssentialGap` evaluates
`realSchrodingerOp δ V`. -/
theorem realSchrodingerCLEOfEssentialGap_apply {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hker : LinearPMap.ker (schrodingerPMap (E := E) δ V) = ⊥) (u : LaplacianH2Space E) :
    realSchrodingerCLEOfEssentialGap hδ V hker u = realSchrodingerOp δ V u :=
  realSchrodingerCLEOfInjective_apply hδ V _ u

end LaplacianH2Space

/-! ### 6. Base-Case and `δ = 0` vs `δ > 0` Threshold Witnesses -/

section ThresholdWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unshifted threshold witness (`δ = 0`).** On any nontrivial finite-dimensional inner product
space `E` and for every potential `V ∈ C₀(E, ℝ)`, `0` belongs to the real essential spectrum of
`schrodingerPMap 0 V`. -/
theorem zero_mem_realNonDiscreteSpectrum_schrodingerPMap_zero [Nontrivial E] (V : C₀(E, ℝ)) :
    (0 : ℝ) ∈ (schrodingerPMap (E := E) 0 V).realNonDiscreteSpectrum := by
  rw [realNonDiscreteSpectrum_schrodingerPMap]; exact Set.mem_Ici.mpr le_rfl

/-- **Positive-shift essential spectral gap (`δ > 0`).** On any nontrivial finite-dimensional
inner product space `E`, whenever `0 < δ` and `V ∈ C₀(E, ℝ)`, `0` lies outside the real essential
spectrum of `schrodingerPMap δ V`. -/
theorem zero_notMem_realNonDiscreteSpectrum_schrodingerPMap_of_pos [Nontrivial E] {δ : ℝ}
    (hδ : 0 < δ) (V : C₀(E, ℝ)) :
    (0 : ℝ) ∉ (schrodingerPMap (E := E) δ V).realNonDiscreteSpectrum := by
  rw [realNonDiscreteSpectrum_schrodingerPMap]; exact not_le_of_gt hδ

/-- **Zero-potential kernel triviality (`δ > 0, V = 0`).** For `0 < δ`, the complexified free
shifted Laplacian `schrodingerPMap δ 0` has trivial kernel, so `realSchrodingerCLEOfEssentialGap`
applies directly. -/
theorem ker_schrodingerPMap_zero_eq_bot_of_pos {δ : ℝ} (hδ : 0 < δ) :
    LinearPMap.ker (schrodingerPMap (E := E) δ (0 : C₀(E, ℝ))) = ⊥ :=
  (LaplacianH2Space.injective_realSchrodingerOp_iff_ker_schrodingerPMap_eq_bot δ 0).mp
    (LaplacianH2Space.injective_realSchrodingerOp_zero hδ)

end ThresholdWitnesses

end TauCeti
