/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesOperators
public import Mathlib.Analysis.Fourier.Notation
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Function.Lp.Subtype
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Half-Space Causality and Multiplier Calculus for `L²` Fourier Multipliers

Establishes the analytic foundation for the half-space Bogovskii right inverse:
1. One-sided exponential kernel `1_{(0,∞)}(t) exp(-ρ t)` and its Fourier transform
   `(2πi τ₀ + ρ)⁻¹`.
2. Half-space causality: any `L^∞` Fourier multiplier of the form
   `(2πi ξ.fst + 2π ‖ξ.snd‖)⁻¹ * S(ξ.snd)` preserves functions supported in the upper
   half-space `normalHalfSpace 0`.
3. `L²` Fourier transform of translations, weak line derivatives of real parts of `L²`
   Fourier multipliers, and Parseval sum-of-squares bounds.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap Distributions
  Convolution Real LineDeriv
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap FourierTransform

namespace TauCeti.PDE

/-! ### Section 1: 1D Causal Exponential Kernel -/

section CausalKernel

private def oneSidedExp (ρ : ℝ) (t : ℝ) : ℂ :=
  if 0 < t then Complex.exp (-(ρ : ℂ) * (t : ℂ)) else 0

private lemma oneSidedExp_eq_indicator (ρ : ℝ) :
    oneSidedExp ρ =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => Complex.exp (-(ρ : ℂ) * (t : ℂ))) := by
  ext t
  by_cases ht : 0 < t <;> simp [oneSidedExp, ht]

private lemma integrable_oneSidedExp {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (oneSidedExp ρ) volume := by
  rw [oneSidedExp_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
  have hnorm : IntegrableOn (fun t : ℝ => Real.exp ((-ρ) * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine hnorm.mono'
    (((measurable_const.mul Complex.measurable_ofReal).cexp).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_)
  rw [Complex.norm_exp]
  have hre : (-(ρ : ℂ) * (t : ℂ)).re = (-ρ) * t := by simp
  rw [hre]

private lemma fourier_oneSidedExp {ρ : ℝ} (hρ : 0 < ρ) (τ₀ : ℝ) :
    𝓕 (oneSidedExp ρ) τ₀ = (2 * (π : ℂ) * Complex.I * (τ₀ : ℂ) + (ρ : ℂ))⁻¹ := by
  rw [Real.fourier_eq']
  have hfg : (fun t : ℝ =>
        Complex.exp (((-2 * π * ⟪t, τ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) • oneSidedExp ρ t) =
      (Ioi (0 : ℝ)).indicator
        (fun t : ℝ => Complex.exp ((-(ρ : ℂ) - 2 * (π : ℂ) * Complex.I * (τ₀ : ℂ)) * t)) := by
    ext t
    by_cases ht : 0 < t
    · simp only [oneSidedExp, ht, ↓reduceIte, indicator_of_mem (mem_Ioi.2 ht), smul_eq_mul,
        ← Complex.exp_add]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    · simp [oneSidedExp, ht]
  rw [hfg, integral_indicator measurableSet_Ioi]
  have hre : (-(ρ : ℂ) - 2 * (π : ℂ) * Complex.I * (τ₀ : ℂ)).re = -ρ := by simp
  rw [integral_exp_mul_complex_Ioi (by rw [hre]; linarith)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : (2 * (π : ℂ) * Complex.I * (τ₀ : ℂ) + (ρ : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hne' : -(ρ : ℂ) - 2 * (π : ℂ) * Complex.I * (τ₀ : ℂ) ≠ 0 := by
    intro h0
    apply hne
    linear_combination -h0
  field_simp
  ring

private lemma testFunction_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (f : 𝓓(U, ℝ)) {x : E} (hx : x ∉ (U : Set E)) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (f.tsupport_subset h)

private lemma oneSidedExp_conv_vanishes (ρ : ℝ)
    (a : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) {t : ℝ} (ht : t ≤ 0) :
    (oneSidedExp ρ ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y : ℝ => (a y : ℂ))) t = 0 := by
  rw [convolution_def]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  by_cases hs : 0 < s
  · have hts : t - s ∉ (Set.Ioi (0 : ℝ)) := by simp only [mem_Ioi, not_lt]; linarith
    have ha0 : a (t - s) = 0 := testFunction_eq_zero_of_notMem a hts
    simp [ha0]
  · simp [oneSidedExp, hs]

private lemma integral_oneSidedExp_fourier_eq_zero {ρ : ℝ} (hρ : 0 < ρ)
    (a : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (c : 𝓓(⟨Set.Iio (0 : ℝ), isOpen_Iio⟩, ℝ)) :
    ∫ τ₀ : ℝ, (2 * (π : ℂ) * Complex.I * (τ₀ : ℂ) + (ρ : ℂ))⁻¹ *
        ⟪𝓕 (fun y : ℝ => (c y : ℂ)) τ₀, 𝓕 (fun y : ℝ => (a y : ℂ)) τ₀⟫_ℂ = 0 := by
  let aC : ℝ → ℂ := fun y => (a y : ℂ)
  let cC : ℝ → ℂ := fun y => (c y : ℂ)
  have ha_cont : Continuous aC := Complex.continuous_ofReal.comp a.continuous
  have hc_cont : Continuous cC := Complex.continuous_ofReal.comp c.continuous
  have ha_supp : HasCompactSupport aC := a.hasCompactSupport.comp_left Complex.ofReal_zero
  have hc_supp : HasCompactSupport cC := c.hasCompactSupport.comp_left Complex.ofReal_zero
  have ha_int : Integrable aC volume := ha_cont.integrable_of_hasCompactSupport ha_supp
  have hc_int : Integrable cC volume := hc_cont.integrable_of_hasCompactSupport hc_supp
  have ha_lp : MemLp aC 2 volume := ha_cont.memLp_of_hasCompactSupport ha_supp
  have hc_lp : MemLp cC 2 volume := hc_cont.memLp_of_hasCompactSupport hc_supp
  have hk_int : Integrable (oneSidedExp ρ) volume := integrable_oneSidedExp hρ
  let h : ℝ → ℂ := oneSidedExp ρ ⋆[ContinuousLinearMap.mul ℂ ℂ] aC
  have hh_e1 : MemLp h 1 volume :=
    hk_int.memLp_convolution (ContinuousLinearMap.mul ℂ ℂ) (memLp_one_iff_integrable.2 ha_int)
      le_rfl
  have hh_int : Integrable h volume := memLp_one_iff_integrable.1 hh_e1
  have hh_lp : MemLp h 2 volume :=
    hk_int.memLp_convolution (ContinuousLinearMap.mul ℂ ℂ) ha_lp (by norm_num)
  have hfh : ∀ τ₀ : ℝ, 𝓕 h τ₀ =
      (2 * (π : ℂ) * Complex.I * (τ₀ : ℂ) + (ρ : ℂ))⁻¹ * 𝓕 aC τ₀ := fun τ₀ => by
    rw [Real.fourier_mul_convolution_eq hk_int ha_int, fourier_oneSidedExp hρ]
  have hinner_eq :
      ∫ τ₀ : ℝ, (2 * (π : ℂ) * Complex.I * (τ₀ : ℂ) + (ρ : ℂ))⁻¹ *
          ⟪𝓕 cC τ₀, 𝓕 aC τ₀⟫_ℂ =
        ⟪𝓕 (hc_lp.toLp cC), 𝓕 (hh_lp.toLp h)⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hc_int.coeFn_fourier_toLp hc_lp, hh_int.coeFn_fourier_toLp hh_lp] with τ₀ h1 h2
    rw [h1, h2, hfh τ₀]
    simp only [RCLike.inner_apply]
    ring
  rw [hinner_eq, Lp.inner_fourier_eq, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hc_lp.coeFn_toLp, hh_lp.coeFn_toLp] with t hct hht
  rw [hct, hht]
  by_cases ht : t ≤ 0
  · have hh0 : h t = 0 := oneSidedExp_conv_vanishes ρ a ht
    simp [hh0]
  · have hc0 : c t = 0 := testFunction_eq_zero_of_notMem c (by simp [not_lt.2 (le_of_not_ge ht)])
    simp [cC, hc0]

end CausalKernel

/-! ### Section 2: Half-Space Causality for Fourier Multipliers -/

section HalfSpaceCausality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma fourier_prod_testFunction {U : Opens ℝ} (a : 𝓓(U, ℝ))
    (b : 𝓓((⊤ : Opens E), ℝ)) (ξ : WithLp 2 (ℝ × E)) :
    𝓕 (fun x : WithLp 2 (ℝ × E) => (a x.fst : ℂ) * (b x.snd : ℂ)) ξ =
      𝓕 (fun t : ℝ => (a t : ℂ)) ξ.fst * 𝓕 (fun y : E => (b y : ℂ)) ξ.snd := by
  rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
  have hmp := WithLp.volume_preserving_ofLp ℝ E
  have h1 : ∫ x : WithLp 2 (ℝ × E),
        Complex.exp (((-2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          ((a x.fst : ℂ) * (b x.snd : ℂ)) =
      ∫ p : ℝ × E,
        (Complex.exp (((-2 * π * ⟪p.1, ξ.fst⟫_ℝ : ℝ) : ℂ) * Complex.I) • (a p.1 : ℂ)) *
        (Complex.exp (((-2 * π * ⟪p.2, ξ.snd⟫_ℝ : ℝ) : ℂ) * Complex.I) • (b p.2 : ℂ)) := by
    have hme := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toHomeomorph
      |>.toMeasurableEquiv.measurableEmbedding
    rw [← hmp.integral_comp hme]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hinner : ⟪x, ξ⟫_ℝ = ⟪x.fst, ξ.fst⟫_ℝ + ⟪x.snd, ξ.snd⟫_ℝ :=
      WithLp.prod_inner_apply x ξ
    simp only [smul_eq_mul, hinner, WithLp.ofLp_fst, WithLp.ofLp_snd]
    have hexp :
        Complex.exp (((-2 * π * (⟪x.fst, ξ.fst⟫_ℝ + ⟪x.snd, ξ.snd⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-2 * π * ⟪x.fst, ξ.fst⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-2 * π * ⟪x.snd, ξ.snd⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  rw [h1, Measure.volume_eq_prod]
  exact integral_prod_mul
    (fun t : ℝ => Complex.exp (((-2 * π * ⟪t, ξ.fst⟫_ℝ : ℝ) : ℂ) * Complex.I) • (a t : ℂ))
    (fun y : E => Complex.exp (((-2 * π * ⟪y, ξ.snd⟫_ℝ : ℝ) : ℂ) * Complex.I) • (b y : ℂ))

private def testToComplexLp (V : Opens (ℝ × E)) :
    𝓓(V, ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E))) :=
  ((Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.ofLp 2 (ℝ × E))
      (WithLp.volume_preserving_ofLp ℝ E)).toContinuousLinearMap.restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLpL 2 (volume : Measure (ℝ × E))).comp
      (TestFunction.ambientToLp ℝ 2 (volume : Measure (ℝ × E))))

private lemma coeFn_testToComplexLp (V : Opens (ℝ × E)) (f : 𝓓(V, ℝ)) :
    (testToComplexLp V f : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] fun x => (f (x.fst, x.snd) : ℂ) := by
  have h1 := Lp.coeFn_compMeasurePreserving
    (Complex.ofRealCLM.compLpL 2 (volume : Measure (ℝ × E))
      (TestFunction.ambientToLp ℝ 2 (volume : Measure (ℝ × E)) f))
    (WithLp.volume_preserving_ofLp ℝ E)
  have h2 := (WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae_eq_comp
    (Complex.ofRealCLM.coeFn_compLpL (μ := (volume : Measure (ℝ × E)))
      (TestFunction.ambientToLp ℝ 2 (volume : Measure (ℝ × E)) f))
  have h3 := (WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae_eq_comp
    (TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure (ℝ × E))) f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have h0 : testToComplexLp V f =
      Lp.compMeasurePreserving (@WithLp.ofLp 2 (ℝ × E))
        (WithLp.volume_preserving_ofLp ℝ E)
        (Complex.ofRealCLM.compLpL 2 (volume : Measure (ℝ × E))
          (TestFunction.ambientToLp ℝ 2 (volume : Measure (ℝ × E)) f)) := rfl
  rw [h0, hx1]
  exact hx2.trans (congrArg Complex.ofReal hx3)

private abbrev posOpen (F : Type*) [TopologicalSpace F] : Opens (ℝ × F) :=
  ⟨Set.Ioi (0 : ℝ) ×ˢ Set.univ, isOpen_Ioi.prod isOpen_univ⟩

private abbrev negOpen (F : Type*) [TopologicalSpace F] : Opens (ℝ × F) :=
  ⟨Set.Iio (0 : ℝ) ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ⟩

private lemma denseRange_testToLp_comap (V : Opens (ℝ × E)) :
    DenseRange (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2
      (volume.comap (Subtype.val : V → ℝ × E)) :
        𝓓(V, ℝ) →L[ℝ] Lp ℝ 2 (volume.comap (Subtype.val : V → ℝ × E))) := by
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  exact TestFunction.denseRange_toLp (n := (⊤ : ℕ∞)) ENNReal.ofNat_ne_top

private lemma testToComplexLp_eq_lift_toLp (V : Opens (ℝ × E)) (f : 𝓓(V, ℝ)) :
    testToComplexLp V f =
      ((Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.ofLp 2 (ℝ × E))
          (WithLp.volume_preserving_ofLp ℝ E)).toContinuousLinearMap.restrictScalars ℝ)
        (Complex.ofRealCLM.compLpL 2 (volume : Measure (ℝ × E))
          (Lp.extendByZeroComapₗᵢ ℝ (volume : Measure (ℝ × E)) V.isOpen.measurableSet
            (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2
              (volume.comap (Subtype.val : V → ℝ × E)) f))) := by
  apply congrArg
    ((Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.ofLp 2 (ℝ × E))
      (WithLp.volume_preserving_ofLp ℝ E)).toContinuousLinearMap.restrictScalars ℝ)
  apply congrArg (Complex.ofRealCLM.compLpL 2 (volume : Measure (ℝ × E)))
  apply Lp.ext
  have h1 := TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure (ℝ × E))) f
  have h2 := Lp.coeFn_extendByZeroComapₗᵢ (𝕜 := ℝ) (μ := (volume : Measure (ℝ × E)))
    V.isOpen.measurableSet
    (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2 (volume.comap (Subtype.val : V → ℝ × E)) f)
  have h3 := TestFunction.coeFn_toLp (n := (⊤ : ℕ∞)) (F := ℝ) (p := 2)
    (μ := volume.comap (Subtype.val : V → ℝ × E)) f
  have h3' : ∀ᵐ p ∂volume, p ∈ (V : Set (ℝ × E)) →
      ∀ (hp : p ∈ (V : Set (ℝ × E))),
        (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2
          (volume.comap (Subtype.val : V → ℝ × E)) f) ⟨p, hp⟩ = f p := by
    have hmap : ∀ᵐ p ∂volume.restrict (V : Set (ℝ × E)),
        ∀ (hp : p ∈ (V : Set (ℝ × E))),
          (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2
            (volume.comap (Subtype.val : V → ℝ × E)) f) ⟨p, hp⟩ = f p :=
      (ae_restrict_iff_subtype V.isOpen.measurableSet).2
        (h3.mono fun x hx _ => hx)
    rw [ae_restrict_iff' V.isOpen.measurableSet] at hmap
    exact hmap
  filter_upwards [h1, h2, h3'] with p hp1 hp2 hp3
  change ((TestFunction.ambientToLp ℝ 2 (volume : Measure (ℝ × E)) f : Lp ℝ 2 volume) :
      ℝ × E → ℝ) p =
    (Lp.extendByZeroComapₗᵢ ℝ (volume : Measure (ℝ × E)) V.isOpen.measurableSet
      (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2
        (volume.comap (Subtype.val : V → ℝ × E)) f) : ℝ × E → ℝ) p
  rw [hp1, hp2]
  by_cases hmem : p ∈ (V : Set (ℝ × E))
  · have hval : (⟨p, hmem⟩ : V).val = p := rfl
    rw [← hval, Subtype.val_injective.extend_apply]
    exact (hp3 hmem hmem).symm
  · rw [Function.extend_apply' _ _ _ (fun ⟨q, hqp⟩ => hmem (hqp ▸ q.property)), Pi.zero_apply]
    exact testFunction_eq_zero_of_notMem f hmem

private lemma inner_fourierMultiplierCLM_tensor_eq_zero [Nontrivial E]
    (m : Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (S : E → ℂ)
    (hm : ∀ᵐ ξ ∂(volume : Measure (WithLp 2 (ℝ × E))),
      ξ.snd ≠ 0 → m ξ = (2 * (π : ℂ) * Complex.I * (ξ.fst : ℂ) + 2 * (π : ℂ) * (‖ξ.snd‖ : ℂ))⁻¹ *
        S ξ.snd)
    (a : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) (b : 𝓓((⊤ : Opens E), ℝ))
    (c : 𝓓(⟨Set.Iio (0 : ℝ), isOpen_Iio⟩, ℝ)) (d : 𝓓((⊤ : Opens E), ℝ)) :
    ⟪testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c),
      Lp.fourierMultiplierCLM ℂ m
        (testToComplexLp (posOpen E) (TestFunction.prodSMulCLM b subset_rfl a))⟫_ℂ = 0 := by
  let Fpos : WithLp 2 (ℝ × E) → ℂ := fun x => (a x.fst : ℂ) * (b x.snd : ℂ)
  let Fneg : WithLp 2 (ℝ × E) → ℂ := fun x => (c x.fst : ℂ) * (d x.snd : ℂ)
  have hFpos_eq : (testToComplexLp (posOpen E) (TestFunction.prodSMulCLM b subset_rfl a) :
      WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] Fpos := by
    filter_upwards [coeFn_testToComplexLp (posOpen E) (TestFunction.prodSMulCLM b subset_rfl a)]
      with x hx
    rw [hx, TestFunction.prodSMulCLM_apply]
    simp [Fpos, mul_comm]
  have hFneg_eq : (testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c) :
      WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume] Fneg := by
    filter_upwards [coeFn_testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c)]
      with x hx
    rw [hx, TestFunction.prodSMulCLM_apply]
    simp [Fneg, mul_comm]
  have hFpos_cont : Continuous Fpos :=
    (Complex.continuous_ofReal.comp (a.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst)).mul
    (Complex.continuous_ofReal.comp (b.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd))
  have hFneg_cont : Continuous Fneg :=
    (Complex.continuous_ofReal.comp (c.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst)).mul
    (Complex.continuous_ofReal.comp (d.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd))
  have hFpos_supp : HasCompactSupport Fpos := by
    have hK : IsCompact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E) ⁻¹'
        (tsupport (a : ℝ → ℝ) ×ˢ tsupport (b : E → ℝ))) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toHomeomorph.isCompact_preimage.2
        (a.hasCompactSupport.prod b.hasCompactSupport)
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
    simp only [Function.mem_support, Fpos, mul_ne_zero_iff, Complex.ofReal_ne_zero] at hx
    exact ⟨subset_tsupport _ hx.1, subset_tsupport _ hx.2⟩
  have hFneg_supp : HasCompactSupport Fneg := by
    have hK : IsCompact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E) ⁻¹'
        (tsupport (c : ℝ → ℝ) ×ˢ tsupport (d : E → ℝ))) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toHomeomorph.isCompact_preimage.2
        (c.hasCompactSupport.prod d.hasCompactSupport)
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
    simp only [Function.mem_support, Fneg, mul_ne_zero_iff, Complex.ofReal_ne_zero] at hx
    exact ⟨subset_tsupport _ hx.1, subset_tsupport _ hx.2⟩
  have hFpos_int : Integrable Fpos volume := hFpos_cont.integrable_of_hasCompactSupport hFpos_supp
  have hFneg_int : Integrable Fneg volume := hFneg_cont.integrable_of_hasCompactSupport hFneg_supp
  have hFpos_lp : MemLp Fpos 2 volume := hFpos_cont.memLp_of_hasCompactSupport hFpos_supp
  have hFneg_lp : MemLp Fneg 2 volume := hFneg_cont.memLp_of_hasCompactSupport hFneg_supp
  have hFpos_toLp : testToComplexLp (posOpen E) (TestFunction.prodSMulCLM b subset_rfl a) =
      hFpos_lp.toLp Fpos := Lp.ext (hFpos_eq.trans hFpos_lp.coeFn_toLp.symm)
  have hFneg_toLp : testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c) =
      hFneg_lp.toLp Fneg := Lp.ext (hFneg_eq.trans hFneg_lp.coeFn_toLp.symm)
  rw [Lp.inner_fourierMultiplierCLM_apply]
  have hstep1 :
      ∫ ξ : WithLp 2 (ℝ × E),
          m ξ * ⟪(𝓕 (testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c)) :
            Lp ℂ 2 volume) ξ,
          (𝓕 (testToComplexLp (posOpen E) (TestFunction.prodSMulCLM b subset_rfl a)) :
            Lp ℂ 2 volume) ξ⟫_ℂ =
        ∫ ξ : WithLp 2 (ℝ × E),
          m ξ * (⟪𝓕 (fun t : ℝ => (c t : ℂ)) ξ.fst, 𝓕 (fun t : ℝ => (a t : ℂ)) ξ.fst⟫_ℂ *
            ⟪𝓕 (fun y : E => (d y : ℂ)) ξ.snd, 𝓕 (fun y : E => (b y : ℂ)) ξ.snd⟫_ℂ) := by
    refine integral_congr_ae ?_
    rw [hFpos_toLp, hFneg_toLp]
    filter_upwards [hFneg_int.coeFn_fourier_toLp hFneg_lp, hFpos_int.coeFn_fourier_toLp hFpos_lp]
      with ξ h1 h2
    rw [h1, h2, fourier_prod_testFunction a b ξ, fourier_prod_testFunction c d ξ]
    simp only [RCLike.inner_apply, map_mul]
    ring
  rw [hstep1]
  have hint_full : Integrable (fun ξ : WithLp 2 (ℝ × E) =>
      m ξ * (⟪𝓕 (fun t : ℝ => (c t : ℂ)) ξ.fst, 𝓕 (fun t : ℝ => (a t : ℂ)) ξ.fst⟫_ℂ *
        ⟪𝓕 (fun y : E => (d y : ℂ)) ξ.snd, 𝓕 (fun y : E => (b y : ℂ)) ξ.snd⟫_ℂ)) volume := by
    have hprod_int : Integrable (fun ξ : WithLp 2 (ℝ × E) =>
        m ξ * ⟪(𝓕 (testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c)) :
          Lp ℂ 2 volume) ξ,
        (𝓕 (testToComplexLp (posOpen E) (TestFunction.prodSMulCLM b subset_rfl a)) :
          Lp ℂ 2 volume) ξ⟫_ℂ) volume := by
      have h1 : Integrable (fun ξ : WithLp 2 (ℝ × E) =>
          ⟪(𝓕 (testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c)) :
            Lp ℂ 2 volume) ξ,
          (𝓕 (testToComplexLp (posOpen E) (TestFunction.prodSMulCLM b subset_rfl a)) :
            Lp ℂ 2 volume) ξ⟫_ℂ) volume := L2.integrable_inner _ _
      have hm_bd : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ ‖m‖ := by
        have htop : eLpNorm (m : WithLp 2 (ℝ × E) → ℂ) ∞ volume =
            eLpNormEssSup (m : WithLp 2 (ℝ × E) → ℂ) volume :=
          eLpNorm_exponent_top (Lp.aestronglyMeasurable m)
        have hlt : eLpNormEssSup (m : WithLp 2 (ℝ × E) → ℂ) volume ≠ ⊤ :=
          htop ▸ (Lp.memLp m).eLpNorm_lt_top.ne
        filter_upwards [ae_le_eLpNormEssSup (f := (m : WithLp 2 (ℝ × E) → ℂ)) (μ := volume)]
          with ξ hξ
        rw [Lp.norm_def, htop]
        simpa using ENNReal.toReal_mono hlt hξ
      refine (h1.norm.const_mul ‖m‖).mono'
        ((Lp.aestronglyMeasurable m).mul h1.aestronglyMeasurable) ?_
      filter_upwards [hm_bd] with ξ hξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
    refine hprod_int.congr ?_
    rw [hFpos_toLp, hFneg_toLp]
    filter_upwards [hFneg_int.coeFn_fourier_toLp hFneg_lp, hFpos_int.coeFn_fourier_toLp hFpos_lp]
      with ξ h1 h2
    rw [h1, h2, fourier_prod_testFunction a b ξ, fourier_prod_testFunction c d ξ]
    simp only [RCLike.inner_apply, map_mul]
    ring
  have hmp := WithLp.volume_preserving_toLp ℝ E
  have hme := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph
    |>.toMeasurableEquiv.measurableEmbedding
  rw [← hmp.integral_comp hme]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hint_prod : Integrable (fun p : ℝ × E =>
      m (WithLp.toLp 2 p) *
        (⟪𝓕 (fun t : ℝ => (c t : ℂ)) p.1, 𝓕 (fun t : ℝ => (a t : ℂ)) p.1⟫_ℂ *
          ⟪𝓕 (fun y : E => (d y : ℂ)) p.2, 𝓕 (fun y : E => (b y : ℂ)) p.2⟫_ℂ))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb hme).2 hint_full
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  have hm_prod : ∀ᵐ p ∂(volume.prod (volume : Measure E)),
      p.2 ≠ 0 → m (WithLp.toLp 2 p) =
        (2 * (π : ℂ) * Complex.I * (p.1 : ℂ) + 2 * (π : ℂ) * (‖p.2‖ : ℂ))⁻¹ * S p.2 := by
    rw [← Measure.volume_eq_prod]
    exact hmp.quasiMeasurePreserving.ae hm
  have hm_fib : ∀ᵐ ξ' ∂(volume : Measure E), ∀ᵐ τ₀ ∂(volume : Measure ℝ),
      ξ' ≠ 0 → m (WithLp.toLp 2 (τ₀, ξ')) =
        (2 * (π : ℂ) * Complex.I * (τ₀ : ℂ) + 2 * (π : ℂ) * (‖ξ'‖ : ℂ))⁻¹ * S ξ' :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure E))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hm_prod)
  have hne0 : ∀ᵐ ξ' ∂(volume : Measure E), ξ' ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (0 : E)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hm_fib, hne0] with ξ' hfib hξ'
  have hρ : 0 < 2 * π * ‖ξ'‖ := by
    have : 0 < ‖ξ'‖ := norm_pos_iff.2 hξ'
    positivity
  have heq : ∫ τ₀ : ℝ,
      m (WithLp.toLp 2 (τ₀, ξ')) *
        (⟪𝓕 (fun t : ℝ => (c t : ℂ)) τ₀, 𝓕 (fun t : ℝ => (a t : ℂ)) τ₀⟫_ℂ *
          ⟪𝓕 (fun y : E => (d y : ℂ)) ξ', 𝓕 (fun y : E => (b y : ℂ)) ξ'⟫_ℂ) =
      (S ξ' * ⟪𝓕 (fun y : E => (d y : ℂ)) ξ', 𝓕 (fun y : E => (b y : ℂ)) ξ'⟫_ℂ) *
      ∫ τ₀ : ℝ, (2 * (π : ℂ) * Complex.I * (τ₀ : ℂ) + ((2 * π * ‖ξ'‖ : ℝ) : ℂ))⁻¹ *
        ⟪𝓕 (fun t : ℝ => (c t : ℂ)) τ₀, 𝓕 (fun t : ℝ => (a t : ℂ)) τ₀⟫_ℂ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hfib] with τ₀ hτ
    rw [hτ hξ']
    push_cast
    ring
  rw [heq, integral_oneSidedExp_fourier_eq_zero hρ a c, mul_zero]
  rfl

/-- **Half-space causality**: if an `L^∞` Fourier multiplier `m` factors a.e. as
`(2πi ξ.fst + 2π ‖ξ.snd‖)⁻¹ * S(ξ.snd)` for `ξ.snd ≠ 0`, and `u₀ ∈ L²` vanishes a.e. outside
`normalHalfSpace 0`, then `Re(T_m u₀)` also vanishes a.e. outside `normalHalfSpace 0`. -/
theorem fourierMultiplierCLM_re_vanishes_off_normalHalfSpace [Nontrivial E]
    (m : Lp ℂ ∞ (volume : Measure (WithLp 2 (ℝ × E))))
    (S : E → ℂ)
    (hm : ∀ᵐ ξ ∂(volume : Measure (WithLp 2 (ℝ × E))),
      ξ.snd ≠ 0 → m ξ = (2 * (π : ℂ) * Complex.I * (ξ.fst : ℂ) + 2 * (π : ℂ) * (‖ξ.snd‖ : ℂ))⁻¹ *
        S ξ.snd)
    (u₀ : Lp ℝ 2 (volume : Measure (WithLp 2 (ℝ × E))))
    (hu₀ : ∀ᵐ x ∂volume, x ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) → u₀ x = 0) :
    ∀ᵐ x ∂volume, x ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) →
      (Complex.reCLM.compLpL 2 volume
        (Lp.fourierMultiplierCLM ℂ m (Complex.ofRealCLM.compLpL 2 volume u₀))) x = 0 := by
  let uC : Lp ℂ 2 volume := Complex.ofRealCLM.compLpL 2 volume u₀
  let Tu : Lp ℂ 2 volume := Lp.fourierMultiplierCLM ℂ m uC
  let w : Lp ℝ 2 volume := Complex.reCLM.compLpL 2 volume Tu
  let μPos : Measure (posOpen E) := volume.comap (Subtype.val : posOpen E → ℝ × E)
  let μNeg : Measure (negOpen E) := volume.comap (Subtype.val : negOpen E → ℝ × E)
  let liftPos : Lp ℝ 2 μPos →L[ℝ] Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E))) :=
    ((Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.ofLp 2 (ℝ × E))
        (WithLp.volume_preserving_ofLp ℝ E)).toContinuousLinearMap.restrictScalars ℝ).comp
      ((Complex.ofRealCLM.compLpL 2 (volume : Measure (ℝ × E))).comp
        (Lp.extendByZeroComapₗᵢ ℝ (volume : Measure (ℝ × E))
          (posOpen E).isOpen.measurableSet).toContinuousLinearMap)
  have huC_range : ∃ v : Lp ℝ 2 μPos, liftPos v = uC := by
    let u0_prod : Lp ℝ 2 (volume : Measure (ℝ × E)) :=
      Lp.compMeasurePreservingₗᵢ ℝ (@WithLp.toLp 2 (ℝ × E))
        (WithLp.volume_preserving_toLp ℝ E) u₀
    have hu0_compl : (u0_prod : ℝ × E → ℝ) =ᵐ[volume.restrict (posOpen E : Set (ℝ × E))ᶜ] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' (posOpen E).isOpen.measurableSet.compl]
      have h1 := Lp.coeFn_compMeasurePreserving u₀ (WithLp.volume_preserving_toLp ℝ E)
      have h2 := (WithLp.volume_preserving_toLp ℝ E).quasiMeasurePreserving.ae hu₀
      filter_upwards [h1, h2] with p hp1 hp2 hpnot
      change (Lp.compMeasurePreserving (@WithLp.toLp 2 (ℝ × E))
        (WithLp.volume_preserving_toLp ℝ E) u₀) p = 0
      rw [hp1]
      apply hp2
      intro hmem
      exact hpnot ⟨(mem_normalHalfSpace 0 _).1 hmem, trivial⟩
    refine ⟨Lp.restrictComapCLM ℝ (volume : Measure (ℝ × E)) 2
        (posOpen E).isOpen.measurableSet u0_prod, ?_⟩
    have hext : Lp.extendByZeroComapₗᵢ ℝ (volume : Measure (ℝ × E))
          (posOpen E).isOpen.measurableSet
        (Lp.restrictComapCLM ℝ (volume : Measure (ℝ × E)) 2
          (posOpen E).isOpen.measurableSet u0_prod) = u0_prod :=
      Lp.extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero
        (posOpen E).isOpen.measurableSet hu0_compl
    simp only [liftPos, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.coe_restrictScalars', hext]
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving
      (Complex.ofRealCLM.compLpL 2 (volume : Measure (ℝ × E)) u0_prod)
      (WithLp.volume_preserving_ofLp ℝ E)
    have h2 := (WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae_eq_comp
      (Complex.ofRealCLM.coeFn_compLpL (μ := (volume : Measure (ℝ × E))) u0_prod)
    have h3 := (WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving u₀ (WithLp.volume_preserving_toLp ℝ E))
    have h4 := Complex.ofRealCLM.coeFn_compLpL (μ := volume) u₀
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    change (Lp.compMeasurePreserving (@WithLp.ofLp 2 (ℝ × E))
      (WithLp.volume_preserving_ofLp ℝ E) _) x = uC x
    have hx3' : u0_prod (@WithLp.ofLp 2 (ℝ × E) x) = u₀ x := hx3
    rw [hx1, hx2, Function.comp_apply, hx3', hx4]
  obtain ⟨v₀, hv₀⟩ := huC_range
  -- Step 1: For every negative tensor test function `c ⊗ d`, `⟪c ⊗ d, T_m uC⟫ = 0`.
  have hneg_tensor : ∀ (c : 𝓓(⟨Set.Iio (0 : ℝ), isOpen_Iio⟩, ℝ)) (d : 𝓓((⊤ : Opens E), ℝ)),
      ⟪testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c), Tu⟫_ℂ = 0 := by
    intro c d
    let L_lp : Lp ℝ 2 μPos →L[ℝ] ℂ :=
      ((innerSL ℂ (testToComplexLp (negOpen E)
          (TestFunction.prodSMulCLM d subset_rfl c))).restrictScalars ℝ).comp
        (((Lp.fourierMultiplierCLM ℂ m).restrictScalars ℝ).comp liftPos)
    have hL_zero : L_lp = 0 := by
      have hL_test : L_lp.comp (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2 μPos) = 0 := by
        refine TestFunction.ext_prodSMulCLM (Ω := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩)
          (O := (⊤ : Opens E)) (V := posOpen E) rfl fun b a => ?_
        have hlift := (testToComplexLp_eq_lift_toLp (posOpen E)
          (TestFunction.prodSMulCLM b subset_rfl a)).symm
        change ⟪testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c),
          Lp.fourierMultiplierCLM ℂ m
            (liftPos (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2 μPos
              (TestFunction.prodSMulCLM b subset_rfl a)))⟫_ℂ = 0
        have hlift' : liftPos (TestFunction.toLp (n := (⊤ : ℕ∞)) (F := ℝ) 2 μPos
              (TestFunction.prodSMulCLM b subset_rfl a)) =
            testToComplexLp (posOpen E) (TestFunction.prodSMulCLM b subset_rfl a) := hlift
        rw [hlift']
        exact inner_fourierMultiplierCLM_tensor_eq_zero m S hm a b c d
      ext v
      refine (denseRange_testToLp_comap (posOpen E)).induction_on v
        (isClosed_eq L_lp.continuous continuous_const) fun f => ?_
      exact congrArg (fun T => T f) hL_test
    have hv := congrArg (fun T => T v₀) hL_zero
    simpa [L_lp, hv₀, Tu] using hv
  -- Step 2: By tensor density on `negOpen E`, `⟪g, T_m uC⟫ = 0` for all `g : 𝓓(negOpen E, ℝ)`.
  have hneg_test : ∀ g : 𝓓(negOpen E, ℝ),
      ⟪testToComplexLp (negOpen E) g, Tu⟫_ℂ = 0 := by
    have hstar : (((innerSL ℂ Tu).restrictScalars ℝ).comp (testToComplexLp (negOpen E))) = 0 := by
      refine TestFunction.ext_prodSMulCLM (Ω := ⟨Set.Iio (0 : ℝ), isOpen_Iio⟩)
        (O := (⊤ : Opens E)) (V := negOpen E) rfl fun d c => ?_
      change ⟪Tu, testToComplexLp (negOpen E) (TestFunction.prodSMulCLM d subset_rfl c)⟫_ℂ = 0
      rw [← inner_conj_symm, hneg_tensor c d, map_zero]
    intro g
    have h0 : ⟪Tu, testToComplexLp (negOpen E) g⟫_ℂ = 0 := congrArg (fun T => T g) hstar
    rw [← inner_conj_symm, h0, map_zero]
  -- Step 3: Restrict `w = Re(Tu)` to `negOpen E` and show it is orthogonal to all `Lp ℝ 2 μNeg`.
  let w_prod : Lp ℝ 2 (volume : Measure (ℝ × E)) :=
    Lp.compMeasurePreservingₗᵢ ℝ (@WithLp.toLp 2 (ℝ × E))
      (WithLp.volume_preserving_toLp ℝ E) w
  let w_neg : Lp ℝ 2 μNeg :=
    Lp.restrictComapCLM ℝ (volume : Measure (ℝ × E)) 2 (negOpen E).isOpen.measurableSet w_prod
  have hw_neg_zero : w_neg = 0 := by
    have hinner0 : ∀ z : Lp ℝ 2 μNeg, ⟪z, w_neg⟫_ℝ = 0 := by
      intro z
      refine (denseRange_testToLp_comap (negOpen E)).induction_on z
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun g => ?_
      have hre0 : (⟪testToComplexLp (negOpen E) g, Tu⟫_ℂ).re = 0 := by
        rw [hneg_test g, Complex.zero_re]
      rw [← hre0]
      have h1 : (⟪testToComplexLp (negOpen E) g, Tu⟫_ℂ).re =
          ∫ x : WithLp 2 (ℝ × E), (g (x.fst, x.snd)) * w x := by
        rw [L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_testToComplexLp (negOpen E) g,
          Complex.reCLM.coeFn_compLpL (μ := volume) Tu] with x hxg hxw
        have hxw' : w x = (Tu x).re := hxw
        simp only [Complex.reCLM_apply, RCLike.inner_apply, hxg, hxw', Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
      rw [h1]
      have hmp := WithLp.volume_preserving_toLp ℝ E
      have hme := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph
        |>.toMeasurableEquiv.measurableEmbedding
      rw [← hmp.integral_comp hme]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have h2 : ∫ p : ℝ × E, g p * w (WithLp.toLp 2 p) =
          ∫ p : ℝ × E in (negOpen E : Set (ℝ × E)), g p * w_prod p := by
        rw [← integral_indicator (negOpen E).isOpen.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving w hmp] with p hp
        change g p * w (WithLp.toLp 2 p) =
          (negOpen E : Set (ℝ × E)).indicator (fun p => g p * w_prod p) p
        by_cases hmem : p ∈ (negOpen E : Set (ℝ × E))
        · rw [indicator_of_mem hmem]
          have hp' : w_prod p = w (WithLp.toLp 2 p) := hp
          rw [hp']
        · rw [indicator_of_notMem hmem, testFunction_eq_zero_of_notMem g hmem, zero_mul]
      rw [h2, L2.inner_def, ← (measurePreserving_subtypeVal (μa := (volume : Measure (ℝ × E)))
        (negOpen E).isOpen.measurableSet).integral_comp
        (MeasurableEmbedding.subtypeVal (negOpen E).isOpen.measurableSet)]
      refine integral_congr_ae ?_
      filter_upwards [TestFunction.coeFn_toLp (n := (⊤ : ℕ∞)) (F := ℝ) (p := 2) (μ := μNeg) g,
        Lp.coeFn_restrictComapCLM (𝕜 := ℝ) (μ := (volume : Measure (ℝ × E))) (p := 2)
          (negOpen E).isOpen.measurableSet w_prod] with p hgp hwp
      rw [RCLike.inner_apply, conj_trivial, hgp, hwp, mul_comm]; rfl
    have hnorm := hinner0 w_neg
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hnorm
    exact hnorm
  -- Step 4: Translate `w_neg = 0` back to `w x = 0` a.e. for `x.fst ≤ 0`.
  have hw_lt : ∀ᵐ x ∂volume, x.fst < 0 → w x = 0 := by
    have hzero : (w_neg : negOpen E → ℝ) =ᵐ[μNeg] 0 := by
      rw [hw_neg_zero]; exact Lp.coeFn_zero ℝ 2 μNeg
    have hprod_lt : ∀ᵐ p ∂(volume : Measure (ℝ × E)), p ∈ (negOpen E : Set (ℝ × E)) →
        w_prod p = 0 := by
      rw [← ae_restrict_iff' (negOpen E).isOpen.measurableSet,
        ae_restrict_iff_subtype (negOpen E).isOpen.measurableSet]
      filter_upwards [Lp.coeFn_restrictComapCLM (𝕜 := ℝ) (μ := (volume : Measure (ℝ × E))) (p := 2)
          (negOpen E).isOpen.measurableSet w_prod, hzero] with p hp1 hp2
      exact hp1.symm.trans hp2
    have hmp := WithLp.volume_preserving_ofLp ℝ E
    filter_upwards [hmp.quasiMeasurePreserving.ae hprod_lt,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving w
        (WithLp.volume_preserving_toLp ℝ E))] with x hx1 hx2 hlt
    have hx_neg : (@WithLp.ofLp 2 (ℝ × E) x) ∈ (negOpen E : Set (ℝ × E)) := ⟨hlt, trivial⟩
    have hw_eq : w_prod (@WithLp.ofLp 2 (ℝ × E) x) = w x := hx2
    exact hw_eq.symm.trans (hx1 hx_neg)
  have hzero_slice : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))), x.fst ≠ 0 := by
    have h0 := Measure.addHaar_setOf_fst_eq (E := E) (volume : Measure (WithLp 2 (ℝ × E))) 0
    rw [measure_eq_zero_iff_ae_notMem] at h0
    exact h0
  filter_upwards [hw_lt, hzero_slice] with x hlt hne hxnot
  have hle : x.fst ≤ 0 := not_lt.1 fun h => hxnot ((mem_normalHalfSpace 0 x).2 h)
  exact hlt (lt_of_le_of_ne hle hne)

end HalfSpaceCausality

/-! ### Section 3: Translation, Weak Derivatives, and Parseval Bounds -/

section MultiplierCalculus

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The `L²` Fourier transform of a right-translation `x ↦ f (x + v)` multiplies `𝓕 f` a.e.
by `ξ ↦ exp(2πi ⟪v, ξ⟫)`. -/
theorem fourier_translate_lp (v : F) (f : Lp ℂ 2 (volume : Measure F)) :
    (𝓕 (Lp.compMeasurePreservingₗᵢ ℂ (fun x : F => x + v)
        (measurePreserving_add_right volume v) f) : Lp ℂ 2 (volume : Measure F)) =ᵐ[volume]
      fun ξ =>
        Complex.exp (2 * (π : ℂ) * Complex.I * (⟪v, ξ⟫_ℝ : ℂ)) *
          (𝓕 f : Lp ℂ 2 (volume : Measure F)) ξ := by
  have htr : Lp.compMeasurePreservingₗᵢ ℂ (fun x : F => x + v)
      (measurePreserving_add_right volume v) f =
      (volume : Measure F).translateLp 2 v f := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume v)).trans
      (Measure.coeFn_translateLp (mu := (volume : Measure F)) v f).symm
  rw [htr]
  filter_upwards [Lp.coeFn_fourier_translateLp v f] with ξ hξ
  rw [hξ, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Weak directional derivative of the real part of an `L²` Fourier multiplier on the whole space,
under the Fourier symbol relation `2πi ⟪ξ, w⟫ m(ξ) 𝓕 pC(ξ) = g(ξ) 𝓕 qC(ξ)`. -/
theorem weakLineDeriv_re_fourierMultiplierCLM
    (m g : Lp ℂ ∞ (volume : Measure F))
    (pC qC : Lp ℂ 2 (volume : Measure F))
    (w : F)
    (hrel : ∀ᵐ ξ ∂(volume : Measure F),
      (2 * (π : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) * (m ξ * (𝓕 pC : Lp ℂ 2 volume) ξ) =
        g ξ * (𝓕 qC : Lp ℂ 2 volume) ξ) :
    HasWeakLineDerivOn volume ⊤
      (Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ m pC))
      (Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ g qC)) w := by
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance,
      ((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      ((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      fun ψ => ?_⟩
  let ψC : 𝓢(F, ℂ) :=
    (ψ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ψ.contDiff)
  let dψC : 𝓢(F, ℂ) := ∂_{w} ψC
  have hψC_apply : ∀ x, ψC x = (ψ x : ℂ) := fun x =>
    HasCompactSupport.toSchwartzMap_toFun _ _ x
  have hderiv_apply : ∀ x, dψC x = (fderiv ℝ (ψ : F → ℝ) x w : ℂ) := by
    intro x
    change (∂_{w} ψC) x = (fderiv ℝ (ψ : F → ℝ) x w : ℂ)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfun : (ψC : F → ℂ) = (Complex.ofRealCLM : ℝ → ℂ) ∘ (ψ : F → ℝ) := funext hψC_apply
    rw [hfun]
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((ψ.contDiff.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have hψ_lp : MemLp (ψC : F → ℂ) 2 (volume : Measure F) := ψC.memLp 2 two_ne_zero volume
  have hdψ_lp : MemLp (dψC : F → ℂ) 2 (volume : Measure F) := dψC.memLp 2 two_ne_zero volume
  have hLHS : ∫ x : F,
      lineDeriv ℝ (ψ : F → ℝ) x w •
        (Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ m pC)) x =
      (⟪hdψ_lp.toLp dψC, Lp.fourierMultiplierCLM ℂ m pC⟫_ℂ).re := by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hdψ_lp.coeFn_toLp,
      Complex.reCLM.coeFn_compLpL (μ := volume) (Lp.fourierMultiplierCLM ℂ m pC)] with x h1 h2
    rw [(ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    simp only [Complex.reCLM_apply, RCLike.inner_apply, h1, h2, hderiv_apply,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
    ring
  have hRHS : ∫ x : F,
      (ψ : F → ℝ) x •
        (Complex.reCLM.compLpL 2 volume (Lp.fourierMultiplierCLM ℂ g qC)) x =
      (⟪hψ_lp.toLp ψC, Lp.fourierMultiplierCLM ℂ g qC⟫_ℂ).re := by
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hψ_lp.coeFn_toLp,
      Complex.reCLM.coeFn_compLpL (μ := volume) (Lp.fourierMultiplierCLM ℂ g qC)] with x h1 h2
    simp only [Complex.reCLM_apply, RCLike.inner_apply, h1, h2, hψC_apply,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
    ring
  rw [hLHS, hRHS, ← Complex.neg_re]
  congr 1
  rw [Lp.inner_fourierMultiplierCLM_apply, Lp.inner_fourierMultiplierCLM_apply, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [dψC.integrable.coeFn_fourier_toLp hdψ_lp,
    ψC.integrable.coeFn_fourier_toLp hψ_lp, hrel] with ξ h1 h2 h3
  rw [h1, h2]
  have hfd : 𝓕 (dψC : F → ℂ) ξ =
      (2 * (π : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) * 𝓕 (ψC : F → ℂ) ξ := by
    simpa [dψC, SchwartzMap.fourier_coe, smul_eq_mul, mul_assoc] using
      SchwartzMap.fourier_lineDerivOp_apply ψC w ξ
  rw [hfd]
  simp only [RCLike.inner_apply, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hring :
      m ξ * ((𝓕 pC : Lp ℂ 2 volume) ξ *
        (2 * (π : ℂ) * -Complex.I * (⟪ξ, w⟫_ℝ : ℂ) * (starRingEnd ℂ) (𝓕 (ψC : F → ℂ) ξ))) =
      -((2 * (π : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) * (m ξ * (𝓕 pC : Lp ℂ 2 volume) ξ)) *
        (starRingEnd ℂ) (𝓕 (ψC : F → ℂ) ξ) := by ring
  rw [hring, h3]
  ring

theorem ae_snd_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∀ᵐ ξ ∂(volume : Measure (WithLp 2 (ℝ × E))), ξ.snd ≠ 0 := by
  have hmp := WithLp.volume_preserving_ofLp ℝ E
  have hset : {ξ : WithLp 2 (ℝ × E) | ξ.snd = 0} =
      (@WithLp.ofLp 2 (ℝ × E)) ⁻¹' (Set.univ ×ˢ ({0} : Set E)) := by
    ext ξ; simp
  rw [ae_iff]
  simp only [not_not]
  rw [hset, hmp.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, measure_singleton (0 : E), mul_zero]

theorem norm_sq_re_compLpL_le (f : Lp ℂ 2 (volume : Measure F)) :
    ‖Complex.reCLM.compLpL 2 volume f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h1 : ‖Complex.reCLM.compLpL 2 volume f‖ ≤ ‖f‖ :=
    calc ‖Complex.reCLM.compLpL 2 volume f‖
        ≤ ‖Complex.reCLM.compLpL 2 volume‖ * ‖f‖ := (Complex.reCLM.compLpL 2 volume).le_opNorm f
      _ ≤ ‖Complex.reCLM‖ * ‖f‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right Complex.reCLM_norm.le (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Parseval sum-of-squares bound for a finite family of `L^∞` Fourier multipliers. -/
theorem sum_norm_sq_fourierMultiplierCLM_le {κ : Type*} [Fintype κ]
    (ms : κ → Lp ℂ ∞ (volume : Measure F))
    (f : Lp ℂ 2 (volume : Measure F)) (C B : ℝ)
    (hB : ∀ k : κ, ∀ᵐ ξ ∂volume, ‖ms k ξ‖ ≤ B)
    (hsum : ∀ᵐ ξ ∂volume, ∑ k : κ, ‖ms k ξ‖ ^ 2 ≤ C) :
    ∑ k : κ, ‖Lp.fourierMultiplierCLM ℂ (ms k) f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  have _ := hB
  simpa only [tsum_fintype] using
    Lp.tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq (F := ℂ) (m := ms)
      (fun _ => Filter.EventuallyEq.rfl)
      (Filter.Eventually.of_forall fun _ => hasSum_fintype _) hsum f

end MultiplierCalculus

end TauCeti.PDE
