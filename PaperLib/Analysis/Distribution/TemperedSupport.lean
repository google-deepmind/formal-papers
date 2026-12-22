module

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Mathlib.Analysis.Distribution.FourierMultiplier

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Localization, Support, Fourier-Multiplier Reproduction, and `L¹` Kernel Invariance

This module develops localization and distributional support for tempered distributions on
finite-dimensional real normed spaces, Fourier-multiplier reproduction from distributional
frequency support, `Lᵖ`-norm domination and vanishing criteria for frequency-localized `Lᵖ`
functions, and affine invariance and product submultiplicativity of the `L¹` norm of inverse
Fourier transforms of Schwartz functions.

## Main declarations

* `TemperedDistribution.isVanishingOn_iff_toDistribution`: vanishing of a tempered distribution
  `u : 𝓢'(E, F)` on a set `U` is equivalent to vanishing of its classical restriction
  `toDistribution (⊤ : Opens E) u` on `U`.
* `TemperedDistribution.dsupport_eq_dsupport_toDistribution`: the tempered distributional support
  of `u` coincides with the classical distributional support of `toDistribution (⊤ : Opens E) u`.
* `TemperedDistribution.isVanishingOn_of_dsupport_subset`: localization of tempered distributions to
  subsets of the complement of their distributional support.
* `TemperedDistribution.apply_eq_zero_of_disjoint_dsupport`,
  `TemperedDistribution.apply_eq_apply_of_eventuallyEq`: germ dependence for tempered
  distributions.
* `TemperedDistribution.fourierMultiplierCLM_eq_self_of_dsupport_fourier_subset`,
  `TemperedDistribution.fourierMultiplierCLM_eq_self_of_eqOn_open`: a Fourier multiplier with
  Schwartz symbol equal to `1` near a set containing `dsupport (𝓕 u)` fixes `u`.
* `MeasureTheory.Lp.eLpNorm_le_eLpNorm_fourierInv_mul_of_dsupport_fourier_subset`,
  `MeasureTheory.Lp.eq_zero_of_tendsto_fourierInv_eLpNorm`: Young-type `Lᵖ → Lᵠ` domination and
  vanishing criterion for `Lᵖ` functions from frequency support and inverse-Fourier norms of
  reproducing symbols.
* `MeasureTheory.eLpNorm_fourierInv_comp_affine_eq`,
  `MeasureTheory.eLpNorm_fourierInv_comp_linear_sub_eq`,
  `MeasureTheory.eLpNorm_fourierInv_mul_le`: affine invariance and product submultiplicativity of
  the `L¹` norm of `𝓕⁻ σ`.
* `TemperedDistribution.dsupport_delta_zero_ne_empty`,
  `TemperedDistribution.isVanishingOn_compl_dsupport_delta_zero`,
  `MeasureTheory.exists_eLpNorm_fourierInv_comp_affine_pos`,
  `MeasureTheory.exists_eLpNorm_fourierInv_mul_pos_and_le`: concrete non-vacuity witnesses on `ℝ`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal FourierTransform RealInnerProductSpace
  SchwartzMap Topology

/-! ### Tempered distribution localization and support -/

namespace TemperedDistribution

section Split

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every compactly supported complex Schwartz function decomposes as
`toSchwartzMapCLM ℝ (postcompCLM Complex.ofRealCLM φRe) +
I • toSchwartzMapCLM ℝ (postcompCLM Complex.ofRealCLM φIm)` with real and imaginary test parts
supported in `tsupport ψ`. -/
private theorem eq_toSchwartzMapCLM_re_add_I_smul_im {ψ : 𝓢(E, ℂ)}
    (hψ : HasCompactSupport (ψ : E → ℂ)) :
    ∃ φRe φIm : 𝓓((⊤ : Opens E), ℝ),
      tsupport (φRe : E → ℝ) ⊆ tsupport (ψ : E → ℂ) ∧
      tsupport (φIm : E → ℝ) ⊆ tsupport (ψ : E → ℂ) ∧
      ψ = TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φRe) +
        Complex.I •
          TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φIm) := by
  let φRe : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ (ψ x).re, Complex.reCLM.contDiff.comp (ψ.smooth ⊤),
      hψ.comp_left Complex.zero_re, fun _ _ ↦ trivial⟩
  let φIm : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ (ψ x).im, Complex.imCLM.contDiff.comp (ψ.smooth ⊤),
      hψ.comp_left Complex.zero_im, fun _ _ ↦ trivial⟩
  refine ⟨φRe, φIm, tsupport_comp_subset Complex.zero_re (ψ : E → ℂ),
    tsupport_comp_subset Complex.zero_im (ψ : E → ℂ), ?_⟩
  ext x
  simp only [add_apply, smul_apply, TestFunction.toSchwartzMapCLM_apply,
    TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  change ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)
  simpa [mul_comm] using (Complex.re_add_im (ψ x)).symm

end Split

section Support

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A tempered distribution vanishes on a set `U` if and only if its restriction to classical
compactly supported test functions `toDistribution (⊤ : Opens E) u` vanishes on `U`. -/
theorem isVanishingOn_iff_toDistribution (u : 𝓢'(E, F)) (U : Set E) :
    Distribution.IsVanishingOn u U ↔
      Distribution.IsVanishingOn (toDistribution (⊤ : Opens E) u) U := by
  constructor
  · intro hu φ hφ
    rw [toDistribution_apply]
    refine hu
      (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ)) ?_
    have hcoe :
        (TestFunction.toSchwartzMapCLM ℝ
          (TestFunction.postcompCLM Complex.ofRealCLM φ) : E → ℂ) =
          Complex.ofRealCLM ∘ (φ : E → ℝ) := by
      ext x
      simp [TestFunction.coe_toSchwartzMapCLM]
    rw [hcoe]
    exact (tsupport_comp_subset Complex.ofReal_zero (φ : E → ℝ)).trans hφ
  · intro hu φ hφ
    let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have hR : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have htend :
        Tendsto (fun N : ℕ ↦
          u (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) φ))
          atTop (𝓝 (u φ)) :=
      u.continuous.continuousAt.tendsto.comp
        (SchwartzMap.tendsto_smulLeftCLM_contDiffBump hR χ φ)
    have hzero : ∀ N : ℕ,
        u (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) φ) = 0 := by
      intro N
      set g : E → ℂ := fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)
      have hg : g.HasTemperateGrowth := by
        have hχ : (⇑χ).HasTemperateGrowth := χ.hasCompactSupport.hasTemperateGrowth χ.contDiff
        exact Complex.hasTemperateGrowth_ofReal.comp
          (hχ.comp (((2 : ℝ) ^ N)⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
      set ψ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ g φ
      have hψ_coe : (ψ : E → ℂ) = fun x ↦ g x • φ x := funext fun x ↦
        SchwartzMap.smulLeftCLM_apply_apply hg φ x
      have hψ_comp : HasCompactSupport (ψ : E → ℂ) := by
        rw [hψ_coe]
        have hg_comp : HasCompactSupport g :=
          (χ.hasCompactSupport.comp_smul (inv_ne_zero (pow_ne_zero N two_ne_zero))).comp_left
            Complex.ofReal_zero
        exact hg_comp.smul_right
      have hψ_supp : tsupport (ψ : E → ℂ) ⊆ U := by
        rw [hψ_coe]
        exact (tsupport_smul_subset_right g (φ : E → ℂ)).trans hφ
      obtain ⟨φRe, φIm, hRe, hIm, hsplit⟩ := eq_toSchwartzMapCLM_re_add_I_smul_im hψ_comp
      rw [hsplit, map_add, map_smul, ← toDistribution_apply, ← toDistribution_apply,
        hu φRe (hRe.trans hψ_supp), hu φIm (hIm.trans hψ_supp), smul_zero, add_zero]
    have htend0 :
        Tendsto (fun N : ℕ ↦
          u (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) φ))
          atTop (𝓝 (0 : F)) := by
      simp_rw [hzero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend htend0

/-- The distributional support of a tempered distribution `u` equals the distributional support of
its classical restriction `toDistribution (⊤ : Opens E) u`. -/
theorem dsupport_eq_dsupport_toDistribution (u : 𝓢'(E, F)) :
    Distribution.dsupport u = Distribution.dsupport (toDistribution (⊤ : Opens E) u) := by
  ext x
  simp only [Distribution.mem_dsupport_iff_not_isVanishingOn, isVanishingOn_iff_toDistribution]

/-- If `dsupport u ⊆ K` and `U ⊆ Kᶜ`, then `u` vanishes on `U`. -/
theorem isVanishingOn_of_dsupport_subset {u : 𝓢'(E, F)} {K U : Set E}
    (hK : Distribution.dsupport u ⊆ K) (hU : U ⊆ Kᶜ) :
    Distribution.IsVanishingOn u U :=
  (Distribution.TemperedDistribution.isVanishingOn_compl_dsupport u).mono
    (hU.trans (compl_subset_compl.mpr hK))

/-- A tempered distribution vanishes on every Schwartz function whose topological support is
disjoint from `dsupport u`. -/
theorem apply_eq_zero_of_disjoint_dsupport {u : 𝓢'(E, F)} {φ : 𝓢(E, ℂ)}
    (h : Disjoint (tsupport (φ : E → ℂ)) (Distribution.dsupport u)) :
    u φ = 0 :=
  Distribution.TemperedDistribution.isVanishingOn_compl_dsupport u φ h.subset_compl_right

/-- The pairing `u φ` of a tempered distribution depends only on the germ of `φ` along
`dsupport u`. -/
theorem apply_eq_apply_of_eventuallyEq {u : 𝓢'(E, F)} {φ ψ : 𝓢(E, ℂ)}
    (h : (φ : E → ℂ) =ᶠ[𝓝ˢ (Distribution.dsupport u)] ψ) :
    u φ = u ψ := by
  obtain ⟨U, hU, huU, hφψ⟩ := mem_nhdsSet_iff_exists.mp h
  rw [← sub_eq_zero, ← map_sub]
  refine apply_eq_zero_of_disjoint_dsupport (Disjoint.mono_left ?_ huU.disjoint_compl_left)
  refine closure_minimal (fun x hx hxU ↦ hx ?_) hU.isClosed_compl
  have hx' : φ x = ψ x := hφψ hxU
  simp [hx']

end Support

/-! ### Fourier multiplier reproduction -/

section FourierMultiplier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Fourier multiplier reproduction from frequency support.** If `dsupport (𝓕 u) ⊆ K` and a
Schwartz symbol `σ` is equal to `1` on a neighborhood of `K`, then the Fourier multiplier with
symbol `σ` fixes `u`. -/
theorem fourierMultiplierCLM_eq_self_of_dsupport_fourier_subset {u : 𝓢'(E, F)} {K : Set E}
    {σ : 𝓢(E, ℂ)} (hK : Distribution.dsupport (𝓕 u : 𝓢'(E, F)) ⊆ K)
    (hσ : (σ : E → ℂ) =ᶠ[𝓝ˢ K] (1 : E → ℂ)) :
    fourierMultiplierCLM F σ u = u := by
  obtain ⟨U, hU, hKU, hσU⟩ := mem_nhdsSet_iff_exists.mp hσ
  refine fourierMultiplierCLM_eq_self_of_isVanishingOn
    (Distribution.TemperedDistribution.isVanishingOn_compl_dsupport (𝓕 u : 𝓢'(E, F)))
    σ.hasTemperateGrowth ?_
  have hsupp : tsupport ((σ : E → ℂ) - 1) ⊆ Uᶜ := by
    refine closure_minimal (fun ξ hξ hξU ↦ hξ ?_) hU.isClosed_compl
    have h1 : σ ξ = 1 := hσU hξU
    simp [h1]
  exact hsupp.trans (compl_subset_compl.mpr (hK.trans hKU))

/-- **Fourier multiplier reproduction on an open neighborhood.** If `dsupport (𝓕 u) ⊆ K ⊆ U` with
`U` open and a Schwartz symbol `σ` equals `1` on `U`, then `fourierMultiplierCLM F σ u = u`. -/
theorem fourierMultiplierCLM_eq_self_of_eqOn_open {u : 𝓢'(E, F)} {K U : Set E} {σ : 𝓢(E, ℂ)}
    (hK : Distribution.dsupport (𝓕 u : 𝓢'(E, F)) ⊆ K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hσ : ∀ ξ ∈ U, σ ξ = 1) :
    fourierMultiplierCLM F σ u = u :=
  fourierMultiplierCLM_eq_self_of_dsupport_fourier_subset hK
    (Filter.eventually_of_mem (hU.mem_nhdsSet.mpr hKU) hσ)

end FourierMultiplier

end TemperedDistribution

/-! ### Fourier-support `Lᵖ` norm domination and vanishing criterion -/

namespace MeasureTheory.Lp

section FourierSupport

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Frequency-support `Lᵖ → Lᵠ` domination.** If `f ∈ Lᵖ(E, F)` has distributional Fourier
support contained in `K` and a Schwartz symbol `σ` equals `1` on a neighborhood of `K`, then for
all Young exponents `1 ≤ p, q, r` with `p⁻¹ + r⁻¹ = 1 + q⁻¹`,
`‖f‖_q ≤ ‖𝓕⁻ σ‖_r · ‖f‖_p`. -/
theorem eLpNorm_le_eLpNorm_fourierInv_mul_of_dsupport_fourier_subset {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹)
    (f : Lp F p (volume : Measure E)) {K : Set E} {σ : 𝓢(E, ℂ)}
    (hK : Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, F)) ⊆ K)
    (hσ : (σ : E → ℂ) =ᶠ[𝓝ˢ K] (1 : E → ℂ)) :
    eLpNorm (f : E → F) q volume ≤
      eLpNorm (𝓕⁻ (σ : E → ℂ)) r volume * eLpNorm (f : E → F) p volume := by
  have hrepro : TemperedDistribution.fourierMultiplierCLM F σ (f : 𝓢'(E, F)) = (f : 𝓢'(E, F)) :=
    TemperedDistribution.fourierMultiplierCLM_eq_self_of_dsupport_fourier_subset hK hσ
  obtain ⟨g, hg, -, hgf⟩ :=
    TemperedDistribution.exists_fourierMultiplierCLM_toTemperedDistribution_eq σ f hr hpqr
  have hfg_dist : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F)) := hrepro.symm.trans hg
  have hfg_ae : (f : E → F) =ᵐ[volume] (g : E → F) :=
    ae_eq_of_toTemperedDistribution_apply_eq f ((Lp.memLp g).locallyIntegrable hq.out) fun φ ↦ by
      rw [hfg_dist, Lp.toTemperedDistribution_apply]
  rw [eLpNorm_congr_ae hfg_ae]
  have hK_lt : eLpNorm (𝓕⁻ (σ : E → ℂ)) r volume < ⊤ := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ σ).eLpNorm_lt_top r volume
  have hrhs_ne : eLpNorm (𝓕⁻ (σ : E → ℂ)) r volume * eLpNorm (f : E → F) p volume ≠ ⊤ :=
    ENNReal.mul_ne_top hK_lt.ne (Lp.eLpNorm_lt_top f).ne
  rw [← ENNReal.toReal_le_toReal (Lp.eLpNorm_lt_top g).ne hrhs_ne, ENNReal.toReal_mul]
  simpa only [Lp.norm_def] using hgf

/-- **Vanishing criterion from vanishing inverse-Fourier norms of reproducing symbols.** If
`f ∈ Lᵖ(E, F)` (`1 ≤ p ≤ ∞`) has Fourier support in `K` and there is a filter-indexed family of
Schwartz symbols `σ i` eventually equal to `1` near `K` whose inverse Fourier transforms tend to
`0` in `L^{p'}`, then `f = 0`. -/
theorem eq_zero_of_tendsto_fourierInv_eLpNorm {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f : Lp F p (volume : Measure E)) {K : Set E}
    (hsupp : Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, F)) ⊆ K)
    {ι : Type*} {l : Filter ι} [l.NeBot] {σ : ι → 𝓢(E, ℂ)}
    (hσ : ∀ᶠ i in l, (σ i : E → ℂ) =ᶠ[𝓝ˢ K] (1 : E → ℂ))
    (htend : Tendsto (fun i ↦ eLpNorm (𝓕⁻ (σ i : E → ℂ)) p.conjExponent volume) l (𝓝 0)) :
    f = 0 := by
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  have hr : 1 ≤ p.conjExponent := hconj.symm.one_le
  have hpqr : p⁻¹ + p.conjExponent⁻¹ = 1 + (⊤ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, add_zero, hconj.inv_add_inv_eq_one]
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have hbound : ∀ᶠ i in l,
      eLpNorm (f : E → F) ⊤ volume ≤
        eLpNorm (𝓕⁻ (σ i : E → ℂ)) p.conjExponent volume * eLpNorm (f : E → F) p volume :=
    hσ.mono fun i hi ↦
      eLpNorm_le_eLpNorm_fourierInv_mul_of_dsupport_fourier_subset hr hpqr f hsupp hi
  have htend_rhs :
      Tendsto (fun i ↦
        eLpNorm (𝓕⁻ (σ i : E → ℂ)) p.conjExponent volume * eLpNorm (f : E → F) p volume)
        l (𝓝 0) := by
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const htend (Or.inr (Lp.eLpNorm_lt_top f).ne)
  have htop_le : eLpNorm (f : E → F) ⊤ volume ≤ 0 :=
    ge_of_tendsto htend_rhs hbound
  have htop_eq : eLpNorm (f : E → F) ⊤ volume = 0 := le_antisymm htop_le zero_le
  have hae : (f : E → F) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp htop_eq
  exact Lp.ext (hae.trans (Lp.coeFn_zero F p volume).symm)

end FourierSupport

end MeasureTheory.Lp

/-! ### Affine invariance and product submultiplicativity of `‖𝓕⁻ σ‖_{L¹}` -/

namespace MeasureTheory

section FourierInvL1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Affine invariance of `‖𝓕⁻ σ‖_{L¹}`.** Precomposing a Schwartz function `σ` by an invertible
affine map `ξ ↦ A (ξ - c)` preserves the `L¹` norm of its inverse Fourier transform. -/
theorem eLpNorm_fourierInv_comp_affine_eq (σ : 𝓢(E, ℂ)) (A : E ≃L[ℝ] E) (c : E) :
    eLpNorm (𝓕⁻ (fun ξ ↦ σ (A (ξ - c)))) 1 volume = eLpNorm (𝓕⁻ (σ : E → ℂ)) 1 volume := by
  change eLpNorm (𝓕⁻ (fun ξ ↦ ((σ : E → ℂ) ∘ A) (ξ - c))) 1 volume =
    eLpNorm (𝓕⁻ (σ : E → ℂ)) 1 volume
  rw [TauCeti.eLpNorm_fourierInv_comp_sub_const ((σ : E → ℂ) ∘ A) c 1,
    A.eLpNorm_fourierInv_comp (σ : E → ℂ) 1]
  simp

/-- **Affine invariance of `‖𝓕⁻ σ‖_{L¹}` in `A ξ - c` form.** Precomposing a Schwartz function `σ`
by `ξ ↦ A ξ - c` preserves the `L¹` norm of its inverse Fourier transform. -/
theorem eLpNorm_fourierInv_comp_linear_sub_eq (σ : 𝓢(E, ℂ)) (A : E ≃L[ℝ] E) (c : E) :
    eLpNorm (𝓕⁻ (fun ξ ↦ σ (A ξ - c))) 1 volume = eLpNorm (𝓕⁻ (σ : E → ℂ)) 1 volume := by
  have heq : (fun ξ ↦ σ (A ξ - c)) = (fun ξ ↦ σ (A (ξ - A.symm c))) := by
    ext ξ
    simp [map_sub]
  rw [heq]
  exact eLpNorm_fourierInv_comp_affine_eq σ A (A.symm c)

/-- **Product submultiplicativity of `‖𝓕⁻ σ‖_{L¹}`.** For complex Schwartz functions `g` and `h`,
`‖𝓕⁻ (g · h)‖₁ ≤ ‖𝓕⁻ g‖₁ · ‖𝓕⁻ h‖₁`. -/
theorem eLpNorm_fourierInv_mul_le (g h : 𝓢(E, ℂ)) :
    eLpNorm (𝓕⁻ (fun ξ ↦ g ξ * h ξ)) 1 volume ≤
      eLpNorm (𝓕⁻ (g : E → ℂ)) 1 volume * eLpNorm (𝓕⁻ (h : E → ℂ)) 1 volume := by
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  have hprod : (fun ξ ↦ g ξ * h ξ) = (SchwartzMap.pairing B g h : E → ℂ) := by
    ext ξ
    simp [B]
  have hconv : 𝓕⁻ (SchwartzMap.pairing B g h) = SchwartzMap.convolution B (𝓕⁻ g) (𝓕⁻ h) := by
    have hF : 𝓕 (SchwartzMap.convolution B (𝓕⁻ g) (𝓕⁻ h)) = SchwartzMap.pairing B g h := by
      rw [SchwartzMap.fourier_convolution, FourierTransform.fourier_fourierInv_eq,
        FourierTransform.fourier_fourierInv_eq]
    rw [← hF, FourierTransform.fourierInv_fourier_eq]
  have hcoe : 𝓕⁻ (fun ξ ↦ g ξ * h ξ) = (𝓕⁻ g : 𝓢(E, ℂ)) ⋆[B] (𝓕⁻ h : 𝓢(E, ℂ)) := by
    rw [hprod, ← SchwartzMap.fourierInv_coe, hconv]
    ext x
    exact SchwartzMap.convolution_apply B (𝓕⁻ g) (𝓕⁻ h) x
  rw [hcoe, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourierInv_coe]
  refine (eLpNorm_convolution_le B (𝓕⁻ g : 𝓢(E, ℂ)).continuous.aestronglyMeasurable
    (𝓕⁻ h : 𝓢(E, ℂ)).continuous.aestronglyMeasurable le_rfl).trans ?_
  have hB : ‖B‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.opNorm_lsmul_le
  calc ‖B‖ₑ * eLpNorm (𝓕⁻ g : 𝓢(E, ℂ)) 1 volume * eLpNorm (𝓕⁻ h : 𝓢(E, ℂ)) 1 volume
      ≤ 1 * eLpNorm (𝓕⁻ g : 𝓢(E, ℂ)) 1 volume * eLpNorm (𝓕⁻ h : 𝓢(E, ℂ)) 1 volume := by
        gcongr
    _ = eLpNorm (𝓕⁻ g : 𝓢(E, ℂ)) 1 volume * eLpNorm (𝓕⁻ h : 𝓢(E, ℂ)) 1 volume := by
        rw [one_mul]

end FourierInvL1

end MeasureTheory

/-! ### Non-vacuity witnesses -/

namespace TemperedDistribution

/-- Concrete non-vacuity witness: `delta (0 : ℝ)` has nonempty distributional support `{0}`. -/
theorem dsupport_delta_zero_ne_empty :
    Distribution.dsupport (TemperedDistribution.delta (0 : ℝ)) ≠ ∅ := by
  rw [Distribution.TemperedDistribution.dsupport_delta]
  exact (Set.singleton_nonempty (0 : ℝ)).ne_empty

/-- Concrete non-vacuity witness: `delta (0 : ℝ)` is nonzero and vanishes on the complement `{0}ᶜ`
of its distributional support. -/
theorem isVanishingOn_compl_dsupport_delta_zero :
    Distribution.IsVanishingOn (TemperedDistribution.delta (0 : ℝ)) ({0} : Set ℝ)ᶜ ∧
      TemperedDistribution.delta (0 : ℝ) ≠ 0 := by
  refine ⟨?_, fun h ↦ dsupport_delta_zero_ne_empty
    (Distribution.TemperedDistribution.dsupport_eq_empty_iff.mpr h)⟩
  simpa [Distribution.TemperedDistribution.dsupport_delta] using
    Distribution.TemperedDistribution.isVanishingOn_compl_dsupport
      (TemperedDistribution.delta (0 : ℝ))

end TemperedDistribution

namespace MeasureTheory

/-- Any complex Schwartz function on `ℝ` that is nonzero at `0` has strictly positive
inverse-Fourier `L¹` norm. -/
private theorem eLpNorm_fourierInv_pos_of_apply_zero_ne_zero {ψ : 𝓢(ℝ, ℂ)} (hψ : ψ 0 ≠ 0) :
    0 < eLpNorm (𝓕⁻ (ψ : ℝ → ℂ)) 1 volume := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [← SchwartzMap.fourierInv_coe] at h0
  have hae : ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff one_ne_zero).mp h0
  have hzero : (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) = 0 := by
    ext x
    exact congrFun (Measure.eq_of_ae_eq hae (𝓕⁻ ψ : 𝓢(ℝ, ℂ)).continuous continuous_const) x
  have hψ0 : ψ = 0 := by
    have hinv : 𝓕 (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) = ψ := FourierTransform.fourier_fourierInv_eq ψ
    rw [← hinv, hzero, FourierTransform.fourier_zero]
  exact hψ (by rw [hψ0]; rfl)

/-- Concrete non-vacuity witness for `eLpNorm_fourierInv_comp_affine_eq`: there exists a Schwartz
function `σ` on `ℝ` with `0 < ‖𝓕⁻ σ‖₁ < ∞` whose inverse-Fourier `L¹` norm is preserved by the
nontrivial affine map `ξ ↦ 2 * (ξ - 1)`. -/
theorem exists_eLpNorm_fourierInv_comp_affine_pos :
    ∃ (σ : 𝓢(ℝ, ℂ)) (A : ℝ ≃L[ℝ] ℝ) (c : ℝ),
      0 < eLpNorm (𝓕⁻ (σ : ℝ → ℂ)) 1 volume ∧
      eLpNorm (𝓕⁻ (σ : ℝ → ℂ)) 1 volume < (⊤ : ℝ≥0∞) ∧
      eLpNorm (𝓕⁻ (fun ξ ↦ σ (A (ξ - c)))) 1 volume = eLpNorm (𝓕⁻ (σ : ℝ → ℂ)) 1 volume := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let σ : 𝓢(ℝ, ℂ) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 : ℝ) two_ne_zero)
  have hσ0 : σ 0 = 1 := by
    change (χ 0 : ℂ) = 1
    simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt zero_lt_one))]
  refine ⟨σ, A, 1, eLpNorm_fourierInv_pos_of_apply_zero_ne_zero (by rw [hσ0]; exact one_ne_zero),
    ?_, eLpNorm_fourierInv_comp_affine_eq σ A 1⟩
  rw [← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ σ).eLpNorm_lt_top 1 volume

/-- Concrete non-vacuity witness for `eLpNorm_fourierInv_mul_le`: there exists a Schwartz function
`σ` on `ℝ` with `0 < ‖𝓕⁻ (σ · σ)‖₁ ≤ ‖𝓕⁻ σ‖₁ · ‖𝓕⁻ σ‖₁ < ∞`. -/
theorem exists_eLpNorm_fourierInv_mul_pos_and_le :
    ∃ σ : 𝓢(ℝ, ℂ),
      0 < eLpNorm (𝓕⁻ (fun ξ ↦ σ ξ * σ ξ)) 1 volume ∧
      eLpNorm (𝓕⁻ (fun ξ ↦ σ ξ * σ ξ)) 1 volume ≤
        eLpNorm (𝓕⁻ (σ : ℝ → ℂ)) 1 volume * eLpNorm (𝓕⁻ (σ : ℝ → ℂ)) 1 volume ∧
      eLpNorm (𝓕⁻ (σ : ℝ → ℂ)) 1 volume * eLpNorm (𝓕⁻ (σ : ℝ → ℂ)) 1 volume < (⊤ : ℝ≥0∞) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let σ : 𝓢(ℝ, ℂ) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hfin : eLpNorm (𝓕⁻ (σ : ℝ → ℂ)) 1 volume < (⊤ : ℝ≥0∞) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ σ).eLpNorm_lt_top 1 volume
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  have hprod : (fun ξ ↦ σ ξ * σ ξ) = (SchwartzMap.pairing B σ σ : ℝ → ℂ) := by
    ext ξ; simp [B]
  have hσ0 : σ 0 = 1 := by
    change (χ 0 : ℂ) = 1
    simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt zero_lt_one))]
  have hp0 : SchwartzMap.pairing B σ σ 0 ≠ 0 := by
    change σ 0 * σ 0 ≠ 0
    simp [hσ0]
  refine ⟨σ, ?_, eLpNorm_fourierInv_mul_le σ σ, ENNReal.mul_lt_top hfin hfin⟩
  rw [hprod]
  exact eLpNorm_fourierInv_pos_of_apply_zero_ne_zero hp0

end MeasureTheory
