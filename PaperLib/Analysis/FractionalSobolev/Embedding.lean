module

public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.Sobolev.BesselKernel

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Critical Fractional Sobolev Embeddings and Local Compactness

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E` and
fractional order `0 < s` satisfying `2 * s < N`, the critical fractional Sobolev exponent is
`2^*_s = 2N / (N - 2s) > 2`, defined as `RealFracSobolev.critExp E s` (with extended real
counterpart `critExpENN E s`).

This module establishes the full subcritical and critical embedding package for
`RealFracSobolev E s`:

1. **Inhomogeneous critical embedding `H^s(E) ↪ L^{2^*_s}(E)`**:
   decomposing `u.toBessel.toLp` into real and imaginary parts expresses `u.toLp` almost everywhere
   as the Bessel convolution `besselKernel s ⋆ Re(J^s u)`, which is dominated pointwise by the
   Riesz potential `I_s(Re(J^s u))` via `TauCeti.besselKernel_le_mul_norm_rpow`. The
   Hardy--Littlewood--Sobolev inequality (`TauCeti.exists_eLpNorm_rieszPotential_le`) then gives
   `u ∈ L^{2^*_s}(E)` with `‖u‖_{2^*_s} ≤ C ‖u‖_{H^s}`.
2. **Homogeneous critical fractional Sobolev inequality**
   (`exists_eLpNorm_critExp_le_fracSeminormSq`):
   applying the inhomogeneous bound to the spatial dilations `(dilate r u)(x) = u(r • x)` and
   letting `r → ∞` eliminates the `L²` term and produces a scale-invariant constant `C > 0`
   satisfying `‖u‖_{2^*_s}² ≤ C [u]_{H^s}²` for all `u : RealFracSobolev E s`.
3. **Intermediate `L^q` embeddings (`2 ≤ q ≤ 2^*_s`) and continuous linear maps** (`toLpQCLM`):
   logarithmic convexity of `L^p` norms (`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`)
   interpolates between `L²` and `L^{2^*_s}` on arbitrary measures, yielding continuous linear
   embeddings `RealFracSobolev E s →L[ℝ] Lp ℝ (ENNReal.ofReal q) volume`.
4. **Local and finite-measure Rellich compactness (`2 ≤ q < 2^*_s`)**:
   combining local `L²` Rellich compactness (`tendsto_setIntegral_sq_sub_zero_of_weak`), weak
   norm-boundedness (`Filter.Tendsto.isBounded_range_of_toWeakSpace`), and `L^q` interpolation gives
   strong `L^q(B_R)` convergence for weakly convergent sequences, and splitting any finite-measure
   measurable set `Ω` into `Ω ∩ B_R` and `Ω \ B_R` extends strong `L^q(Ω)` compactness to all
   measurable sets of finite Lebesgue measure.

## Main declarations

* `PaperLib.RealFracSobolev.critExp`, `PaperLib.RealFracSobolev.critExp_def`,
  `PaperLib.RealFracSobolev.two_lt_critExp`, `PaperLib.RealFracSobolev.critExp_pos`,
  `PaperLib.RealFracSobolev.critExpENN`, `PaperLib.RealFracSobolev.critExpENN_def`,
  `PaperLib.RealFracSobolev.two_lt_critExpENN`, `PaperLib.RealFracSobolev.critExpENN_ne_top`,
  `PaperLib.RealFracSobolev.inv_critExp`:
  critical fractional Sobolev exponent `2^*_s = 2N / (N - 2s)` in `ℝ` and `ℝ≥0∞`.
* `PaperLib.RealFracSobolev.dilate`, `PaperLib.RealFracSobolev.dilate_toLp_ae`,
  `PaperLib.RealFracSobolev.norm_toLp_dilate_sq`, `PaperLib.RealFracSobolev.fracSeminormSq_dilate`,
  `PaperLib.RealFracSobolev.eLpNorm_dilate`:
  spatial dilation on `RealFracSobolev E s` and exact scaling laws for `L²`, `Ḣ^s`, and `L^p`.
* `PaperLib.RealFracSobolev.exists_eLpNorm_critExp_le_norm`,
  `PaperLib.RealFracSobolev.exists_eLpNorm_critExp_le_fracSeminormSq`,
  `PaperLib.RealFracSobolev.memLp_critExp`:
  inhomogeneous and homogeneous critical fractional Sobolev inequalities.
* `PaperLib.RealFracSobolev.eLpNorm_interp_le`,
  `PaperLib.RealFracSobolev.memLp_of_le_critExp`,
  `PaperLib.RealFracSobolev.exists_eLpNorm_le_mul_norm`,
  `PaperLib.RealFracSobolev.toLpQCLM`, `PaperLib.RealFracSobolev.toLpQCLM_ae`:
  `L^q` interpolation for `2 ≤ q ≤ 2^*_s` and continuous linear embeddings into `L^q(E)`.
* `PaperLib.RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_weak`,
  `PaperLib.RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_measure_lt_top`:
  subcritical local Rellich compactness on balls and on arbitrary finite-measure sets.
* `PaperLib.RealFracSobolev.mono`, `PaperLib.RealFracSobolev.monoCLM`,
  `PaperLib.RealFracSobolev.norm_mono_le`,
  `PaperLib.RealFracSobolev.memLp_of_finrank_le`,
  `PaperLib.RealFracSobolev.exists_eLpNorm_le_mul_norm_of_finrank_le`,
  `PaperLib.RealFracSobolev.toLpQCLMOfFinrankLe`,
  `PaperLib.RealFracSobolev.toLpQCLMOfFinrankLe_ae`,
  `PaperLib.RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_weak_of_finrank_le`:
  Sobolev order monotonicity and critical/supercritical `L^q` embeddings and local compactness
  for `dim E ≤ 2 * s` (`2 ≤ q < ∞`).
-/

public section

noncomputable section

namespace PaperLib.RealFracSobolev

open TauCeti
open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

/-! ### Critical Fractional Sobolev Exponent -/

section CriticalExponent

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The critical fractional Sobolev exponent `2^*_s = 2N / (N - 2s)` on a real normed space `E`
of dimension `N = Module.finrank ℝ E`. Meaningful for `0 < s` and `2 * s < N`. -/
def critExp (s : ℝ) : ℝ :=
  2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2 * s)

/-- Definitional formula for `RealFracSobolev.critExp`. -/
theorem critExp_def (s : ℝ) :
    critExp E s = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2 * s) := by rfl

/-- The critical fractional Sobolev exponent in `ℝ≥0∞`. -/
def critExpENN (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (critExp E s)

/-- Definitional formula for `RealFracSobolev.critExpENN`. -/
theorem critExpENN_def (s : ℝ) : critExpENN E s = ENNReal.ofReal (critExp E s) := by rfl

variable {E}

/-- When `0 < s` and `2 * s < dim E`, the critical exponent strictly exceeds `2`. -/
theorem two_lt_critExp {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) :
    2 < critExp E s := by
  rw [critExp_def, lt_div_iff₀ (sub_pos.mpr hN)]
  linarith

/-- When `0 < s` and `2 * s < dim E`, the critical exponent is strictly positive. -/
theorem critExp_pos {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) :
    0 < critExp E s :=
  zero_lt_two.trans (two_lt_critExp hs hN)

/-- Extended-real version of `two_lt_critExp`: `2 < critExpENN E s`. -/
theorem two_lt_critExpENN {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) :
    2 < critExpENN E s := by
  rw [critExpENN_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (critExp_pos hs hN)).mpr (two_lt_critExp hs hN)

/-- The extended-real critical exponent is always finite. -/
@[simp]
theorem critExpENN_ne_top (s : ℝ) : critExpENN E s ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Reciprocal identity `1 / 2^*_s = 1 / 2 - s / N` for the critical exponent. -/
theorem inv_critExp {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) :
    (critExp E s)⁻¹ = (2 : ℝ)⁻¹ - s / (Module.finrank ℝ E : ℝ) := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  rw [critExp_def, inv_div]
  field_simp [hN_pos.ne']

end CriticalExponent

/-! ### Pointwise Riesz Domination of the Bessel Kernel -/

section BesselRieszDomination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit Riesz domination of the heat-kernel-subordinated Bessel kernel: for `0 < s < dim E`,
there is an explicit constant `C > 0` such that
`besselKernel s x ≤ C * ‖x‖ ^ (s - dim E)` for every nonzero `x : E`. -/
theorem besselKernel_le_rieszKernel {s : ℝ} (hs : 0 < s) (hN : s < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, x ≠ 0 →
      besselKernel s x ≤ C * ‖x‖ ^ (s - (Module.finrank ℝ E : ℝ)) := by
  have hgamma_s : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  have hgamma_Ns : 0 < Real.Gamma (((Module.finrank ℝ E : ℝ) - s) / 2) :=
    Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hN))
  exact ⟨Real.Gamma (((Module.finrank ℝ E : ℝ) - s) / 2) / Real.Gamma (s / 2) *
      Real.pi ^ (s - (Module.finrank ℝ E : ℝ) / 2),
    by positivity, fun _ hx ↦ besselKernel_le_mul_norm_rpow hs hN hx⟩

end BesselRieszDomination

/-! ### Spatial Dilation on `RealFracSobolev` -/

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `L^p` norm scaling under spatial dilation `x ↦ f (r • x)` for `r > 0`. -/
private theorem eLpNorm_comp_smul_eq {F : Type*} [NormedAddCommGroup F] {f : E → F}
    {p : ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x : E ↦ f (r • x)) p (volume : Measure E) =
      ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)) *
        eLpNorm f p (volume : Measure E) := by
  have h := (volume : Measure E).eLpNorm_comp_inv_smul f (inv_ne_zero hr.ne') p
  simp only [inv_inv, abs_of_pos (inv_pos.mpr hr), Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le, ← neg_div] at h
  exact h

/-- Spatial dilation `x ↦ f (r • x)` on `Lp F 2 volume` for `r > 0`, obtained by unnormalizing
`MeasureTheory.Measure.dilateLp`. -/
private def dilateLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r)
    (f : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E) :=
  (r ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
    (volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.mpr hr) f

private theorem coeFn_dilateLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure E)) :
    (dilateLp hr f : E → F) =ᵐ[volume] fun x : E ↦ f (r • x) := by
  filter_upwards [Lp.coeFn_smul (r ^ (-(Module.finrank ℝ E : ℝ) / 2))
      ((volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.mpr hr) f),
    Measure.coeFn_dilateLp (μ := (volume : Measure E)) (𝕜 := ℝ) (p := 2) (inv_pos.mpr hr) f]
    with x h1 h2
  dsimp only [dilateLp]
  rw [h1, Pi.smul_apply, h2, inv_inv, ENNReal.toReal_ofNat, smul_smul, neg_div,
    Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg, ← Real.rpow_add hr,
    neg_add_cancel, Real.rpow_zero, one_smul]

/-- Fourier transform of an `L²` spatial dilation:
`𝓕 (dilateLp hr f) = r ^ (-N) • dilateLp (inv_pos.mpr hr) (𝓕 f)`. -/
private theorem fourier_dilateLp {r : ℝ} (hr : 0 < r) (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (dilateLp hr f) =
      (((r ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) • dilateLp (inv_pos.mpr hr) (𝓕 f)) := by
  have hfour : 𝓕 ((volume : Measure E).dilateLp ℝ 2 r⁻¹ (inv_pos.mpr hr) f) =
      (volume : Measure E).dilateLp ℝ 2 r hr (𝓕 f) := by
    simpa only [inv_inv] using Lp.fourier_dilateLp (inv_pos.mpr hr) f
  have hdil_inv : (volume : Measure E).dilateLp ℝ 2 (r⁻¹)⁻¹ (inv_pos.mpr (inv_pos.mpr hr))
      (𝓕 f) = (volume : Measure E).dilateLp ℝ 2 r hr (𝓕 f) := by
    simp only [inv_inv]
  have hsmul : ∀ (a : ℝ) (g : Lp ℂ 2 (volume : Measure E)), ((a : ℂ) • g) = a • g :=
    fun a g ↦ algebraMap_smul ℂ a g
  dsimp only [dilateLp]
  rw [← Lp.fourierTransformₗᵢ_apply, ← hsmul, map_smul, hsmul, Lp.fourierTransformₗᵢ_apply,
    hfour, hdil_inv, hsmul, smul_smul, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    ← Real.rpow_add hr]
  congr 2
  ring

/-- Pointwise a.e. weighted-Fourier identity for `dilateLp hr u.toLp` (`s ≥ 0`, `r > 0`). -/
private theorem weightedFourier_dilateLp_ae {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    (u : RealFracSobolev E s) :
    (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) •
      (𝓕 (Complex.ofRealCLM.compLp (dilateLp hr u.toLp)) :
        Lp ℂ 2 (volume : Measure E)) ξ) =ᵐ[volume]
    fun ξ : E ↦ (r ^ (s - (Module.finrank ℝ E : ℝ)) : ℝ) •
      u.weightedFourier (r⁻¹ • ξ) := by
  have hofReal : Complex.ofRealCLM.compLp (dilateLp hr u.toLp) =
      dilateLp hr (Complex.ofRealCLM.compLp u.toLp) := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (dilateLp hr u.toLp),
      coeFn_dilateLp hr u.toLp, coeFn_dilateLp hr (Complex.ofRealCLM.compLp u.toLp),
      (Measure.quasiMeasurePreserving_smul (volume : Measure E) hr.ne').ae_eq_comp
        (Complex.ofRealCLM.coeFn_compLp u.toLp)] with x h1 h2 h3 h4
    rw [h1, Complex.ofRealCLM_apply, h2, h3]; exact h4.symm
  have hfour : (𝓕 (Complex.ofRealCLM.compLp (dilateLp hr u.toLp)) :
      Lp ℂ 2 (volume : Measure E)) =
      (((r ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) •
        dilateLp (inv_pos.mpr hr) u.fourierLp) := by
    rw [hofReal, fourier_dilateLp hr, fourierLp_def]
  filter_upwards [Lp.coeFn_smul (((r ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ))
      (dilateLp (inv_pos.mpr hr) u.fourierLp),
    coeFn_dilateLp (inv_pos.mpr hr) u.fourierLp,
    (Measure.quasiMeasurePreserving_smul (volume : Measure E)
      (inv_pos.mpr hr).ne').ae_eq_comp (weightedFourier_ae hs u)] with ξ h1 h2 h3
  rw [hfour, h1, Pi.smul_apply, h2]
  have h3' : u.weightedFourier (r⁻¹ • ξ) =
      ((2 * π * ‖r⁻¹ • ξ‖) ^ s : ℝ) • u.fourierLp (r⁻¹ • ξ) := h3
  rw [h3', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have hnorm : 2 * π * ‖ξ‖ = r * (2 * π * (r⁻¹ * ‖ξ‖)) := by field_simp [hr.ne']
  rw [hnorm, Real.mul_rpow hr.le (by positivity), Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_right_comm, ← Real.rpow_add hr,
    show s + -(Module.finrank ℝ E : ℝ) = s - (Module.finrank ℝ E : ℝ) by ring]

/-- Spatial dilation `u ↦ (x ↦ u(r • x))` on `RealFracSobolev E s` for `s ≥ 0` and `r > 0`. -/
def dilate {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) (u : RealFracSobolev E s) :
    RealFracSobolev E s where
  toLp := dilateLp hr u.toLp
  mem_sobolev := by
    rw [memSobolev_iff_memLp_rpow_smul_fourier hs]
    have hmem_wf : MemLp (fun ξ : E ↦ (r ^ (s - (Module.finrank ℝ E : ℝ)) : ℝ) •
        u.weightedFourier (r⁻¹ • ξ)) 2 volume := by
      refine MemLp.const_smul ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ?_)
        (r ^ (s - (Module.finrank ℝ E : ℝ)))
      rw [eLpNorm_comp_smul_eq (inv_pos.mpr hr)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top _)
    exact hmem_wf.ae_eq (weightedFourier_dilateLp_ae hs hr u).symm

/-- Pointwise a.e. formula for spatial dilation: `(dilate hs hr u).toLp x = u.toLp (r • x)`. -/
theorem dilate_toLp_ae {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) (u : RealFracSobolev E s) :
    (dilate hs hr u).toLp =ᵐ[volume] fun x : E ↦ u.toLp (r • x) :=
  coeFn_dilateLp hr u.toLp

/-- Exact `L^p` scaling of spatial dilations for any finite `p ≠ 0`. -/
theorem eLpNorm_dilate {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    {p : ℝ≥0∞} (_hp0 : p ≠ 0) (_hp_top : p ≠ ⊤) (u : RealFracSobolev E s) :
    eLpNorm (dilate hs hr u).toLp p (volume : Measure E) =
      ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ) / p.toReal)) *
        eLpNorm u.toLp p (volume : Measure E) := by
  rw [eLpNorm_congr_ae (dilate_toLp_ae hs hr u)]
  exact eLpNorm_comp_smul_eq hr

/-- Exact `L²` norm-squared scaling of spatial dilations:
`‖(dilate hs hr u).toLp‖² = r ^ (-dim E) * ‖u.toLp‖²`. -/
theorem norm_toLp_dilate_sq {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) (u : RealFracSobolev E s) :
    ‖(dilate hs hr u).toLp‖ ^ 2 = r ^ (-(Module.finrank ℝ E : ℝ)) * ‖u.toLp‖ ^ 2 := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_dilate hs hr two_ne_zero ENNReal.ofNat_ne_top u,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 2; push_cast; ring

/-- Exact homogeneous seminorm scaling of spatial dilations:
`fracSeminormSq (dilate hs hr u) = r ^ (2 * s - dim E) * fracSeminormSq u`. -/
theorem fracSeminormSq_dilate {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    (u : RealFracSobolev E s) :
    fracSeminormSq (dilate hs hr u) =
      r ^ (2 * s - (Module.finrank ℝ E : ℝ)) * fracSeminormSq u := by
  have hwf_ae : (dilate hs hr u).weightedFourier =ᵐ[volume]
      fun ξ : E ↦ (r ^ (s - (Module.finrank ℝ E : ℝ)) : ℝ) • u.weightedFourier (r⁻¹ • ξ) := by
    have h1 := weightedFourier_ae hs (dilate hs hr u)
    rw [fourierLp_def] at h1
    exact h1.trans (weightedFourier_dilateLp_ae hs hr u)
  have hconst_smul : eLpNorm (fun ξ : E ↦ (r ^ (s - (Module.finrank ℝ E : ℝ)) : ℝ) •
        u.weightedFourier (r⁻¹ • ξ)) 2 (volume : Measure E) =
      ‖(r ^ (s - (Module.finrank ℝ E : ℝ)) : ℝ)‖ₑ *
        eLpNorm (fun ξ : E ↦ u.weightedFourier (r⁻¹ • ξ)) 2 (volume : Measure E) :=
    eLpNorm_const_smul (r ^ (s - (Module.finrank ℝ E : ℝ)))
      (fun ξ : E ↦ u.weightedFourier (r⁻¹ • ξ)) 2 (volume : Measure E)
  rw [fracSeminormSq_eq_norm_sq, fracSeminormSq_eq_norm_sq, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae hwf_ae, hconst_smul,
    eLpNorm_comp_smul_eq (inv_pos.mpr hr),
    ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal (Real.rpow_nonneg hr.le _),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_pos.mpr hr).le _),
    Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← mul_assoc, ← Real.rpow_add hr, mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 2; push_cast; ring

end Dilation

/-! ### Critical Fractional Sobolev Embedding (Inhomogeneous and Homogeneous) -/

section CriticalEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every `u : RealFracSobolev E s` (`s > 0`) is represented almost everywhere by the Bessel
kernel convolution `besselKernel s ⋆ Re(u.toBessel.toLp)`. -/
private theorem toLp_eq_convolutionLp_besselKernel {s : ℝ} (hs : 0 < s)
    (u : RealFracSobolev E s) :
    u.toLp = convolutionLp ENNReal.ofNat_ne_top (besselKernel s) (volume : Measure E)
      (Complex.reCLM.compLp u.toBessel.toLp) := by
  set h : Lp ℂ 2 (volume : Measure E) := u.toBessel.toLp
  set g₁ : Lp ℝ 2 (volume : Measure E) := Complex.reCLM.compLp h
  set g₂ : Lp ℝ 2 (volume : Measure E) := Complex.imCLM.compLp h
  set K₁ := convolutionLp ENNReal.ofNat_ne_top (besselKernel s) (volume : Measure E) g₁
  set K₂ := convolutionLp ENNReal.ofNat_ne_top (besselKernel s) (volume : Measure E) g₂
  have hh_decomp : h = Complex.ofRealCLM.compLp g₁ + Complex.I • Complex.ofRealCLM.compLp g₂ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp g₁)
        (Complex.I • Complex.ofRealCLM.compLp g₂),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp g₂),
      Complex.ofRealCLM.coeFn_compLp g₁, Complex.ofRealCLM.coeFn_compLp g₂,
      Complex.reCLM.coeFn_compLp h, Complex.imCLM.coeFn_compLp h] with x hadd hsmul h1 h2 hr hi
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, h1, h2, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, hr, hi, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      mul_comm Complex.I]
    exact (Complex.re_add_im (h x)).symm
  have hdist : Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp K₁ +
        Complex.I • Complex.ofRealCLM.compLp K₂) := by
    calc Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)
        = TemperedDistribution.besselPotential E ℂ (-s)
            (TemperedDistribution.besselPotential E ℂ s
              (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp))) := by
          rw [TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
            TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]
      _ = TemperedDistribution.besselPotential E ℂ (-s)
            (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g₁) +
              Complex.I • Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g₂)) := by
          rw [← toDistr_toBessel u, u.toBessel.bessel_toDistr_eq_toLp]
          change TemperedDistribution.besselPotential E ℂ (-s) (Lp.toTemperedDistribution h) = _
          rw [hh_decomp, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul]
      _ = _ := by
          rw [map_add, map_smul,
            besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp hs
              ENNReal.ofNat_ne_top g₁,
            besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp hs
              ENNReal.ofNat_ne_top g₂,
            Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul]
  have hLp_eq : Complex.ofRealCLM.compLp u.toLp =
      Complex.ofRealCLM.compLp K₁ + Complex.I • Complex.ofRealCLM.compLp K₂ :=
    LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (E := E) (F := ℂ) (μ := (volume : Measure E))
        (p := 2)) hdist
  apply Lp.ext
  filter_upwards [Lp.ext_iff.mp hLp_eq, Complex.ofRealCLM.coeFn_compLp u.toLp,
    Complex.ofRealCLM.coeFn_compLp K₁, Complex.ofRealCLM.coeFn_compLp K₂,
    Lp.coeFn_add (Complex.ofRealCLM.compLp K₁) (Complex.I • Complex.ofRealCLM.compLp K₂),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp K₂)] with x hpt hu1 hg1 hg2 hadd hsmul
  have hre_pt := congrArg Complex.re hpt
  rw [hu1, hadd, Pi.add_apply, hg1, hsmul, Pi.smul_apply, hg2] at hre_pt
  simpa [Complex.ofRealCLM_apply] using hre_pt

/-- **Inhomogeneous critical fractional Sobolev embedding** `H^s(E) ↪ L^{2^*_s}(E)`:
for `0 < s` and `2 * s < dim E`, there exists `C > 0` such that every `u : RealFracSobolev E s`
satisfies `eLpNorm u.toLp (critExpENN E s) volume ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖`. -/
theorem exists_eLpNorm_critExp_le_norm {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RealFracSobolev E s,
      eLpNorm u.toLp (critExpENN E s) (volume : Measure E) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  have hsN : s < Module.finrank ℝ E := by linarith
  set C₀ : ℝ := Real.Gamma (((Module.finrank ℝ E : ℝ) - s) / 2) / Real.Gamma (s / 2) *
    Real.pi ^ (s - (Module.finrank ℝ E : ℝ) / 2)
  have hC₀_pos : 0 < C₀ := by
    have := Real.Gamma_pos_of_pos (half_pos hs)
    have := Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hsN))
    positivity
  set q₀ : ℝ≥0 := Real.toNNReal (critExp E s)
  have hq₀_coe : (q₀ : ℝ) = critExp E s := Real.coe_toNNReal _ (critExp_pos hs hN).le
  have hq₀_enn : (q₀ : ℝ≥0∞) = critExpENN E s := by
    rw [critExpENN_def, ← hq₀_coe, ENNReal.ofReal_coe_nnreal]
  have hpq : (q₀ : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - s / (Module.finrank ℝ E : ℝ) := by
    rw [hq₀_coe, NNReal.coe_ofNat]; exact inv_critExp hs hN
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_rieszPotential_le (E := E) (F := ℝ) (volume : Measure E)
    hs (p := 2) (q := q₀) (by norm_num) hpq
  set C : ℝ := C₀ * ((C₁ : ℝ) + 1) * 2 ^ (s / 2)
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  set g : Lp ℝ 2 (volume : Measure E) := Complex.reCLM.compLp u.toBessel.toLp
  have hconv_ae :=
    convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top (integrable_besselKernel (E := E) hs)
      (Lp.memLp g)
  rw [Lp.toLp_coeFn] at hconv_ae
  have hpt : ∀ᵐ x ∂(volume : Measure E),
      ‖u.toLp x‖ₑ ≤ ENNReal.ofReal C₀ * rieszPotential (volume : Measure E) s g x := by
    filter_upwards [toLp_eq_convolutionLp_besselKernel hs u ▸ hconv_ae] with x hx
    rw [hx, convolution_lsmul, ← integral_sub_left_eq_self _ volume x, rieszPotential_def,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [sub_sub_cancel, smul_eq_mul, eNorm_mul, ← mul_assoc]
    gcongr
    by_cases hxy : x - y = 0
    · rw [hxy, eNorm_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr hsN),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₀_pos).ne']
      exact le_top
    · rw [Real.eNorm_eq_ofReal (besselKernel_nonneg hs (x - y)), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hxy), ← ENNReal.ofReal_mul hC₀_pos.le]
      exact ENNReal.ofReal_le_ofReal (besselKernel_le_mul_norm_rpow hs hsN hxy)
  have hg_norm : eLpNorm g 2 (volume : Measure E) ≤ ENNReal.ofReal (2 ^ (s / 2)) *
      ENNReal.ofReal ‖u‖ := by
    have hre : ‖g‖ ≤ ‖u.toBessel.toLp‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable g) ?_)
      filter_upwards [Complex.reCLM.coeFn_compLp u.toBessel.toLp] with x hx
      rw [hx, Complex.reCLM_apply]; exact Complex.abs_re_le_norm _
    have hbessel_norm : ‖u.toBessel.toLp‖ ≤ 2 ^ (s / 2) * ‖u‖ := by
      have hmul : (2 ^ (s / 2) : ℝ) * 2 ^ (-s / 2) = 1 := by
        rw [← Real.rpow_add two_pos, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
      have h2 : ‖u.toBessel‖ ≤ 2 ^ (s / 2) * ‖u‖ := by
        calc ‖u.toBessel‖ = 2 ^ (s / 2) * (2 ^ (-s / 2) * ‖u.toBessel‖) := by
              rw [← mul_assoc, hmul, one_mul]
          _ ≤ 2 ^ (s / 2) * ‖u‖ :=
              mul_le_mul_of_nonneg_left (norm_toBessel_le hs.le u) (by positivity)
      simpa only [BesselPotentialSpace.norm_toLp_eq] using h2
    rw [← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hre.trans hbessel_norm)
  calc eLpNorm u.toLp (critExpENN E s) (volume : Measure E)
      ≤ eLpNorm (fun x ↦ ENNReal.ofReal C₀ * rieszPotential (volume : Measure E) s g x)
          (critExpENN E s) (volume : Measure E) :=
        eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable u.toLp)
          (hpt.mono fun _ hx ↦ by simpa only [eNorm_eq_self] using hx)
    _ = ENNReal.ofReal C₀ * eLpNorm (rieszPotential (volume : Measure E) s g) q₀ volume := by
        rw [← hq₀_enn, eLpNorm_const_mul_ennreal_of_pos
          (by rw [hq₀_enn]; exact zero_lt_two.trans (two_lt_critExpENN hs hN))]
    _ ≤ ENNReal.ofReal C₀ * ((C₁ : ℝ≥0∞) * eLpNorm g 2 volume) := by gcongr; exact hC₁ g
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal ((C₁ : ℝ) + 1) *
          (ENNReal.ofReal (2 ^ (s / 2)) * ENNReal.ofReal ‖u‖)) := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC₀_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Every `u : RealFracSobolev E s` (`0 < s`, `2 * s < dim E`) belongs to `L^{2^*_s}(E)`. -/
theorem memLp_critExp {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (u : RealFracSobolev E s) :
    MemLp u.toLp (critExpENN E s) (volume : Measure E) := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_critExp_le_norm (E := E) hs hN
  exact (memLp_iff_eLpNorm_of_pos (zero_lt_two.trans (two_lt_critExpENN hs hN))).mpr <|
    (hC u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- **Homogeneous critical fractional Sobolev inequality**: for `0 < s` and `2 * s < dim E`,
there exists a scale-invariant constant `C > 0` such that every `u : RealFracSobolev E s` satisfies
`(eLpNorm u.toLp (critExpENN E s) volume).toReal ^ 2 ≤ C * u.fracSeminormSq`. -/
theorem exists_eLpNorm_critExp_le_fracSeminormSq {s : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RealFracSobolev E s,
      (eLpNorm u.toLp (critExpENN E s) (volume : Measure E)).toReal ^ 2 ≤
        C * u.fracSeminormSq := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_critExp_le_norm (E := E) hs hN
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀_pos, fun u ↦ ?_⟩
  have hq_pos : 0 < critExp E s := critExp_pos hs hN
  have hq0 : critExpENN E s ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  -- Apply the inhomogeneous bound to the spatial dilation `dilate hs.le hr u` for any `r > 0`.
  have hscale : ∀ r : ℝ, 0 < r →
      (eLpNorm u.toLp (critExpENN E s) (volume : Measure E)).toReal ^ 2 ≤
        C₀ ^ 2 * (u.fracSeminormSq + r ^ (-(2 * s)) * ‖u.toLp‖ ^ 2) := fun r hr ↦ by
    set v : RealFracSobolev E s := dilate hs.le hr u
    have hv_le : (eLpNorm v.toLp (critExpENN E s) (volume : Measure E)).toReal ≤ C₀ * ‖v‖ := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (hC₀ v)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_pos.le,
        ENNReal.toReal_ofReal (norm_nonneg v)] at h
    have hv_sq : (eLpNorm v.toLp (critExpENN E s) (volume : Measure E)).toReal ^ 2 ≤
        C₀ ^ 2 * (v.fracSeminormSq + ‖v.toLp‖ ^ 2) := by
      rw [← norm_sq_eq v, ← mul_pow]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hv_le 2
    have hlhs : (eLpNorm v.toLp (critExpENN E s) (volume : Measure E)).toReal ^ 2 =
        r ^ (2 * s - (Module.finrank ℝ E : ℝ)) *
          (eLpNorm u.toLp (critExpENN E s) (volume : Measure E)).toReal ^ 2 := by
      rw [eLpNorm_dilate hs.le hr hq0 (critExpENN_ne_top s) u, critExpENN_def,
        ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 2
      have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
      rw [critExp_def]; push_cast; field_simp [hN_pos.ne']; ring
    have hrhs : v.fracSeminormSq + ‖v.toLp‖ ^ 2 =
        r ^ (2 * s - (Module.finrank ℝ E : ℝ)) *
          (u.fracSeminormSq + r ^ (-(2 * s)) * ‖u.toLp‖ ^ 2) := by
      rw [fracSeminormSq_dilate hs.le hr u, norm_toLp_dilate_sq hs.le hr u, mul_add, ← mul_assoc,
        ← Real.rpow_add hr]
      congr 2; congr 1; ring
    rw [hlhs, hrhs] at hv_sq
    have hfac : 0 < r ^ (2 * s - (Module.finrank ℝ E : ℝ)) := Real.rpow_pos_of_pos hr _
    nlinarith
  have htend : Tendsto (fun r : ℝ ↦ C₀ ^ 2 * (u.fracSeminormSq + r ^ (-(2 * s)) * ‖u.toLp‖ ^ 2))
      atTop (𝓝 (C₀ ^ 2 * u.fracSeminormSq)) := by
    simpa only [zero_mul, add_zero] using
      (((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 * s)).mul_const
        (‖u.toLp‖ ^ 2)).const_add u.fracSeminormSq).const_mul (C₀ ^ 2)
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun r hr ↦ hscale r (by linarith)⟩)

end CriticalEmbedding

/-! ### Subcritical `L^q` Interpolation and Continuous Embeddings -/

section SubcriticalEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Measure-agnostic Hölder interpolation between `L²` and `L^r` (`2 ≤ q ≤ r < ∞`):
for `θ = (q⁻¹ - r⁻¹) / (2⁻¹ - r⁻¹)`,
`eLpNorm f (ofReal q) μ ≤ eLpNorm f 2 μ ^ θ * eLpNorm f (ofReal r) μ ^ (1 - θ)`. -/
theorem eLpNorm_interp_le {α ε : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε} {q r : ℝ}
    (hq2 : 2 ≤ q) (hqr : q ≤ r) (hr2 : 2 < r) :
    let θ : ℝ := (q⁻¹ - r⁻¹) / ((2 : ℝ)⁻¹ - r⁻¹)
    0 ≤ θ ∧ θ ≤ 1 ∧ (q < r → 0 < θ) ∧
      eLpNorm f (ENNReal.ofReal q) μ ≤
        eLpNorm f 2 μ ^ θ * eLpNorm f (ENNReal.ofReal r) μ ^ (1 - θ) := by
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < r := by linarith
  have hden : 0 < (2 : ℝ)⁻¹ - r⁻¹ := sub_pos.mpr (inv_strictAnti₀ zero_lt_two hr2)
  have hnum_nn : 0 ≤ q⁻¹ - r⁻¹ := sub_nonneg.mpr (inv_anti₀ hq_pos hqr)
  have hnum_le : q⁻¹ - r⁻¹ ≤ (2 : ℝ)⁻¹ - r⁻¹ :=
    sub_le_sub_right (inv_anti₀ zero_lt_two hq2) _
  set θ : ℝ := (q⁻¹ - r⁻¹) / ((2 : ℝ)⁻¹ - r⁻¹)
  have hθ_nn : 0 ≤ θ := div_nonneg hnum_nn hden.le
  have hθ_le : θ ≤ 1 := (div_le_one hden).mpr hnum_le
  have hθ_pos : q < r → 0 < θ := fun hlt ↦
    div_pos (sub_pos.mpr (inv_strictAnti₀ hq_pos hlt)) hden
  have h1mθ_mem : 1 - θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hinv_real : q⁻¹ = θ * (2 : ℝ)⁻¹ + (1 - θ) * r⁻¹ := by
    simp only [θ]
    field_simp [hden.ne']
    ring
  have h2_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hinv_enn : (ENNReal.ofReal q)⁻¹ =
      ENNReal.ofReal (1 - (1 - θ)) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal (1 - θ) * (ENNReal.ofReal r)⁻¹ := by
    rw [sub_sub_cancel, ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
      h2_inv, ← ENNReal.ofReal_mul hθ_nn, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ_le),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hinv_real]
  refine ⟨hθ_nn, hθ_le, hθ_pos, ?_⟩
  simpa only [sub_sub_cancel] using
    eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ) h1mθ_mem hinv_enn

/-- For `0 < s`, `2 * s < dim E`, and `2 ≤ q ≤ critExp E s`, every `u : RealFracSobolev E s`
belongs to `L^q(E)`. -/
theorem memLp_of_le_critExp {s q : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s) (u : RealFracSobolev E s) :
    MemLp u.toLp (ENNReal.ofReal q) (volume : Measure E) :=
  (Lp.memLp u.toLp).of_le_of_le (memLp_critExp hs hN u) two_ne_zero
    (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq2)
    (by rw [critExpENN_def]; exact ENNReal.ofReal_le_ofReal hqr)

/-- Quantitative `L^q` embedding bound for all `2 ≤ q ≤ critExp E s`:
there exists `C > 0` such that `eLpNorm u.toLp (ofReal q) volume ≤ ofReal C * ofReal ‖u‖`
for all `u : RealFracSobolev E s`. -/
theorem exists_eLpNorm_le_mul_norm {s q : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RealFracSobolev E s,
      eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨C_crit, hC_pos, hC⟩ := exists_eLpNorm_critExp_le_norm (E := E) hs hN
  have hr2 : 2 < critExp E s := two_lt_critExp hs hN
  set θ : ℝ := (q⁻¹ - (critExp E s)⁻¹) / ((2 : ℝ)⁻¹ - (critExp E s)⁻¹)
  refine ⟨C_crit ^ (1 - θ), Real.rpow_pos_of_pos hC_pos _, fun u ↦ ?_⟩
  obtain ⟨hθ0, hθ1, -, hinterp⟩ := eLpNorm_interp_le (f := (u.toLp : E → ℝ)) (μ := volume)
    hq2 hqr hr2
  have h2 : eLpNorm u.toLp 2 (volume : Measure E) ≤ ENNReal.ofReal ‖u‖ := by
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_toLp_le u)
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  calc eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E)
      ≤ eLpNorm u.toLp 2 volume ^ θ * eLpNorm u.toLp (critExpENN E s) volume ^ (1 - θ) := by
        simpa only [critExpENN_def] using hinterp
    _ ≤ ENNReal.ofReal ‖u‖ ^ θ *
          (ENNReal.ofReal C_crit * ENNReal.ofReal ‖u‖) ^ (1 - θ) := by
        gcongr
        exact hC u
    _ = ENNReal.ofReal C_crit ^ (1 - θ) *
          (ENNReal.ofReal ‖u‖ ^ θ * ENNReal.ofReal ‖u‖ ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1mθ]; ring
    _ = ENNReal.ofReal (C_crit ^ (1 - θ)) * ENNReal.ofReal ‖u‖ := by
        rw [ENNReal.ofReal_rpow_of_pos hC_pos,
          ← ENNReal.rpow_add_of_nonneg _ _ hθ0 h1mθ, add_sub_cancel, ENNReal.rpow_one]

/-- The continuous real-linear Sobolev embedding
`RealFracSobolev E s →L[ℝ] Lp ℝ (ENNReal.ofReal q) volume` for `0 < s`, `2 * s < dim E`, and
`2 ≤ q ≤ 2^*_s`. -/
def toLpQCLM {s q : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s) [Fact (1 ≤ ENNReal.ofReal q)] :
    RealFracSobolev E s →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure E) :=
  let C := (exists_eLpNorm_le_mul_norm (E := E) hs hN hq2 hqr).choose
  let hC := (exists_eLpNorm_le_mul_norm (E := E) hs hN hq2 hqr).choose_spec
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_of_le_critExp hs hN hq2 hqr u).toLp u.toLp
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_of_le_critExp hs hN hq2 hqr (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_of_le_critExp hs hN hq2 hqr u).toLp u.toLp)
            ((memLp_of_le_critExp hs hN hq2 hqr v).toLp v.toLp),
          (memLp_of_le_critExp hs hN hq2 hqr u).coeFn_toLp,
          (memLp_of_le_critExp hs hN hq2 hqr v).coeFn_toLp,
          Lp.coeFn_add u.toLp v.toLp] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, toLp_add, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_of_le_critExp hs hN hq2 hqr (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_of_le_critExp hs hN hq2 hqr u).toLp u.toLp),
          (memLp_of_le_critExp hs hN hq2 hqr u).coeFn_toLp,
          Lp.coeFn_smul c u.toLp] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, toLp_smul, h4, Pi.smul_apply] }
    C
    (fun u ↦ by
      change ‖(memLp_of_le_critExp hs hN hq2 hqr u).toLp u.toLp‖ ≤ C * ‖u‖
      rw [Lp.norm_def, eLpNorm_congr_ae (memLp_of_le_critExp hs hN hq2 hqr u).coeFn_toLp]
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hC.2 u)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.1.le,
        ENNReal.toReal_ofReal (norm_nonneg u)] at h)

/-- The image of `u` under `toLpQCLM` agrees almost everywhere with `u.toLp`. -/
theorem toLpQCLM_ae {s q : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s) [Fact (1 ≤ ENNReal.ofReal q)]
    (u : RealFracSobolev E s) :
    (toLpQCLM hs hN hq2 hqr u : E → ℝ) =ᵐ[volume] u.toLp :=
  (memLp_of_le_critExp hs hN hq2 hqr u).coeFn_toLp

end SubcriticalEmbedding

/-! ### Local and Finite-Measure Rellich Compactness in `L^q` (`2 ≤ q < 2^*_s`) -/

section SubcriticalCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper identity converting `∫ x in Ω, |f x| ^ q` to
`(eLpNorm f (ofReal q) (volume.restrict Ω)).toReal ^ q`. -/
private theorem setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow {Ω : Set E} {f : E → ℝ} {q : ℝ}
    (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Ω)) :
    (∫ x in Ω, |f x| ^ q) =
      (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ q := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hint : Integrable (fun x ↦ |f x| ^ q) (volume.restrict Ω) := by
    simpa only [hq_toReal, Real.norm_eq_abs] using
      hf.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have heq : (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)) ^ q =
      ∫⁻ x in Ω, ENNReal.ofReal (|f x| ^ q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      hq_toReal, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [ENNReal.toReal_rpow, heq,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

/-- Every weakly convergent sequence `u n ⇀ u₀` in `RealFracSobolev E s` has uniformly bounded
`L^{2^*_s}` error `eLpNorm (u n - u₀) (critExpENN E s) volume ≤ ENNReal.ofReal B` with `B > 0`. -/
private theorem exists_critExp_bound_of_weak {s : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (S : Set E),
      eLpNorm (fun x ↦ (u n).toLp x - u₀.toLp x) (critExpENN E s) (volume.restrict S) ≤
        ENNReal.ofReal B := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨C_crit, hC_pos, hC_crit⟩ := exists_eLpNorm_critExp_le_norm (E := E) hs hN
  refine ⟨max (C_crit * (M + ‖u₀‖)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n S ↦ ?_⟩
  have hsub : (fun x ↦ (u n).toLp x - u₀.toLp x) =ᵐ[volume.restrict S] ((u n - u₀).toLp : E → ℝ) :=
    EventuallyEq.symm (ae_restrict_of_ae (toLp_sub (u n) u₀ ▸ Lp.coeFn_sub (u n).toLp u₀.toLp))
  rw [eLpNorm_congr_ae hsub]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((hC_crit (u n - u₀)).trans ?_)
  rw [← ENNReal.ofReal_mul hC_pos.le]
  refine ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left ?_ hC_pos.le).trans (le_max_left _ _))
  calc ‖u n - u₀‖ ≤ ‖u n‖ + ‖u₀‖ := norm_sub_le _ _
    _ ≤ M + ‖u₀‖ := add_le_add_left (hM (u n) (mem_range_self n)) _

/-- **Local subcritical Rellich compactness**: for `0 < s`, `2 * s < dim E`, `2 ≤ q < 2^*_s`,
and any radius `R : ℝ`, weak convergence `u n ⇀ u₀` in `RealFracSobolev E s` implies strong `L^q`
convergence on `Metric.ball 0 R`:
`∫ x in ball 0 R, |(u n).toLp x - u₀.toLp x| ^ q → 0`. -/
theorem tendsto_setIntegral_abs_sub_rpow_zero_of_weak {s q : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hq2 : 2 ≤ q) (hqr : q < critExp E s) (R : ℝ)
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x in ball (0 : E) R, |(u n).toLp x - u₀.toLp x| ^ q) atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  have hr2 : 2 < critExp E s := two_lt_critExp hs hN
  obtain ⟨B, hB_pos, hB⟩ := exists_critExp_bound_of_weak hs hN hw
  set θ : ℝ := (q⁻¹ - (critExp E s)⁻¹) / ((2 : ℝ)⁻¹ - (critExp E s)⁻¹)
  have hinterp_aux := eLpNorm_interp_le (f := (0 : E → ℝ)) (μ := volume) hq2 hqr.le hr2
  have hθ_pos : 0 < θ := hinterp_aux.2.2.1 hqr
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hinterp_aux.2.1
  -- Bound `∫_{B_R} |u_n - u₀|^q` by interpolating `L²(B_R)` and `L^{2^*_s}`.
  have hle : ∀ n : ℕ,
      (∫ x in ball (0 : E) R, |(u n).toLp x - u₀.toLp x| ^ q) ≤
        (∫ x in ball (0 : E) R, ((u n).toLp x - u₀.toLp x) ^ 2) ^ (θ * q / 2) *
          B ^ ((1 - θ) * q) := fun n ↦ by
    set μR := volume.restrict (ball (0 : E) R)
    set d : E → ℝ := fun x ↦ (u n).toLp x - u₀.toLp x
    have hw_ae : ((u n - u₀).toLp : E → ℝ) =ᵐ[μR] d :=
      ae_restrict_of_ae (toLp_sub (u n) u₀ ▸ Lp.coeFn_sub (u n).toLp u₀.toLp)
    have hmem_q : MemLp d (ENNReal.ofReal q) μR :=
      ((memLp_of_le_critExp hs hN hq2 hqr.le (u n - u₀)).restrict _).ae_eq hw_ae
    have hmem_2 : MemLp d 2 μR := ((Lp.memLp (u n - u₀).toLp).restrict _).ae_eq hw_ae
    rw [setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow hq_pos hmem_q]
    have hL2_eq : (∫ x in ball (0 : E) R, (d x) ^ 2) = (eLpNorm d 2 μR).toReal ^ (2 : ℝ) := by
      have hsq := setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow zero_lt_two
        (by simpa only [ENNReal.ofReal_ofNat] using hmem_2)
      simp only [Real.rpow_two, sq_abs, ENNReal.ofReal_ofNat] at hsq
      rw [Real.rpow_two]; exact hsq
    have hinterp := (eLpNorm_interp_le (f := d) (μ := μR) hq2 hqr.le hr2).2.2.2
    rw [← critExpENN_def] at hinterp
    have hprod : eLpNorm d (ENNReal.ofReal q) μR ≤
        eLpNorm d 2 μR ^ θ * ENNReal.ofReal B ^ (1 - θ) :=
      hinterp.trans (by have := hB n (ball (0 : E) R); gcongr)
    have htop : eLpNorm d 2 μR ^ θ * ENNReal.ofReal B ^ (1 - θ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ_pos.le hmem_2.eLpNorm_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg h1mθ ENNReal.ofReal_ne_top)
    have hreal : (eLpNorm d (ENNReal.ofReal q) μR).toReal ≤
        (eLpNorm d 2 μR).toReal ^ θ * B ^ (1 - θ) := by
      have h := ENNReal.toReal_mono htop hprod
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hB_pos.le] at h
    calc (eLpNorm d (ENNReal.ofReal q) μR).toReal ^ q
        ≤ ((eLpNorm d 2 μR).toReal ^ θ * B ^ (1 - θ)) ^ q :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hreal hq_pos.le
      _ = ((eLpNorm d 2 μR).toReal ^ (2 : ℝ)) ^ (θ * q / 2) * B ^ ((1 - θ) * q) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ENNReal.toReal_nonneg,
            ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hB_pos.le]
          congr 2; ring
      _ = (∫ x in ball (0 : E) R, (d x) ^ 2) ^ (θ * q / 2) * B ^ ((1 - θ) * q) := by rw [hL2_eq]
  have hlim_rhs : Tendsto (fun n ↦
      (∫ x in ball (0 : E) R, ((u n).toLp x - u₀.toLp x) ^ 2) ^ (θ * q / 2) *
        B ^ ((1 - θ) * q)) atTop (𝓝 0) := by
    have hpow_pos : 0 < θ * q / 2 := by positivity
    have hpow : Tendsto (fun n ↦
        (∫ x in ball (0 : E) R, ((u n).toLp x - u₀.toLp x) ^ 2) ^ (θ * q / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hpow_pos.ne'] using
        (Real.continuous_rpow_const hpow_pos.le).continuousAt.tendsto.comp
          (tendsto_setIntegral_sq_sub_zero_of_weak hs R hw)
    simpa only [zero_mul] using hpow.mul_const (B ^ ((1 - θ) * q))
  exact squeeze_zero
    (fun _ ↦ setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity)
    hle hlim_rhs

/-- **Finite-measure subcritical Rellich compactness**: for `0 < s`, `2 * s < dim E`,
`2 ≤ q < 2^*_s`, and any measurable set `Ω ⊆ E` with finite Lebesgue measure `volume Ω < ⊤`,
weak convergence `u n ⇀ u₀` in `RealFracSobolev E s` implies strong `L^q(Ω)` convergence:
`∫ x in Ω, |(u n).toLp x - u₀.toLp x| ^ q → 0`. -/
theorem tendsto_setIntegral_abs_sub_rpow_zero_of_measure_lt_top {s q : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hq2 : 2 ≤ q) (hqr : q < critExp E s)
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤)
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x in Ω, |(u n).toLp x - u₀.toLp x| ^ q) atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < critExp E s := critExp_pos hs hN
  have hexp_pos : 0 < 1 - q / critExp E s := sub_pos.mpr ((div_lt_one hr_pos).mpr hqr)
  obtain ⟨B, hB_pos, hB⟩ := exists_critExp_bound_of_weak hs hN hw
  -- Tail measure `volume (Ω \ ball 0 m) → 0` as `m → ∞`.
  have htail_zero : Tendsto (fun m : ℕ ↦ (volume (Ω \ ball (0 : E) (m : ℝ))).toReal)
      atTop (𝓝 0) := by
    have hanti : Antitone (fun m : ℕ ↦ Ω \ ball (0 : E) (m : ℝ)) := fun m₁ m₂ hle ↦
      sdiff_subset_sdiff_right (ball_subset_ball (Nat.cast_le.mpr hle))
    have hinter : (⋂ m : ℕ, Ω \ ball (0 : E) (m : ℝ)) = ∅ := by
      ext x
      simp only [mem_iInter, Set.mem_sdiff, mem_ball, dist_zero_right, mem_empty_iff_false,
        iff_false, not_forall, not_and, not_not]
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact ⟨m, fun _ ↦ hm⟩
    have hmeas_tend : Tendsto (fun m : ℕ ↦ volume (Ω \ ball (0 : E) (m : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hinter, measure_empty] using
        tendsto_measure_iInter_atTop (fun m ↦ (hΩ.diff isOpen_ball.measurableSet).nullMeasurableSet)
          hanti ⟨0, ((measure_mono sdiff_subset).trans_lt hΩ_fin).ne⟩
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tend
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_pow : Tendsto (fun m : ℕ ↦
      (volume (Ω \ ball (0 : E) (m : ℝ))).toReal ^ (1 - q / critExp E s) * B ^ q)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦
        (volume (Ω \ ball (0 : E) (m : ℝ))).toReal ^ (1 - q / critExp E s)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using
        (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp htail_zero
    simpa only [zero_mul] using h1.mul_const (B ^ q)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htail_pow (ε / 2) (half_pos hε)
  have hm_tail : (volume (Ω \ ball (0 : E) (m : ℝ))).toReal ^ (1 - q / critExp E s) * B ^ q <
      ε / 2 := by
    have hnn : 0 ≤ (volume (Ω \ ball (0 : E) (m : ℝ))).toReal ^ (1 - q / critExp E s) * B ^ q := by
      positivity
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hm m le_rfl
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs hN hq2 hqr (m : ℝ) hw)
    (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set d : E → ℝ := fun x ↦ (u n).toLp x - u₀.toLp x
  have hnn : 0 ≤ ∫ x in Ω, |d x| ^ q := setIntegral_nonneg hΩ fun _ _ ↦ by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hmem_q : MemLp d (ENNReal.ofReal q) volume :=
    (memLp_of_le_critExp hs hN hq2 hqr.le (u n - u₀)).ae_eq
      (toLp_sub (u n) u₀ ▸ Lp.coeFn_sub (u n).toLp u₀.toLp)
  have hint_q : Integrable (fun x ↦ |d x| ^ q) volume := by
    simpa only [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
      hmem_q.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  have hsplit : (∫ x in Ω, |d x| ^ q) =
      (∫ x in Ω ∩ ball (0 : E) (m : ℝ), |d x| ^ q) +
        ∫ x in Ω \ ball (0 : E) (m : ℝ), |d x| ^ q := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hΩ.diff isOpen_ball.measurableSet) hint_q.integrableOn hint_q.integrableOn,
      inter_union_sdiff]
  have hnear : (∫ x in Ω ∩ ball (0 : E) (m : ℝ), |d x| ^ q) < ε / 2 := by
    have hle : (∫ x in Ω ∩ ball (0 : E) (m : ℝ), |d x| ^ q) ≤
        ∫ x in ball (0 : E) (m : ℝ), |d x| ^ q :=
      setIntegral_mono_set hint_q.integrableOn (.of_forall fun _ ↦ by positivity)
        (.of_forall fun _ hx ↦ hx.2)
    have hball_nn : 0 ≤ ∫ x in ball (0 : E) (m : ℝ), |d x| ^ q :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity
    have hlt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hball_nn] at hlt
    exact hle.trans_lt hlt
  have hfar : (∫ x in Ω \ ball (0 : E) (m : ℝ), |d x| ^ q) ≤
      (volume (Ω \ ball (0 : E) (m : ℝ))).toReal ^ (1 - q / critExp E s) * B ^ q := by
    set T : Set E := Ω \ ball (0 : E) (m : ℝ)
    have hT_fin : volume T ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hΩ_fin).ne
    rw [setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow hq_pos (hmem_q.restrict T)]
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict T) (f := d) (p := ENNReal.ofReal q) (q := critExpENN E s)
      (by rw [critExpENN_def]; exact ENNReal.ofReal_le_ofReal hqr.le)
      (hmem_q.restrict T).aestronglyMeasurable
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq_pos.le,
      critExpENN_def, ENNReal.toReal_ofReal hr_pos.le] at hholder
    have hcomb : eLpNorm d (ENNReal.ofReal q) (volume.restrict T) ≤
        ENNReal.ofReal B * volume T ^ (1 / q - 1 / critExp E s) := by
      rw [← critExpENN_def] at hholder
      have := hB n T; exact hholder.trans (by gcongr)
    have hdiff_nn : 0 ≤ 1 / q - 1 / critExp E s :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos hqr.le)
    have htop : ENNReal.ofReal B * volume T ^ (1 / q - 1 / critExp E s) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hdiff_nn hT_fin)
    have hreal : (eLpNorm d (ENNReal.ofReal q) (volume.restrict T)).toReal ≤
        B * (volume T).toReal ^ (1 / q - 1 / critExp E s) := by
      have h := ENNReal.toReal_mono htop hcomb
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_pos.le, ← ENNReal.toReal_rpow] at h
    calc (eLpNorm d (ENNReal.ofReal q) (volume.restrict T)).toReal ^ q
        ≤ (B * (volume T).toReal ^ (1 / q - 1 / critExp E s)) ^ q :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hreal hq_pos.le
      _ = (volume T).toReal ^ ((1 / q - 1 / critExp E s) * q) * B ^ q := by
          rw [Real.mul_rpow hB_pos.le (by positivity),
            ← Real.rpow_mul ENNReal.toReal_nonneg, mul_comm]
      _ = (volume T).toReal ^ (1 - q / critExp E s) * B ^ q := by
          congr 2; field_simp [hq_pos.ne']
  linarith

end SubcriticalCompactness

/-! ### Order Monotonicity and Critical/Supercritical `L^q` Embeddings (`dim E ≤ 2 * s`) -/

section OrderMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Order monotonicity of `RealFracSobolev`: if `s' ≤ s` and `u : RealFracSobolev E s`, then
`u.toLp` also belongs to `RealFracSobolev E s'`. -/
def mono {s' s : ℝ} (hs : s' ≤ s) (u : RealFracSobolev E s) : RealFracSobolev E s' :=
  ⟨u.toLp, u.mem_sobolev.mono hs⟩

@[simp]
theorem mono_toLp {s' s : ℝ} (hs : s' ≤ s) (u : RealFracSobolev E s) :
    (mono hs u).toLp = u.toLp := by rfl

@[simp]
theorem mono_zero {s' s : ℝ} (hs : s' ≤ s) :
    mono hs (0 : RealFracSobolev E s) = 0 := by ext; rfl

@[simp]
theorem mono_add {s' s : ℝ} (hs : s' ≤ s) (u v : RealFracSobolev E s) :
    mono hs (u + v) = mono hs u + mono hs v := by ext; rfl

@[simp]
theorem mono_neg {s' s : ℝ} (hs : s' ≤ s) (u : RealFracSobolev E s) :
    mono hs (-u) = -mono hs u := by ext; rfl

@[simp]
theorem mono_sub {s' s : ℝ} (hs : s' ≤ s) (u v : RealFracSobolev E s) :
    mono hs (u - v) = mono hs u - mono hs v := by ext; rfl

@[simp]
theorem mono_smul {s' s : ℝ} (hs : s' ≤ s) (c : ℝ) (u : RealFracSobolev E s) :
    mono hs (c • u) = c • mono hs u := by ext; rfl

/-- Norm bound for order monotonicity when `0 ≤ s' ≤ s`: `‖mono hs u‖ ≤ √2 * ‖u‖`. -/
theorem norm_mono_le {s' s : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s) (u : RealFracSobolev E s) :
    ‖mono hs u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hs0 : 0 ≤ s := hs'.trans hs
  have hint_fn : ∀ {r : ℝ} (hr : 0 ≤ r) (w : RealFracSobolev E r),
      Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * r) * ‖w.fourierLp ξ‖ ^ 2) volume := by
    intro r hr w
    refine ((Lp.memLp w.weightedFourier).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr ?_
    filter_upwards [weightedFourier_ae hr w] with ξ hξ
    have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    have hr_nn : 0 ≤ (2 * π * ‖ξ‖) ^ r := Real.rpow_nonneg hnn r
    rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg hr_nn,
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_ofNat, mul_comm r 2]
  have hfour_eq : (mono hs u).fourierLp = u.fourierLp := by
    rw [fourierLp_def, fourierLp_def, mono_toLp]
  have hint_s' : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s') * ‖u.fourierLp ξ‖ ^ 2)
      volume := by
    simpa only [hfour_eq] using hint_fn hs' (mono hs u)
  have hint_s : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2)
      volume := hint_fn hs0 u
  have hint_2 : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hsq : ‖mono hs u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, fracSeminormSq_eq_integral hs', fracSeminormSq_eq_integral hs0,
      mono_toLp, ← norm_fourierLp u]
    have hflp : ‖u.fourierLp‖ ^ 2 = ∫ ξ : E, ‖u.fourierLp ξ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
      change Complex.reCLM (∫ ξ : E, ⟪u.fourierLp ξ, u.fourierLp ξ⟫_ℂ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      exact integral_congr_ae
        (.of_forall fun ξ ↦ by simp [Complex.reCLM_apply, ← Complex.ofReal_pow])
    simp_rw [hfour_eq]
    rw [hflp, ← integral_add hint_s' hint_2, ← integral_add hint_s hint_2, ← integral_const_mul]
    refine integral_mono (hint_s'.add hint_2) ((hint_s.add hint_2).const_mul 2) fun ξ ↦ ?_
    have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    have hpow_le : (2 * π * ‖ξ‖) ^ (2 * s') ≤ (2 * π * ‖ξ‖) ^ (2 * s) + 1 := by
      by_cases h1 : 2 * π * ‖ξ‖ ≤ 1
      · exact (Real.rpow_le_one hnn h1 (by positivity)).trans
          (by linarith [Real.rpow_nonneg hnn (2 * s)])
      · have hgt : 1 ≤ 2 * π * ‖ξ‖ := (not_le.mp h1).le
        exact (Real.rpow_le_rpow_of_exponent_le hgt
          (mul_le_mul_of_nonneg_left hs zero_le_two)).trans (by linarith)
    have hξ_sq : 0 ≤ ‖u.fourierLp ξ‖ ^ 2 := sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hpow_le hξ_sq
    linarith [mul_nonneg (Real.rpow_nonneg hnn (2 * s)) hξ_sq]
  have hsq' : ‖mono hs u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt zero_le_two]
  exact le_of_sq_le_sq hsq' (by positivity)

/-- Continuous real-linear order-monotonicity embedding
`RealFracSobolev E s →L[ℝ] RealFracSobolev E s'` for `0 ≤ s' ≤ s`. -/
def monoCLM {s' s : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s) :
    RealFracSobolev E s →L[ℝ] RealFracSobolev E s' :=
  LinearMap.mkContinuous
    { toFun := mono hs
      map_add' := mono_add hs
      map_smul' := mono_smul hs }
    (Real.sqrt 2) (norm_mono_le hs' hs)

@[simp]
theorem monoCLM_apply {s' s : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s) (u : RealFracSobolev E s) :
    monoCLM hs' hs u = mono hs u := by rfl

/-- Underlying `L²` equivalence class of `monoCLM hs' hs u`. -/
theorem monoCLM_toLp {s' s : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s) (u : RealFracSobolev E s) :
    (monoCLM hs' hs u).toLp = u.toLp := by rfl

end OrderMonotonicity

section SupercriticalEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_subcrit_order_for_rpow [Nontrivial E] {s q : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hq2 : 2 ≤ q) :
    ∃ s' : ℝ, 0 < s' ∧ s' < s ∧ 2 * s' < Module.finrank ℝ E ∧ q < critExp E s' := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  set s' : ℝ := N * (q - 1) / (2 * q)
  have hq_pos : 0 < q := by linarith
  have hs'_pos : 0 < s' := div_pos (mul_pos hN_pos (by linarith)) (by positivity)
  have h2s'_lt_N : 2 * s' < N := by
    have heq : 2 * s' = N * (q - 1) / q := by dsimp only [s']; field_simp [hq_pos.ne']
    rw [heq, div_lt_iff₀ hq_pos]
    nlinarith
  have hs'_lt_s : s' < s := by linarith
  have hcrit : critExp E s' = 2 * q := by
    rw [critExp_def]
    have hsub : (Module.finrank ℝ E : ℝ) - 2 * s' = N / q := by
      change N - 2 * s' = N / q
      rw [show 2 * s' = N * (q - 1) / q by dsimp only [s']; field_simp [hq_pos.ne']]
      field_simp [hq_pos.ne']; ring
    rw [hsub]
    change 2 * N / (N / q) = 2 * q
    field_simp [hN_pos.ne', hq_pos.ne']
  exact ⟨s', hs'_pos, hs'_lt_s, h2s'_lt_N, by linarith⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- In the critical/supercritical regime `dim E ≤ 2 * s`, every `u : RealFracSobolev E s`
belongs to `L^q(E)` for every finite exponent `2 ≤ q`. -/
theorem memLp_of_finrank_le [Nontrivial E] {s q : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hq2 : 2 ≤ q) (u : RealFracSobolev E s) :
    MemLp u.toLp (ENNReal.ofReal q) (volume : Measure E) := by
  obtain ⟨s', hs', hs's, hNs', hqcrit⟩ := exists_subcrit_order_for_rpow (E := E) hN hq2
  exact mono_toLp hs's.le u ▸ memLp_of_le_critExp hs' hNs' hq2 hqcrit.le (mono hs's.le u)

/-- Quantitative `L^q` embedding bound in the critical/supercritical regime `dim E ≤ 2 * s`
for every `2 ≤ q`: there exists `C > 0` such that
`eLpNorm u.toLp (ofReal q) volume ≤ ofReal C * ofReal ‖u‖` for all `u : RealFracSobolev E s`. -/
theorem exists_eLpNorm_le_mul_norm_of_finrank_le [Nontrivial E] {s q : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hq2 : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RealFracSobolev E s,
      eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨s', hs', hs's, hNs', hqcrit⟩ := exists_subcrit_order_for_rpow (E := E) hN hq2
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_le_mul_norm (E := E) hs' hNs' hq2 hqcrit.le
  refine ⟨C * Real.sqrt 2, mul_pos hC_pos (Real.sqrt_pos.mpr zero_lt_two), fun u ↦ ?_⟩
  calc eLpNorm u.toLp (ENNReal.ofReal q) volume
      = eLpNorm (mono hs's.le u).toLp (ENNReal.ofReal q) volume := by rw [mono_toLp]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖mono hs's.le u‖ := hC (mono hs's.le u)
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt 2 * ‖u‖) := by
        gcongr; exact norm_mono_le hs'.le hs's.le u
    _ = ENNReal.ofReal (C * Real.sqrt 2) * ENNReal.ofReal ‖u‖ := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2), ← mul_assoc, ENNReal.ofReal_mul hC_pos.le]

/-- The continuous real-linear Sobolev embedding
`RealFracSobolev E s →L[ℝ] Lp ℝ (ENNReal.ofReal q) volume` in the critical/supercritical regime
`dim E ≤ 2 * s` (`[Nontrivial E]`, all `2 ≤ q`). -/
def toLpQCLMOfFinrankLe [Nontrivial E] {s q : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hq2 : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] :
    RealFracSobolev E s →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure E) :=
  let hs'_spec := (exists_subcrit_order_for_rpow (E := E) hN hq2).choose_spec
  (toLpQCLM hs'_spec.1 hs'_spec.2.2.1 hq2 hs'_spec.2.2.2.le).comp
    (monoCLM hs'_spec.1.le hs'_spec.2.1.le)

/-- The image of `u` under `toLpQCLMOfFinrankLe` agrees almost everywhere with `u.toLp`. -/
theorem toLpQCLMOfFinrankLe_ae [Nontrivial E] {s q : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hq2 : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)]
    (u : RealFracSobolev E s) :
    (toLpQCLMOfFinrankLe hN hq2 u : E → ℝ) =ᵐ[volume] u.toLp := by
  let hs'_spec := (exists_subcrit_order_for_rpow (E := E) hN hq2).choose_spec
  change (toLpQCLM hs'_spec.1 hs'_spec.2.2.1 hq2 hs'_spec.2.2.2.le
    (monoCLM hs'_spec.1.le hs'_spec.2.1.le u) : E → ℝ) =ᵐ[volume] u.toLp
  refine (toLpQCLM_ae hs'_spec.1 hs'_spec.2.2.1 hq2 hs'_spec.2.2.2.le _).trans ?_
  rw [monoCLM_toLp]

/-- **Local Rellich compactness in the critical/supercritical regime (`dim E ≤ 2 * s`)**:
for `[Nontrivial E]`, `dim E ≤ 2 * s`, `2 ≤ q`, and any radius `R : ℝ`, weak convergence
`u n ⇀ u₀` in `RealFracSobolev E s` implies strong `L^q` convergence on `Metric.ball 0 R`. -/
theorem tendsto_setIntegral_abs_sub_rpow_zero_of_weak_of_finrank_le [Nontrivial E] {s q : ℝ}
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * s) (hq2 : 2 ≤ q) (R : ℝ)
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x in ball (0 : E) R, |(u n).toLp x - u₀.toLp x| ^ q) atTop (𝓝 0) := by
  obtain ⟨s', hs', hs's, hNs', hqcrit⟩ := exists_subcrit_order_for_rpow (E := E) hN hq2
  have hw' : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s') (monoCLM hs'.le hs's.le (u n)))
      atTop (𝓝 (toWeakSpace ℝ (RealFracSobolev E s') (monoCLM hs'.le hs's.le u₀))) := by
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
    intro f
    simpa only [ContinuousLinearMap.comp_apply] using hw (f.comp (monoCLM hs'.le hs's.le))
  simpa only [monoCLM_toLp] using
    tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs' hNs' hq2 hqcrit R hw'

end SupercriticalEmbedding

end PaperLib.RealFracSobolev
