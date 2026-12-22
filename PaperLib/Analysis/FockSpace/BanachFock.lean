module

public import PaperLib.Analysis.FockSpace.BerezinMeasure

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Convergence
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Weighted Lebesgue Spaces $L_\alpha^p(\mathrm{d}\mu)$ and Banach Fock Spaces $F_\alpha^p$

For a Gaussian scale parameter $\alpha > 0$, exponent $p \in (0, \infty]$, and positive Borel
measure $\mu$ on $\mathbb{C}$, this module formalizes:
1. **Gaussian-weighted Lebesgue spaces $L_\alpha^p(\mathrm{d}\mu)$**: the weight
   $w_\alpha(z) = \exp(-\alpha |z|^2 / 2)$, membership `Complex.MemWeightedFockLp`, extended and
   real-valued norms `Complex.weightedFockLpENorm` and `Complex.weightedFockLpNorm`, and the
   high-exponent limit $\lim_{p \to \infty} \|f\|_{p, \mu} = \|f\|_{\infty, \mu}$ for finite $\mu$.
2. **Planar Banach Fock spaces $F_\alpha^p$**: membership `Complex.MemFockLp`, normalized Fock
   norms `Complex.fockAlphaENorm` and `Complex.fockAlphaNorm`, pointwise growth bounds
   $|f(a) e^{-\alpha |a|^2 / 2}| \le \|f\|_{p, \alpha}$ ($1 \le p \le \infty$), continuous
   embeddings $F_\alpha^p \subseteq F_\alpha^q \subseteq F_\alpha^\infty$, the high-exponent
   limit $\lim_{p \to \infty} \|f\|_{p, \alpha} = \|f\|_{\infty, \alpha}$ on
   $\bigcup_{p \ge 1} F_\alpha^p$, and the complex Banach space structure on
   `Complex.FockSpaceLp α p` ($1 \le p \le \infty$).
3. **Reproducing kernels, radial dilations, and witnesses**: `Complex.fockRawKernel`,
   `Complex.fockNormKernelFun` ($\|k_z\|_{p, \alpha} = 1$ and $k_z \to 0$ locally uniformly as
   $|z| \to \infty$), radial dilations `Complex.fockRadialDilate` mapping $F_\alpha^\infty$ into
   $F_\alpha^1$, and non-vacuity witnesses separating $F_\alpha^\infty$ from
   $\bigcup_{p \ge 1} F_\alpha^p$.

## Main declarations

- `Complex.fockWeightAlpha`, `Complex.fockWeightedAlpha`, `Complex.MemWeightedFockLp`,
  `Complex.weightedFockLpENorm`, `Complex.weightedFockLpNorm`,
  `Complex.tendsto_weightedFockLpENorm_atTop`, `Complex.tendsto_weightedFockLpNorm_atTop`
- `Complex.fockAlphaENorm`, `Complex.fockAlphaNorm`, `Complex.MemFockLp`,
  `Complex.norm_apply_mul_exp_le_fockAlphaNorm`, `Complex.fockAlphaNorm_top_le`,
  `Complex.MemFockLp.mono`, `Complex.fockAlphaNorm_le_of_le`,
  `Complex.exists_fockAlphaNorm_le_of_le`, `Complex.tendsto_fockAlphaNorm_atTop_of_memFockLp`,
  `Complex.FockSpaceLp`, `Complex.FockSpaceLp.instNormedAddCommGroup`,
  `Complex.FockSpaceLp.instNormedSpace`, `Complex.FockSpaceLp.instCompleteSpace`
- `Complex.fockRawKernel`, `Complex.fockNormKernelFun`, `Complex.memFockLp_fockNormKernelFun`,
  `Complex.fockAlphaNorm_fockNormKernelFun`, `Complex.tendstoLocallyUniformly_fockNormKernelFun`,
  `Complex.fockRadialDilate`, `Complex.memFockLp_one_fockRadialDilate`,
  `Complex.fockAlphaNorm_top_fockRadialDilate_le`, `Complex.memFockLp_const_one`,
  `Complex.exists_memFockLp_top_not_memFockLp_of_le`

## References

* Sui Huang, Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$*, arXiv:2502.09983
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

/-! ### 1. Gaussian Weight and Weighted Lebesgue Spaces $L_\alpha^p(\mathrm{d}\mu)$ -/

/-- Planar Gaussian weight `w_α(z) = exp (-α / 2 * ‖z‖ ^ 2)`. -/
def fockWeightAlpha (α : ℝ) (z : ℂ) : ℝ :=
  Real.exp (-(α / 2) * ‖z‖ ^ 2)

/-- Definitional equation for `Complex.fockWeightAlpha`. -/
theorem fockWeightAlpha_def (α : ℝ) :
    fockWeightAlpha α = fun z : ℂ ↦ Real.exp (-(α / 2) * ‖z‖ ^ 2) := rfl

/-- Pointwise evaluation of `Complex.fockWeightAlpha`. -/
@[simp, grind =] theorem fockWeightAlpha_apply (α : ℝ) (z : ℂ) :
    fockWeightAlpha α z = Real.exp (-(α / 2) * ‖z‖ ^ 2) := rfl

/-- Strict positivity of `Complex.fockWeightAlpha α z`. -/
theorem fockWeightAlpha_pos (α : ℝ) (z : ℂ) : 0 < fockWeightAlpha α z := Real.exp_pos _

/-- Nonnegativity of `Complex.fockWeightAlpha α z`. -/
theorem fockWeightAlpha_nonneg (α : ℝ) (z : ℂ) : 0 ≤ fockWeightAlpha α z := Real.exp_nonneg _

/-- For `0 ≤ α`, `fockWeightAlpha α z ≤ 1`. -/
theorem fockWeightAlpha_le_one {α : ℝ} (hα : 0 ≤ α) (z : ℂ) : fockWeightAlpha α z ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])

/-- Continuity of `Complex.fockWeightAlpha α`. -/
@[fun_prop] theorem continuous_fockWeightAlpha (α : ℝ) : Continuous (fockWeightAlpha α) := by
  change Continuous fun z : ℂ ↦ Real.exp (-(α / 2) * ‖z‖ ^ 2); fun_prop

/-- Gaussian-weighted function `z ↦ f z * exp (-α / 2 * ‖z‖ ^ 2)`. -/
def fockWeightedAlpha (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * (fockWeightAlpha α z : ℂ)

/-- Definitional equation for `Complex.fockWeightedAlpha`. -/
theorem fockWeightedAlpha_def (α : ℝ) (f : ℂ → ℂ) :
    fockWeightedAlpha α f = fun z : ℂ ↦ f z * (fockWeightAlpha α z : ℂ) := rfl

/-- Pointwise evaluation of `Complex.fockWeightedAlpha`. -/
@[simp, grind =] theorem fockWeightedAlpha_apply (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    fockWeightedAlpha α f z = f z * (fockWeightAlpha α z : ℂ) := rfl

/-- Norm of `Complex.fockWeightedAlpha α f z`. -/
theorem norm_fockWeightedAlpha_apply (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ‖fockWeightedAlpha α f z‖ = ‖f z‖ * fockWeightAlpha α z := by
  rw [fockWeightedAlpha_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (fockWeightAlpha_nonneg α z)]

/-- Membership in the weighted Lebesgue space `L_α^p(dμ)`: `f` is a.e. strongly measurable with
respect to `μ` and `fockWeightedAlpha α f` belongs to `L^p(ℂ, μ)`. -/
def MemWeightedFockLp (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  AEStronglyMeasurable f μ ∧ MemLp (fockWeightedAlpha α f) p μ

/-- Definitional equation for `Complex.MemWeightedFockLp`. -/
theorem memWeightedFockLp_def (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemWeightedFockLp α μ p f = (AEStronglyMeasurable f μ ∧ MemLp (fockWeightedAlpha α f) p μ) :=
  rfl

/-- Characterization of `Complex.MemWeightedFockLp`. -/
@[simp, grind =] theorem memWeightedFockLp_iff (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemWeightedFockLp α μ p f ↔ AEStronglyMeasurable f μ ∧ MemLp (fockWeightedAlpha α f) p μ :=
  Iff.rfl

/-- Extended seminorm `‖f‖_{p, μ}` in `ℝ≥0∞` on `L_α^p(dμ)`. -/
def weightedFockLpENorm (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  eLpNorm (fockWeightedAlpha α f) p μ

/-- Definitional equation for `Complex.weightedFockLpENorm`. -/
theorem weightedFockLpENorm_def (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    weightedFockLpENorm α μ p f = eLpNorm (fockWeightedAlpha α f) p μ := rfl

/-- Real-valued norm `‖f‖_{p, μ}` on `L_α^p(dμ)`. -/
def weightedFockLpNorm (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ :=
  (weightedFockLpENorm α μ p f).toReal

/-- Definitional equation for `Complex.weightedFockLpNorm`. -/
theorem weightedFockLpNorm_def (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    weightedFockLpNorm α μ p f = (weightedFockLpENorm α μ p f).toReal := rfl

private lemma tendsto_rpow_one_div_atTop {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) :
    Tendsto (fun p : ℝ ↦ c ^ (1 / p)) atTop (𝓝 1) := by
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have h1 : Tendsto (fun p : ℝ ↦ (1 : ℝ) / p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun p : ℝ ↦ c.toReal ^ ((1 : ℝ) / p)) atTop (𝓝 1) := by
    have ht := (Real.continuousAt_const_rpow hc_pos.ne').tendsto.comp h1
    rw [Real.rpow_zero] at ht
    exact ht
  have h3 : Tendsto (fun p : ℝ ↦ ENNReal.ofReal (c.toReal ^ ((1 : ℝ) / p))) atTop (𝓝 1) := by
    have ht := (ENNReal.continuous_ofReal.tendsto 1).comp h2
    rw [ENNReal.ofReal_one] at ht
    exact ht
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hctop]

/-- For any finite positive Borel measure `μ` on `ℂ` and `μ`-a.e. strongly measurable `f`, the
extended weighted seminorms converge to `weightedFockLpENorm α μ ∞ f` as `p → ∞`. -/
theorem tendsto_weightedFockLpENorm_atTop (α : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f μ) :
    Tendsto (fun p : ℝ ↦ weightedFockLpENorm α μ (ENNReal.ofReal p) f) atTop
      (𝓝 (weightedFockLpENorm α μ ∞ f)) := by
  set g : ℂ → ℂ := fockWeightedAlpha α f
  have hm : AEStronglyMeasurable g μ :=
    hf.mul (Complex.continuous_ofReal.comp (continuous_fockWeightAlpha α)).aestronglyMeasurable
  by_cases hμ0 : μ Set.univ = 0
  · have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    subst hμ_zero; simp [weightedFockLpENorm_def]
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a', haa', ha'⟩ := exists_between ha
    rw [weightedFockLpENorm_def, eLpNorm_exponent_top hm, eLpNormEssSup_eq_essSup_eNorm] at ha'
    have hpos : 0 < μ {z : ℂ | a' < ‖g z‖ₑ} := by
      by_contra h0; push Not at h0
      have hae : ∀ᵐ z ∂μ, ‖g z‖ₑ ≤ a' := by
        rw [ae_iff]; exact nonpos_iff_eq_zero.mp (by simpa [not_le] using h0)
      exact not_lt_of_ge (essSup_le_of_ae_le a' hae) ha'
    set S : Set ℂ := {z : ℂ | a' < ‖g z‖ₑ}
    have hlim : Tendsto (fun p : ℝ ↦ a' * μ S ^ (1 / p)) atTop (𝓝 a') := by
      simpa using ENNReal.Tendsto.const_mul
        (tendsto_rpow_one_div_atTop hpos.ne' (measure_ne_top μ S))
        (Or.inr (ha'.trans_le le_top).ne)
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp hlim).1 a haa'] with p hp hlt
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have hp_to : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
    obtain ⟨h_meas, hh_meas, hh_ae⟩ := hm.eNorm
    set S' : Set ℂ := {z : ℂ | a' < h_meas z}
    have hS'_meas : MeasurableSet S' := hh_meas measurableSet_Ioi
    have hS_eq : μ S' = μ S := measure_congr (hh_ae.mono fun z hz ↦ by simp [S, S', hz])
    have hlow : a' * μ S ^ (1 / p) ≤ eLpNorm' g p μ := by
      rw [← hS_eq, eLpNorm', one_div, ENNReal.le_rpow_inv_iff hp,
        ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne']
      calc a' ^ p * μ S' = ∫⁻ _ in S', a' ^ p ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in S', h_meas z ^ p ∂μ := setLIntegral_mono_ae' hS'_meas
              (.of_forall fun z hz ↦ ENNReal.rpow_le_rpow (le_of_lt hz) hp.le)
        _ = ∫⁻ z in S', ‖g z‖ₑ ^ p ∂μ := lintegral_congr_ae
              (ae_restrict_of_ae (hh_ae.mono fun z hz ↦ congrArg (· ^ p) hz.symm))
        _ ≤ ∫⁻ z : ℂ, ‖g z‖ₑ ^ p ∂μ := setLIntegral_le_lintegral S' _
    refine hlt.trans_le (hlow.trans_eq ?_)
    rw [weightedFockLpENorm_def, eLpNorm_eq_eLpNorm' hp_ne hp_top hm, hp_to]
  · have htop_ne : weightedFockLpENorm α μ ∞ f ≠ ∞ := (hb.trans_le le_top).ne
    have hlim : Tendsto (fun p : ℝ ↦ weightedFockLpENorm α μ ∞ f * μ Set.univ ^ (1 / p))
        atTop (𝓝 (weightedFockLpENorm α μ ∞ f)) := by
      simpa using ENNReal.Tendsto.const_mul
        (tendsto_rpow_one_div_atTop hμ0 (measure_ne_top μ Set.univ)) (Or.inr htop_ne)
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp hlim).2 b hb] with p hp hgt
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have hp_to : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
    have hup : weightedFockLpENorm α μ (ENNReal.ofReal p) f ≤
        weightedFockLpENorm α μ ∞ f * μ Set.univ ^ (1 / p) := by
      rw [weightedFockLpENorm_def, weightedFockLpENorm_def, eLpNorm_eq_eLpNorm' hp_ne hp_top hm,
        hp_to, eLpNorm_exponent_top hm]
      exact eLpNorm'_le_eLpNormEssSup_mul_rpow_measure_univ hp
    exact hup.trans_lt hgt

/-- For any finite positive Borel measure `μ` on `ℂ` and `f ∈ L_α^∞(dμ)`, the real-valued norms
converge to `weightedFockLpNorm α μ ∞ f` as `p → ∞`. -/
theorem tendsto_weightedFockLpNorm_atTop (α : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : MemWeightedFockLp α μ ∞ f) :
    Tendsto (fun p : ℝ ↦ weightedFockLpNorm α μ (ENNReal.ofReal p) f) atTop
      (𝓝 (weightedFockLpNorm α μ ∞ f)) :=
  (ENNReal.tendsto_toReal hf.2.eLpNorm_lt_top.ne).comp
    (tendsto_weightedFockLpENorm_atTop α μ hf.1)

/-! ### 2. Normalized Fock `p`-Norms, Pointwise Bounds, and Completeness -/

/-- Extended normalized Fock `p`-seminorm `‖f‖_{p, α}` in `ℝ≥0∞` (`0 < p ≤ ∞`). -/
def fockAlphaENorm (α : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ∞ then eLpNorm (fockWeightedAlpha α f) ∞ volume
  else ENNReal.ofReal ((p.toReal * α / (2 * π)) ^ (1 / p.toReal)) *
    eLpNorm (fockWeightedAlpha α f) p volume

/-- Real-valued normalized Fock `p`-norm `‖f‖_{p, α}` (`0 < p ≤ ∞`). -/
def fockAlphaNorm (α : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ :=
  (fockAlphaENorm α p f).toReal

/-- At `p = ∞`, `fockAlphaENorm α ∞ f = eLpNorm (fockWeightedAlpha α f) ∞ volume`. -/
@[simp] theorem fockAlphaENorm_top (α : ℝ) (f : ℂ → ℂ) :
    fockAlphaENorm α ∞ f = eLpNorm (fockWeightedAlpha α f) ∞ volume := by
  simp [fockAlphaENorm]

/-- For `p ≠ ∞`, `fockAlphaENorm α p f` equals the normalized `L^p(ℂ, dA)` weighted seminorm. -/
theorem fockAlphaENorm_of_ne_top (α : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) (f : ℂ → ℂ) :
    fockAlphaENorm α p f = ENNReal.ofReal ((p.toReal * α / (2 * π)) ^ (1 / p.toReal)) *
      eLpNorm (fockWeightedAlpha α f) p volume := by
  simp [fockAlphaENorm, hp]

/-- Membership in the planar Banach Fock space `F_α^p`: `f` is entire and
`fockWeightedAlpha α f ∈ L^p(ℂ, volume)`. -/
def MemFockLp (α : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ MemLp (fockWeightedAlpha α f) p volume

/-- Definitional equation for `Complex.MemFockLp`. -/
theorem memFockLp_def (α : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFockLp α p f = (Differentiable ℂ f ∧ MemLp (fockWeightedAlpha α f) p volume) := rfl

/-- Characterization of `Complex.MemFockLp`. -/
@[simp, grind =] theorem memFockLp_iff (α : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemFockLp α p f ↔ Differentiable ℂ f ∧ MemLp (fockWeightedAlpha α f) p volume := Iff.rfl

/-- `fockAlphaENorm α p f < ∞` whenever `MemFockLp α p f`. -/
theorem MemFockLp.fockAlphaENorm_lt_top {α : ℝ} {p : ℝ≥0∞} {f : ℂ → ℂ} (hf : MemFockLp α p f) :
    fockAlphaENorm α p f < ∞ := by
  by_cases hp : p = ∞
  · subst hp; rw [fockAlphaENorm_top]; exact hf.2.eLpNorm_lt_top
  · rw [fockAlphaENorm_of_ne_top α hp]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.eLpNorm_lt_top

/-- Nonnegativity of `fockAlphaNorm α p f`. -/
theorem fockAlphaNorm_nonneg (α : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : 0 ≤ fockAlphaNorm α p f :=
  ENNReal.toReal_nonneg

private lemma continuous_fockWeightedAlpha {α : ℝ} {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (fockWeightedAlpha α f) := by
  change Continuous fun z : ℂ ↦ f z * (fockWeightAlpha α z : ℂ); fun_prop

/-- For continuous `f : ℂ → ℂ`, `fockAlphaENorm α ∞ f` equals the pointwise supremum
`⨆ z, ‖fockWeightedAlpha α f z‖ₑ`. -/
theorem fockAlphaENorm_top_eq_iSup (α : ℝ) {f : ℂ → ℂ} (hf : Continuous f) :
    fockAlphaENorm α ∞ f = ⨆ z : ℂ, ‖fockWeightedAlpha α f z‖ₑ := by
  rw [fockAlphaENorm_top,
    eLpNorm_exponent_top (continuous_fockWeightedAlpha hf).aestronglyMeasurable, eLpNormEssSup]
  refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun z ↦
      le_iSup (fun w : ℂ ↦ ‖fockWeightedAlpha α f w‖ₑ) z)) (iSup_le fun z ↦ ?_)
  by_contra hlt; push Not at hlt
  set M := essSup (fun w : ℂ ↦ ‖fockWeightedAlpha α f w‖ₑ) (volume : Measure ℂ)
  have hopen : IsOpen {w : ℂ | M < ‖fockWeightedAlpha α f w‖ₑ} :=
    isOpen_lt continuous_const (continuous_eNorm.comp (continuous_fockWeightedAlpha hf))
  have hae : ∀ᵐ w ∂(volume : Measure ℂ), ‖fockWeightedAlpha α f w‖ₑ ≤ M := ae_le_essSup
  rw [ae_iff] at hae
  exact (hopen.measure_pos volume ⟨z, hlt⟩).ne' (by simpa [not_le] using hae)

/-- Pointwise bound in `F_α^∞`: `‖f z‖ * exp (-α / 2 * ‖z‖ ^ 2) ≤ fockAlphaNorm α ∞ f`. -/
theorem norm_apply_mul_exp_le_fockAlphaNorm_top {α : ℝ} {f : ℂ → ℂ}
    (hf : MemFockLp α ∞ f) (z : ℂ) :
    ‖f z‖ * fockWeightAlpha α z ≤ fockAlphaNorm α ∞ f := by
  have hle : ‖fockWeightedAlpha α f z‖ₑ ≤ fockAlphaENorm α ∞ f := by
    rw [fockAlphaENorm_top_eq_iSup α hf.1.continuous]
    exact le_iSup (fun w : ℂ ↦ ‖fockWeightedAlpha α f w‖ₑ) z
  have htr := ENNReal.toReal_mono hf.fockAlphaENorm_lt_top.ne hle
  rwa [toReal_eNorm, norm_fockWeightedAlpha_apply] at htr

private def fockShiftRaw (α : ℝ) (a : ℂ) (f : ℂ → ℂ) (η : ℂ) : ℂ :=
  f (η + a) * Complex.exp (-((α : ℂ) * conj a * η) - ((α / 2 * ‖a‖ ^ 2 : ℝ) : ℂ))

private lemma norm_fockWeightedAlpha_fockShiftRaw (α : ℝ) (a : ℂ) (f : ℂ → ℂ) (η : ℂ) :
    ‖fockWeightedAlpha α (fockShiftRaw α a f) η‖ = ‖fockWeightedAlpha α f (η + a)‖ := by
  simp only [norm_fockWeightedAlpha_apply, fockShiftRaw, fockWeightAlpha_apply, norm_mul,
    Complex.norm_exp, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.sq_norm, normSq_apply]
  ring

private lemma differentiable_fockShiftRaw (α : ℝ) (a : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fockShiftRaw α a f) := by
  change Differentiable ℂ fun η : ℂ ↦
    f (η + a) * Complex.exp (-((α : ℂ) * conj a * η) - ((α / 2 * ‖a‖ ^ 2 : ℝ) : ℂ))
  fun_prop

private lemma fockAlphaNorm_fockShiftRaw (α : ℝ) (a : ℂ) (p : ℝ≥0∞) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    fockAlphaNorm α p (fockShiftRaw α a f) = fockAlphaNorm α p f := by
  have hm1 : AEStronglyMeasurable (fockWeightedAlpha α (fockShiftRaw α a f)) volume :=
    (continuous_fockWeightedAlpha
      (differentiable_fockShiftRaw α a hf).continuous).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fockWeightedAlpha α f) volume :=
    (continuous_fockWeightedAlpha hf.continuous).aestronglyMeasurable
  have heq : eLpNorm (fockWeightedAlpha α (fockShiftRaw α a f)) p volume =
      eLpNorm (fockWeightedAlpha α f) p volume := by
    have hm2_shift : AEStronglyMeasurable (fun η : ℂ ↦ fockWeightedAlpha α f (η + a)) volume :=
      hm2.comp_measurePreserving (measurePreserving_add_right volume a)
    have h1 : eLpNorm (fockWeightedAlpha α (fockShiftRaw α a f)) p volume =
        eLpNorm (fun η : ℂ ↦ fockWeightedAlpha α f (η + a)) p volume :=
      eLpNorm_congr_norm_ae (p := p) hm1 hm2_shift
        (.of_forall fun η ↦ norm_fockWeightedAlpha_fockShiftRaw α a f η)
    have h2 : eLpNorm (fun η : ℂ ↦ fockWeightedAlpha α f (η + a)) p volume =
        eLpNorm (fockWeightedAlpha α f) p volume :=
      MeasureTheory.eLpNorm_comp_measurePreserving hm2 (measurePreserving_add_right volume a)
    exact h1.trans h2
  by_cases hp : p = ∞
  · subst hp; simp [fockAlphaNorm, fockAlphaENorm_top, heq]
  · simp [fockAlphaNorm, fockAlphaENorm_of_ne_top α hp, heq]

private lemma integrable_exp_neg_mul_norm_sub_sq_planar {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    Integrable (fun w : ℂ ↦ Real.exp (-β * ‖z - w‖ ^ 2)) volume := by
  have h0 : Integrable (fun w : ℂ ↦ (β / π) * Real.exp (-β * ‖w‖ ^ 2)) volume := by
    simpa using (integrable_gaussianPlanarMeasure_iff hβ.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hβ 0)
  have hc : β / π ≠ 0 := by positivity
  exact (((integrable_const_mul_iff hc.isUnit _).mp h0).comp_sub_right z).congr
    (.of_forall fun w ↦ by dsimp only; rw [norm_sub_rev])

private lemma integral_exp_neg_mul_norm_sub_sq_planar {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    (∫ w : ℂ, Real.exp (-β * ‖z - w‖ ^ 2)) = π / β := by
  have : IsProbabilityMeasure (gaussianPlanarMeasure β) := ⟨gaussianPlanarMeasure_univ hβ⟩
  have hprob : (∫ w : ℂ, (1 : ℝ) ∂gaussianPlanarMeasure β) = 1 := by simp
  rw [integral_gaussianPlanarMeasure hβ.le] at hprob
  simp only [smul_eq_mul, mul_one, integral_const_mul] at hprob
  have h0 : (∫ w : ℂ, Real.exp (-β * ‖w‖ ^ 2)) = π / β := by
    field_simp [hβ.ne', Real.pi_pos.ne'] at hprob ⊢; linarith
  exact (integral_congr_ae (.of_forall fun w ↦ by simp only [norm_sub_rev])).trans
    ((integral_sub_right_eq_self (fun u : ℂ ↦ Real.exp (-β * ‖u‖ ^ 2)) z).trans h0)

private lemma integrableOn_Ioi_circleMap_radial {h : ℂ → ℝ} (hh : Integrable h volume) (c : ℂ) :
    IntegrableOn (fun r : ℝ ↦ r • ∫ θ in -π..π, h (circleMap c r θ)) (Ioi 0) := by
  have hp := TauCeti.integrableOn_comp_complexPolarCoord_symm_iff.mpr (hh.comp_add_left c)
  rw [_root_.polarCoord_target, Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hp
  have hprod := hp.integral_prod_left
  simp only [TauCeti.add_polarCoord_symm_eq_circleMap, integral_smul,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hprod
  exact hprod

private lemma norm_zero_rpow_le_of_entire {α q : ℝ} (hα : 0 < α) (hq : 1 ≤ q)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hint : Integrable (fun z : ℂ ↦ ‖fockWeightedAlpha α g z‖ ^ q) volume) :
    ‖g 0‖ ^ q ≤ (q * α / (2 * π)) * ∫ z : ℂ, ‖fockWeightedAlpha α g z‖ ^ q := by
  have hq0 : 0 < q := by linarith
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := convexOn_rpow hq
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ q) (Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  have hcircle : ∀ r : ℝ, 0 < r →
      ‖g 0‖ ^ q ≤ (2 * π)⁻¹ * ∫ θ in -π..π, ‖g (circleMap 0 r θ)‖ ^ q := fun r hr ↦ by
    have hper : Function.Periodic (fun θ ↦ g (circleMap 0 r θ)) (2 * π) :=
      fun θ ↦ by simp [periodic_circleMap 0 r θ]
    have hc := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr 0
      hg.differentiableOn.diffContOnCl (c := 0)
    rw [circleIntegral] at hc
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, Nat.zero_add,
      pow_one, deriv_circleMap, sub_zero, smul_eq_mul, ← mul_assoc] at hc
    have hc_simp : (∫ θ in 0..2 * π, I * g (circleMap 0 r θ)) = (2 * π * I : ℂ) * g 0 := by
      refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).symm.trans hc
      have hne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
      calc circleMap 0 r θ * I * (1 / circleMap 0 r θ) * g (circleMap 0 r θ)
          = (circleMap 0 r θ * (1 / circleMap 0 r θ)) * (I * g (circleMap 0 r θ)) := by ring
        _ = I * g (circleMap 0 r θ) := by rw [mul_one_div_cancel hne, one_mul]
    have hg0 : g 0 = (2 * π : ℂ)⁻¹ * ∫ θ in 0..2 * π, g (circleMap 0 r θ) := by
      have hI : (2 * π * I : ℂ) ≠ 0 := by
        simp [Real.pi_pos.ne', Complex.I_ne_zero]
      rw [← mul_right_inj' hI, ← hc_simp, intervalIntegral.integral_const_mul, ← mul_assoc,
        show (2 * π * I : ℂ) * (2 * π : ℂ)⁻¹ = I by
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']]
    have hnorm0 : ‖g 0‖ ≤ (2 * π)⁻¹ * ∫ θ in -π..π, ‖g (circleMap 0 r θ)‖ := by
      have h0eq : (∫ θ in 0..2 * π, g (circleMap 0 r θ)) =
          ∫ θ in -π..π, g (circleMap 0 r θ) := by
        simpa [show -π + 2 * π = π by ring, zero_add] using
          (hper.intervalIntegral_add_eq (-π) 0).symm
      rw [hg0, h0eq, norm_mul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
    let μ₀ : Measure ℝ := (ENNReal.ofReal (2 * π)⁻¹) • volume.restrict (Ioc (-π) π)
    have hμ₀ : IsProbabilityMeasure μ₀ := by
      refine ⟨?_⟩
      change (ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc (-π) π)) univ = 1
      rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_Ioc, sub_neg_eq_add, ← two_mul, smul_eq_mul,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
    have hcont_c : Continuous fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ :=
      (hg.continuous.comp (continuous_circleMap 0 r)).norm
    have hj := hconv.map_integral_le (μ := μ₀) hcont isClosed_Ici
      (.of_forall fun _ ↦ norm_nonneg _)
      ((hcont_c.integrableOn_Ioc (a := -π) (b := π) (μ := volume)).smul_measure
        (c := ENNReal.ofReal (2 * π)⁻¹) ENNReal.ofReal_ne_top)
      (((hcont_c.rpow_const (fun _ ↦ Or.inr (by linarith))).integrableOn_Ioc
        (a := -π) (b := π) (μ := volume)).smul_measure
        (c := ENNReal.ofReal (2 * π)⁻¹) ENNReal.ofReal_ne_top)
    have hinv_nn : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
    simp_rw [μ₀, integral_smul_measure, ENNReal.toReal_ofReal hinv_nn, smul_eq_mul,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hj
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm0 (by linarith)).trans hj
  have hpol := hint.integral_eq_integral_circleMap 0
  have hnorm_cm : ∀ r > (0 : ℝ), ∀ θ : ℝ,
      ‖fockWeightedAlpha α g (circleMap 0 r θ)‖ ^ q =
        Real.exp (-(q * α / 2) * r ^ 2) * ‖g (circleMap 0 r θ)‖ ^ q := fun r hr θ ↦ by
    rw [norm_fockWeightedAlpha_apply, Real.mul_rpow (norm_nonneg _) (fockWeightAlpha_nonneg α _),
      fockWeightAlpha_apply, show ‖circleMap 0 r θ‖ = r by simp [abs_of_pos hr],
      ← Real.exp_mul, mul_comm]
    congr 2; ring
  have hradial : ∀ r > (0 : ℝ),
      ((q * α) * r * Real.exp (-(q * α / 2) * r ^ 2)) * ‖g 0‖ ^ q ≤
        (q * α / (2 * π)) * (r • ∫ θ in -π..π, ‖fockWeightedAlpha α g (circleMap 0 r θ)‖ ^ q) := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (hcircle r hr)
      (by positivity : 0 ≤ (q * α) * r * Real.exp (-(q * α / 2) * r ^ 2))
    have h2 : (∫ θ in -π..π, ‖fockWeightedAlpha α g (circleMap 0 r θ)‖ ^ q) =
        Real.exp (-(q * α / 2) * r ^ 2) * ∫ θ in -π..π, ‖g (circleMap 0 r θ)‖ ^ q := by
      simp_rw [hnorm_cm r hr, intervalIntegral.integral_const_mul]
    rw [smul_eq_mul, h2]; linarith [show
      ((q * α) * r * Real.exp (-(q * α / 2) * r ^ 2)) *
        ((2 * π)⁻¹ * ∫ θ in -π..π, ‖g (circleMap 0 r θ)‖ ^ q) =
      (q * α / (2 * π)) * (r * (Real.exp (-(q * α / 2) * r ^ 2) *
        ∫ θ in -π..π, ‖g (circleMap 0 r θ)‖ ^ q)) by ring]
  have hint_rad : IntegrableOn
      (fun r : ℝ ↦ r • ∫ θ in -π..π, ‖fockWeightedAlpha α g (circleMap 0 r θ)‖ ^ q) (Ioi 0) :=
    integrableOn_Ioi_circleMap_radial hint 0
  have hint_gauss : IntegrableOn
      (fun r : ℝ ↦ (q * α) * r * Real.exp (-(q * α / 2) * r ^ 2)) (Ioi 0) := by
    have h2d := integrable_exp_neg_mul_norm_sub_sq_planar (by positivity : 0 < q * α / 2) 0
    have hrad := (integrableOn_Ioi_circleMap_radial h2d 0).const_mul ((q * α) / (2 * π))
    refine IntegrableOn.congr_fun hrad (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    have hcm : ∀ θ : ℝ, Real.exp (-(q * α / 2) * ‖0 - circleMap 0 r θ‖ ^ 2) =
        Real.exp (-(q * α / 2) * r ^ 2) := fun θ ↦ by
      simp [abs_of_pos hr]
    simp_rw [hcm, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  have hval_gauss : (∫ r in Ioi (0 : ℝ), (q * α) * r * Real.exp (-(q * α / 2) * r ^ 2)) = 1 := by
    have hv := _root_.integral_rpow_mul_exp_neg_mul_rpow
      zero_lt_two (by linarith : (-1 : ℝ) < 1) (by positivity : 0 < q * α / 2)
    have heq : (fun r : ℝ ↦ (q * α) * r * Real.exp (-(q * α / 2) * r ^ 2)) =
        fun r : ℝ ↦ (q * α) * (r ^ (1 : ℝ) * Real.exp (-(q * α / 2) * r ^ (2 : ℝ))) := by
      ext r; simp only [Real.rpow_one, Real.rpow_two]; ring
    rw [heq, integral_const_mul, hv,
      show (1 + 1 : ℝ) / 2 = 1 by ring, Real.Gamma_one,
      show -(1 + 1 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
    field_simp [hq0.ne', hα.ne']
  have hmono := setIntegral_mono_on (hint_gauss.mul_const (‖g 0‖ ^ q))
    (hint_rad.const_mul (q * α / (2 * π))) measurableSet_Ioi fun r hr ↦ hradial r hr
  rw [integral_mul_const, hval_gauss, one_mul, integral_const_mul, ← hpol] at hmono
  exact hmono

/-- Fundamental pointwise bound in `F_α^p` (`0 < α`, `1 ≤ p ≤ ∞`):
`‖f a‖ * exp (-α / 2 * ‖a‖ ^ 2) ≤ fockAlphaNorm α p f`. -/
theorem norm_apply_mul_exp_le_fockAlphaNorm {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : MemFockLp α p f) (a : ℂ) :
    ‖f a‖ * fockWeightAlpha α a ≤ fockAlphaNorm α p f := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact norm_apply_mul_exp_le_fockAlphaNorm_top hf a
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_ge : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hptop hp
  have hp_pos : 0 < p.toReal := by linarith
  set g := fockShiftRaw α a f
  have hg_diff : Differentiable ℂ g := differentiable_fockShiftRaw α a hf.1
  have hg_mem : MemLp (fockWeightedAlpha α g) p volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero hp0).mpr ?_
    have hm1 : AEStronglyMeasurable (fockWeightedAlpha α g) volume :=
      (continuous_fockWeightedAlpha hg_diff.continuous).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fockWeightedAlpha α f) volume :=
      (continuous_fockWeightedAlpha hf.1.continuous).aestronglyMeasurable
    have hm2_shift : AEStronglyMeasurable (fun η : ℂ ↦ fockWeightedAlpha α f (η + a)) volume :=
      hm2.comp_measurePreserving (measurePreserving_add_right volume a)
    rw [eLpNorm_congr_norm_ae (p := p) hm1 hm2_shift
      (.of_forall fun η ↦ norm_fockWeightedAlpha_fockShiftRaw α a f η)]
    change eLpNorm (fockWeightedAlpha α f ∘ fun η : ℂ ↦ η + a) p volume < ∞
    rw [MeasureTheory.eLpNorm_comp_measurePreserving hm2 (measurePreserving_add_right volume a)]
    exact hf.2.eLpNorm_lt_top
  have hg_int : Integrable (fun z : ℂ ↦ ‖fockWeightedAlpha α g z‖ ^ p.toReal) volume :=
    (integrable_norm_rpow_iff (continuous_fockWeightedAlpha hg_diff.continuous).aestronglyMeasurable
      hp0 hptop).mpr hg_mem
  have h0 := norm_zero_rpow_le_of_entire hα hp_ge hg_diff hg_int
  have hg0 : ‖g 0‖ = ‖f a‖ * fockWeightAlpha α a := by
    simp only [g, fockShiftRaw, fockWeightAlpha_apply, zero_add, mul_zero, neg_zero, zero_sub,
      norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    ring_nf
  have hrhs : (p.toReal * α / (2 * π)) * ∫ z : ℂ, ‖fockWeightedAlpha α g z‖ ^ p.toReal =
      fockAlphaNorm α p g ^ p.toReal := by
    have heq : fockAlphaNorm α p g =
        (p.toReal * α / (2 * π)) ^ (1 / p.toReal) *
          (∫ z : ℂ, ‖fockWeightedAlpha α g z‖ ^ p.toReal) ^ (1 / p.toReal) := by
      have hl : (∫⁻ z : ℂ, ‖fockWeightedAlpha α g z‖ₑ ^ p.toReal) =
          ∫⁻ z : ℂ, ENNReal.ofReal (‖fockWeightedAlpha α g z‖ ^ p.toReal) :=
        lintegral_congr fun z ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      rw [fockAlphaNorm, fockAlphaENorm_of_ne_top α hptop, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
          (continuous_fockWeightedAlpha hg_diff.continuous).aestronglyMeasurable,
        ← ENNReal.toReal_rpow, hl,
        integral_eq_lintegral_of_nonneg_ae
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hg_int.aestronglyMeasurable]
    rw [heq, Real.mul_rpow (by positivity) (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one]
  rw [hg0, hrhs, fockAlphaNorm_fockShiftRaw α a p hf.1] at h0
  exact (Real.rpow_le_rpow_iff
    (mul_nonneg (norm_nonneg _) (fockWeightAlpha_nonneg α a))
    (fockAlphaNorm_nonneg α p f) hp_pos).mp h0

/-- Continuous embedding bound `fockAlphaNorm α ∞ f ≤ fockAlphaNorm α p f`
(`0 < α`, `1 ≤ p ≤ ∞`). -/
theorem fockAlphaNorm_top_le {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : MemFockLp α p f) :
    fockAlphaNorm α ∞ f ≤ fockAlphaNorm α p f := by
  have hle : fockAlphaENorm α ∞ f ≤ ENNReal.ofReal (fockAlphaNorm α p f) := by
    rw [fockAlphaENorm_top_eq_iSup α hf.1.continuous]
    refine iSup_le fun z ↦ ?_
    rw [← ofReal_norm, norm_fockWeightedAlpha_apply]
    exact ENNReal.ofReal_le_ofReal (norm_apply_mul_exp_le_fockAlphaNorm hα hp hf z)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (fockAlphaNorm_nonneg α p f)] at htr

/-- Monotonicity of Fock space membership: `MemFockLp α p f → MemFockLp α q f` for `0 < α` and
`1 ≤ p ≤ q ≤ ∞`. -/
theorem MemFockLp.mono {α : ℝ} (hα : 0 < α) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {f : ℂ → ℂ} (hf : MemFockLp α p f) : MemFockLp α q f := by
  refine ⟨hf.1, ?_⟩
  have hm : AEStronglyMeasurable (fockWeightedAlpha α f) volume :=
    (continuous_fockWeightedAlpha hf.1.continuous).aestronglyMeasurable
  rcases eq_or_ne q ∞ with rfl | hqtop
  · refine memLp_top_of_bound hm (fockAlphaNorm α p f) (.of_forall fun z ↦ ?_)
    rw [norm_fockWeightedAlpha_apply]
    exact norm_apply_mul_exp_le_fockAlphaNorm hα hp hf z
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top hqtop hpq
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpq_r : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop hpq
  have hintp : Integrable (fun z : ℂ ↦ ‖fockWeightedAlpha α f z‖ ^ p.toReal) volume :=
    (integrable_norm_rpow_iff hm hp0 hptop).mpr hf.2
  refine (integrable_norm_rpow_iff hm hq0 hqtop).mp ?_
  let M : ℝ := fockAlphaNorm α p f
  have hM : 0 ≤ M := fockAlphaNorm_nonneg α p f
  refine (hintp.const_mul (M ^ (q.toReal - p.toReal))).mono'
    (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hzn : ‖fockWeightedAlpha α f z‖ ≤ M := by
    rw [norm_fockWeightedAlpha_apply]
    exact norm_apply_mul_exp_le_fockAlphaNorm hα hp hf z
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖fockWeightedAlpha α f z‖ ^ q.toReal
      = ‖fockWeightedAlpha α f z‖ ^ (q.toReal - p.toReal) *
          ‖fockWeightedAlpha α f z‖ ^ p.toReal := by
        rw [← Real.rpow_add' (norm_nonneg _) (by positivity), sub_add_cancel]
    _ ≤ M ^ (q.toReal - p.toReal) * ‖fockWeightedAlpha α f z‖ ^ p.toReal := by
        gcongr

private lemma fockAlphaNorm_eq_rpow_integral {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hptop : p ≠ ∞) {f : ℂ → ℂ} (hf : MemFockLp α p f) :
    fockAlphaNorm α p f = ((p.toReal * α / (2 * π)) *
      ∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hm : AEStronglyMeasurable (fockWeightedAlpha α f) volume :=
    (continuous_fockWeightedAlpha hf.1.continuous).aestronglyMeasurable
  have hint : Integrable (fun z : ℂ ↦ ‖fockWeightedAlpha α f z‖ ^ p.toReal) volume :=
    (integrable_norm_rpow_iff hm hp0 hptop).mpr hf.2
  have hl : (∫⁻ z : ℂ, ‖fockWeightedAlpha α f z‖ₑ ^ p.toReal) =
      ∫⁻ z : ℂ, ENNReal.ofReal (‖fockWeightedAlpha α f z‖ ^ p.toReal) :=
    lintegral_congr fun z ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [fockAlphaNorm, fockAlphaENorm_of_ne_top α hptop, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm,
    ← ENNReal.toReal_rpow, hl,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint.aestronglyMeasurable,
    ← Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]

private lemma fockAlphaNorm_le_interp {α : ℝ} (hα : 0 < α) {p₀ q : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hlt : p₀ < q) (hq_top : q ≠ ∞) {f : ℂ → ℂ} (hf : MemFockLp α p₀ f)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ z : ℂ, ‖fockWeightedAlpha α f z‖ ≤ M) :
    fockAlphaNorm α q f ≤ (q.toReal / p₀.toReal) ^ (1 / q.toReal) *
      (fockAlphaNorm α p₀ f) ^ (p₀.toReal / q.toReal) * M ^ (1 - p₀.toReal / q.toReal) := by
  have hp₀_top : p₀ ≠ ∞ := ne_top_of_lt hlt
  have hp₀_ne : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hq_ne : q ≠ 0 := (zero_lt_one.trans_le (hp₀.trans hlt.le)).ne'
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_ne hp₀_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne hq_top
  have hpq_r : p₀.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hlt
  have hqf : MemFockLp α q f := hf.mono hα hp₀ hlt.le
  have hm : AEStronglyMeasurable (fockWeightedAlpha α f) volume :=
    (continuous_fockWeightedAlpha hf.1.continuous).aestronglyMeasurable
  have hint0 := (integrable_norm_rpow_iff hm hp₀_ne hp₀_top).mpr hf.2
  have hintq := (integrable_norm_rpow_iff hm hq_ne hq_top).mpr hqf.2
  have hdom : (∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ q.toReal) ≤
      M ^ (q.toReal - p₀.toReal) * ∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ p₀.toReal := by
    rw [← integral_const_mul]
    refine integral_mono hintq (hint0.const_mul _) fun z ↦ ?_
    have hzn := hM z
    calc ‖fockWeightedAlpha α f z‖ ^ q.toReal
        = ‖fockWeightedAlpha α f z‖ ^ (q.toReal - p₀.toReal) *
            ‖fockWeightedAlpha α f z‖ ^ p₀.toReal := by
            rw [← Real.rpow_add' (norm_nonneg _) (by positivity), sub_add_cancel]
      _ ≤ M ^ (q.toReal - p₀.toReal) * ‖fockWeightedAlpha α f z‖ ^ p₀.toReal := by gcongr
  have h0eq : (p₀.toReal * α / (2 * π)) * ∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ p₀.toReal =
      fockAlphaNorm α p₀ f ^ p₀.toReal := by
    rw [fockAlphaNorm_eq_rpow_integral hα hp₀_ne hp₀_top hf, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hp₀_pos.ne', Real.rpow_one]
  have hmul : (q.toReal * α / (2 * π)) * ∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ q.toReal ≤
      ((q.toReal / p₀.toReal) * fockAlphaNorm α p₀ f ^ p₀.toReal) * M ^ (q.toReal - p₀.toReal) := by
    calc (q.toReal * α / (2 * π)) * ∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ q.toReal
        ≤ (q.toReal * α / (2 * π)) *
            (M ^ (q.toReal - p₀.toReal) * ∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ p₀.toReal) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
      _ = (q.toReal / p₀.toReal) * ((p₀.toReal * α / (2 * π)) *
            ∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ p₀.toReal) * M ^ (q.toReal - p₀.toReal) := by
          field_simp [hp₀_pos.ne', hα.ne', Real.pi_pos.ne']
      _ = ((q.toReal / p₀.toReal) * fockAlphaNorm α p₀ f ^ p₀.toReal) *
            M ^ (q.toReal - p₀.toReal) := by rw [h0eq]
  rw [fockAlphaNorm_eq_rpow_integral hα hq_ne hq_top hqf]
  calc ((q.toReal * α / (2 * π)) * ∫ z : ℂ, ‖fockWeightedAlpha α f z‖ ^ q.toReal) ^ (1 / q.toReal)
      ≤ (((q.toReal / p₀.toReal) * fockAlphaNorm α p₀ f ^ p₀.toReal) *
          M ^ (q.toReal - p₀.toReal)) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow (by positivity) hmul (by positivity)
    _ = ((q.toReal / p₀.toReal) ^ (1 / q.toReal) *
          (fockAlphaNorm α p₀ f ^ p₀.toReal) ^ (1 / q.toReal)) *
          (M ^ (q.toReal - p₀.toReal)) ^ (1 / q.toReal) := by
        rw [Real.mul_rpow (mul_nonneg (by positivity)
            (Real.rpow_nonneg (fockAlphaNorm_nonneg α p₀ f) _)) (Real.rpow_nonneg hM_nn _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (fockAlphaNorm_nonneg α p₀ f) _)]
    _ = (q.toReal / p₀.toReal) ^ (1 / q.toReal) *
          (fockAlphaNorm α p₀ f) ^ (p₀.toReal / q.toReal) * M ^ (1 - p₀.toReal / q.toReal) := by
        rw [← Real.rpow_mul (fockAlphaNorm_nonneg α p₀ f), ← Real.rpow_mul hM_nn]
        congr 2
        · congr 1; ring
        · field_simp [hq_pos.ne']

/-- Continuous inclusion norm bound on `F_α^p ⊆ F_α^q`: for `0 < α` and `1 ≤ p ≤ q < ∞`,
`fockAlphaNorm α q f ≤ (q.toReal / p.toReal) ^ (1 / q.toReal) * fockAlphaNorm α p f`. -/
theorem fockAlphaNorm_le_of_le {α : ℝ} (hα : 0 < α) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) (hqtop : q ≠ ∞) {f : ℂ → ℂ} (hf : MemFockLp α p f) :
    fockAlphaNorm α q f ≤ (q.toReal / p.toReal) ^ (1 / q.toReal) * fockAlphaNorm α p f := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hqtop
    rw [div_self hp_pos.ne', Real.one_rpow, one_mul]
  have hM : ∀ z : ℂ, ‖fockWeightedAlpha α f z‖ ≤ fockAlphaNorm α p f := fun z ↦ by
    rw [norm_fockWeightedAlpha_apply]; exact norm_apply_mul_exp_le_fockAlphaNorm hα hp hf z
  refine (fockAlphaNorm_le_interp hα hp hlt hqtop hf (fockAlphaNorm_nonneg α p f) hM).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add' (fockAlphaNorm_nonneg α p f) (by norm_num),
    add_sub_cancel, Real.rpow_one]

/-- Uniform continuous inclusion constant for `F_α^p ⊆ F_α^q` (`0 < α`, `1 ≤ p ≤ q ≤ ∞`). -/
theorem exists_fockAlphaNorm_le_of_le {α : ℝ} (hα : 0 < α) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) :
    ∃ C > 0, ∀ {f : ℂ → ℂ}, MemFockLp α p f → fockAlphaNorm α q f ≤ C * fockAlphaNorm α p f := by
  rcases eq_or_ne q ∞ with rfl | hqtop
  · exact ⟨1, zero_lt_one, fun hf ↦ by rw [one_mul]; exact fockAlphaNorm_top_le hα hp hf⟩
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top hqtop hpq
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (hp.trans hpq)).ne' hqtop
  exact ⟨(q.toReal / p.toReal) ^ (1 / q.toReal), by positivity,
    fun hf ↦ fockAlphaNorm_le_of_le hα hp hpq hqtop hf⟩

/-- High-exponent limit on `⋃_{1 ≤ p < ∞} F_α^p`: if `MemFockLp α p₀ f` for some `1 ≤ p₀ < ∞`,
then `lim_{p → ∞} fockAlphaNorm α p f = fockAlphaNorm α ∞ f`. -/
theorem tendsto_fockAlphaNorm_atTop_of_memFockLp {α : ℝ} (hα : 0 < α) {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) {f : ℂ → ℂ} (hf : MemFockLp α p₀ f) :
    Tendsto (fun p : ℝ ↦ fockAlphaNorm α (ENNReal.ofReal p) f) atTop
      (𝓝 (fockAlphaNorm α ∞ f)) := by
  have hinf : MemFockLp α ∞ f := hf.mono hα hp₀ le_top
  by_cases hf0 : f = 0
  · subst hf0
    have hz : ∀ q : ℝ≥0∞, fockAlphaNorm α q (0 : ℂ → ℂ) = 0 := fun q ↦ by
      have hw : fockWeightedAlpha α (0 : ℂ → ℂ) = 0 := by ext z; simp [fockWeightedAlpha]
      rw [fockAlphaNorm, fockAlphaENorm]
      split_ifs <;> simp [hw]
    simp_rw [hz]
    exact tendsto_const_nhds
  have hne_inf : fockAlphaNorm α ∞ f ≠ 0 := by
    intro h0
    apply hf0; ext z
    have hpt := norm_apply_mul_exp_le_fockAlphaNorm_top hinf z
    rw [h0] at hpt
    have hprod : ‖f z‖ * fockWeightAlpha α z = 0 :=
      le_antisymm hpt (mul_nonneg (norm_nonneg _) (fockWeightAlpha_nonneg α z))
    rcases mul_eq_zero.mp hprod with hfz | hw
    · exact norm_eq_zero.mp hfz
    · exact absurd hw (fockWeightAlpha_pos α z).ne'
  have hne_p0 : fockAlphaNorm α p₀ f ≠ 0 := by
    intro h0
    apply hne_inf
    exact le_antisymm ((fockAlphaNorm_top_le hα hp₀ hf).trans_eq h0) (fockAlphaNorm_nonneg α ∞ f)
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp₀).ne' hp₀_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h := fun p : ℝ ↦ ((p / p₀.toReal) ^ (1 / p)) * (fockAlphaNorm α p₀ f) ^ (p₀.toReal / p) *
      (fockAlphaNorm α ∞ f) ^ (1 - p₀.toReal / p))
    tendsto_const_nhds ?_ ?_ ?_
  · have h1 : Tendsto (fun p : ℝ ↦ (p / p₀.toReal) ^ (1 / p)) atTop (𝓝 1) := by
      have hlog : Tendsto (fun p : ℝ ↦ (1 / p) * Real.log (p / p₀.toReal)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero |> fun h ↦ by
            simpa using h
        have h2 : Tendsto
            (fun p : ℝ ↦ (1 / p₀.toReal) * (Real.log (p / p₀.toReal) / (p / p₀.toReal)))
            atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul
            (hcomp.comp (tendsto_id.atTop_div_const hp₀_pos))
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
        field_simp [hp.ne', hp₀_pos.ne']
      have h1_aux : Tendsto (fun p : ℝ ↦ Real.exp ((1 / p) * Real.log (p / p₀.toReal)))
          atTop (𝓝 1) := by
        have hcomp := (Real.continuous_exp.tendsto 0).comp hlog
        rw [Real.exp_zero] at hcomp
        exact hcomp
      refine h1_aux.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    have h2 : Tendsto (fun p : ℝ ↦ (fockAlphaNorm α p₀ f) ^ (p₀.toReal / p)) atTop (𝓝 1) := by
      have hexp : Tendsto (fun p : ℝ ↦ p₀.toReal / p) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hbase := (Real.continuous_const_rpow hne_p0).tendsto 0
      rw [Real.rpow_zero] at hbase
      exact hbase.comp hexp
    have h3 : Tendsto (fun p : ℝ ↦ (fockAlphaNorm α ∞ f) ^ (1 - p₀.toReal / p)) atTop
        (𝓝 (fockAlphaNorm α ∞ f)) := by
      have hexp : Tendsto (fun p : ℝ ↦ (1 : ℝ) - p₀.toReal / p) atTop (𝓝 1) := by
        have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds (x := p₀.toReal).div_atTop tendsto_id)
        rw [sub_zero] at hsub
        exact hsub
      have hbase := (Real.continuous_const_rpow hne_inf).tendsto 1
      rw [Real.rpow_one] at hbase
      exact hbase.comp hexp
    simpa only [one_mul] using (h1.mul h2).mul h3
  · filter_upwards [eventually_ge_atTop (max p₀.toReal 1)] with p hp
    have hp_gt : p₀.toReal ≤ p := (le_max_left _ _).trans hp
    have hp1_r : 1 ≤ p := (le_max_right _ _).trans hp
    have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1_r
    have hp₀_le_p : p₀ ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_toReal hp₀_top]
      exact ENNReal.ofReal_le_ofReal hp_gt
    exact fockAlphaNorm_top_le hα hp1 (hf.mono hα hp₀ hp₀_le_p)
  · filter_upwards [eventually_gt_atTop (max p₀.toReal 1)] with p hp
    have hp_gt : p₀.toReal < p := (le_max_left _ _).trans_lt hp
    have hp_pos : 0 < p := by linarith
    have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
    have hlt : p₀ < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_toReal hp₀_top]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp₀_pos.le |>.mpr hp_gt
    have hM : ∀ z : ℂ, ‖fockWeightedAlpha α f z‖ ≤ fockAlphaNorm α ∞ f := fun z ↦ by
      rw [norm_fockWeightedAlpha_apply]; exact norm_apply_mul_exp_le_fockAlphaNorm_top hinf z
    simpa only [hp_toReal] using
      fockAlphaNorm_le_interp hα hp₀ hlt ENNReal.ofReal_ne_top hf (fockAlphaNorm_nonneg α ∞ f) hM

/-- The planar Banach Fock space `F_α^p` as a subtype of `ℂ → ℂ`. -/
def FockSpaceLp (α : ℝ) (p : ℝ≥0∞) : Type :=
  {f : ℂ → ℂ // MemFockLp α p f}

namespace FockSpaceLp

instance instFunLike (α : ℝ) (p : ℝ≥0∞) : FunLike (FockSpaceLp α p) ℂ ℂ where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext h

@[simp] theorem coe_apply {α : ℝ} {p : ℝ≥0∞} (f : FockSpaceLp α p) (z : ℂ) :
    f z = f.val z := rfl

@[ext] theorem ext {α : ℝ} {p : ℝ≥0∞} {f g : FockSpaceLp α p} (h : ∀ z : ℂ, f z = g z) :
    f = g := Subtype.ext (funext h)

instance instZero (α : ℝ) (p : ℝ≥0∞) : Zero (FockSpaceLp α p) where
  zero := ⟨0, differentiable_const 0, by
    have hz : fockWeightedAlpha α (0 : ℂ → ℂ) = 0 := by ext z; simp [fockWeightedAlpha]
    rw [hz]; exact MemLp.zero⟩

instance instAdd (α : ℝ) (p : ℝ≥0∞) : Add (FockSpaceLp α p) where
  add f g := ⟨f.val + g.val, f.property.1.add g.property.1, by
    have heq : fockWeightedAlpha α (f.val + g.val) =
        fockWeightedAlpha α f.val + fockWeightedAlpha α g.val := by
      ext z; simp [fockWeightedAlpha, add_mul]
    rw [heq]; exact f.property.2.add g.property.2⟩

instance instNeg (α : ℝ) (p : ℝ≥0∞) : Neg (FockSpaceLp α p) where
  neg f := ⟨-f.val, f.property.1.neg, by
    have heq : fockWeightedAlpha α (-f.val) = -fockWeightedAlpha α f.val := by
      ext z; simp [fockWeightedAlpha]
    rw [heq]; exact f.property.2.neg⟩

instance instSub (α : ℝ) (p : ℝ≥0∞) : Sub (FockSpaceLp α p) where
  sub f g := ⟨f.val - g.val, f.property.1.sub g.property.1, by
    have heq : fockWeightedAlpha α (f.val - g.val) =
        fockWeightedAlpha α f.val - fockWeightedAlpha α g.val := by
      ext z; simp [fockWeightedAlpha, sub_mul]
    rw [heq]; exact f.property.2.sub g.property.2⟩

@[simp] theorem val_zero (α : ℝ) (p : ℝ≥0∞) : (0 : FockSpaceLp α p).val = (0 : ℂ → ℂ) := rfl

@[simp] theorem val_add {α : ℝ} {p : ℝ≥0∞} (f g : FockSpaceLp α p) :
    (f + g).val = f.val + g.val := rfl

@[simp] theorem val_neg {α : ℝ} {p : ℝ≥0∞} (f : FockSpaceLp α p) :
    (-f).val = -f.val := rfl

@[simp] theorem val_sub {α : ℝ} {p : ℝ≥0∞} (f g : FockSpaceLp α p) :
    (f - g).val = f.val - g.val := rfl

instance instAddCommGroup (α : ℝ) (p : ℝ≥0∞) : AddCommGroup (FockSpaceLp α p) where
  add_assoc a b c := Subtype.ext (add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (zero_add a.val)
  add_zero a := Subtype.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.val)
  add_comm a b := Subtype.ext (add_comm a.val b.val)

instance instModule (α : ℝ) (p : ℝ≥0∞) : Module ℂ (FockSpaceLp α p) where
  smul c f := ⟨c • f.val, f.property.1.const_smul c, by
    have heq : fockWeightedAlpha α (c • f.val) = c • fockWeightedAlpha α f.val := by
      ext z
      change (c * f.val z) * (fockWeightAlpha α z : ℂ) =
        c * (f.val z * (fockWeightAlpha α z : ℂ))
      ring
    rw [heq]; exact f.property.2.const_smul c⟩
  one_smul a := Subtype.ext (one_smul ℂ a.val)
  mul_smul c₁ c₂ a := Subtype.ext (mul_smul c₁ c₂ a.val)
  smul_zero c := Subtype.ext (by change c • (0 : ℂ → ℂ) = 0; exact smul_zero c)
  smul_add c a b := Subtype.ext (by
    change c • (a.val + b.val) = c • a.val + c • b.val; exact smul_add c a.val b.val)
  add_smul c₁ c₂ a := Subtype.ext (by
    change (c₁ + c₂) • a.val = c₁ • a.val + c₂ • a.val; exact add_smul c₁ c₂ a.val)
  zero_smul a := Subtype.ext (by
    change (0 : ℂ) • a.val = 0; exact zero_smul ℂ a.val)

@[simp] theorem val_smul {α : ℝ} {p : ℝ≥0∞} (c : ℂ) (f : FockSpaceLp α p) :
    (c • f).val = c • f.val := rfl

private def fockScaleFactor (α : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then 1 else ENNReal.ofReal ((p.toReal * α / (2 * π)) ^ (1 / p.toReal))

private lemma fockAlphaENorm_eq_scale_mul (α : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    fockAlphaENorm α p f = fockScaleFactor α p * eLpNorm (fockWeightedAlpha α f) p volume := by
  by_cases hp : p = ∞
  · subst hp; simp [fockAlphaENorm, fockScaleFactor]
  · simp [fockAlphaENorm, fockScaleFactor, hp]

/-- `NormedAddCommGroup` on `FockSpaceLp α p` for `0 < α` and `1 ≤ p ≤ ∞`. -/
instance instNormedAddCommGroup (α : ℝ) (p : ℝ≥0∞) [hα : Fact (0 < α)] [hp : Fact (1 ≤ p)] :
    NormedAddCommGroup (FockSpaceLp α p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ fockAlphaNorm α p f.val
      map_zero' := by
        have hz : fockWeightedAlpha α (0 : ℂ → ℂ) = 0 := by ext z; simp [fockWeightedAlpha]
        change fockAlphaNorm α p (0 : ℂ → ℂ) = 0
        simp only [fockAlphaNorm, fockAlphaENorm_eq_scale_mul, hz, eLpNorm_zero,
          mul_zero, ENNReal.toReal_zero]
      add_le' := fun f g ↦ by
        have heq : fockWeightedAlpha α (f + g).val =
            fockWeightedAlpha α f.val + fockWeightedAlpha α g.val := by
          ext z
          change (f.val z + g.val z) * (fockWeightAlpha α z : ℂ) =
            f.val z * (fockWeightAlpha α z : ℂ) + g.val z * (fockWeightAlpha α z : ℂ)
          ring
        have htri : eLpNorm (fockWeightedAlpha α f.val + fockWeightedAlpha α g.val) p volume ≤
            eLpNorm (fockWeightedAlpha α f.val) p volume +
              eLpNorm (fockWeightedAlpha α g.val) p volume :=
          eLpNorm_add_le hp.out
        have hmul : fockAlphaENorm α p (f + g).val ≤
            fockAlphaENorm α p f.val + fockAlphaENorm α p g.val := by
          rw [fockAlphaENorm_eq_scale_mul, fockAlphaENorm_eq_scale_mul,
            fockAlphaENorm_eq_scale_mul, ← mul_add, heq]
          exact mul_le_mul_of_nonneg_left htri bot_le
        have hfin : fockAlphaENorm α p f.val + fockAlphaENorm α p g.val ≠ ∞ :=
          ENNReal.add_ne_top.mpr
            ⟨f.property.fockAlphaENorm_lt_top.ne, g.property.fockAlphaENorm_lt_top.ne⟩
        rw [fockAlphaNorm, fockAlphaNorm, fockAlphaNorm, ← ENNReal.toReal_add
          f.property.fockAlphaENorm_lt_top.ne g.property.fockAlphaENorm_lt_top.ne]
        exact ENNReal.toReal_mono hfin hmul
      neg' := fun f ↦ by
        have heq : fockWeightedAlpha α (-f).val = -fockWeightedAlpha α f.val := by
          ext z
          change (-f.val z) * (fockWeightAlpha α z : ℂ) =
            -(f.val z * (fockWeightAlpha α z : ℂ))
          ring
        rw [fockAlphaNorm, fockAlphaNorm, fockAlphaENorm_eq_scale_mul,
          fockAlphaENorm_eq_scale_mul, heq, eLpNorm_neg]
      eq_zero_of_map_eq_zero' := fun f hf0 ↦ by
        refine Subtype.ext (funext fun z ↦ ?_)
        change f.val z = 0
        have hle := norm_apply_mul_exp_le_fockAlphaNorm hα.out hp.out f.property z
        rw [show fockAlphaNorm α p f.val = 0 from hf0] at hle
        have hnonneg : 0 ≤ ‖f.val z‖ * fockWeightAlpha α z :=
          mul_nonneg (norm_nonneg _) (fockWeightAlpha_nonneg α z)
        have hprod : ‖f.val z‖ * fockWeightAlpha α z = 0 := le_antisymm hle hnonneg
        rcases mul_eq_zero.mp hprod with hfz | hw
        · exact norm_eq_zero.mp hfz
        · exact absurd hw (fockWeightAlpha_pos α z).ne' }

private lemma norm_eq_fockAlphaNorm (α : ℝ) (p : ℝ≥0∞) [Fact (0 < α)] [Fact (1 ≤ p)]
    (f : FockSpaceLp α p) : ‖f‖ = fockAlphaNorm α p f.val := rfl

/-- `NormedSpace ℂ` on `FockSpaceLp α p` for `0 < α` and `1 ≤ p ≤ ∞`. -/
instance instNormedSpace (α : ℝ) (p : ℝ≥0∞) [Fact (0 < α)] [Fact (1 ≤ p)] :
    NormedSpace ℂ (FockSpaceLp α p) where
  norm_smul_le c f := by
    have heq : fockWeightedAlpha α (c • f).val = c • fockWeightedAlpha α f.val := by
      ext z
      change (c * f.val z) * (fockWeightAlpha α z : ℂ) =
        c * (f.val z * (fockWeightAlpha α z : ℂ))
      ring
    rw [norm_eq_fockAlphaNorm, norm_eq_fockAlphaNorm, fockAlphaNorm, fockAlphaNorm,
      fockAlphaENorm_eq_scale_mul, fockAlphaENorm_eq_scale_mul,
      heq, eLpNorm_const_smul, ← mul_assoc, mul_comm (fockScaleFactor α p) ‖c‖ₑ, mul_assoc,
      ENNReal.toReal_mul, toReal_eNorm]

/-- Completeness of `FockSpaceLp α p` for `0 < α` and `1 ≤ p ≤ ∞`. -/
instance instCompleteSpace (α : ℝ) (p : ℝ≥0∞) [hα : Fact (0 < α)] [hp : Fact (1 ≤ p)] :
    CompleteSpace (FockSpaceLp α p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hloc_cauchy : ∀ R : ℝ, UniformCauchySeqOn (fun n : ℕ ↦ (u n : ℂ → ℂ)) atTop
      (Metric.closedBall 0 R) := fun R ↦ by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu
      (ε * Real.exp (-(α / 2) * max R 0 ^ 2)) (by positivity)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hzr : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0)
    have hα_pos : 0 < α := hα.out
    have hexp_le : Real.exp (-(α / 2) * max R 0 ^ 2) ≤ fockWeightAlpha α z := by
      rw [fockWeightAlpha_apply]
      have hsq_le : ‖z‖ ^ 2 ≤ max R 0 ^ 2 := by nlinarith [norm_nonneg z]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpt := norm_apply_mul_exp_le_fockAlphaNorm hα.out hp.out (u m - u n).property z
    have hdist :
        fockAlphaNorm α p (u m - u n).val < ε * Real.exp (-(α / 2) * max R 0 ^ 2) := by
      have hmn := hN m hm n hn
      rwa [dist_eq_norm, norm_eq_fockAlphaNorm] at hmn
    have hprod : ‖(u m : ℂ → ℂ) z - (u n : ℂ → ℂ) z‖ * Real.exp (-(α / 2) * max R 0 ^ 2) <
        ε * Real.exp (-(α / 2) * max R 0 ^ 2) := by
      have hsubz : ‖(u m : ℂ → ℂ) z - (u n : ℂ → ℂ) z‖ = ‖(u m - u n).val z‖ := by
        simp only [coe_apply, val_sub, Pi.sub_apply]
      calc ‖(u m : ℂ → ℂ) z - (u n : ℂ → ℂ) z‖ * Real.exp (-(α / 2) * max R 0 ^ 2)
          = ‖(u m - u n).val z‖ * Real.exp (-(α / 2) * max R 0 ^ 2) := by rw [hsubz]
        _ ≤ ‖(u m - u n).val z‖ * fockWeightAlpha α z :=
            mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        _ ≤ fockAlphaNorm α p (u m - u n).val := hpt
        _ < ε * Real.exp (-(α / 2) * max R 0 ^ 2) := hdist
    rw [dist_eq_norm]
    exact (mul_lt_mul_iff_of_pos_right (Real.exp_pos _)).mp hprod
  have hpt_cauchy : ∀ z : ℂ, CauchySeq (fun n : ℕ ↦ (u n : ℂ → ℂ) z) := fun z ↦
    (hloc_cauchy ‖z‖).cauchySeq (mem_closedBall_zero_iff.mpr le_rfl)
  choose f hf_lim using fun z ↦ cauchySeq_tendsto_of_complete (hpt_cauchy z)
  have hloc_lim : TendstoLocallyUniformly (fun n : ℕ ↦ (u n : ℂ → ℂ)) f atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    have huc := (hloc_cauchy R).tendstoUniformlyOn_of_tendsto fun z _ ↦ hf_lim z
    exact huc.mono hKR
  have hf_diff : Differentiable ℂ f :=
    differentiableOn_univ.mp
      (hloc_lim.tendstoLocallyUniformlyOn.differentiableOn
        (.of_forall fun n ↦ (u n).property.1.differentiableOn) isOpen_univ)
  let wseq : ℕ → Lp ℂ p volume := fun n ↦ (u n).property.2.toLp (fockWeightedAlpha α (u n).val)
  have hw_cauchy : CauchySeq wseq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hs_pos : 0 < (fockScaleFactor α p).toReal := by
      by_cases hp_eq : p = ∞
      · subst hp_eq; simp [fockScaleFactor]
      · have hp_r : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp.out).ne' hp_eq
        have ha_r : 0 < α := hα.out
        simp only [fockScaleFactor, hp_eq, ↓reduceIte]
        rw [ENNReal.toReal_ofReal (by positivity)]
        positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε * (fockScaleFactor α p).toReal) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub :
        wseq m - wseq n = (u m - u n).property.2.toLp (fockWeightedAlpha α (u m - u n).val) := by
      ext1
      filter_upwards [MemLp.coeFn_toLp (u m).property.2, MemLp.coeFn_toLp (u n).property.2,
        MemLp.coeFn_toLp (u m - u n).property.2, Lp.coeFn_sub (wseq m) (wseq n)]
        with z h1 h2 h3 h4
      rw [h4, Pi.sub_apply, h1, h2, h3]
      simp only [fockWeightedAlpha_apply]
      change (u m : ℂ → ℂ) z * (fockWeightAlpha α z : ℂ) -
          (u n : ℂ → ℂ) z * (fockWeightAlpha α z : ℂ) =
        ((u m : ℂ → ℂ) z - (u n : ℂ → ℂ) z) * (fockWeightAlpha α z : ℂ)
      ring
    rw [dist_eq_norm, hsub, Lp.norm_toLp]
    have heq_norm : (eLpNorm (fockWeightedAlpha α (u m - u n).val) p volume).toReal =
        (fockScaleFactor α p).toReal⁻¹ * fockAlphaNorm α p (u m - u n).val := by
      rw [fockAlphaNorm, fockAlphaENorm_eq_scale_mul, ENNReal.toReal_mul,
        inv_mul_cancel_left₀ hs_pos.ne']
    rw [heq_norm, inv_mul_lt_iff₀ hs_pos]
    have hmn := hN m hm n hn
    rw [dist_eq_norm, norm_eq_fockAlphaNorm] at hmn
    exact hmn.trans_eq (mul_comm ε _)
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hcoe : ∀ n : ℕ, (wseq n : ℂ → ℂ) =ᵐ[volume] fockWeightedAlpha α (u n).val :=
    fun n ↦ MemLp.coeFn_toLp _
  have hcoe_all : ∀ᵐ z ∂(volume : Measure ℂ),
      ∀ n : ℕ, (wseq n : ℂ → ℂ) z = fockWeightedAlpha α (u n).val z :=
    ae_all_iff.mpr hcoe
  have hg_ae : (g : ℂ → ℂ) =ᵐ[volume] fockWeightedAlpha α f := by
    by_cases hp_eq : p = ∞
    · subst hp_eq
      have hae_le : ∀ w : Lp ℂ ∞ volume, ∀ᵐ z ∂(volume : Measure ℂ),
          ‖(w : ℂ → ℂ) z‖ ≤ ‖w‖ := fun w ↦ by
        filter_upwards [ae_le_eLpNormEssSup (f := (w : ℂ → ℂ))] with z hz
        rw [← eLpNorm_exponent_top] at hz
        · rw [Lp.norm_def, ← toReal_eNorm]
          exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) hz
        · exact Lp.aestronglyMeasurable w
      have hpair : ∀ᵐ z ∂(volume : Measure ℂ),
          ∀ m n : ℕ, ‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ ≤ ‖wseq m - wseq n‖ :=
        ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ by
          filter_upwards [Lp.coeFn_sub (wseq m) (wseq n), hae_le (wseq m - wseq n)] with z h1 h2
          have h1' : (wseq m - wseq n : Lp ℂ ∞ volume) z =
              (wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z := h1
          rwa [h1'] at h2
      have hbound_n : ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure ℂ),
          ‖fockWeightedAlpha α f z - (wseq n : ℂ → ℂ) z‖ ≤ ‖g - wseq n‖ := fun n ↦ by
        filter_upwards [hcoe_all, hpair] with z hcz hpz
        have hlim_lhs : Tendsto (fun m : ℕ ↦ ‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖) atTop
            (𝓝 ‖fockWeightedAlpha α f z - (wseq n : ℂ → ℂ) z‖) := by
          have h1 : Tendsto (fun m : ℕ ↦ (wseq m : ℂ → ℂ) z) atTop
              (𝓝 (fockWeightedAlpha α f z)) := by
            simp_rw [hcz, fockWeightedAlpha_apply]
            exact (hf_lim z).mul tendsto_const_nhds
          exact (h1.sub tendsto_const_nhds).norm
        have hlim_rhs : Tendsto (fun m : ℕ ↦ ‖wseq m - wseq n‖) atTop (𝓝 ‖g - wseq n‖) :=
          (hg_lim.sub tendsto_const_nhds).norm
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall fun m ↦ hpz m n)
      have hbound_all : ∀ᵐ z ∂(volume : Measure ℂ),
          ∀ n : ℕ, ‖(g : ℂ → ℂ) z - fockWeightedAlpha α f z‖ ≤ 2 * ‖g - wseq n‖ := by
        filter_upwards [ae_all_iff.mpr hbound_n,
          ae_all_iff.mpr fun n ↦ Lp.coeFn_sub g (wseq n),
          ae_all_iff.mpr fun n ↦ hae_le (g - wseq n)] with z h1 h2 h3 n
        have hgw : ‖(g : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ ≤ ‖g - wseq n‖ := by
          have h2' : (g - wseq n : Lp ℂ ∞ volume) z = (g : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z := h2 n
          have h3' := h3 n
          rwa [h2'] at h3'
        calc ‖(g : ℂ → ℂ) z - fockWeightedAlpha α f z‖
            ≤ ‖(g : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ +
                ‖(wseq n : ℂ → ℂ) z - fockWeightedAlpha α f z‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖(g : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ +
                ‖fockWeightedAlpha α f z - (wseq n : ℂ → ℂ) z‖ := by
              rw [norm_sub_rev ((wseq n : ℂ → ℂ) z)]
          _ ≤ ‖g - wseq n‖ + ‖g - wseq n‖ := add_le_add hgw (h1 n)
          _ = 2 * ‖g - wseq n‖ := by ring
      filter_upwards [hbound_all] with z hz
      have hlim0 : Tendsto (fun n : ℕ ↦ 2 * ‖g - wseq n‖) atTop (𝓝 0) := by
        have hdist0 : Tendsto (fun n : ℕ ↦ ‖g - wseq n‖) atTop (𝓝 0) := by
          simp_rw [← dist_eq_norm, dist_comm g]
          exact tendsto_iff_dist_tendsto_zero.mp hg_lim
        simpa using tendsto_const_nhds.mul hdist0
      have h0 : ‖(g : ℂ → ℂ) z - fockWeightedAlpha α f z‖ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (.of_forall hz)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_eq
      have hf_meas : AEStronglyMeasurable (fockWeightedAlpha α f) volume :=
        (continuous_fockWeightedAlpha hf_diff.continuous).aestronglyMeasurable
      have hel_n : ∀ n : ℕ, eLpNorm (fockWeightedAlpha α f - (wseq n : ℂ → ℂ)) p volume ≤
          ENNReal.ofReal ‖g - wseq n‖ := fun n ↦ by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_eq
          (hf_meas.sub (Lp.aestronglyMeasurable (wseq n)))]
        have hae_lim : ∀ᵐ z ∂(volume : Measure ℂ),
            Tendsto (fun m : ℕ ↦ ‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal) atTop
              (𝓝 (‖fockWeightedAlpha α f z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal)) := by
          filter_upwards [hcoe_all] with z hcz
          have h1 : Tendsto (fun m : ℕ ↦ (wseq m : ℂ → ℂ) z) atTop
              (𝓝 (fockWeightedAlpha α f z)) := by
            simp_rw [hcz, fockWeightedAlpha_apply]
            exact (hf_lim z).mul tendsto_const_nhds
          have h2 : Tendsto (fun m : ℕ ↦
              ENNReal.ofReal (‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ ^ p.toReal)) atTop
              (𝓝 (ENNReal.ofReal (‖fockWeightedAlpha α f z - (wseq n : ℂ → ℂ) z‖ ^ p.toReal))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (((h1.sub tendsto_const_nhds).norm).rpow_const (Or.inr hp_pos.le))
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm] at h2
          refine h2.congr' (.of_forall fun m ↦ ?_)
          dsimp only
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
        have hfatou : ∫⁻ z : ℂ, ‖fockWeightedAlpha α f z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal ≤
            Filter.liminf
              (fun m : ℕ ↦ ∫⁻ z : ℂ, ‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal)
              atTop := by
          have hle_liminf : ∀ᵐ z ∂(volume : Measure ℂ),
              ‖fockWeightedAlpha α f z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal ≤
                Filter.liminf
                  (fun m : ℕ ↦ ‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal) atTop := by
            filter_upwards [hae_lim] with z hz
            exact hz.liminf_eq.ge
          exact (lintegral_mono_ae hle_liminf).trans (lintegral_liminf_le' fun m ↦
            (((Lp.aestronglyMeasurable (wseq m)).sub
              (Lp.aestronglyMeasurable (wseq n))).eNorm.pow_const p.toReal))
        have hint_eq : ∀ m : ℕ,
            ∫⁻ z : ℂ, ‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal =
              ENNReal.ofReal (‖wseq m - wseq n‖ ^ p.toReal) := fun m ↦ by
          have hsub_ae : (fun z : ℂ ↦ (wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z) =ᵐ[volume]
              (wseq m - wseq n : Lp ℂ p volume) :=
            (Lp.coeFn_sub (wseq m) (wseq n)).symm
          have hsub_meas : AEStronglyMeasurable
              (fun z : ℂ ↦ (wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z) volume :=
            (Lp.aestronglyMeasurable (wseq m)).sub (Lp.aestronglyMeasurable (wseq n))
          have he1 : eLpNorm (fun z : ℂ ↦ (wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z) p volume =
              eLpNorm (wseq m - wseq n : Lp ℂ p volume) p volume :=
            eLpNorm_congr_ae hsub_ae
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_eq hsub_meas] at he1
          have he2 : ∫⁻ z : ℂ, ‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal =
              (eLpNorm (wseq m - wseq n : Lp ℂ p volume) p volume) ^ p.toReal := by
            rw [← he1, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
          rw [he2, Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
            ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        have hlim_int : Tendsto
            (fun m : ℕ ↦ ∫⁻ z : ℂ, ‖(wseq m : ℂ → ℂ) z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal) atTop
            (𝓝 (ENNReal.ofReal (‖g - wseq n‖ ^ p.toReal))) := by
          simp_rw [hint_eq]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((hg_lim.sub tendsto_const_nhds).norm).rpow_const (Or.inr hp_pos.le))
        rw [hlim_int.liminf_eq] at hfatou
        calc (∫⁻ z : ℂ, ‖fockWeightedAlpha α f z - (wseq n : ℂ → ℂ) z‖ₑ ^ p.toReal) ^
              (1 / p.toReal)
            ≤ (ENNReal.ofReal (‖g - wseq n‖ ^ p.toReal)) ^ (1 / p.toReal) :=
              ENNReal.rpow_le_rpow hfatou (by positivity)
          _ = ENNReal.ofReal ‖g - wseq n‖ := by
              rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
                ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      have hel_zero : eLpNorm ((g : ℂ → ℂ) - fockWeightedAlpha α f) p volume = 0 := by
        have hle_n : ∀ n : ℕ, eLpNorm ((g : ℂ → ℂ) - fockWeightedAlpha α f) p volume ≤
            2 * ENNReal.ofReal ‖g - wseq n‖ := fun n ↦ by
          have hsplit : (g : ℂ → ℂ) - fockWeightedAlpha α f =
              ((g : ℂ → ℂ) - (wseq n : ℂ → ℂ)) + ((wseq n : ℂ → ℂ) - fockWeightedAlpha α f) := by
            ext z; simp
          have hgw_norm : eLpNorm ((g : ℂ → ℂ) - (wseq n : ℂ → ℂ)) p volume =
              ENNReal.ofReal ‖g - wseq n‖ := by
            rw [eLpNorm_congr_ae (Lp.coeFn_sub g (wseq n)).symm, Lp.norm_def,
              ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          have hwf_norm : eLpNorm ((wseq n : ℂ → ℂ) - fockWeightedAlpha α f) p volume ≤
              ENNReal.ofReal ‖g - wseq n‖ := by
            have hneg : (wseq n : ℂ → ℂ) - fockWeightedAlpha α f =
                -(fockWeightedAlpha α f - (wseq n : ℂ → ℂ)) := by ext z; simp
            rw [hneg, eLpNorm_neg]
            exact hel_n n
          calc eLpNorm ((g : ℂ → ℂ) - fockWeightedAlpha α f) p volume
              ≤ eLpNorm ((g : ℂ → ℂ) - (wseq n : ℂ → ℂ)) p volume +
                  eLpNorm ((wseq n : ℂ → ℂ) - fockWeightedAlpha α f) p volume := by
                rw [hsplit]
                exact eLpNorm_add_le hp.out
            _ ≤ ENNReal.ofReal ‖g - wseq n‖ + ENNReal.ofReal ‖g - wseq n‖ :=
                add_le_add hgw_norm.le hwf_norm
            _ = 2 * ENNReal.ofReal ‖g - wseq n‖ := (two_mul _).symm
        have hlim0 : Tendsto (fun n : ℕ ↦ 2 * ENNReal.ofReal ‖g - wseq n‖) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ‖g - wseq n‖) atTop (𝓝 0) := by
            have hdist0 : Tendsto (fun n : ℕ ↦ ‖g - wseq n‖) atTop (𝓝 0) := by
              simp_rw [← dist_eq_norm, dist_comm g]
              exact tendsto_iff_dist_tendsto_zero.mp hg_lim
            rw [← ENNReal.ofReal_zero]
            exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdist0
          simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofNat_ne_top)
        exact le_bot_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (.of_forall hle_n))
      exact (eLpNorm_eq_zero_iff hp0).mp hel_zero
        |>.mono fun _ hz ↦ sub_eq_zero.mp hz
  have hf_mem : MemFockLp α p f :=
    ⟨hf_diff, (Lp.memLp g).ae_eq hg_ae⟩
  let limFock : FockSpaceLp α p := ⟨f, hf_mem⟩
  refine ⟨limFock, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist_eq : ∀ n : ℕ, dist (u n) limFock =
      (fockScaleFactor α p).toReal * dist (wseq n) g := fun n ↦ by
    have hsub : wseq n - g =
        (u n - limFock).property.2.toLp (fockWeightedAlpha α (u n - limFock).val) := by
      ext1
      filter_upwards [MemLp.coeFn_toLp (u n).property.2,
        MemLp.coeFn_toLp (u n - limFock).property.2,
        hg_ae, Lp.coeFn_sub (wseq n) g] with z h1 h2 hg1 hsub1
      rw [hsub1, Pi.sub_apply, h1, hg1, h2]
      simp only [fockWeightedAlpha_apply]
      change (u n : ℂ → ℂ) z * (fockWeightAlpha α z : ℂ) - f z * (fockWeightAlpha α z : ℂ) =
        ((u n : ℂ → ℂ) z - f z) * (fockWeightAlpha α z : ℂ)
      ring
    rw [dist_eq_norm, dist_eq_norm, norm_eq_fockAlphaNorm, hsub, Lp.norm_toLp,
      fockAlphaNorm, fockAlphaENorm_eq_scale_mul, ENNReal.toReal_mul]
  simp_rw [hdist_eq]
  simpa using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hg_lim)

end FockSpaceLp

/-! ### 3. Reproducing Kernels, Radial Dilations, and Non-Vacuity Witnesses -/

/-- Unnormalized Bargmann–Fock reproducing kernel `K_z(ω) = exp (α * conj z * ω)`. -/
def fockRawKernel (α : ℝ) (z ω : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * conj z * ω)

/-- Normalized Bargmann–Fock reproducing kernel
`k_z(ω) = exp (α * conj z * ω - α / 2 * ‖z‖ ^ 2)`. -/
def fockNormKernelFun (α : ℝ) (z ω : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * conj z * ω - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))

/-- Pointwise weighted modulus of `fockNormKernelFun α z`:
`‖fockWeightedAlpha α (fockNormKernelFun α z) ω‖ = exp (-α / 2 * ‖ω - z‖ ^ 2)`. -/
theorem norm_fockWeightedAlpha_fockNormKernelFun (α : ℝ) (z ω : ℂ) :
    ‖fockWeightedAlpha α (fockNormKernelFun α z) ω‖ =
      Real.exp (-(α / 2) * ‖ω - z‖ ^ 2) := by
  rw [norm_fockWeightedAlpha_apply, fockNormKernelFun, fockWeightAlpha_apply, Complex.norm_exp,
    ← Real.exp_add]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, normSq_apply]
  ring

/-- `fockNormKernelFun α z` belongs to `F_α^p` for all `0 < α` and `1 ≤ p ≤ ∞`. -/
theorem memFockLp_fockNormKernelFun {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) (z : ℂ) :
    MemFockLp α p (fockNormKernelFun α z) := by
  refine ⟨by change Differentiable ℂ fun ω : ℂ ↦
    Complex.exp ((α : ℂ) * conj z * ω - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)); fun_prop, ?_⟩
  have hcont : Continuous (fockWeightedAlpha α (fockNormKernelFun α z)) :=
    continuous_fockWeightedAlpha (by
      change Continuous fun ω : ℂ ↦
        Complex.exp ((α : ℂ) * conj z * ω - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)); fun_prop)
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [norm_fockWeightedAlpha_fockNormKernelFun]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ω - z‖])
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  refine (integrable_norm_rpow_iff hcont.aestronglyMeasurable hp0 hptop).mp ?_
  have heq : (fun ω : ℂ ↦ ‖fockWeightedAlpha α (fockNormKernelFun α z) ω‖ ^ p.toReal) =
      fun ω : ℂ ↦ Real.exp (-(p.toReal * α / 2) * ‖z - ω‖ ^ 2) := by
    ext ω
    rw [norm_fockWeightedAlpha_fockNormKernelFun, ← Real.exp_mul, norm_sub_rev]
    congr 1; ring
  rw [heq]
  exact integrable_exp_neg_mul_norm_sub_sq_planar (by positivity) z

/-- Exact unit norm `fockAlphaNorm α p (fockNormKernelFun α z) = 1` for `0 < α` and `1 ≤ p ≤ ∞`. -/
theorem fockAlphaNorm_fockNormKernelFun {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) (z : ℂ) :
    fockAlphaNorm α p (fockNormKernelFun α z) = 1 := by
  have hm := memFockLp_fockNormKernelFun hα hp z
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine le_antisymm ?_ ?_
    · have hle : fockAlphaENorm α ∞ (fockNormKernelFun α z) ≤ 1 := by
        rw [fockAlphaENorm_top_eq_iSup α hm.1.continuous]
        refine iSup_le fun ω ↦ ?_
        rw [← ofReal_norm, norm_fockWeightedAlpha_fockNormKernelFun, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ω - z‖]))
      simpa [fockAlphaNorm] using ENNReal.toReal_mono ENNReal.one_ne_top hle
    · have hpt := norm_apply_mul_exp_le_fockAlphaNorm_top hm z
      have h1 : ‖fockNormKernelFun α z z‖ * fockWeightAlpha α z = 1 := by
        rw [← norm_fockWeightedAlpha_apply, norm_fockWeightedAlpha_fockNormKernelFun]
        simp
      linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have heq : (fun ω : ℂ ↦ ‖fockWeightedAlpha α (fockNormKernelFun α z) ω‖ ^ p.toReal) =
      fun ω : ℂ ↦ Real.exp (-(p.toReal * α / 2) * ‖z - ω‖ ^ 2) := by
    ext ω
    rw [norm_fockWeightedAlpha_fockNormKernelFun, ← Real.exp_mul, norm_sub_rev]
    congr 1; ring
  have hint : (∫ ω : ℂ, ‖fockWeightedAlpha α (fockNormKernelFun α z) ω‖ ^ p.toReal) =
      π / (p.toReal * α / 2) := by
    rw [heq]; exact integral_exp_neg_mul_norm_sub_sq_planar (by positivity) z
  rw [fockAlphaNorm_eq_rpow_integral hα hp0 hptop hm, hint,
    show (p.toReal * α / (2 * π)) * (π / (p.toReal * α / 2)) = 1 by
      field_simp [hp_pos.ne', hα.ne', Real.pi_pos.ne'], Real.one_rpow]

/-- As `z → cocompact ℂ`, `fockNormKernelFun α z` converges to `0` uniformly on every compact
subset of `ℂ`. -/
theorem tendstoLocallyUniformly_fockNormKernelFun {α : ℝ} (hα : 0 < α) :
    TendstoLocallyUniformly (fockNormKernelFun α) 0 (cocompact ℂ) := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let s : ℝ := max R 0
  let B : ℝ := Real.sqrt ((2 / α) * max 0 (-Real.log (ε / 2)) + s ^ 2)
  let M : ℝ := s + B
  rw [Filter.Eventually, mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℂ) M, ProperSpace.isCompact_closedBall (0 : ℂ) M,
    fun z hz ω hω ↦ ?_⟩
  rw [Pi.zero_apply, dist_zero_left, fockNormKernelFun, Complex.norm_exp]
  have hωr : ‖ω‖ ≤ s := (mem_closedBall_zero_iff.mp (hKR hω)).trans (le_max_left R 0)
  have hzn : M < ‖z‖ := by simpa [mem_closedBall_zero_iff, not_le] using hz
  have hre : ((α : ℂ) * conj z * ω).re ≤ α * ‖z‖ * s := by
    calc ((α : ℂ) * conj z * ω).re ≤ ‖(α : ℂ) * conj z * ω‖ := Complex.re_le_norm _
      _ = α * ‖z‖ * ‖ω‖ := by
          simp [Complex.norm_real, Real.norm_of_nonneg hα.le]
      _ ≤ α * ‖z‖ * s := mul_le_mul_of_nonneg_left hωr (by positivity)
  have hquad : α * ‖z‖ * s - α / 2 * ‖z‖ ^ 2 < Real.log (ε / 2) := by
    have h1 : B < ‖z‖ - s := by dsimp only [M] at hzn; linarith
    have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
    have h2 : (2 / α) * max 0 (-Real.log (ε / 2)) + s ^ 2 < (‖z‖ - s) ^ 2 := by
      have hsq : B ^ 2 < (‖z‖ - s) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 : (α / 2) * ((2 / α) * max 0 (-Real.log (ε / 2)) + s ^ 2) <
        (α / 2) * (‖z‖ - s) ^ 2 := mul_lt_mul_of_pos_left h2 (half_pos hα)
    have h4 : max 0 (-Real.log (ε / 2)) < α / 2 * ‖z‖ ^ 2 - α * ‖z‖ * s := by
      have hsimp : (α / 2) * ((2 / α) * max 0 (-Real.log (ε / 2)) + s ^ 2) =
          max 0 (-Real.log (ε / 2)) + (α / 2) * s ^ 2 := by field_simp [hα.ne']
      linarith [show (α / 2) * (‖z‖ - s) ^ 2 =
        (α / 2) * ‖z‖ ^ 2 - α * ‖z‖ * s + (α / 2) * s ^ 2 by ring]
    linarith [le_max_right (0 : ℝ) (-Real.log (ε / 2))]
  have hre_sub : (((α : ℂ) * conj z * ω - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))).re =
      ((α : ℂ) * conj z * ω).re - α / 2 * ‖z‖ ^ 2 := by
    simp only [Complex.sub_re, Complex.ofReal_re]
  rw [hre_sub]
  have hexp_lt : Real.exp (((α : ℂ) * conj z * ω).re - α / 2 * ‖z‖ ^ 2) < ε / 2 := by
    calc Real.exp (((α : ℂ) * conj z * ω).re - α / 2 * ‖z‖ ^ 2)
        < Real.exp (Real.log (ε / 2)) := Real.exp_lt_exp.mpr (by linarith [hre, hquad])
      _ = ε / 2 := Real.exp_log (half_pos hε)
  linarith

/-- Radial dilation `(D_r f)(z) = f (r * z)` (`r : ℝ`). -/
def fockRadialDilate (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f ((r : ℂ) * z)

/-- For `0 ≤ r ≤ 1` and `f ∈ F_α^∞`, `‖fockRadialDilate r f‖_{∞, α} ≤ ‖f‖_{∞, α}`. -/
theorem fockAlphaNorm_top_fockRadialDilate_le {α r : ℝ} (hα : 0 < α) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {f : ℂ → ℂ} (hf : MemFockLp α ∞ f) :
    fockAlphaNorm α ∞ (fockRadialDilate r f) ≤ fockAlphaNorm α ∞ f := by
  have hdiff : Differentiable ℂ (fockRadialDilate r f) := by
    have := hf.1; change Differentiable ℂ fun z : ℂ ↦ f ((r : ℂ) * z); fun_prop
  have hle : fockAlphaENorm α ∞ (fockRadialDilate r f) ≤ ENNReal.ofReal (fockAlphaNorm α ∞ f) := by
    rw [fockAlphaENorm_top_eq_iSup α hdiff.continuous]
    refine iSup_le fun z ↦ ?_
    rw [← ofReal_norm, norm_fockWeightedAlpha_apply, fockRadialDilate]
    have hw : fockWeightAlpha α z ≤ fockWeightAlpha α ((r : ℂ) * z) := by
      rw [fockWeightAlpha_apply, fockWeightAlpha_apply]
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      rw [hnorm]
      have hsq : (r * ‖z‖) ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self (mul_nonneg hr0 (norm_nonneg z))
          (mul_le_of_le_one_left (norm_nonneg z) hr1)
      exact mul_le_mul_of_nonpos_left hsq (by linarith [hα])
    calc ENNReal.ofReal (‖f ((r : ℂ) * z)‖ * fockWeightAlpha α z)
        ≤ ENNReal.ofReal (‖f ((r : ℂ) * z)‖ * fockWeightAlpha α ((r : ℂ) * z)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      _ ≤ ENNReal.ofReal (fockAlphaNorm α ∞ f) :=
          ENNReal.ofReal_le_ofReal (norm_apply_mul_exp_le_fockAlphaNorm_top hf _)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (fockAlphaNorm_nonneg α ∞ f)] at htr

/-- For `0 < α`, `0 ≤ r < 1`, and `f ∈ F_α^∞`, `fockRadialDilate r f` belongs to `F_α^1`. -/
theorem memFockLp_one_fockRadialDilate {α r : ℝ} (hα : 0 < α) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : MemFockLp α ∞ f) :
    MemFockLp α 1 (fockRadialDilate r f) := by
  have hdiff : Differentiable ℂ (fockRadialDilate r f) := by
    have := hf.1; change Differentiable ℂ fun z : ℂ ↦ f ((r : ℂ) * z); fun_prop
  refine ⟨hdiff, ?_⟩
  have hcont := continuous_fockWeightedAlpha (α := α) hdiff.continuous
  refine memLp_one_iff_integrable.mpr ?_
  have h1mr : 0 < 1 - r ^ 2 := by nlinarith
  have hint := integrable_exp_neg_mul_norm_sub_sq_planar
    (by positivity : 0 < (α / 2) * (1 - r ^ 2)) 0
  refine (hint.const_mul (fockAlphaNorm α ∞ f)).mono' hcont.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [norm_fockWeightedAlpha_apply, fockRadialDilate]
  have hpt := norm_apply_mul_exp_le_fockAlphaNorm_top hf ((r : ℂ) * z)
  have hnorm : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hw_eq : fockWeightAlpha α z =
      fockWeightAlpha α ((r : ℂ) * z) * Real.exp (-((α / 2) * (1 - r ^ 2)) * ‖0 - z‖ ^ 2) := by
    rw [fockWeightAlpha_apply, fockWeightAlpha_apply, hnorm, zero_sub, norm_neg, ← Real.exp_add]
    congr 1; ring
  rw [hw_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le

/-- Constant `1` belongs to `F_α^p` for all `0 < α` and `1 ≤ p ≤ ∞`. -/
theorem memFockLp_const_one {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemFockLp α p (fun _ : ℂ ↦ (1 : ℂ)) := by
  have h0 : fockNormKernelFun α 0 = fun _ : ℂ ↦ (1 : ℂ) := by
    ext ω; simp [fockNormKernelFun]
  rw [← h0]; exact memFockLp_fockNormKernelFun hα hp 0

/-- Witness separating `F_α^∞` from `⋃_{p ≥ 1} F_α^p`: `z ↦ exp ((α / 2) * z ^ 2)` belongs to
`F_α^∞` but fails to belong to `F_α^p` for every `1 ≤ p < ∞`. -/
theorem exists_memFockLp_top_not_memFockLp_of_le {α : ℝ} (hα : 0 < α) :
    ∃ f : ℂ → ℂ, MemFockLp α ∞ f ∧ ∀ p : ℝ≥0∞, 1 ≤ p → p < ∞ → ¬ MemFockLp α p f := by
  let f₀ : ℂ → ℂ := fun z : ℂ ↦ Complex.exp (((α / 2 : ℝ) : ℂ) * z ^ 2)
  have hre_bound : ∀ z : ℂ,
      (((α / 2 : ℝ) : ℂ) * z ^ 2).re + -(α / 2) * ‖z‖ ^ 2 = -(α * z.im ^ 2) := fun z ↦ by
    have hz2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq]
    have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz2, hzn]
    ring
  refine ⟨f₀, ?_, ?_⟩
  · refine ⟨by dsimp only [f₀]; fun_prop, memLp_top_of_bound
      (continuous_fockWeightedAlpha (by dsimp only [f₀]; fun_prop)).aestronglyMeasurable
      1 (.of_forall fun z ↦ ?_)⟩
    rw [norm_fockWeightedAlpha_apply, fockWeightAlpha_apply]
    dsimp only [f₀]
    rw [Complex.norm_exp, ← Real.exp_add, hre_bound z]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z.im])
  · intro p hp1 hplt hfp
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hplt.ne
    have hnot_int : ¬ Integrable (fun z : ℂ ↦
        ‖fockWeightedAlpha α f₀ z‖ ^ p.toReal) volume := by
      have heq : (fun z : ℂ ↦ ‖fockWeightedAlpha α f₀ z‖ ^ p.toReal) =
          fun z : ℂ ↦ Real.exp (-(p.toReal * α) * z.im ^ 2) := by
        ext z
        rw [norm_fockWeightedAlpha_apply, fockWeightAlpha_apply]
        dsimp only [f₀]
        rw [Complex.norm_exp, ← Real.exp_add, hre_bound z, ← Real.exp_mul]
        congr 1; ring
      rw [heq]
      intro hint
      have hprod : Integrable (fun q : ℝ × ℝ ↦ Real.exp (-(p.toReal * α) * q.2 ^ 2))
          (volume.prod volume) :=
        (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
          Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hint
      let μ₂ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      have hfin2 : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
      have hprod2 : Integrable (fun q : ℝ × ℝ ↦ Real.exp (-(p.toReal * α) * q.2 ^ 2))
          (volume.prod μ₂) :=
        hprod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hint_const : Integrable
          (fun _ : ℝ ↦ ∫ y : ℝ, Real.exp (-(p.toReal * α) * y ^ 2) ∂μ₂) volume :=
        hprod2.integral_prod_left
      have hc0 : (∫ y : ℝ, Real.exp (-(p.toReal * α) * y ^ 2) ∂μ₂) = 0 := by
        rw [integrable_const_iff] at hint_const
        rcases hint_const with h0 | hfin
        · exact h0
        · exact absurd hfin.measure_univ_lt_top (by simp)
      have hpos : 0 < ∫ y : ℝ, Real.exp (-(p.toReal * α) * y ^ 2) ∂μ₂ := by
        have hneg_coeff : -(p.toReal * α) ≤ 0 := by nlinarith [mul_pos hp_pos hα]
        have hle : (∫ _ : ℝ, Real.exp (-(p.toReal * α)) ∂μ₂) ≤
            ∫ y : ℝ, Real.exp (-(p.toReal * α) * y ^ 2) ∂μ₂ := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc
            fun y hy ↦ Real.exp_le_exp.mpr ?_
          have hysq : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          simpa only [mul_one] using mul_le_mul_of_nonpos_left hysq hneg_coeff
        have hc_pos : 0 < ∫ _ : ℝ, Real.exp (-(p.toReal * α)) ∂μ₂ := by
          rw [integral_const]
          simp only [μ₂, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_smul]
          exact Real.exp_pos _
        linarith
      linarith
    exact hnot_int ((integrable_norm_rpow_iff
      (continuous_fockWeightedAlpha hfp.1.continuous).aestronglyMeasurable
      (zero_lt_one.trans_le hp1).ne' hplt.ne).mpr hfp.2)

end Complex
