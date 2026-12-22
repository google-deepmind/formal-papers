module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.SlantPath

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Close-In Free-Space Reference Path Loss Models with Diffraction and Shadow Fading

This module develops the mathematical theory of close-in (`CI`) and close-in with diffraction
(`CID`) free-space reference path loss propagation models, Gaussian log-normal shadow fading
distributions, and amplifier link budgets over `PaperLib.RadioPropagation.fsplDB`,
`PaperLib.RadioPropagation.toDecibel`, `PaperLib.RadioPropagation.amplitudeToDecibel`, and
`ProbabilityTheory.gaussianReal`, formalized under standard Lean axioms:

1. **Close-in path loss models and link-budget primitives**:
   `PaperLib.RadioPropagation.ciBaselineConstDB` ($32.4\,\mathrm{dB}$),
   `PaperLib.RadioPropagation.ciBaseInterceptDB`,
   `PaperLib.RadioPropagation.ciPathLossGeneralDB`,
   `PaperLib.RadioPropagation.ciPathLossGeneralDiffDB`,
   `PaperLib.RadioPropagation.ciPathLossDB`, `PaperLib.RadioPropagation.ciPathLossDiffDB`,
   `PaperLib.RadioPropagation.ciExcessPathLossDiffDB`,
   `PaperLib.RadioPropagation.rxAfterLnaDBm`, and
   `PaperLib.RadioPropagation.maxMeasurablePathLossDB`.
2. **Structural reductions and frequency scaling**: reduction at $d = d_0$ and $d = 1\,\mathrm{m}$,
   free-space specialization at path loss exponent $n_{\mathrm{CI}} = 2$, vanishing diffraction
   reduction ($\alpha = 0$ or $\varphi = 0$), general carrier-frequency scaling, and $\mathrm{MHz}$
   vs.\ $\mathrm{GHz}$ reference decompositions.
3. **Certified $1\,\mathrm{GHz}$, $1\,\mathrm{m}$ free-space bounds**: interval enclosures showing
   $32.44 < \mathrm{FSPL}(c, 1, 10^9) < 32.45\,\mathrm{dB}$ for all $c \in [299792458, 300000000]$
   and bounding the approximation error of the $32.4\,\mathrm{dB}$ intercept strictly to
   $(0.04, 0.05)\,\mathrm{dB}$.
4. **Excess path loss invariance and strict monotonicity**: frequency independence of excess path
   loss beyond the reference distance and strict monotonicity in distance ($n_{\mathrm{CI}} > 0$)
   and diffraction loss ($\alpha > 0$).
5. **Gaussian shadow-fading laws and link budgets**: pushforward laws
   `PaperLib.RadioPropagation.ciPathLossGeneralLaw`, `PaperLib.RadioPropagation.ciPathLossLaw`,
   and `PaperLib.RadioPropagation.ciPathLossDiffLaw` under $\chi \sim \mathcal{N}(0, \sigma^2)$,
   closed-form expectations, variances, standard deviations, and post-LNA link-budget threshold
   equivalences.

## Main definitions

- `PaperLib.RadioPropagation.ciBaselineConstDB`, `PaperLib.RadioPropagation.ciBaseInterceptDB`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDB`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDiffDB`, `PaperLib.RadioPropagation.ciPathLossDB`,
  `PaperLib.RadioPropagation.ciPathLossDiffDB`,
  `PaperLib.RadioPropagation.ciExcessPathLossDiffDB`.
- `PaperLib.RadioPropagation.ciPathLossGeneralLaw`, `PaperLib.RadioPropagation.ciPathLossLaw`,
  `PaperLib.RadioPropagation.ciPathLossDiffLaw`.
- `PaperLib.RadioPropagation.rxAfterLnaDBm`,
  `PaperLib.RadioPropagation.maxMeasurablePathLossDB`.

## Main results

- `PaperLib.RadioPropagation.fsplOneGHz_bounds`,
  `PaperLib.RadioPropagation.fsplOneGHz_tight_bounds`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDB_ghz_sub_ciPathLossDB_bounds`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDiffDB_ghz_sub_ciPathLossDiffDB_bounds`.
- `PaperLib.RadioPropagation.ciPathLossGeneralDB_at_ref`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDiffDB_at_ref`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDB_freeSpace`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDB_ghz`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDB_mhz`,
  `PaperLib.RadioPropagation.ciPathLossGeneral_sub_fspl_indep_freq`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDiff_sub_fspl_indep_freq`.
- `PaperLib.RadioPropagation.ciPathLossGeneralDB_strictMonoOn_dist`,
  `PaperLib.RadioPropagation.ciPathLossGeneralDiffDB_strictMonoOn_dist`,
  `PaperLib.RadioPropagation.ciPathLossDB_strictMonoOn_dist`,
  `PaperLib.RadioPropagation.ciPathLossDiffDB_strictMonoOn_dist`.
- `PaperLib.RadioPropagation.gaussianReal_map_ciPathLossGeneralDB`,
  `PaperLib.RadioPropagation.ciPathLossGeneralLaw_eq_map`,
  `PaperLib.RadioPropagation.integral_id_ciPathLossGeneralLaw`,
  `PaperLib.RadioPropagation.variance_id_ciPathLossGeneralLaw`,
  `PaperLib.RadioPropagation.sqrt_variance_id_ciPathLossGeneralLaw`, and counterparts for
  `PaperLib.RadioPropagation.ciPathLossLaw` and `PaperLib.RadioPropagation.ciPathLossDiffLaw`.
- `PaperLib.RadioPropagation.rxAfterLnaDBm_le_iff`,
  `PaperLib.RadioPropagation.rxAfterLnaDBm_eq_wattsToDBm`.

## References

- S. D. Sun, T. S. Rappaport, et al., *Investigation of Prediction Accuracy, Sensitivity, and
  Parameter Stability of Large-Scale Propagation Path Loss Models for 5G Wireless Communications*,
  IEEE Trans. Veh. Technol. **65** (2016), 2843–2860, `doi:10.1109/tvt.2016.2543139`.
- A. I. Sulyman et al., *Directional Radio Propagation Path Loss Models for Millimeter-Wave
  Wireless Networks in the 28-, 60-, and 73-GHz Bands*, IEEE Trans. Wireless Commun. **15**
  (2016), 6939–6947, `doi:10.1109/twc.2016.2594067`.
- M. Haenggi, *Stochastic Geometry for Wireless Networks*, Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139043816`.
* Jaedon Park, Hong-Bae Jeon, Jungho Cho, Chan-Byoung Chae, *Measurement-based Close-in Path
  Loss Modeling with Diffraction for Rural Long-distance Communications*, arXiv:2305.01152
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.RadioPropagation

/-! ### Close-In Path Loss Definitions and Normal Forms -/

/-- Standard $1\,\mathrm{GHz}$ close-in free-space reference path loss constant
($32.4\,\mathrm{dB}$) at $1\,\mathrm{m}$. -/
def ciBaselineConstDB : ℝ := 32.4

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciBaselineConstDB`. -/
theorem ciBaselineConstDB_def : ciBaselineConstDB = (32.4 : ℝ) := by rfl

/-- Strict positivity of `ciBaselineConstDB`. -/
theorem ciBaselineConstDB_pos : 0 < ciBaselineConstDB := by
  rw [ciBaselineConstDB_def]
  norm_num

/-- Frequency-dependent $1\,\mathrm{m}$ close-in reference intercept
$A_{\mathrm{CI}}(f_c) = 32.4 + 20 \log_{10}(f_c)$ in $\mathrm{dB}$ for carrier frequency
$f_c$ in $\mathrm{GHz}$. -/
noncomputable def ciBaseInterceptDB (fc : ℝ) : ℝ :=
  ciBaselineConstDB + amplitudeToDecibel fc

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciBaseInterceptDB`. -/
theorem ciBaseInterceptDB_def :
    ciBaseInterceptDB = fun fc ↦ ciBaselineConstDB + amplitudeToDecibel fc := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciBaseInterceptDB`. -/
theorem ciBaseInterceptDB_apply (fc : ℝ) :
    ciBaseInterceptDB fc = ciBaselineConstDB + amplitudeToDecibel fc := by rfl

/-- General close-in (`CI`) path loss in $\mathrm{dB}$ with carrier frequency $f$ ($\mathrm{Hz}$),
reference distance $d_0$ ($\mathrm{m}$), link distance $d$ ($\mathrm{m}$), propagation speed $c$
($\mathrm{m/s}$), path loss exponent $n_{\mathrm{CI}}$, and shadow fading $\chi$ ($\mathrm{dB}$). -/
noncomputable def ciPathLossGeneralDB (f d₀ d c nCI χ : ℝ) : ℝ :=
  fsplDB c d₀ f + nCI * toDecibel (d / d₀) + χ

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciPathLossGeneralDB`. -/
theorem ciPathLossGeneralDB_def :
    ciPathLossGeneralDB = fun f d₀ d c nCI χ ↦
      fsplDB c d₀ f + nCI * toDecibel (d / d₀) + χ := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciPathLossGeneralDB`. -/
theorem ciPathLossGeneralDB_apply (f d₀ d c nCI χ : ℝ) :
    ciPathLossGeneralDB f d₀ d c nCI χ =
      fsplDB c d₀ f + nCI * toDecibel (d / d₀) + χ := by rfl

/-- General close-in path loss with diffraction (`CID`) in $\mathrm{dB}$, adding diffraction term
$\alpha \varphi$ with weight $\alpha$ and diffraction loss $\varphi$ ($\mathrm{dB}$). -/
noncomputable def ciPathLossGeneralDiffDB (f d₀ d c nCI α φ χ : ℝ) : ℝ :=
  fsplDB c d₀ f + nCI * toDecibel (d / d₀) + α * φ + χ

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciPathLossGeneralDiffDB`. -/
theorem ciPathLossGeneralDiffDB_def :
    ciPathLossGeneralDiffDB = fun f d₀ d c nCI α φ χ ↦
      fsplDB c d₀ f + nCI * toDecibel (d / d₀) + α * φ + χ := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciPathLossGeneralDiffDB`. -/
theorem ciPathLossGeneralDiffDB_apply (f d₀ d c nCI α φ χ : ℝ) :
    ciPathLossGeneralDiffDB f d₀ d c nCI α φ χ =
      fsplDB c d₀ f + nCI * toDecibel (d / d₀) + α * φ + χ := by rfl

/-- Close-in (`CI`) path loss in $\mathrm{dB}$ at $1\,\mathrm{m}$ reference distance using the
$32.4\,\mathrm{dB}$ baseline intercept, carrier frequency $f_c$ ($\mathrm{GHz}$), distance $d$
($\mathrm{m}$), path loss exponent $n_{\mathrm{CI}}$, and shadow fading $\chi$ ($\mathrm{dB}$). -/
noncomputable def ciPathLossDB (fc d nCI χ : ℝ) : ℝ :=
  ciBaseInterceptDB fc + nCI * toDecibel d + χ

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciPathLossDB`. -/
theorem ciPathLossDB_def :
    ciPathLossDB = fun fc d nCI χ ↦ ciBaseInterceptDB fc + nCI * toDecibel d + χ := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciPathLossDB`. -/
theorem ciPathLossDB_apply (fc d nCI χ : ℝ) :
    ciPathLossDB fc d nCI χ = ciBaseInterceptDB fc + nCI * toDecibel d + χ := by rfl

/-- Close-in path loss with diffraction (`CID`) in $\mathrm{dB}$ at $1\,\mathrm{m}$ reference
distance using the $32.4\,\mathrm{dB}$ baseline intercept, diffraction weight $\alpha$, diffraction
loss $\varphi$ ($\mathrm{dB}$), and shadow fading $\chi$ ($\mathrm{dB}$). -/
noncomputable def ciPathLossDiffDB (fc d nCI α φ χ : ℝ) : ℝ :=
  ciBaseInterceptDB fc + nCI * toDecibel d + α * φ + χ

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciPathLossDiffDB`. -/
theorem ciPathLossDiffDB_def :
    ciPathLossDiffDB = fun fc d nCI α φ χ ↦
      ciBaseInterceptDB fc + nCI * toDecibel d + α * φ + χ := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciPathLossDiffDB`. -/
theorem ciPathLossDiffDB_apply (fc d nCI α φ χ : ℝ) :
    ciPathLossDiffDB fc d nCI α φ χ =
      ciBaseInterceptDB fc + nCI * toDecibel d + α * φ + χ := by rfl

/-- Excess path loss beyond the $1\,\mathrm{m}$ free-space reference in the close-in diffraction
model, $n_{\mathrm{CI}} L_{\mathrm{dB}}(d) + \alpha \varphi + \chi$. -/
noncomputable def ciExcessPathLossDiffDB (d nCI α φ χ : ℝ) : ℝ :=
  nCI * toDecibel d + α * φ + χ

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciExcessPathLossDiffDB`. -/
theorem ciExcessPathLossDiffDB_def :
    ciExcessPathLossDiffDB = fun d nCI α φ χ ↦ nCI * toDecibel d + α * φ + χ := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciExcessPathLossDiffDB`. -/
theorem ciExcessPathLossDiffDB_apply (d nCI α φ χ : ℝ) :
    ciExcessPathLossDiffDB d nCI α φ χ = nCI * toDecibel d + α * φ + χ := by rfl

/-- Gaussian probability law of `ciPathLossGeneralDB` under shadow fading
$\chi \sim \mathcal{N}(0, \sigma^2)$. -/
noncomputable def ciPathLossGeneralLaw (f d₀ d c nCI : ℝ) (σ : NNReal) :
    MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal (ciPathLossGeneralDB f d₀ d c nCI 0) (σ ^ 2)

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciPathLossGeneralLaw`. -/
theorem ciPathLossGeneralLaw_def :
    ciPathLossGeneralLaw = fun f d₀ d c nCI (σ : NNReal) ↦
      ProbabilityTheory.gaussianReal (ciPathLossGeneralDB f d₀ d c nCI 0) (σ ^ 2) := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciPathLossGeneralLaw`. -/
theorem ciPathLossGeneralLaw_apply (f d₀ d c nCI : ℝ) (σ : NNReal) :
    ciPathLossGeneralLaw f d₀ d c nCI σ =
      ProbabilityTheory.gaussianReal (ciPathLossGeneralDB f d₀ d c nCI 0) (σ ^ 2) := by rfl

/-- Gaussian probability law of `ciPathLossDB` under shadow fading
$\chi \sim \mathcal{N}(0, \sigma^2)$. -/
noncomputable def ciPathLossLaw (fc d nCI : ℝ) (σ : NNReal) :
    MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal (ciPathLossDB fc d nCI 0) (σ ^ 2)

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciPathLossLaw`. -/
theorem ciPathLossLaw_def :
    ciPathLossLaw = fun fc d nCI (σ : NNReal) ↦
      ProbabilityTheory.gaussianReal (ciPathLossDB fc d nCI 0) (σ ^ 2) := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciPathLossLaw`. -/
theorem ciPathLossLaw_apply (fc d nCI : ℝ) (σ : NNReal) :
    ciPathLossLaw fc d nCI σ =
      ProbabilityTheory.gaussianReal (ciPathLossDB fc d nCI 0) (σ ^ 2) := by rfl

/-- Gaussian probability law of `ciPathLossDiffDB` under shadow fading
$\chi \sim \mathcal{N}(0, \sigma^2)$. -/
noncomputable def ciPathLossDiffLaw (fc d nCI α φ : ℝ) (σ : NNReal) :
    MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal (ciPathLossDiffDB fc d nCI α φ 0) (σ ^ 2)

/-- Definitional unfolding of `PaperLib.RadioPropagation.ciPathLossDiffLaw`. -/
theorem ciPathLossDiffLaw_def :
    ciPathLossDiffLaw = fun fc d nCI α φ (σ : NNReal) ↦
      ProbabilityTheory.gaussianReal (ciPathLossDiffDB fc d nCI α φ 0) (σ ^ 2) := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.ciPathLossDiffLaw`. -/
theorem ciPathLossDiffLaw_apply (fc d nCI α φ : ℝ) (σ : NNReal) :
    ciPathLossDiffLaw fc d nCI α φ σ =
      ProbabilityTheory.gaussianReal (ciPathLossDiffDB fc d nCI α φ 0) (σ ^ 2) := by rfl

/-- Received signal power after low-noise amplifier (`LNA`) gain in $\mathrm{dBm}$:
$P_{\mathrm{tx}} + G_{\mathrm{LNA}} - \mathrm{PL}$. -/
def rxAfterLnaDBm (txPowerDBm lnaGainDB pathLossDB : ℝ) : ℝ :=
  txPowerDBm + lnaGainDB - pathLossDB

/-- Definitional unfolding of `PaperLib.RadioPropagation.rxAfterLnaDBm`. -/
theorem rxAfterLnaDBm_def :
    rxAfterLnaDBm = fun txPowerDBm lnaGainDB pathLossDB ↦
      txPowerDBm + lnaGainDB - pathLossDB := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.rxAfterLnaDBm`. -/
theorem rxAfterLnaDBm_apply (txPowerDBm lnaGainDB pathLossDB : ℝ) :
    rxAfterLnaDBm txPowerDBm lnaGainDB pathLossDB =
      txPowerDBm + lnaGainDB - pathLossDB := by rfl

/-- Maximum measurable path loss budget in $\mathrm{dB}$ for transmit power
$P_{\mathrm{tx}}$ ($\mathrm{dBm}$), amplifier gain $G_{\mathrm{LNA}}$ ($\mathrm{dB}$), and
effective receiver sensitivity threshold $P_{\mathrm{rx,eff}}$ ($\mathrm{dBm}$). -/
def maxMeasurablePathLossDB (txPowerDBm lnaGainDB effectiveRxDBm : ℝ) : ℝ :=
  txPowerDBm + lnaGainDB - effectiveRxDBm

/-- Definitional unfolding of `PaperLib.RadioPropagation.maxMeasurablePathLossDB`. -/
theorem maxMeasurablePathLossDB_def :
    maxMeasurablePathLossDB = fun txPowerDBm lnaGainDB effectiveRxDBm ↦
      txPowerDBm + lnaGainDB - effectiveRxDBm := by rfl

/-- Pointwise evaluation of `PaperLib.RadioPropagation.maxMeasurablePathLossDB`. -/
theorem maxMeasurablePathLossDB_apply (txPowerDBm lnaGainDB effectiveRxDBm : ℝ) :
    maxMeasurablePathLossDB txPowerDBm lnaGainDB effectiveRxDBm =
      txPowerDBm + lnaGainDB - effectiveRxDBm := by rfl

/-! ### Reference-Distance, Free-Space, and Diffraction Reductions -/

/-- At a nonzero close-in reference distance $d = d_0$, `ciPathLossGeneralDB` reduces to
$\mathrm{FSPL}(c, d_0, f) + \chi$. -/
theorem ciPathLossGeneralDB_at_ref {f d₀ c nCI χ : ℝ} (hd₀ : d₀ ≠ 0) :
    ciPathLossGeneralDB f d₀ d₀ c nCI χ = fsplDB c d₀ f + χ := by
  simp [ciPathLossGeneralDB_apply, hd₀]

/-- At a nonzero close-in reference distance $d = d_0$, `ciPathLossGeneralDiffDB` reduces to
$\mathrm{FSPL}(c, d_0, f) + \alpha \varphi + \chi$. -/
theorem ciPathLossGeneralDiffDB_at_ref {f d₀ c nCI α φ χ : ℝ} (hd₀ : d₀ ≠ 0) :
    ciPathLossGeneralDiffDB f d₀ d₀ c nCI α φ χ = fsplDB c d₀ f + α * φ + χ := by
  simp [ciPathLossGeneralDiffDB_apply, hd₀]

/-- At $d = 1\,\mathrm{m}$, `ciPathLossDB` equals the reference intercept plus shadow fading. -/
@[simp, grind =]
theorem ciPathLossDB_at_one (fc nCI χ : ℝ) :
    ciPathLossDB fc 1 nCI χ = ciBaseInterceptDB fc + χ := by
  simp [ciPathLossDB_apply]

/-- At $d = 1\,\mathrm{m}$, `ciPathLossDiffDB` equals the reference intercept plus the diffraction
and shadow fading terms. -/
@[simp, grind =]
theorem ciPathLossDiffDB_at_one (fc nCI α φ χ : ℝ) :
    ciPathLossDiffDB fc 1 nCI α φ χ = ciBaseInterceptDB fc + α * φ + χ := by
  simp [ciPathLossDiffDB_apply]

/-- Specialization of `ciPathLossGeneralDB` to reference distance $d_0 = 1\,\mathrm{m}$. -/
theorem ciPathLossGeneralDB_ref_one (f d c nCI χ : ℝ) :
    ciPathLossGeneralDB f 1 d c nCI χ = fsplDB c 1 f + nCI * toDecibel d + χ := by
  simp [ciPathLossGeneralDB_apply]

/-- Specialization of `ciPathLossGeneralDiffDB` to reference distance $d_0 = 1\,\mathrm{m}$. -/
theorem ciPathLossGeneralDiffDB_ref_one (f d c nCI α φ χ : ℝ) :
    ciPathLossGeneralDiffDB f 1 d c nCI α φ χ =
      fsplDB c 1 f + nCI * toDecibel d + α * φ + χ := by
  simp [ciPathLossGeneralDiffDB_apply]

/-- When the path loss exponent takes the free-space value $n_{\mathrm{CI}} = 2$ and $\chi = 0$,
`ciPathLossGeneralDB` reduces to `fsplDB c d f` for any positive $f, d_0, d, c$. -/
theorem ciPathLossGeneralDB_freeSpace {f d₀ d c : ℝ}
    (hf : 0 < f) (hd₀ : 0 < d₀) (hd : 0 < d) (hc : 0 < c) :
    ciPathLossGeneralDB f d₀ d c 2 0 = fsplDB c d f := by
  rw [ciPathLossGeneralDB_apply, add_zero, fsplDB_ref_dist hc hd hd₀ hf,
    amplitudeToDecibel_eq_toDecibel_sq (div_pos hd hd₀), toDecibel_pow (div_pos hd hd₀) 2]
  norm_num

/-- When $n_{\mathrm{CI}} = 2$, `ciPathLossGeneralDB` equals $\mathrm{FSPL}(c, d, f) + \chi$
for any positive $f, d_0, d, c$. -/
theorem ciPathLossGeneralDB_freeSpace_with_fading {f d₀ d c χ : ℝ}
    (hf : 0 < f) (hd₀ : 0 < d₀) (hd : 0 < d) (hc : 0 < c) :
    ciPathLossGeneralDB f d₀ d c 2 χ = fsplDB c d f + χ := by
  have h0 := ciPathLossGeneralDB_freeSpace hf hd₀ hd hc
  rw [ciPathLossGeneralDB_apply, add_zero] at h0
  rw [ciPathLossGeneralDB_apply, h0]

/-- Setting $\alpha = 0$ reduces `ciPathLossGeneralDiffDB` to `ciPathLossGeneralDB`. -/
@[simp, grind =]
theorem ciPathLossGeneralDiffDB_zero_alpha (f d₀ d c nCI φ χ : ℝ) :
    ciPathLossGeneralDiffDB f d₀ d c nCI 0 φ χ = ciPathLossGeneralDB f d₀ d c nCI χ := by
  simp [ciPathLossGeneralDiffDB_apply, ciPathLossGeneralDB_apply]

/-- Setting $\varphi = 0$ reduces `ciPathLossGeneralDiffDB` to `ciPathLossGeneralDB`. -/
@[simp, grind =]
theorem ciPathLossGeneralDiffDB_zero_phi (f d₀ d c nCI α χ : ℝ) :
    ciPathLossGeneralDiffDB f d₀ d c nCI α 0 χ = ciPathLossGeneralDB f d₀ d c nCI χ := by
  simp [ciPathLossGeneralDiffDB_apply, ciPathLossGeneralDB_apply]

/-- Setting $\alpha = 1$ adds the diffraction loss $\varphi$ directly to `ciPathLossGeneralDB`. -/
theorem ciPathLossGeneralDiffDB_unit_alpha (f d₀ d c nCI φ χ : ℝ) :
    ciPathLossGeneralDiffDB f d₀ d c nCI 1 φ χ = ciPathLossGeneralDB f d₀ d c nCI χ + φ := by
  simp only [ciPathLossGeneralDiffDB_apply, ciPathLossGeneralDB_apply, one_mul]
  ring

/-- Setting $\alpha = 0$ reduces `ciPathLossDiffDB` to `ciPathLossDB`. -/
@[simp, grind =]
theorem ciPathLossDiffDB_zero_alpha (fc d nCI φ χ : ℝ) :
    ciPathLossDiffDB fc d nCI 0 φ χ = ciPathLossDB fc d nCI χ := by
  simp [ciPathLossDiffDB_apply, ciPathLossDB_apply]

/-- Setting $\varphi = 0$ reduces `ciPathLossDiffDB` to `ciPathLossDB`. -/
@[simp, grind =]
theorem ciPathLossDiffDB_zero_phi (fc d nCI α χ : ℝ) :
    ciPathLossDiffDB fc d nCI α 0 χ = ciPathLossDB fc d nCI χ := by
  simp [ciPathLossDiffDB_apply, ciPathLossDB_apply]

/-- Setting $\alpha = 1$ adds the diffraction loss $\varphi$ directly to `ciPathLossDB`. -/
theorem ciPathLossDiffDB_unit_alpha (fc d nCI φ χ : ℝ) :
    ciPathLossDiffDB fc d nCI 1 φ χ = ciPathLossDB fc d nCI χ + φ := by
  simp only [ciPathLossDiffDB_apply, ciPathLossDB_apply, one_mul]
  ring

/-! ### Frequency Scaling and MHz / GHz Decompositions -/

/-- At $1\,\mathrm{GHz}$, `ciBaseInterceptDB 1` equals `ciBaselineConstDB`. -/
@[simp, grind =]
theorem ciBaseInterceptDB_one : ciBaseInterceptDB 1 = ciBaselineConstDB := by
  simp [ciBaseInterceptDB_apply]

/-- Frequency scaling law for `ciBaseInterceptDB`: scaling $f_c > 0$ by $k > 0$ shifts the
$1\,\mathrm{m}$ intercept by $20 \log_{10}(k)$. -/
theorem ciBaseInterceptDB_mul {k fc : ℝ} (hk : 0 < k) (hfc : 0 < fc) :
    ciBaseInterceptDB (k * fc) = ciBaseInterceptDB fc + amplitudeToDecibel k := by
  rw [ciBaseInterceptDB_apply, ciBaseInterceptDB_apply, amplitudeToDecibel_mul hk hfc]
  ring

/-- Difference of `ciBaseInterceptDB` at two positive frequencies depends only on their ratio. -/
theorem ciBaseInterceptDB_freq_shift {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    ciBaseInterceptDB f₂ - ciBaseInterceptDB f₁ = amplitudeToDecibel (f₂ / f₁) := by
  rw [ciBaseInterceptDB_apply, ciBaseInterceptDB_apply, amplitudeToDecibel_div hf₂ hf₁]
  ring

/-- Conversion of `ciBaseInterceptDB` from $\mathrm{MHz}$ input $f_{\mathrm{MHz}} > 0$:
`ciBaseInterceptDB (fMHz / 1000) = ciBaselineConstDB - 60 + amplitudeToDecibel fMHz`. -/
theorem ciBaseInterceptDB_mhz {fMHz : ℝ} (hfMHz : 0 < fMHz) :
    ciBaseInterceptDB (fMHz / 1000) = ciBaselineConstDB - 60 + amplitudeToDecibel fMHz := by
  have h1000 : amplitudeToDecibel 1000 = 60 := by
    have hpow : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, amplitudeToDecibel_pow (by norm_num) 3, amplitudeToDecibel_ten]
    norm_num
  rw [ciBaseInterceptDB_apply, amplitudeToDecibel_div hfMHz (by norm_num), h1000]
  ring

/-- Scaling carrier frequency $f > 0$ by $k > 0$ shifts `ciPathLossGeneralDB` by
$20 \log_{10}(k)$. -/
theorem ciPathLossGeneralDB_freq_mul {k f d₀ d c nCI χ : ℝ}
    (hk : 0 < k) (hf : 0 < f) (hd₀ : 0 < d₀) (hc : 0 < c) :
    ciPathLossGeneralDB (k * f) d₀ d c nCI χ =
      ciPathLossGeneralDB f d₀ d c nCI χ + amplitudeToDecibel k := by
  have hfspl : fsplDB c d₀ (k * f) - fsplDB c d₀ f = amplitudeToDecibel (k * f / f) :=
    fsplDB_freq_shift hc hd₀ hf (mul_pos hk hf)
  rw [mul_div_cancel_right₀ k hf.ne'] at hfspl
  rw [ciPathLossGeneralDB_apply, ciPathLossGeneralDB_apply]
  linarith

/-- Frequency-shift identity for `ciPathLossGeneralDB` at fixed geometry and exponent. -/
theorem ciPathLossGeneralDB_freq_shift {f₁ f₂ d₀ d c nCI χ : ℝ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hd₀ : 0 < d₀) (hc : 0 < c) :
    ciPathLossGeneralDB f₂ d₀ d c nCI χ - ciPathLossGeneralDB f₁ d₀ d c nCI χ =
      amplitudeToDecibel (f₂ / f₁) := by
  rw [ciPathLossGeneralDB_apply, ciPathLossGeneralDB_apply]
  have hfspl := fsplDB_freq_shift hc hd₀ hf₁ hf₂
  linarith

/-- Frequency-shift identity for `ciPathLossDB` at fixed distance, exponent, and fading. -/
theorem ciPathLossDB_freq_shift {f₁ f₂ d nCI χ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    ciPathLossDB f₂ d nCI χ - ciPathLossDB f₁ d nCI χ = amplitudeToDecibel (f₂ / f₁) := by
  rw [ciPathLossDB_apply, ciPathLossDB_apply]
  have h := ciBaseInterceptDB_freq_shift hf₁ hf₂
  linarith

/-- Frequency-shift identity for `ciPathLossDiffDB` at fixed geometry, diffraction, and fading. -/
theorem ciPathLossDiffDB_freq_shift {f₁ f₂ d nCI α φ χ : ℝ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    ciPathLossDiffDB f₂ d nCI α φ χ - ciPathLossDiffDB f₁ d nCI α φ χ =
      amplitudeToDecibel (f₂ / f₁) := by
  rw [ciPathLossDiffDB_apply, ciPathLossDiffDB_apply]
  have h := ciBaseInterceptDB_freq_shift hf₁ hf₂
  linarith

/-- Specialization of `ciPathLossGeneralDB` to $d_0 = 1\,\mathrm{m}$ and carrier frequency
$10^9 f_c\,\mathrm{Hz}$ ($f_c > 0$ in $\mathrm{GHz}$), separating the $1\,\mathrm{GHz}$
free-space loss from $20 \log_{10}(f_c)$. -/
theorem ciPathLossGeneralDB_ghz {fc d c nCI χ : ℝ} (hfc : 0 < fc) (hc : 0 < c) :
    ciPathLossGeneralDB (10 ^ 9 * fc) 1 d c nCI χ =
      fsplDB c 1 (10 ^ 9) + amplitudeToDecibel fc + nCI * toDecibel d + χ := by
  have hfspl : fsplDB c 1 (10 ^ 9 * fc) = fsplDB c 1 (10 ^ 9) + amplitudeToDecibel fc := by
    have hdiff := fsplDB_freq_shift hc zero_lt_one (by positivity : (0 : ℝ) < 10 ^ 9)
      (by positivity : 0 < (10 : ℝ) ^ 9 * fc)
    have hdiv : ((10 : ℝ) ^ 9 * fc) / (10 : ℝ) ^ 9 = fc := by
      field_simp
    rw [hdiv] at hdiff
    linarith
  rw [ciPathLossGeneralDB_ref_one, hfspl]

/-- Specialization of `ciPathLossGeneralDiffDB` to $d_0 = 1\,\mathrm{m}$ and carrier frequency
$10^9 f_c\,\mathrm{Hz}$ ($f_c > 0$ in $\mathrm{GHz}$), separating the $1\,\mathrm{GHz}$
free-space loss from $20 \log_{10}(f_c)$. -/
theorem ciPathLossGeneralDiffDB_ghz {fc d c nCI α φ χ : ℝ} (hfc : 0 < fc) (hc : 0 < c) :
    ciPathLossGeneralDiffDB (10 ^ 9 * fc) 1 d c nCI α φ χ =
      fsplDB c 1 (10 ^ 9) + amplitudeToDecibel fc + nCI * toDecibel d + α * φ + χ := by
  have h := ciPathLossGeneralDB_ghz (d := d) (nCI := nCI) (χ := 0) hfc hc
  rw [ciPathLossGeneralDB_apply, div_one, add_zero] at h
  rw [ciPathLossGeneralDiffDB_ref_one]
  linarith

/-- Specialization of `ciPathLossGeneralDB` to $d_0 = 1\,\mathrm{m}$ and carrier frequency
$10^6 f_{\mathrm{MHz}}\,\mathrm{Hz}$ ($f_{\mathrm{MHz}} > 0$ in $\mathrm{MHz}$), expressing
the intercept via the $1\,\mathrm{GHz}$ reference minus $60\,\mathrm{dB}$. -/
theorem ciPathLossGeneralDB_mhz {fMHz d c nCI χ : ℝ} (hfMHz : 0 < fMHz) (hc : 0 < c) :
    ciPathLossGeneralDB (10 ^ 6 * fMHz) 1 d c nCI χ =
      fsplDB c 1 (10 ^ 9) - 60 + amplitudeToDecibel fMHz + nCI * toDecibel d + χ := by
  have hfreq : (10 : ℝ) ^ 6 * fMHz = (10 : ℝ) ^ 9 * (fMHz / 1000) := by ring
  have h1000 : amplitudeToDecibel 1000 = 60 := by
    have hpow : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, amplitudeToDecibel_pow (by norm_num) 3, amplitudeToDecibel_ten]
    norm_num
  rw [hfreq, ciPathLossGeneralDB_ghz (div_pos hfMHz (by norm_num)) hc,
    amplitudeToDecibel_div hfMHz (by norm_num), h1000]
  ring

/-! ### Certified Bounds at 1 GHz, 1 m and 32.4 dB Approximation Error -/

private lemma log_le_sub_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := by
  have h := Real.add_one_le_exp (y - 1)
  rw [sub_add_cancel] at h
  exact (Real.log_le_iff_le_exp hy).2 h

private lemma one_sub_inv_le_log {y : ℝ} (hy : 0 < y) : 1 - y⁻¹ ≤ Real.log y := by
  have h := log_le_sub_one (inv_pos.2 hy)
  rw [Real.log_inv] at h
  linarith

private lemma fsplOneGHz_interval {c : ℝ} (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    (32.44 : ℝ) < fsplDB c 1 (10 ^ 9) ∧ fsplDB c 1 (10 ^ 9) < 32.45 := by
  have hfspl : fsplDB c 1 (10 ^ 9) = 20 * Real.logb 10 (4 * Real.pi * 10 ^ 9 / c) := by
    rw [fsplDB_def, amplitudeToDecibel_def, mul_one]
  rw [hfspl]
  have hL_gt : (2.3025850926 : ℝ) < Real.log 10 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hL_lt : Real.log 10 < (2.3025850934 : ℝ) := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hL_pos : 0 < Real.log 10 := by linarith
  let r₀ : ℝ := (2 : ℝ) ^ 17 / 5 ^ 5
  have hr₀_pos : 0 < r₀ := by norm_num [r₀]
  have hr₀_log : Real.log r₀ = 17 * Real.log 2 - 5 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hr₀_gt : (3.7363125021 : ℝ) < Real.log r₀ := by
    rw [hr₀_log]
    linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
  have hr₀_lt : Real.log r₀ < (3.7363125121 : ℝ) := by
    rw [hr₀_log]
    linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  let x : ℝ := 4 * Real.pi * 10 ^ 9 / c
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hx_gt : (41.8866 : ℝ) < x := by
    calc (41.8866 : ℝ)
        < 4 * 3.1415 * 10 ^ 9 / 300000000 := by norm_num
      _ < 4 * Real.pi * 10 ^ 9 / 300000000 := by gcongr
      _ ≤ 4 * Real.pi * 10 ^ 9 / c := by gcongr
  have hx_lt : x < (41.9171 : ℝ) := by
    calc 4 * Real.pi * 10 ^ 9 / c
        ≤ 4 * Real.pi * 10 ^ 9 / 299792458 := by gcongr
      _ < 4 * 3.1416 * 10 ^ 9 / 299792458 := by gcongr
      _ < (41.9171 : ℝ) := by norm_num
  have hx_pos : 0 < x := by linarith
  have hx_eq : x = r₀ * (x / r₀) := by field_simp [hr₀_pos.ne']
  have hlog_x : Real.log x = Real.log r₀ + Real.log (x / r₀) := by
    conv_lhs => rw [hx_eq]
    exact Real.log_mul hr₀_pos.ne' (div_pos hx_pos hr₀_pos).ne'
  have hlog_upper : Real.log x < (3.7356946 : ℝ) := by
    have h1 : Real.log (x / r₀) ≤ x / r₀ - 1 := log_le_sub_one (div_pos hx_pos hr₀_pos)
    linarith
  have hlog_lower : (3.7349645 : ℝ) < Real.log x := by
    have h1 : 1 - (x / r₀)⁻¹ ≤ Real.log (x / r₀) :=
      one_sub_inv_le_log (div_pos hx_pos hr₀_pos)
    have hinv : (x / r₀)⁻¹ = r₀ / x := inv_div x r₀
    have h2 : r₀ / x < ((2 : ℝ) ^ 17 / 5 ^ 5) / (41.8866 : ℝ) := by gcongr
    linarith
  refine ⟨?_, ?_⟩
  · change (32.44 : ℝ) < 20 * Real.logb 10 x
    rw [Real.logb, ← mul_div_assoc, lt_div_iff₀ hL_pos]
    linarith
  · change 20 * Real.logb 10 x < 32.45
    rw [Real.logb, ← mul_div_assoc, div_lt_iff₀ hL_pos]
    linarith

/-- Rigorous enclosure for the $1\,\mathrm{GHz}$, $1\,\mathrm{m}$ free-space path loss: for any
speed of light $c \in [299792458, 300000000]\,\mathrm{m/s}$, `fsplDB c 1 (10 ^ 9)` lies strictly
between `ciBaselineConstDB` ($32.4\,\mathrm{dB}$) and $32.45\,\mathrm{dB}$, within
$1/20\,\mathrm{dB}$ of `ciBaselineConstDB`. -/
theorem fsplOneGHz_bounds {c : ℝ} (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    ciBaselineConstDB < fsplDB c 1 (10 ^ 9) ∧
      fsplDB c 1 (10 ^ 9) < 32.45 ∧
      |fsplDB c 1 (10 ^ 9) - ciBaselineConstDB| < 1 / 20 := by
  obtain ⟨hlo, hhi⟩ := fsplOneGHz_interval hc₁ hc₂
  rw [ciBaselineConstDB_def]
  refine ⟨by linarith, hhi, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

/-- Tight enclosure for `fsplDB c 1 (10 ^ 9)`: for $c \in [299792458, 300000000]\,\mathrm{m/s}$,
`fsplDB c 1 (10 ^ 9)` lies strictly in $(32.44, 32.45)\,\mathrm{dB}$ and is strictly closer to
`ciBaselineConstDB` ($32.4$) than to $32.5$. -/
theorem fsplOneGHz_tight_bounds {c : ℝ} (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    (32.44 : ℝ) < fsplDB c 1 (10 ^ 9) ∧
      fsplDB c 1 (10 ^ 9) < 32.45 ∧
      |fsplDB c 1 (10 ^ 9) - ciBaselineConstDB| < |fsplDB c 1 (10 ^ 9) - 32.5| := by
  obtain ⟨hlo, hhi⟩ := fsplOneGHz_interval hc₁ hc₂
  rw [ciBaselineConstDB_def]
  refine ⟨hlo, hhi, ?_⟩
  rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
  linarith

/-- Specialization of `fsplOneGHz_bounds` to the exact SI speed of light
$c = 299792458\,\mathrm{m/s}$. -/
theorem fsplOneGHz_approx_exact :
    ciBaselineConstDB < fsplDB 299792458 1 (10 ^ 9) ∧
      fsplDB 299792458 1 (10 ^ 9) < 32.45 ∧
      |fsplDB 299792458 1 (10 ^ 9) - ciBaselineConstDB| < 1 / 20 :=
  fsplOneGHz_bounds (by norm_num) (by norm_num)

/-- Specialization of `fsplOneGHz_bounds` to the nominal speed of light
$c = 300000000\,\mathrm{m/s}$. -/
theorem fsplOneGHz_approx_nominal :
    ciBaselineConstDB < fsplDB 300000000 1 (10 ^ 9) ∧
      fsplDB 300000000 1 (10 ^ 9) < 32.45 ∧
      |fsplDB 300000000 1 (10 ^ 9) - ciBaselineConstDB| < 1 / 20 :=
  fsplOneGHz_bounds (by norm_num) (by norm_num)

/-- Difference between the exact $1\,\mathrm{m}$ general `CI` path loss at $10^9 f_c\,\mathrm{Hz}$
and the $32.4\,\mathrm{dB}$ approximation `ciPathLossDB` lies strictly in
$(0.04, 0.05)\,\mathrm{dB}$. -/
theorem ciPathLossGeneralDB_ghz_sub_ciPathLossDB_bounds {fc d c nCI χ : ℝ}
    (hfc : 0 < fc) (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    (0.04 : ℝ) < ciPathLossGeneralDB (10 ^ 9 * fc) 1 d c nCI χ - ciPathLossDB fc d nCI χ ∧
      ciPathLossGeneralDB (10 ^ 9 * fc) 1 d c nCI χ - ciPathLossDB fc d nCI χ < 0.05 := by
  have hc : 0 < c := by linarith
  obtain ⟨hlo, hhi⟩ := fsplOneGHz_interval hc₁ hc₂
  rw [ciPathLossGeneralDB_ghz hfc hc, ciPathLossDB_apply, ciBaseInterceptDB_apply,
    ciBaselineConstDB_def]
  constructor <;> linarith

/-- Difference between the exact $1\,\mathrm{m}$ general `CID` path loss at
$10^9 f_c\,\mathrm{Hz}$ and the $32.4\,\mathrm{dB}$ approximation `ciPathLossDiffDB` lies
strictly in $(0.04, 0.05)\,\mathrm{dB}$. -/
theorem ciPathLossGeneralDiffDB_ghz_sub_ciPathLossDiffDB_bounds {fc d c nCI α φ χ : ℝ}
    (hfc : 0 < fc) (hc₁ : 299792458 ≤ c) (hc₂ : c ≤ 300000000) :
    (0.04 : ℝ) < ciPathLossGeneralDiffDB (10 ^ 9 * fc) 1 d c nCI α φ χ -
        ciPathLossDiffDB fc d nCI α φ χ ∧
      ciPathLossGeneralDiffDB (10 ^ 9 * fc) 1 d c nCI α φ χ -
        ciPathLossDiffDB fc d nCI α φ χ < 0.05 := by
  have hc : 0 < c := by linarith
  obtain ⟨hlo, hhi⟩ := fsplOneGHz_interval hc₁ hc₂
  rw [ciPathLossGeneralDiffDB_ghz hfc hc, ciPathLossDiffDB_apply, ciBaseInterceptDB_apply,
    ciBaselineConstDB_def]
  constructor <;> linarith

/-! ### Excess Path Loss Frequency Independence and Monotonicity -/

/-- Excess path loss in `ciPathLossGeneralDB` over the reference free-space path loss. -/
theorem ciPathLossGeneralDB_sub_fsplDB (f d₀ d c nCI χ : ℝ) :
    ciPathLossGeneralDB f d₀ d c nCI χ - fsplDB c d₀ f = nCI * toDecibel (d / d₀) + χ := by
  rw [ciPathLossGeneralDB_apply]
  ring

/-- Excess path loss in `ciPathLossGeneralDiffDB` over the reference free-space path loss. -/
theorem ciPathLossGeneralDiffDB_sub_fsplDB (f d₀ d c nCI α φ χ : ℝ) :
    ciPathLossGeneralDiffDB f d₀ d c nCI α φ χ - fsplDB c d₀ f =
      nCI * toDecibel (d / d₀) + α * φ + χ := by
  rw [ciPathLossGeneralDiffDB_apply]
  ring

/-- At $d_0 = 1\,\mathrm{m}$, subtracting the reference free-space path loss from
`ciPathLossGeneralDiffDB` yields `ciExcessPathLossDiffDB`. -/
theorem ciPathLossGeneralDiffDB_ref_one_sub_fsplDB (f d c nCI α φ χ : ℝ) :
    ciPathLossGeneralDiffDB f 1 d c nCI α φ χ - fsplDB c 1 f =
      ciExcessPathLossDiffDB d nCI α φ χ := by
  simp only [ciPathLossGeneralDiffDB_ref_one, ciExcessPathLossDiffDB_apply]
  ring

/-- Frequency independence of excess path loss over `fsplDB` in the general `CI` model. -/
theorem ciPathLossGeneral_sub_fspl_indep_freq (f₁ f₂ d₀ d c₁ c₂ nCI χ : ℝ) :
    ciPathLossGeneralDB f₁ d₀ d c₁ nCI χ - fsplDB c₁ d₀ f₁ =
      ciPathLossGeneralDB f₂ d₀ d c₂ nCI χ - fsplDB c₂ d₀ f₂ := by
  rw [ciPathLossGeneralDB_sub_fsplDB, ciPathLossGeneralDB_sub_fsplDB]

/-- Frequency independence of excess path loss over `fsplDB` in the general `CID` model. -/
theorem ciPathLossGeneralDiff_sub_fspl_indep_freq (f₁ f₂ d₀ d c₁ c₂ nCI α φ χ : ℝ) :
    ciPathLossGeneralDiffDB f₁ d₀ d c₁ nCI α φ χ - fsplDB c₁ d₀ f₁ =
      ciPathLossGeneralDiffDB f₂ d₀ d c₂ nCI α φ χ - fsplDB c₂ d₀ f₂ := by
  rw [ciPathLossGeneralDiffDB_sub_fsplDB, ciPathLossGeneralDiffDB_sub_fsplDB]

/-- Subtracting the $1\,\mathrm{m}$ zero-fading reference loss from `ciPathLossDB` cancels the
carrier-frequency intercept `ciBaseInterceptDB fc`. -/
theorem ciPathLossDB_sub_at_one (fc d nCI χ : ℝ) :
    ciPathLossDB fc d nCI χ - ciPathLossDB fc 1 nCI 0 = nCI * toDecibel d + χ := by
  simp only [ciPathLossDB_apply, toDecibel_one, mul_zero, add_zero]
  ring

/-- Subtracting the $1\,\mathrm{m}$ zero-diffraction, zero-fading reference loss from
`ciPathLossDiffDB` yields the frequency-independent excess loss `ciExcessPathLossDiffDB`. -/
theorem ciPathLossDiffDB_sub_at_one (fc d nCI α φ χ : ℝ) :
    ciPathLossDiffDB fc d nCI α φ χ - ciPathLossDiffDB fc 1 nCI α 0 0 =
      ciExcessPathLossDiffDB d nCI α φ χ := by
  simp only [ciPathLossDiffDB_apply, ciExcessPathLossDiffDB_apply, toDecibel_one, mul_zero,
    add_zero]
  ring

/-- Beyond the $1\,\mathrm{m}$ reference distance, the excess path loss in `ciPathLossDB` is
independent of carrier frequency. -/
theorem ciPathLossDB_excess_indep_freq (f₁ f₂ d nCI χ : ℝ) :
    ciPathLossDB f₁ d nCI χ - ciPathLossDB f₁ 1 nCI 0 =
      ciPathLossDB f₂ d nCI χ - ciPathLossDB f₂ 1 nCI 0 := by
  rw [ciPathLossDB_sub_at_one, ciPathLossDB_sub_at_one]

/-- Beyond the $1\,\mathrm{m}$ reference distance, the excess path loss in `ciPathLossDiffDB` is
independent of carrier frequency. -/
theorem ciPathLossDiffDB_excess_indep_freq (f₁ f₂ d nCI α φ χ : ℝ) :
    ciPathLossDiffDB f₁ d nCI α φ χ - ciPathLossDiffDB f₁ 1 nCI α 0 0 =
      ciPathLossDiffDB f₂ d nCI α φ χ - ciPathLossDiffDB f₂ 1 nCI α 0 0 := by
  rw [ciPathLossDiffDB_sub_at_one, ciPathLossDiffDB_sub_at_one]

/-- Strict distance monotonicity of `ciPathLossGeneralDB` on $(0, \infty)$ for $d_0 > 0$ and
$n_{\mathrm{CI}} > 0$. -/
theorem ciPathLossGeneralDB_strictMonoOn_dist {f d₀ c nCI χ : ℝ}
    (hd₀ : 0 < d₀) (hn : 0 < nCI) :
    StrictMonoOn (fun d ↦ ciPathLossGeneralDB f d₀ d c nCI χ) (Set.Ioi 0) := by
  intro d₁ (hd₁ : 0 < d₁) d₂ (hd₂ : 0 < d₂) h₁₂
  dsimp only
  rw [ciPathLossGeneralDB_apply, ciPathLossGeneralDB_apply]
  have hdec : toDecibel (d₁ / d₀) < toDecibel (d₂ / d₀) :=
    (toDecibel_lt_iff (div_pos hd₁ hd₀) (div_pos hd₂ hd₀)).mpr (div_lt_div_of_pos_right h₁₂ hd₀)
  nlinarith

/-- Strict distance monotonicity of `ciPathLossGeneralDiffDB` on $(0, \infty)$ for $d_0 > 0$
and $n_{\mathrm{CI}} > 0$. -/
theorem ciPathLossGeneralDiffDB_strictMonoOn_dist {f d₀ c nCI α φ χ : ℝ}
    (hd₀ : 0 < d₀) (hn : 0 < nCI) :
    StrictMonoOn (fun d ↦ ciPathLossGeneralDiffDB f d₀ d c nCI α φ χ) (Set.Ioi 0) := by
  intro d₁ (hd₁ : 0 < d₁) d₂ (hd₂ : 0 < d₂) h₁₂
  dsimp only
  rw [ciPathLossGeneralDiffDB_apply, ciPathLossGeneralDiffDB_apply]
  have hdec : toDecibel (d₁ / d₀) < toDecibel (d₂ / d₀) :=
    (toDecibel_lt_iff (div_pos hd₁ hd₀) (div_pos hd₂ hd₀)).mpr (div_lt_div_of_pos_right h₁₂ hd₀)
  nlinarith

/-- Strict distance monotonicity of `ciPathLossDB` on $(0, \infty)$ for $n_{\mathrm{CI}} > 0$. -/
theorem ciPathLossDB_strictMonoOn_dist {fc nCI χ : ℝ} (hn : 0 < nCI) :
    StrictMonoOn (fun d ↦ ciPathLossDB fc d nCI χ) (Set.Ioi 0) := by
  intro d₁ (hd₁ : 0 < d₁) d₂ (hd₂ : 0 < d₂) h₁₂
  dsimp only
  rw [ciPathLossDB_apply, ciPathLossDB_apply]
  have hdec : toDecibel d₁ < toDecibel d₂ := (toDecibel_lt_iff hd₁ hd₂).mpr h₁₂
  nlinarith

/-- Strict distance monotonicity of `ciPathLossDiffDB` on $(0, \infty)$ for
$n_{\mathrm{CI}} > 0$. -/
theorem ciPathLossDiffDB_strictMonoOn_dist {fc nCI α φ χ : ℝ} (hn : 0 < nCI) :
    StrictMonoOn (fun d ↦ ciPathLossDiffDB fc d nCI α φ χ) (Set.Ioi 0) := by
  intro d₁ (hd₁ : 0 < d₁) d₂ (hd₂ : 0 < d₂) h₁₂
  dsimp only
  rw [ciPathLossDiffDB_apply, ciPathLossDiffDB_apply]
  have hdec : toDecibel d₁ < toDecibel d₂ := (toDecibel_lt_iff hd₁ hd₂).mpr h₁₂
  nlinarith

/-- Strict monotonicity of `ciPathLossDiffDB` with respect to the diffraction loss $\varphi$
whenever $\alpha > 0$. -/
theorem ciPathLossDiffDB_strictMono_phi {fc d nCI α χ : ℝ} (hα : 0 < α) :
    StrictMono (fun φ ↦ ciPathLossDiffDB fc d nCI α φ χ) := by
  intro φ₁ φ₂ hφ
  dsimp only
  rw [ciPathLossDiffDB_apply, ciPathLossDiffDB_apply]
  nlinarith

/-! ### Gaussian Shadow-Fading Laws and Link-Budget Algebra -/

/-- Pushing forward $\mathcal{N}(0, \sigma^2)$ along `ciPathLossGeneralDB f d₀ d c nCI` yields
`ciPathLossGeneralLaw f d₀ d c nCI σ`. -/
theorem gaussianReal_map_ciPathLossGeneralDB (f d₀ d c nCI : ℝ) (σ : NNReal) :
    (ProbabilityTheory.gaussianReal 0 (σ ^ 2)).map (fun χ ↦ ciPathLossGeneralDB f d₀ d c nCI χ) =
      ciPathLossGeneralLaw f d₀ d c nCI σ := by
  have h_eq : (fun χ ↦ ciPathLossGeneralDB f d₀ d c nCI χ) =
      (ciPathLossGeneralDB f d₀ d c nCI 0 + ·) := by
    ext χ
    simp [ciPathLossGeneralDB_apply]
  rw [h_eq, ProbabilityTheory.gaussianReal_map_const_add, zero_add, ciPathLossGeneralLaw_apply]

/-- If $\chi \sim \mathcal{N}(0, \sigma^2)$ under $P$, then the pushforward distribution of
`ciPathLossGeneralDB f d₀ d c nCI ∘ χ` equals `ciPathLossGeneralLaw f d₀ d c nCI σ`. -/
theorem ciPathLossGeneralLaw_eq_map {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {χ : Ω → ℝ} {f d₀ d c nCI : ℝ} {σ : NNReal}
    (hχ : ProbabilityTheory.HasLaw χ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P) :
    P.map (fun ω ↦ ciPathLossGeneralDB f d₀ d c nCI (χ ω)) =
      ciPathLossGeneralLaw f d₀ d c nCI σ := by
  have h_eq : (fun ω ↦ ciPathLossGeneralDB f d₀ d c nCI (χ ω)) =
      fun ω ↦ ciPathLossGeneralDB f d₀ d c nCI 0 + χ ω := by
    ext ω
    simp [ciPathLossGeneralDB_apply]
  rw [h_eq, (ProbabilityTheory.gaussianReal_const_add hχ
    (ciPathLossGeneralDB f d₀ d c nCI 0)).map_eq, zero_add, ciPathLossGeneralLaw_apply]

/-- Mean of `ciPathLossGeneralLaw f d₀ d c nCI σ`. -/
theorem integral_id_ciPathLossGeneralLaw (f d₀ d c nCI : ℝ) (σ : NNReal) :
    ∫ x, x ∂ciPathLossGeneralLaw f d₀ d c nCI σ = ciPathLossGeneralDB f d₀ d c nCI 0 := by
  rw [ciPathLossGeneralLaw_apply, ProbabilityTheory.integral_id_gaussianReal]

/-- Variance of `ciPathLossGeneralLaw f d₀ d c nCI σ`. -/
theorem variance_id_ciPathLossGeneralLaw (f d₀ d c nCI : ℝ) (σ : NNReal) :
    ProbabilityTheory.variance id (ciPathLossGeneralLaw f d₀ d c nCI σ) = (σ : ℝ) ^ 2 := by
  rw [ciPathLossGeneralLaw_apply, ProbabilityTheory.variance_id_gaussianReal, NNReal.coe_pow]

/-- Standard deviation of `ciPathLossGeneralLaw f d₀ d c nCI σ`. -/
theorem sqrt_variance_id_ciPathLossGeneralLaw (f d₀ d c nCI : ℝ) (σ : NNReal) :
    √(ProbabilityTheory.variance id (ciPathLossGeneralLaw f d₀ d c nCI σ)) = (σ : ℝ) := by
  rw [variance_id_ciPathLossGeneralLaw, Real.sqrt_sq σ.coe_nonneg]

/-- Pushing forward $\mathcal{N}(0, \sigma^2)$ along `ciPathLossDB fc d nCI` yields
`ciPathLossLaw fc d nCI σ`. -/
theorem gaussianReal_map_ciPathLossDB (fc d nCI : ℝ) (σ : NNReal) :
    (ProbabilityTheory.gaussianReal 0 (σ ^ 2)).map (fun χ ↦ ciPathLossDB fc d nCI χ) =
      ciPathLossLaw fc d nCI σ := by
  have h_eq : (fun χ ↦ ciPathLossDB fc d nCI χ) = (ciPathLossDB fc d nCI 0 + ·) := by
    ext χ
    simp [ciPathLossDB_apply]
  rw [h_eq, ProbabilityTheory.gaussianReal_map_const_add, zero_add, ciPathLossLaw_apply]

/-- If $\chi \sim \mathcal{N}(0, \sigma^2)$ under $P$, then the pushforward distribution of
`ciPathLossDB fc d nCI ∘ χ` equals `ciPathLossLaw fc d nCI σ`. -/
theorem ciPathLossLaw_eq_map {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {χ : Ω → ℝ} {fc d nCI : ℝ} {σ : NNReal}
    (hχ : ProbabilityTheory.HasLaw χ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P) :
    P.map (fun ω ↦ ciPathLossDB fc d nCI (χ ω)) = ciPathLossLaw fc d nCI σ := by
  have h_eq : (fun ω ↦ ciPathLossDB fc d nCI (χ ω)) =
      fun ω ↦ ciPathLossDB fc d nCI 0 + χ ω := by
    ext ω
    simp [ciPathLossDB_apply]
  rw [h_eq, (ProbabilityTheory.gaussianReal_const_add hχ
    (ciPathLossDB fc d nCI 0)).map_eq, zero_add, ciPathLossLaw_apply]

/-- Mean of `ciPathLossLaw fc d nCI σ`. -/
theorem integral_id_ciPathLossLaw (fc d nCI : ℝ) (σ : NNReal) :
    ∫ x, x ∂ciPathLossLaw fc d nCI σ = ciPathLossDB fc d nCI 0 := by
  rw [ciPathLossLaw_apply, ProbabilityTheory.integral_id_gaussianReal]

/-- Variance of `ciPathLossLaw fc d nCI σ`. -/
theorem variance_id_ciPathLossLaw (fc d nCI : ℝ) (σ : NNReal) :
    ProbabilityTheory.variance id (ciPathLossLaw fc d nCI σ) = (σ : ℝ) ^ 2 := by
  rw [ciPathLossLaw_apply, ProbabilityTheory.variance_id_gaussianReal, NNReal.coe_pow]

/-- Standard deviation of `ciPathLossLaw fc d nCI σ`. -/
theorem sqrt_variance_id_ciPathLossLaw (fc d nCI : ℝ) (σ : NNReal) :
    √(ProbabilityTheory.variance id (ciPathLossLaw fc d nCI σ)) = (σ : ℝ) := by
  rw [variance_id_ciPathLossLaw, Real.sqrt_sq σ.coe_nonneg]

/-- Pushing forward $\mathcal{N}(0, \sigma^2)$ along `ciPathLossDiffDB fc d nCI α φ` yields
`ciPathLossDiffLaw fc d nCI α φ σ`. -/
theorem gaussianReal_map_ciPathLossDiffDB (fc d nCI α φ : ℝ) (σ : NNReal) :
    (ProbabilityTheory.gaussianReal 0 (σ ^ 2)).map (fun χ ↦ ciPathLossDiffDB fc d nCI α φ χ) =
      ciPathLossDiffLaw fc d nCI α φ σ := by
  have h_eq : (fun χ ↦ ciPathLossDiffDB fc d nCI α φ χ) =
      (ciPathLossDiffDB fc d nCI α φ 0 + ·) := by
    ext χ
    simp [ciPathLossDiffDB_apply]
  rw [h_eq, ProbabilityTheory.gaussianReal_map_const_add, zero_add, ciPathLossDiffLaw_apply]

/-- If $\chi \sim \mathcal{N}(0, \sigma^2)$ under $P$, then the pushforward distribution of
`ciPathLossDiffDB fc d nCI α φ ∘ χ` equals `ciPathLossDiffLaw fc d nCI α φ σ`. -/
theorem ciPathLossDiffLaw_eq_map {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {χ : Ω → ℝ} {fc d nCI α φ : ℝ} {σ : NNReal}
    (hχ : ProbabilityTheory.HasLaw χ (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) P) :
    P.map (fun ω ↦ ciPathLossDiffDB fc d nCI α φ (χ ω)) =
      ciPathLossDiffLaw fc d nCI α φ σ := by
  have h_eq : (fun ω ↦ ciPathLossDiffDB fc d nCI α φ (χ ω)) =
      fun ω ↦ ciPathLossDiffDB fc d nCI α φ 0 + χ ω := by
    ext ω
    simp [ciPathLossDiffDB_apply]
  rw [h_eq, (ProbabilityTheory.gaussianReal_const_add hχ
    (ciPathLossDiffDB fc d nCI α φ 0)).map_eq, zero_add, ciPathLossDiffLaw_apply]

/-- Mean of `ciPathLossDiffLaw fc d nCI α φ σ`. -/
theorem integral_id_ciPathLossDiffLaw (fc d nCI α φ : ℝ) (σ : NNReal) :
    ∫ x, x ∂ciPathLossDiffLaw fc d nCI α φ σ = ciPathLossDiffDB fc d nCI α φ 0 := by
  rw [ciPathLossDiffLaw_apply, ProbabilityTheory.integral_id_gaussianReal]

/-- Variance of `ciPathLossDiffLaw fc d nCI α φ σ`. -/
theorem variance_id_ciPathLossDiffLaw (fc d nCI α φ : ℝ) (σ : NNReal) :
    ProbabilityTheory.variance id (ciPathLossDiffLaw fc d nCI α φ σ) = (σ : ℝ) ^ 2 := by
  rw [ciPathLossDiffLaw_apply, ProbabilityTheory.variance_id_gaussianReal, NNReal.coe_pow]

/-- Standard deviation of `ciPathLossDiffLaw fc d nCI α φ σ`. -/
theorem sqrt_variance_id_ciPathLossDiffLaw (fc d nCI α φ : ℝ) (σ : NNReal) :
    √(ProbabilityTheory.variance id (ciPathLossDiffLaw fc d nCI α φ σ)) = (σ : ℝ) := by
  rw [variance_id_ciPathLossDiffLaw, Real.sqrt_sq σ.coe_nonneg]

/-- Link-budget reception threshold equivalence: post-LNA received power meets `effRxDBm`
if and only if path loss does not exceed `maxMeasurablePathLossDB`. -/
theorem rxAfterLnaDBm_le_iff (txPowerDBm lnaGainDB pathLossDB effRxDBm : ℝ) :
    effRxDBm ≤ rxAfterLnaDBm txPowerDBm lnaGainDB pathLossDB ↔
      pathLossDB ≤ maxMeasurablePathLossDB txPowerDBm lnaGainDB effRxDBm := by
  rw [rxAfterLnaDBm_apply, maxMeasurablePathLossDB_apply]
  constructor <;> intro h <;> linarith

/-- Strict link-budget reception threshold equivalence. -/
theorem rxAfterLnaDBm_lt_iff (txPowerDBm lnaGainDB pathLossDB effRxDBm : ℝ) :
    effRxDBm < rxAfterLnaDBm txPowerDBm lnaGainDB pathLossDB ↔
      pathLossDB < maxMeasurablePathLossDB txPowerDBm lnaGainDB effRxDBm := by
  rw [rxAfterLnaDBm_apply, maxMeasurablePathLossDB_apply]
  constructor <;> intro h <;> linarith

/-- At the maximum measurable path loss budget, post-LNA received power equals the sensitivity
threshold `effRxDBm`. -/
theorem rxAfterLnaDBm_at_maxMeasurablePathLossDB (txPowerDBm lnaGainDB effRxDBm : ℝ) :
    rxAfterLnaDBm txPowerDBm lnaGainDB
        (maxMeasurablePathLossDB txPowerDBm lnaGainDB effRxDBm) =
      effRxDBm := by
  rw [rxAfterLnaDBm_apply, maxMeasurablePathLossDB_apply]
  ring

/-- Post-LNA received power is strictly decreasing in path loss. -/
theorem rxAfterLnaDBm_strictAnti_pathLoss (txPowerDBm lnaGainDB : ℝ) :
    StrictAnti (rxAfterLnaDBm txPowerDBm lnaGainDB) := by
  intro pl₁ pl₂ h
  rw [rxAfterLnaDBm_apply, rxAfterLnaDBm_apply]
  linarith

/-- Equivalence between the logarithmic post-LNA link budget and linear power amplification /
attenuation in watts for positive linear transmit power `pt`, LNA gain `gLna`, and path loss
`lossLin`. -/
theorem rxAfterLnaDBm_eq_wattsToDBm {pt gLna lossLin : ℝ}
    (hpt : 0 < pt) (hg : 0 < gLna) (hl : 0 < lossLin) :
    rxAfterLnaDBm (wattsToDBm pt) (toDecibel gLna) (toDecibel lossLin) =
      wattsToDBm (pt * gLna / lossLin) := by
  rw [rxAfterLnaDBm_apply, wattsToDBm_div (mul_pos hpt hg) hl, wattsToDBm_mul hpt hg]

end PaperLib.RadioPropagation
