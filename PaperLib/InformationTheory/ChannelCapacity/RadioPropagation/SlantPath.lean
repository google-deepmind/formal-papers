module

public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.Decibel

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Friis Free-Space Path Loss, Specific Attenuation, and Slant-Path Geometry

This module develops the logarithmic and linear algebra of Friis free-space propagation,
effective-aperture antenna gain compensation, distance-scaled atmospheric and rain attenuation,
and planar vs. spherical-earth slant-path geometry for line-of-sight and satellite-to-terrestrial
radio links, formalized under standard Lean axioms:

1. **Free-space path loss and Friis link budgets**: `PaperLib.RadioPropagation.wavelength`
   ($\lambda = c / f_c$), `PaperLib.RadioPropagation.fsplLinear`
   ($L_{\mathrm{FS}} = (4 \pi d f_c / c)^2$), `PaperLib.RadioPropagation.fsplDB`
   ($\mathrm{FSPL} = 20 \log_{10}(4 \pi d f_c / c)$),
   `PaperLib.RadioPropagation.friisReceivedWatts`,
   `PaperLib.RadioPropagation.friisReceivedDBm`, and `PaperLib.RadioPropagation.apertureGain`
   ($G_{\mathrm{ap}} = 4 \pi A_e f_c^2 / c^2$), together with the logarithmic Friis link-budget
   identity, first-meter reference decomposition, frequency-shift law, and effective-aperture
   frequency compensation.
2. **Terrestrial specific attenuation**: `PaperLib.RadioPropagation.specificLossDB`
   ($A_{\mathrm{spec}}(\gamma, d) = \gamma (d / 1000)$),
   `PaperLib.RadioPropagation.ituRainSpecificAtten`
   ($\gamma_{\mathrm{rain}}(k, \alpha, R) = k R^\alpha$), and
   `PaperLib.RadioPropagation.terrestrialTotalPathLossDB`, together with first-meter
   decomposition and strict distance monotonicity.
3. **Planar and spherical-earth slant-path geometry**: `PaperLib.RadioPropagation.degToRad`,
   `PaperLib.RadioPropagation.planarSlantRange` ($d_{\mathrm{slant}}(h, \alpha) = h / \sin\alpha$),
   `PaperLib.RadioPropagation.slantAtmoLossDB`
   ($A_{\mathrm{slant}}(A_0, \alpha) = A_0 / \sin\alpha$), and
   `PaperLib.RadioPropagation.sphericalSlantRange`
   ($d_{\mathrm{sph}}(R_E, h, \alpha) = \sqrt{(R_E + h)^2 - R_E^2 \cos^2\alpha} - R_E \sin\alpha$),
   establishing strict elevation antitonicity on $(0, \pi/2]$, horizon divergence as
   $\alpha \to 0^+$, the strict spherical-vs.-planar inequality
   $d_{\mathrm{sph}}(R_E, h, \alpha) < d_{\mathrm{slant}}(h, \alpha)$ on $(0, \pi/2)$, and
   certified trigonometric bounds at $15^\circ$ and $10^\circ$.

## Main definitions

- `PaperLib.RadioPropagation.wavelength`, `PaperLib.RadioPropagation.fsplLinear`,
  `PaperLib.RadioPropagation.fsplDB`, `PaperLib.RadioPropagation.friisReceivedWatts`,
  `PaperLib.RadioPropagation.friisReceivedDBm`, `PaperLib.RadioPropagation.apertureGain`.
- `PaperLib.RadioPropagation.specificLossDB`,
  `PaperLib.RadioPropagation.ituRainSpecificAtten`,
  `PaperLib.RadioPropagation.terrestrialTotalPathLossDB`.
- `PaperLib.RadioPropagation.degToRad`, `PaperLib.RadioPropagation.planarSlantRange`,
  `PaperLib.RadioPropagation.slantAtmoLossDB`,
  `PaperLib.RadioPropagation.sphericalSlantRange`.

## Main results

- `PaperLib.RadioPropagation.wavelength_def`,
  `PaperLib.RadioPropagation.wavelength_zero_speed`,
  `PaperLib.RadioPropagation.wavelength_zero_freq`,
  `PaperLib.RadioPropagation.wavelength_pos`.
- `PaperLib.RadioPropagation.fsplLinear_def`,
  `PaperLib.RadioPropagation.fsplLinear_zero_dist`,
  `PaperLib.RadioPropagation.fsplLinear_zero_freq`,
  `PaperLib.RadioPropagation.fsplLinear_pos`.
- `PaperLib.RadioPropagation.fsplDB_def`,
  `PaperLib.RadioPropagation.fsplDB_zero_dist`,
  `PaperLib.RadioPropagation.fsplDB_zero_freq`,
  `PaperLib.RadioPropagation.fsplDB_eq_toDecibel_fsplLinear`,
  `PaperLib.RadioPropagation.fsplDB_eq_wavelength`.
- `PaperLib.RadioPropagation.friisReceivedWatts_def`,
  `PaperLib.RadioPropagation.friisReceivedWatts_zero_power`,
  `PaperLib.RadioPropagation.friisReceivedWatts_pos`,
  `PaperLib.RadioPropagation.friisReceivedDBm_def`,
  `PaperLib.RadioPropagation.wattsToDBm_friisReceivedWatts`.
- `PaperLib.RadioPropagation.apertureGain_def`,
  `PaperLib.RadioPropagation.apertureGain_zero_area`,
  `PaperLib.RadioPropagation.apertureGain_zero_freq`,
  `PaperLib.RadioPropagation.apertureGain_pos`,
  `PaperLib.RadioPropagation.friisReceivedWatts_aperture`.
- `PaperLib.RadioPropagation.fsplDB_ref_dist`, `PaperLib.RadioPropagation.fsplDB_first_meter`,
  `PaperLib.RadioPropagation.fsplDB_excess_over_one_meter_indep_freq`,
  `PaperLib.RadioPropagation.fsplDB_freq_shift`,
  `PaperLib.RadioPropagation.fsplDB_strictMonoOn_dist`.
- `PaperLib.RadioPropagation.specificLossDB_def`,
  `PaperLib.RadioPropagation.specificLossDB_zero_left`,
  `PaperLib.RadioPropagation.specificLossDB_zero_right`,
  `PaperLib.RadioPropagation.specificLossDB_add_left`,
  `PaperLib.RadioPropagation.specificLossDB_nonneg`,
  `PaperLib.RadioPropagation.specificLossDB_pos`.
- `PaperLib.RadioPropagation.ituRainSpecificAtten_def`,
  `PaperLib.RadioPropagation.ituRainSpecificAtten_zero_coeff`,
  `PaperLib.RadioPropagation.ituRainSpecificAtten_nonneg`,
  `PaperLib.RadioPropagation.ituRainSpecificAtten_pos`.
- `PaperLib.RadioPropagation.terrestrialTotalPathLossDB_def`,
  `PaperLib.RadioPropagation.terrestrialTotalPathLossDB_eq_first_meter`,
  `PaperLib.RadioPropagation.terrestrialTotalPathLossDB_strictMonoOn`.
- `PaperLib.RadioPropagation.degToRad_def`,
  `PaperLib.RadioPropagation.degToRad_zero`,
  `PaperLib.RadioPropagation.degToRad_ninety`,
  `PaperLib.RadioPropagation.degToRad_180`,
  `PaperLib.RadioPropagation.degToRad_strictMono`,
  `PaperLib.RadioPropagation.degToRad_pos_iff`,
  `PaperLib.RadioPropagation.degToRad_le_pi_div_two_iff`.
- `PaperLib.RadioPropagation.planarSlantRange_def`,
  `PaperLib.RadioPropagation.planarSlantRange_zero_height`,
  `PaperLib.RadioPropagation.planarSlantRange_zenith`,
  `PaperLib.RadioPropagation.planarSlantRange_pos`,
  `PaperLib.RadioPropagation.planarSlantRange_strictAntiOn`,
  `PaperLib.RadioPropagation.tendsto_planarSlantRange_atTop_nhdsGT_zero`.
- `PaperLib.RadioPropagation.slantAtmoLossDB_def`,
  `PaperLib.RadioPropagation.slantAtmoLossDB_zero`,
  `PaperLib.RadioPropagation.slantAtmoLossDB_zenith`,
  `PaperLib.RadioPropagation.slantAtmoLossDB_pos`,
  `PaperLib.RadioPropagation.slantAtmoLossDB_strictAntiOn`,
  `PaperLib.RadioPropagation.fsplDB_planarSlantRange_strictAntiOn`.
- `PaperLib.RadioPropagation.sphericalSlantRange_def`,
  `PaperLib.RadioPropagation.sphericalSlantRange_zenith`,
  `PaperLib.RadioPropagation.sphericalSlantRange_horizon`,
  `PaperLib.RadioPropagation.sphericalSlantRange_nonneg`,
  `PaperLib.RadioPropagation.sphericalSlantRange_pos`,
  `PaperLib.RadioPropagation.sphericalSlantRange_quadratic_law`,
  `PaperLib.RadioPropagation.sphericalSlantRange_lt_planarSlantRange`.
- `PaperLib.RadioPropagation.sin_degToRad_15_eq`,
  `PaperLib.RadioPropagation.inv_sin_degToRad_15_eq`,
  `PaperLib.RadioPropagation.three_point_eight_six_lt_inv_sin_degToRad_15`,
  `PaperLib.RadioPropagation.sin_degToRad_10_bounds`.

## References

- A. I. Sulyman et al., *Directional Radio Propagation Path Loss Models for Millimeter-Wave
  Wireless Networks in the 28-, 60-, and 73-GHz Bands*, IEEE Trans. Wireless Commun. **15**
  (2016), 6939–6947, `doi:10.1109/twc.2016.2594067`.
- M. K. Samimi, T. S. Rappaport, and G. R. MacCartney, *Probabilistic Omnidirectional Path Loss
  Models for Millimeter-Wave Outdoor Communications*, IEEE Wireless Commun. Lett. **4** (2015),
  357–360, `doi:10.1109/lwc.2015.2417559`.
- M. Haenggi, *Stochastic Geometry for Wireless Networks*, Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139043816`.
* Yunchou Xing, Theodore S. Rappaport, *Terahertz Wireless Communications: Co-sharing for
  Terrestrial and Satellite Systems above 100 GHz*, arXiv:2103.00604 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.RadioPropagation

/-! ### Core Definitions and Normal Forms -/

/-- Carrier wavelength $\lambda(c, f_c) = c / f_c$ for propagation speed $c$ and carrier
frequency $f_c$. -/
noncomputable def wavelength (c fc : ℝ) : ℝ := c / fc

/-- Definitional unfolding of `PaperLib.RadioPropagation.wavelength`. -/
theorem wavelength_def (c fc : ℝ) : wavelength c fc = c / fc := by rfl

@[simp, grind =]
theorem wavelength_zero_speed (fc : ℝ) : wavelength 0 fc = 0 := by
  simp [wavelength_def]

@[simp, grind =]
theorem wavelength_zero_freq (c : ℝ) : wavelength c 0 = 0 := by
  simp [wavelength_def]

/-- Linear free-space path loss $L_{\mathrm{FS}}(c, d, f_c) = (4 \pi d f_c / c)^2$ for
propagation speed $c$, distance $d$, and carrier frequency $f_c$. -/
noncomputable def fsplLinear (c d fc : ℝ) : ℝ := (4 * Real.pi * d * fc / c) ^ 2

/-- Definitional unfolding of `PaperLib.RadioPropagation.fsplLinear`. -/
theorem fsplLinear_def (c d fc : ℝ) :
    fsplLinear c d fc = (4 * Real.pi * d * fc / c) ^ 2 := by rfl

@[simp, grind =]
theorem fsplLinear_zero_dist (c fc : ℝ) : fsplLinear c 0 fc = 0 := by
  simp [fsplLinear_def]

@[simp, grind =]
theorem fsplLinear_zero_freq (c d : ℝ) : fsplLinear c d 0 = 0 := by
  simp [fsplLinear_def]

/-- Logarithmic free-space path loss
$\mathrm{FSPL}(c, d, f_c) = 20 \log_{10}(4 \pi d f_c / c)$ in decibels ($\mathrm{dB}$). -/
noncomputable def fsplDB (c d fc : ℝ) : ℝ :=
  amplitudeToDecibel (4 * Real.pi * d * fc / c)

/-- Definitional unfolding of `PaperLib.RadioPropagation.fsplDB`. -/
theorem fsplDB_def (c d fc : ℝ) :
    fsplDB c d fc = amplitudeToDecibel (4 * Real.pi * d * fc / c) := by rfl

@[simp, grind =]
theorem fsplDB_zero_dist (c fc : ℝ) : fsplDB c 0 fc = 0 := by
  rw [fsplDB_def, mul_zero, zero_mul, zero_div, amplitudeToDecibel_zero]

@[simp, grind =]
theorem fsplDB_zero_freq (c d : ℝ) : fsplDB c d 0 = 0 := by
  rw [fsplDB_def, mul_zero, zero_div, amplitudeToDecibel_zero]

/-- Friis free-space received power
$P_{r,\mathrm{W}}(c, P_t, G_t, G_r, d, f_c) = P_t G_t G_r (c / (4 \pi d f_c))^2$ in watts
for transmit power $P_t$, directional antenna gains $G_t, G_r$, link distance $d$, and
carrier frequency $f_c$. -/
noncomputable def friisReceivedWatts (c Pt Gt Gr d fc : ℝ) : ℝ :=
  Pt * Gt * Gr * (c / (4 * Real.pi * d * fc)) ^ 2

/-- Definitional unfolding of `PaperLib.RadioPropagation.friisReceivedWatts`. -/
theorem friisReceivedWatts_def (c Pt Gt Gr d fc : ℝ) :
    friisReceivedWatts c Pt Gt Gr d fc =
      Pt * Gt * Gr * (c / (4 * Real.pi * d * fc)) ^ 2 := by rfl

@[simp, grind =]
theorem friisReceivedWatts_zero_power (c Gt Gr d fc : ℝ) :
    friisReceivedWatts c 0 Gt Gr d fc = 0 := by
  simp [friisReceivedWatts_def]

/-- Friis logarithmic link-budget received power in $\mathrm{dBm}$,
$P_{r,\mathrm{dBm}}(c, P_{t,\mathrm{dBm}}, G_{t,\mathrm{dBi}}, G_{r,\mathrm{dBi}}, d, f_c) =
P_{t,\mathrm{dBm}} + G_{t,\mathrm{dBi}} + G_{r,\mathrm{dBi}} - \mathrm{FSPL}(c, d, f_c)$. -/
noncomputable def friisReceivedDBm (c PtDBm GtDBi GrDBi d fc : ℝ) : ℝ :=
  PtDBm + GtDBi + GrDBi - fsplDB c d fc

/-- Definitional unfolding of `PaperLib.RadioPropagation.friisReceivedDBm`. -/
theorem friisReceivedDBm_def (c PtDBm GtDBi GrDBi d fc : ℝ) :
    friisReceivedDBm c PtDBm GtDBi GrDBi d fc =
      PtDBm + GtDBi + GrDBi - fsplDB c d fc := by rfl

/-- Effective-aperture antenna gain $G_{\mathrm{ap}}(A_e, c, f_c) = 4 \pi A_e f_c^2 / c^2$
for effective aperture area $A_e$, propagation speed $c$, and carrier frequency $f_c$. -/
noncomputable def apertureGain (Ae c fc : ℝ) : ℝ :=
  4 * Real.pi * Ae * fc ^ 2 / c ^ 2

/-- Definitional unfolding of `PaperLib.RadioPropagation.apertureGain`. -/
theorem apertureGain_def (Ae c fc : ℝ) :
    apertureGain Ae c fc = 4 * Real.pi * Ae * fc ^ 2 / c ^ 2 := by rfl

@[simp, grind =]
theorem apertureGain_zero_area (c fc : ℝ) : apertureGain 0 c fc = 0 := by
  simp [apertureGain_def]

@[simp, grind =]
theorem apertureGain_zero_freq (Ae c : ℝ) : apertureGain Ae c 0 = 0 := by
  simp [apertureGain_def]

/-- Distance-scaled specific attenuation $A_{\mathrm{spec}}(\gamma, d) = \gamma (d / 1000)$ in
$\mathrm{dB}$ for specific attenuation $\gamma$ in $\mathrm{dB}/\mathrm{km}$ and path length
$d$ in meters. -/
noncomputable def specificLossDB (γ dMeters : ℝ) : ℝ := γ * (dMeters / 1000)

/-- Definitional unfolding of `PaperLib.RadioPropagation.specificLossDB`. -/
theorem specificLossDB_def (γ dMeters : ℝ) :
    specificLossDB γ dMeters = γ * (dMeters / 1000) := by rfl

@[simp, grind =]
theorem specificLossDB_zero_left (dMeters : ℝ) : specificLossDB 0 dMeters = 0 := by
  simp [specificLossDB_def]

@[simp, grind =]
theorem specificLossDB_zero_right (γ : ℝ) : specificLossDB γ 0 = 0 := by
  simp [specificLossDB_def]

/-- Power-law rain specific attenuation $\gamma_{\mathrm{rain}}(k, \alpha, R) = k R^\alpha$
in $\mathrm{dB}/\mathrm{km}$ for regression coefficients $k, \alpha$ and rainfall rate $R$
in $\mathrm{mm}/\mathrm{h}$. -/
noncomputable def ituRainSpecificAtten (k α R : ℝ) : ℝ := k * R ^ α

/-- Definitional unfolding of `PaperLib.RadioPropagation.ituRainSpecificAtten`. -/
theorem ituRainSpecificAtten_def (k α R : ℝ) :
    ituRainSpecificAtten k α R = k * R ^ α := by rfl

@[simp, grind =]
theorem ituRainSpecificAtten_zero_coeff (α R : ℝ) :
    ituRainSpecificAtten 0 α R = 0 := by
  simp [ituRainSpecificAtten_def]

/-- Total terrestrial path loss
$\mathrm{PL}_{\mathrm{terr}}(c, d, f_c, \gamma_a, \gamma_r) =
\mathrm{FSPL}(c, d, f_c) + A_{\mathrm{spec}}(\gamma_a, d) + A_{\mathrm{spec}}(\gamma_r, d)$
in $\mathrm{dB}$ combining free-space spreading loss, atmospheric gas attenuation, and
rain attenuation over path length $d$ in meters. -/
noncomputable def terrestrialTotalPathLossDB (c d fc γAtmo γRain : ℝ) : ℝ :=
  fsplDB c d fc + specificLossDB γAtmo d + specificLossDB γRain d

/-- Definitional unfolding of `PaperLib.RadioPropagation.terrestrialTotalPathLossDB`. -/
theorem terrestrialTotalPathLossDB_def (c d fc γAtmo γRain : ℝ) :
    terrestrialTotalPathLossDB c d fc γAtmo γRain =
      fsplDB c d fc + specificLossDB γAtmo d + specificLossDB γRain d := by rfl

/-- Conversion $\mathrm{rad}(\theta) = \theta \pi / 180$ from degrees to radians. -/
noncomputable def degToRad (θDeg : ℝ) : ℝ := θDeg * (Real.pi / 180)

/-- Definitional unfolding of `PaperLib.RadioPropagation.degToRad`. -/
theorem degToRad_def (θDeg : ℝ) : degToRad θDeg = θDeg * (Real.pi / 180) := by rfl

@[simp, grind =]
theorem degToRad_zero : degToRad 0 = 0 := by
  simp [degToRad_def]

@[simp, grind =]
theorem degToRad_ninety : degToRad 90 = Real.pi / 2 := by
  rw [degToRad_def]
  ring

@[simp, grind =]
theorem degToRad_180 : degToRad 180 = Real.pi := by
  rw [degToRad_def]
  ring

/-- Planar stratified slant range $d_{\mathrm{slant}}(h, \alpha) = h / \sin\alpha$ for
altitude $h$ and elevation angle $\alpha$ in radians. -/
noncomputable def planarSlantRange (h αRad : ℝ) : ℝ := h / Real.sin αRad

/-- Definitional unfolding of `PaperLib.RadioPropagation.planarSlantRange`. -/
theorem planarSlantRange_def (h αRad : ℝ) :
    planarSlantRange h αRad = h / Real.sin αRad := by rfl

@[simp, grind =]
theorem planarSlantRange_zero_height (αRad : ℝ) :
    planarSlantRange 0 αRad = 0 := by
  simp [planarSlantRange_def]

@[simp, grind =]
theorem planarSlantRange_zenith (h : ℝ) :
    planarSlantRange h (Real.pi / 2) = h := by
  simp [planarSlantRange_def]

/-- Slant-path atmospheric gaseous attenuation
$A_{\mathrm{slant}}(A_0, \alpha) = A_0 / \sin\alpha$ in $\mathrm{dB}$ for zenith
attenuation $A_0$ and elevation angle $\alpha$ in radians. -/
noncomputable def slantAtmoLossDB (A0 αRad : ℝ) : ℝ := A0 / Real.sin αRad

/-- Definitional unfolding of `PaperLib.RadioPropagation.slantAtmoLossDB`. -/
theorem slantAtmoLossDB_def (A0 αRad : ℝ) :
    slantAtmoLossDB A0 αRad = A0 / Real.sin αRad := by rfl

@[simp, grind =]
theorem slantAtmoLossDB_zero (αRad : ℝ) :
    slantAtmoLossDB 0 αRad = 0 := by
  simp [slantAtmoLossDB_def]

@[simp, grind =]
theorem slantAtmoLossDB_zenith (A0 : ℝ) :
    slantAtmoLossDB A0 (Real.pi / 2) = A0 := by
  simp [slantAtmoLossDB_def]

/-- Spherical-earth slant range
$d_{\mathrm{sph}}(R_E, h, \alpha) =
\sqrt{(R_E + h)^2 - R_E^2 \cos^2\alpha} - R_E \sin\alpha$
for Earth radius $R_E$, orbital altitude $h$, and elevation angle $\alpha$ in radians. -/
noncomputable def sphericalSlantRange (Re h αRad : ℝ) : ℝ :=
  Real.sqrt ((Re + h) ^ 2 - Re ^ 2 * Real.cos αRad ^ 2) - Re * Real.sin αRad

/-- Definitional unfolding of `PaperLib.RadioPropagation.sphericalSlantRange`. -/
theorem sphericalSlantRange_def (Re h αRad : ℝ) :
    sphericalSlantRange Re h αRad =
      Real.sqrt ((Re + h) ^ 2 - Re ^ 2 * Real.cos αRad ^ 2) - Re * Real.sin αRad := by rfl

@[simp, grind =]
theorem sphericalSlantRange_zenith {Re h : ℝ} (hRe : 0 ≤ Re) (hh : 0 ≤ h) :
    sphericalSlantRange Re h (Real.pi / 2) = h := by
  rw [sphericalSlantRange_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hrad : (Re + h) ^ 2 - Re ^ 2 * 0 ^ 2 = (Re + h) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (add_nonneg hRe hh)]
  ring

@[simp, grind =]
theorem sphericalSlantRange_horizon (Re h : ℝ) :
    sphericalSlantRange Re h 0 = Real.sqrt (2 * Re * h + h ^ 2) := by
  rw [sphericalSlantRange_def, Real.cos_zero, Real.sin_zero]
  have hid : (Re + h) ^ 2 - Re ^ 2 * 1 ^ 2 = 2 * Re * h + h ^ 2 := by ring
  rw [hid, mul_zero, sub_zero]

/-! ### Friis Free-Space Path Loss and Aperture Compensation Laws -/

/-- Strict positivity of carrier wavelength $\lambda(c, f_c) = c / f_c$ for $c, f_c > 0$. -/
theorem wavelength_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    0 < wavelength c fc := by
  rw [wavelength_def]
  exact div_pos hc hfc

/-- Strict positivity of effective-aperture antenna gain $G_{\mathrm{ap}}(A_e, c, f_c)$
for $A_e, c, f_c > 0$. -/
theorem apertureGain_pos {Ae c fc : ℝ} (hAe : 0 < Ae) (hc : 0 < c) (hfc : 0 < fc) :
    0 < apertureGain Ae c fc := by
  rw [apertureGain_def]
  positivity

/-- Strict positivity of linear free-space path loss $L_{\mathrm{FS}}(c, d, f_c)$ for
$c, d, f_c > 0$. -/
theorem fsplLinear_pos {c d fc : ℝ} (hc : 0 < c) (hd : 0 < d) (hfc : 0 < fc) :
    0 < fsplLinear c d fc := by
  rw [fsplLinear_def]
  positivity

/-- Equivalence between logarithmic free-space path loss $\mathrm{FSPL}(c, d, f_c)$ and power
decibels applied to linear free-space path loss $L_{\mathrm{FS}}(c, d, f_c)$ for
$c, d, f_c > 0$. -/
theorem fsplDB_eq_toDecibel_fsplLinear {c d fc : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hfc : 0 < fc) :
    fsplDB c d fc = toDecibel (fsplLinear c d fc) := by
  rw [fsplDB_def, fsplLinear_def, amplitudeToDecibel_eq_toDecibel_sq (by positivity)]

/-- Expressing logarithmic free-space path loss in terms of carrier wavelength:
$\mathrm{FSPL}(c, d, f_c) = 20 \log_{10}(4 \pi d / \lambda(c, f_c))$. -/
theorem fsplDB_eq_wavelength (c d fc : ℝ) :
    fsplDB c d fc = amplitudeToDecibel (4 * Real.pi * d / wavelength c fc) := by
  rw [fsplDB_def, wavelength_def, div_div_eq_mul_div]

/-- Strict positivity of Friis received power $P_{r,\mathrm{W}}(c, P_t, G_t, G_r, d, f_c)$
for $c, P_t, G_t, G_r, d, f_c > 0$. -/
theorem friisReceivedWatts_pos {c Pt Gt Gr d fc : ℝ}
    (hc : 0 < c) (hPt : 0 < Pt) (hGt : 0 < Gt) (hGr : 0 < Gr) (hd : 0 < d) (hfc : 0 < fc) :
    0 < friisReceivedWatts c Pt Gt Gr d fc := by
  rw [friisReceivedWatts_def]
  positivity

/-- Friis logarithmic link-budget identity:
$P_{\mathrm{dBm}}(P_{r,\mathrm{W}}(c, P_t, G_t, G_r, d, f_c)) =
P_{r,\mathrm{dBm}}(c, P_{\mathrm{dBm}}(P_t), L_{\mathrm{dB}}(G_t), L_{\mathrm{dB}}(G_r), d, f_c)$
for $c, P_t, G_t, G_r, d, f_c > 0$. -/
theorem wattsToDBm_friisReceivedWatts {c Pt Gt Gr d fc : ℝ}
    (hc : 0 < c) (hPt : 0 < Pt) (hGt : 0 < Gt) (hGr : 0 < Gr) (hd : 0 < d) (hfc : 0 < fc) :
    wattsToDBm (friisReceivedWatts c Pt Gt Gr d fc) =
      friisReceivedDBm c (wattsToDBm Pt) (toDecibel Gt) (toDecibel Gr) d fc := by
  have hX : 0 < 4 * Real.pi * d * fc / c := by positivity
  have hrew : friisReceivedWatts c Pt Gt Gr d fc =
      (Pt * (Gt * Gr)) / ((4 * Real.pi * d * fc / c) ^ 2) := by
    rw [friisReceivedWatts_def]
    field_simp
  rw [friisReceivedDBm_def, hrew,
    wattsToDBm_div (mul_pos hPt (mul_pos hGt hGr)) (sq_pos_of_pos hX),
    wattsToDBm_mul hPt (mul_pos hGt hGr), toDecibel_mul hGt hGr,
    ← amplitudeToDecibel_eq_toDecibel_sq hX, ← fsplDB_def]
  ring

/-- Reference-distance decomposition of free-space path loss:
$\mathrm{FSPL}(c, d, f_c) = \mathrm{FSPL}(c, d_0, f_c) + 20 \log_{10}(d / d_0)$
for $c, d, d_0, f_c > 0$. -/
theorem fsplDB_ref_dist {c d d0 fc : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hd0 : 0 < d0) (hfc : 0 < fc) :
    fsplDB c d fc = fsplDB c d0 fc + amplitudeToDecibel (d / d0) := by
  have hrew : 4 * Real.pi * d * fc / c = (4 * Real.pi * d0 * fc / c) * (d / d0) := by
    field_simp
  rw [fsplDB_def, fsplDB_def, hrew, amplitudeToDecibel_mul (by positivity) (div_pos hd hd0)]

/-- First-meter reference decomposition of free-space path loss:
$\mathrm{FSPL}(c, d, f_c) = \mathrm{FSPL}(c, 1, f_c) + 20 \log_{10}(d)$
for $c, d, f_c > 0$. -/
theorem fsplDB_first_meter {c d fc : ℝ} (hc : 0 < c) (hd : 0 < d) (hfc : 0 < fc) :
    fsplDB c d fc = fsplDB c 1 fc + amplitudeToDecibel d := by
  simpa using fsplDB_ref_dist hc hd zero_lt_one hfc

/-- Frequency independence of excess free-space path loss over $1\,\mathrm{m}$:
$\mathrm{FSPL}(c, d, f_1) - \mathrm{FSPL}(c, 1, f_1) =
\mathrm{FSPL}(c, d, f_2) - \mathrm{FSPL}(c, 1, f_2)$ for $c, d, f_1, f_2 > 0$. -/
theorem fsplDB_excess_over_one_meter_indep_freq {c d f1 f2 : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hf1 : 0 < f1) (hf2 : 0 < f2) :
    fsplDB c d f1 - fsplDB c 1 f1 = fsplDB c d f2 - fsplDB c 1 f2 := by
  rw [fsplDB_first_meter hc hd hf1, fsplDB_first_meter hc hd hf2]
  ring

/-- Frequency-shift law for free-space path loss at fixed distance:
$\mathrm{FSPL}(c, d, f_2) - \mathrm{FSPL}(c, d, f_1) = 20 \log_{10}(f_2 / f_1)$
for $c, d, f_1, f_2 > 0$. -/
theorem fsplDB_freq_shift {c d f1 f2 : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hf1 : 0 < f1) (hf2 : 0 < f2) :
    fsplDB c d f2 - fsplDB c d f1 = amplitudeToDecibel (f2 / f1) := by
  have hrew : 4 * Real.pi * d * f2 / c = (4 * Real.pi * d * f1 / c) * (f2 / f1) := by
    field_simp
  rw [fsplDB_def, fsplDB_def, hrew, amplitudeToDecibel_mul (by positivity) (div_pos hf2 hf1)]
  ring

/-- Effective-aperture frequency compensation law: for fixed physical apertures $A_t, A_r$,
Friis received power scales quadratically with carrier frequency:
$P_{r,\mathrm{W}}(c, P_t, G_{\mathrm{ap}}(A_t, c, f_c), G_{\mathrm{ap}}(A_r, c, f_c), d, f_c) =
P_t A_t A_r f_c^2 / (c^2 d^2)$ whenever $c, f_c, d \ne 0$. -/
theorem friisReceivedWatts_aperture {c Pt At Ar d fc : ℝ}
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hd : d ≠ 0) :
    friisReceivedWatts c Pt (apertureGain At c fc) (apertureGain Ar c fc) d fc =
      Pt * At * Ar * fc ^ 2 / (c ^ 2 * d ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [friisReceivedWatts_def, apertureGain_def, apertureGain_def]
  field_simp

/-- Strict monotonicity of free-space path loss $\mathrm{FSPL}(c, \cdot, f_c)$ with respect
to distance on $(0, \infty)$ for $c, f_c > 0$. -/
theorem fsplDB_strictMonoOn_dist {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    StrictMonoOn (fun d ↦ fsplDB c d fc) (Set.Ioi 0) := by
  intro d₁ (hd₁ : 0 < d₁) d₂ (hd₂ : 0 < d₂) h₁₂
  dsimp only
  rw [fsplDB_def, fsplDB_def, amplitudeToDecibel_lt_iff (by positivity) (by positivity)]
  gcongr

/-! ### Specific Attenuation and Terrestrial Total Path Loss -/

/-- Additivity of distance-scaled specific attenuation in the specific attenuation rate:
$A_{\mathrm{spec}}(\gamma_1, d) + A_{\mathrm{spec}}(\gamma_2, d) =
A_{\mathrm{spec}}(\gamma_1 + \gamma_2, d)$. -/
theorem specificLossDB_add_left (γ₁ γ₂ d : ℝ) :
    specificLossDB γ₁ d + specificLossDB γ₂ d = specificLossDB (γ₁ + γ₂) d := by
  rw [specificLossDB_def, specificLossDB_def, specificLossDB_def]
  ring

/-- Nonnegativity of `specificLossDB γ d` when $\gamma \ge 0$ and $d \ge 0$. -/
theorem specificLossDB_nonneg {γ d : ℝ} (hγ : 0 ≤ γ) (hd : 0 ≤ d) :
    0 ≤ specificLossDB γ d := by
  rw [specificLossDB_def]
  positivity

/-- Strict positivity of `specificLossDB γ d` when $\gamma > 0$ and $d > 0$. -/
theorem specificLossDB_pos {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    0 < specificLossDB γ d := by
  rw [specificLossDB_def]
  positivity

/-- Nonnegativity of rain specific attenuation
$\gamma_{\mathrm{rain}}(k, \alpha, R) = k R^\alpha$ when $k \ge 0$ and $R \ge 0$. -/
theorem ituRainSpecificAtten_nonneg {k α R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) :
    0 ≤ ituRainSpecificAtten k α R := by
  rw [ituRainSpecificAtten_def]
  positivity

/-- Strict positivity of rain specific attenuation
$\gamma_{\mathrm{rain}}(k, \alpha, R) = k R^\alpha$ when $k > 0$ and $R > 0$. -/
theorem ituRainSpecificAtten_pos {k α R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    0 < ituRainSpecificAtten k α R := by
  rw [ituRainSpecificAtten_def]
  positivity

/-- First-meter reference decomposition of total terrestrial path loss:
$\mathrm{PL}_{\mathrm{terr}}(c, d, f_c, \gamma_a, \gamma_r) =
\mathrm{FSPL}(c, 1, f_c) + 20 \log_{10}(d) +
A_{\mathrm{spec}}(\gamma_a, d) + A_{\mathrm{spec}}(\gamma_r, d)$
for $c, d, f_c > 0$. -/
theorem terrestrialTotalPathLossDB_eq_first_meter {c d fc : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hfc : 0 < fc) (γAtmo γRain : ℝ) :
    terrestrialTotalPathLossDB c d fc γAtmo γRain =
      fsplDB c 1 fc + amplitudeToDecibel d +
        specificLossDB γAtmo d + specificLossDB γRain d := by
  rw [terrestrialTotalPathLossDB_def, fsplDB_first_meter hc hd hfc]

/-- Strict monotonicity of total terrestrial path loss with respect to distance $d \in (0, \infty)$
for $c, f_c > 0$ and nonnegative specific attenuations $\gamma_a, \gamma_r \ge 0$. -/
theorem terrestrialTotalPathLossDB_strictMonoOn {c fc γAtmo γRain : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hAtmo : 0 ≤ γAtmo) (hRain : 0 ≤ γRain) :
    StrictMonoOn (fun d ↦ terrestrialTotalPathLossDB c d fc γAtmo γRain) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ h₁₂
  dsimp only
  rw [terrestrialTotalPathLossDB_def, terrestrialTotalPathLossDB_def,
    specificLossDB_def, specificLossDB_def, specificLossDB_def, specificLossDB_def]
  have hfspl : fsplDB c d₁ fc < fsplDB c d₂ fc :=
    fsplDB_strictMonoOn_dist hc hfc hd₁ hd₂ h₁₂
  have ha : γAtmo * (d₁ / 1000) ≤ γAtmo * (d₂ / 1000) := by gcongr
  have hr : γRain * (d₁ / 1000) ≤ γRain * (d₂ / 1000) := by gcongr
  linarith

/-! ### Degree-to-Radian Conversion and Slant-Path Geometry -/

/-- Strict monotonicity of degree-to-radian conversion `degToRad`. -/
theorem degToRad_strictMono : StrictMono degToRad := by
  intro θ₁ θ₂ hθ
  rw [degToRad_def, degToRad_def]
  exact mul_lt_mul_of_pos_right hθ (by positivity)

/-- Positivity equivalence `0 < degToRad θ ↔ 0 < θ`. -/
theorem degToRad_pos_iff (θ : ℝ) : 0 < degToRad θ ↔ 0 < θ := by
  rw [degToRad_def]
  exact mul_pos_iff_of_pos_right (by positivity)

/-- Upper-quadrant equivalence `degToRad θ ≤ Real.pi / 2 ↔ θ ≤ 90`. -/
theorem degToRad_le_pi_div_two_iff (θ : ℝ) :
    degToRad θ ≤ Real.pi / 2 ↔ θ ≤ 90 := by
  rw [← degToRad_ninety, degToRad_strictMono.le_iff_le]

/-- Strict positivity of planar slant range $d_{\mathrm{slant}}(h, \alpha) = h / \sin\alpha$
for $h > 0$ and $\alpha \in (0, \pi)$. -/
theorem planarSlantRange_pos {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hαπ : α < Real.pi) :
    0 < planarSlantRange h α := by
  rw [planarSlantRange_def]
  exact div_pos hh (Real.sin_pos_of_pos_of_lt_pi hα0 hαπ)

/-- Strict positivity of slant-path atmospheric attenuation
$A_{\mathrm{slant}}(A_0, \alpha) = A_0 / \sin\alpha$ for $A_0 > 0$ and $\alpha \in (0, \pi)$. -/
theorem slantAtmoLossDB_pos {A0 α : ℝ} (hA0 : 0 < A0) (hα0 : 0 < α) (hαπ : α < Real.pi) :
    0 < slantAtmoLossDB A0 α := by
  rw [slantAtmoLossDB_def]
  exact div_pos hA0 (Real.sin_pos_of_pos_of_lt_pi hα0 hαπ)

/-- Strict antitonicity of planar slant range $d_{\mathrm{slant}}(h, \cdot)$ with respect to
elevation angle $\alpha \in (0, \pi/2]$ for $h > 0$. -/
theorem planarSlantRange_strictAntiOn {h : ℝ} (hh : 0 < h) :
    StrictAntiOn (planarSlantRange h) (Set.Ioc 0 (Real.pi / 2)) := by
  intro α₁ ⟨hα₁_pos, hα₁_le⟩ α₂ ⟨_, hα₂_le⟩ h₁₂
  rw [planarSlantRange_def, planarSlantRange_def]
  have hpi : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hsin1 : 0 < Real.sin α₁ :=
    Real.sin_pos_of_pos_of_lt_pi hα₁_pos (lt_of_le_of_lt hα₁_le hpi)
  have hsin12 : Real.sin α₁ < Real.sin α₂ :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hα₁_le⟩
      ⟨by linarith [Real.pi_pos], hα₂_le⟩ h₁₂
  exact div_lt_div_of_pos_left hh hsin1 hsin12

/-- Strict antitonicity of slant-path atmospheric gaseous attenuation
$A_{\mathrm{slant}}(A_0, \cdot)$ with respect to elevation angle $\alpha \in (0, \pi/2]$
for $A_0 > 0$. -/
theorem slantAtmoLossDB_strictAntiOn {A0 : ℝ} (hA0 : 0 < A0) :
    StrictAntiOn (slantAtmoLossDB A0) (Set.Ioc 0 (Real.pi / 2)) := by
  intro α₁ hα₁ α₂ hα₂ h₁₂
  rw [slantAtmoLossDB_def, slantAtmoLossDB_def, ← planarSlantRange_def, ← planarSlantRange_def]
  exact planarSlantRange_strictAntiOn hA0 hα₁ hα₂ h₁₂

/-- Strict antitonicity of slant-path free-space path loss
$\alpha \mapsto \mathrm{FSPL}(c, d_{\mathrm{slant}}(h, \alpha), f_c)$ with respect to elevation
angle $\alpha \in (0, \pi/2]$ for $c, h, f_c > 0$. -/
theorem fsplDB_planarSlantRange_strictAntiOn {c h fc : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hfc : 0 < fc) :
    StrictAntiOn (fun α ↦ fsplDB c (planarSlantRange h α) fc) (Set.Ioc 0 (Real.pi / 2)) :=
  (fsplDB_strictMonoOn_dist hc hfc).comp_strictAntiOn (planarSlantRange_strictAntiOn hh)
    (fun _ hα ↦ planarSlantRange_pos hh hα.1 (lt_of_le_of_lt hα.2 (half_lt_self Real.pi_pos)))

/-- Horizon divergence of planar slant range: for $h > 0$,
$d_{\mathrm{slant}}(h, \alpha) \to +\infty$ as $\alpha \to 0^+$. -/
theorem tendsto_planarSlantRange_atTop_nhdsGT_zero {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (planarSlantRange h) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hsin_nhds : Filter.Tendsto Real.sin (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Real.continuous_sin.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
  have hev : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), Real.sin α ∈ Set.Ioi 0 := by
    have hlt : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), α < Real.pi :=
      nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)
    filter_upwards [self_mem_nhdsWithin, hlt] with α hα0 hαπ
    exact Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hsin_gt :
      Filter.Tendsto Real.sin (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sin hsin_nhds hev
  have hinv :
      Filter.Tendsto (fun α ↦ (Real.sin α)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_gt
  have hfun : planarSlantRange h = fun α ↦ h * (Real.sin α)⁻¹ := by
    ext α
    rw [planarSlantRange_def, div_eq_mul_inv]
  rw [hfun]
  exact hinv.const_mul_atTop hh

/-- Quadratic law-of-cosines identity for spherical-earth slant range:
$(d_{\mathrm{sph}}(R_E, h, \alpha) + R_E \sin\alpha)^2 = (R_E + h)^2 - R_E^2 \cos^2\alpha$
for $R_E \ge 0$, $h \ge 0$, and $\alpha \in [0, \pi/2]$. -/
theorem sphericalSlantRange_quadratic_law {Re h α : ℝ}
    (hRe : 0 ≤ Re) (hh : 0 ≤ h) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / 2) :
    (sphericalSlantRange Re h α + Re * Real.sin α) ^ 2 =
      (Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2 := by
  rw [sphericalSlantRange_def, sub_add_cancel]
  have hnonneg : 0 ≤ (Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2 := by
    have hcos : Real.cos α ^ 2 ≤ 1 := Real.cos_sq_le_one α
    have hsin : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα0 (le_trans hαπ (half_le_self Real.pi_pos.le))
    nlinarith [sq_nonneg Re, hsin]
  exact Real.sq_sqrt hnonneg

/-- Nonnegativity of spherical-earth slant range $d_{\mathrm{sph}}(R_E, h, \alpha) \ge 0$
for $R_E \ge 0$, $h \ge 0$, and $\alpha \in [0, \pi/2]$. -/
theorem sphericalSlantRange_nonneg {Re h α : ℝ}
    (hRe : 0 ≤ Re) (hh : 0 ≤ h) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / 2) :
    0 ≤ sphericalSlantRange Re h α := by
  rw [sphericalSlantRange_def, sub_nonneg]
  have hsin : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (le_trans hαπ (half_le_self Real.pi_pos.le))
  have hsq : (Re * Real.sin α) ^ 2 ≤ (Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2 := by
    have hid :
        ((Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2) - (Re * Real.sin α) ^ 2 =
          2 * Re * h + h ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      nlinarith
    linarith [show 0 ≤ 2 * Re * h + h ^ 2 by positivity]
  rw [← Real.sqrt_sq (mul_nonneg hRe hsin)]
  exact Real.sqrt_le_sqrt hsq

/-- Strict positivity of spherical-earth slant range $d_{\mathrm{sph}}(R_E, h, \alpha) > 0$
for $R_E \ge 0$, $h > 0$, and $\alpha \in [0, \pi/2]$. -/
theorem sphericalSlantRange_pos {Re h α : ℝ}
    (hRe : 0 ≤ Re) (hh : 0 < h) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / 2) :
    0 < sphericalSlantRange Re h α := by
  rw [sphericalSlantRange_def, sub_pos]
  have hsin : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (le_trans hαπ (half_le_self Real.pi_pos.le))
  have hsq : (Re * Real.sin α) ^ 2 < (Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2 := by
    have hid :
        ((Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2) - (Re * Real.sin α) ^ 2 =
          2 * Re * h + h ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      nlinarith
    linarith [show 0 < 2 * Re * h + h ^ 2 by positivity]
  rw [← Real.sqrt_sq (mul_nonneg hRe hsin)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Strict spherical-earth vs. planar slant-range comparison:
$d_{\mathrm{sph}}(R_E, h, \alpha) < d_{\mathrm{slant}}(h, \alpha)$
for all $R_E > 0$, $h > 0$, and $\alpha \in (0, \pi/2)$. -/
theorem sphericalSlantRange_lt_planarSlantRange {Re h α : ℝ}
    (hRe : 0 < Re) (hh : 0 < h) (hα0 : 0 < α) (hαπ : α < Real.pi / 2) :
    sphericalSlantRange Re h α < planarSlantRange h α := by
  rw [sphericalSlantRange_def, planarSlantRange_def]
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (lt_trans hαπ (half_lt_self Real.pi_pos))
  have hsin_lt : Real.sin α < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hαπ.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hαπ
  have hrad_lt :
      (Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2 < (h / Real.sin α + Re * Real.sin α) ^ 2 := by
    have hcos : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := Real.cos_sq' α
    have hdiff :
        (h / Real.sin α + Re * Real.sin α) ^ 2 -
          ((Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2) =
          h ^ 2 * (1 - Real.sin α ^ 2) / Real.sin α ^ 2 := by
      rw [hcos]
      field_simp
      ring
    have hpos_diff : 0 < h ^ 2 * (1 - Real.sin α ^ 2) / Real.sin α ^ 2 := by
      have h1 : 0 < 1 - Real.sin α ^ 2 := by nlinarith
      positivity
    linarith
  have hsqrt_lt :
      Real.sqrt ((Re + h) ^ 2 - Re ^ 2 * Real.cos α ^ 2) <
        h / Real.sin α + Re * Real.sin α :=
    (Real.sqrt_lt' (by positivity)).mpr hrad_lt
  linarith

/-! ### Exact and Certified Trigonometric Values at Reference Elevation Angles -/

/-- Exact sine value at $15^\circ$:
$\sin(\mathrm{rad}(15)) = (\sqrt{6} - \sqrt{2}) / 4$. -/
theorem sin_degToRad_15_eq :
    Real.sin (degToRad 15) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
  have harg : degToRad 15 = Real.pi / 3 - Real.pi / 4 := by
    rw [degToRad_def]
    ring
  rw [harg, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_four,
    Real.cos_pi_div_three, Real.sin_pi_div_four]
  have hmul : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  ring_nf
  rw [hmul]
  ring

/-- Exact cosecant value at $15^\circ$:
$(\sin(\mathrm{rad}(15)))^{-1} = \sqrt{6} + \sqrt{2}$. -/
theorem inv_sin_degToRad_15_eq :
    (Real.sin (degToRad 15))⁻¹ = Real.sqrt 6 + Real.sqrt 2 := by
  rw [sin_degToRad_15_eq]
  refine inv_eq_of_mul_eq_one_right ?_
  have hprod :
      ((Real.sqrt 6 - Real.sqrt 2) / 4) * (Real.sqrt 6 + Real.sqrt 2) =
        (Real.sqrt 6 ^ 2 - Real.sqrt 2 ^ 2) / 4 := by
    ring
  rw [hprod, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Certified numerical lower bound on the slant-range multiplier at $15^\circ$:
$3.86 < (\sin(\mathrm{rad}(15)))^{-1}$. -/
theorem three_point_eight_six_lt_inv_sin_degToRad_15 :
    (3.86 : ℝ) < (Real.sin (degToRad 15))⁻¹ := by
  rw [inv_sin_degToRad_15_eq]
  have h6 : (2.449 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Two-sided Taylor polynomial bounds on $\sin(\mathrm{rad}(10))$:
$\mathrm{rad}(10) - \mathrm{rad}(10)^3 / 6 < \sin(\mathrm{rad}(10)) < \mathrm{rad}(10)$. -/
theorem sin_degToRad_10_bounds :
    degToRad 10 - degToRad 10 ^ 3 / 6 < Real.sin (degToRad 10) ∧
      Real.sin (degToRad 10) < degToRad 10 := by
  have hpos : 0 < degToRad 10 := (degToRad_pos_iff 10).mpr (by norm_num)
  exact ⟨Real.sin_gt_sub_cube hpos, Real.sin_lt hpos⟩

end PaperLib.RadioPropagation
