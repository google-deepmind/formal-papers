module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Decibel and dBm Power Algebra and Non-Coherent Aggregation

This module develops the logarithmic algebra, order-isomorphism theory, non-coherent multi-emitter
power aggregation, radiometric interference threshold identities, and rational power-comparison
certification lemmas for base-$10$ decibel ($\mathrm{dB}$) and milliwatt-referenced decibel
($\mathrm{dBm}$) power scales, formalized under standard Lean axioms:

1. **Power and amplitude decibel transforms**: `PaperLib.RadioPropagation.toDecibel`
   ($L_{\mathrm{dB}}(x) = 10 \log_{10}(x)$), `PaperLib.RadioPropagation.fromDecibel`
   ($L_{\mathrm{dB}}^{-1}(L) = 10^{L / 10}$), and
   `PaperLib.RadioPropagation.amplitudeToDecibel` ($A_{\mathrm{dB}}(x) = 20 \log_{10}(x)$),
   together with multiplicative-to-additive identities and inverse laws on
   $(0, \infty) \leftrightarrow \mathbb{R}$.
2. **Milliwatt-referenced $\mathrm{dBm}$ transforms**: `PaperLib.RadioPropagation.wattsToDBm`
   ($P_{\mathrm{dBm}}(P) = 10 \log_{10}(1000 P)$) and `PaperLib.RadioPropagation.dBmToWatts`
   ($P_{\mathrm{W}}(L) = 10^{(L - 30) / 10}$), order isomorphisms on
   $(0, \infty) \leftrightarrow \mathbb{R}$, and link-budget addition/subtraction laws.
3. **Non-coherent multi-emitter aggregation**:
   `PaperLib.RadioPropagation.noncoherentSumPower`
   ($P_{\mathrm{tot}}(s, P) = \sum_{i \in s} P_i$), scaling for $n$ identical emitters, and
   exact emitter-count threshold equivalences.
4. **Thermal noise and radiometric sensitivity**:
   `PaperLib.RadioPropagation.thermalNoiseWatts` ($N_{\mathrm{th}}(k_B, \Delta T, B) =
   k_B \Delta T B$), `PaperLib.RadioPropagation.permissibleInterferenceDBm`, and
   sensitivity-fraction equivalence.
5. **Rational power-comparison certification**: reduction of strict and non-strict base-$10$
   logarithmic inequalities (`PaperLib.RadioPropagation.toDecibel_lt_div_of_pow_lt`,
   `PaperLib.RadioPropagation.div_lt_toDecibel_of_lt_pow`,
   `PaperLib.RadioPropagation.wattsToDBm_lt_of_pow_lt`,
   `PaperLib.RadioPropagation.lt_wattsToDBm_of_lt_pow`, and companions) to elementary
   integer/natural power inequalities decidable by `norm_num`.

## Main definitions

- `PaperLib.RadioPropagation.toDecibel`, `PaperLib.RadioPropagation.fromDecibel`,
  `PaperLib.RadioPropagation.amplitudeToDecibel`.
- `PaperLib.RadioPropagation.wattsToDBm`, `PaperLib.RadioPropagation.dBmToWatts`.
- `PaperLib.RadioPropagation.noncoherentSumPower`,
  `PaperLib.RadioPropagation.thermalNoiseWatts`,
  `PaperLib.RadioPropagation.permissibleInterferenceDBm`.

## Main results

- `PaperLib.RadioPropagation.toDecibel_def`, `PaperLib.RadioPropagation.toDecibel_zero`,
  `PaperLib.RadioPropagation.toDecibel_one`, `PaperLib.RadioPropagation.toDecibel_ten`.
- `PaperLib.RadioPropagation.fromDecibel_def`, `PaperLib.RadioPropagation.fromDecibel_zero`,
  `PaperLib.RadioPropagation.fromDecibel_ten`, `PaperLib.RadioPropagation.fromDecibel_pos`.
- `PaperLib.RadioPropagation.amplitudeToDecibel_def`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_zero`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_one`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_ten`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_eq_toDecibel_sq`.
- `PaperLib.RadioPropagation.wattsToDBm_def`, `PaperLib.RadioPropagation.wattsToDBm_zero`,
  `PaperLib.RadioPropagation.wattsToDBm_millivatts_one`,
  `PaperLib.RadioPropagation.wattsToDBm_one`,
  `PaperLib.RadioPropagation.wattsToDBm_eq_toDecibel_add`.
- `PaperLib.RadioPropagation.dBmToWatts_def`, `PaperLib.RadioPropagation.dBmToWatts_zero`,
  `PaperLib.RadioPropagation.dBmToWatts_thirty`, `PaperLib.RadioPropagation.dBmToWatts_pos`.
- `PaperLib.RadioPropagation.toDecibel_mul`, `PaperLib.RadioPropagation.toDecibel_div`,
  `PaperLib.RadioPropagation.toDecibel_inv`, `PaperLib.RadioPropagation.toDecibel_pow`,
  `PaperLib.RadioPropagation.toDecibel_zpow`, `PaperLib.RadioPropagation.toDecibel_rpow`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_mul`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_div`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_inv`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_pow`.
- `PaperLib.RadioPropagation.fromDecibel_toDecibel`,
  `PaperLib.RadioPropagation.toDecibel_fromDecibel`,
  `PaperLib.RadioPropagation.fromDecibel_add`, `PaperLib.RadioPropagation.fromDecibel_sub`,
  `PaperLib.RadioPropagation.fromDecibel_neg`,
  `PaperLib.RadioPropagation.dBmToWatts_wattsToDBm`,
  `PaperLib.RadioPropagation.wattsToDBm_dBmToWatts`,
  `PaperLib.RadioPropagation.dBmToWatts_eq_fromDecibel_sub`,
  `PaperLib.RadioPropagation.dBmToWatts_eq_fromDecibel_div`,
  `PaperLib.RadioPropagation.wattsToDBm_mul`, `PaperLib.RadioPropagation.wattsToDBm_div`.
- `PaperLib.RadioPropagation.toDecibel_strictMonoOn`,
  `PaperLib.RadioPropagation.fromDecibel_strictMono`,
  `PaperLib.RadioPropagation.toDecibel_le_iff`,
  `PaperLib.RadioPropagation.toDecibel_lt_iff`,
  `PaperLib.RadioPropagation.toDecibel_le_iff_le_fromDecibel`,
  `PaperLib.RadioPropagation.le_toDecibel_iff_fromDecibel_le`,
  `PaperLib.RadioPropagation.toDecibel_lt_iff_lt_fromDecibel`,
  `PaperLib.RadioPropagation.lt_toDecibel_iff_fromDecibel_lt`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_strictMonoOn`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_le_iff`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_lt_iff`,
  `PaperLib.RadioPropagation.wattsToDBm_strictMonoOn`,
  `PaperLib.RadioPropagation.dBmToWatts_strictMono`,
  `PaperLib.RadioPropagation.wattsToDBm_le_iff`,
  `PaperLib.RadioPropagation.wattsToDBm_lt_iff`,
  `PaperLib.RadioPropagation.wattsToDBm_le_iff_le_dBmToWatts`,
  `PaperLib.RadioPropagation.le_wattsToDBm_iff_dBmToWatts_le`,
  `PaperLib.RadioPropagation.wattsToDBm_lt_iff_lt_dBmToWatts`,
  `PaperLib.RadioPropagation.lt_wattsToDBm_iff_dBmToWatts_lt`.
- `PaperLib.RadioPropagation.noncoherentSumPower_def`,
  `PaperLib.RadioPropagation.noncoherentSumPower_empty`,
  `PaperLib.RadioPropagation.noncoherentSumPower_singleton`,
  `PaperLib.RadioPropagation.noncoherentSumPower_zero`,
  `PaperLib.RadioPropagation.noncoherentSumPower_nonneg`,
  `PaperLib.RadioPropagation.noncoherentSumPower_pos`,
  `PaperLib.RadioPropagation.noncoherentSumPower_mono`,
  `PaperLib.RadioPropagation.noncoherentSumPower_add`,
  `PaperLib.RadioPropagation.noncoherentSumPower_const`,
  `PaperLib.RadioPropagation.noncoherentSumPower_mul_const`,
  `PaperLib.RadioPropagation.noncoherentSumPower_const_mul`,
  `PaperLib.RadioPropagation.wattsToDBm_mul_nat`,
  `PaperLib.RadioPropagation.wattsToDBm_noncoherentSum_const`,
  `PaperLib.RadioPropagation.aggregate_wattsToDBm_le_iff`,
  `PaperLib.RadioPropagation.aggregate_wattsToDBm_lt_iff`.
- `PaperLib.RadioPropagation.thermalNoiseWatts_def`,
  `PaperLib.RadioPropagation.thermalNoiseWatts_zero_left`,
  `PaperLib.RadioPropagation.thermalNoiseWatts_zero_mid`,
  `PaperLib.RadioPropagation.thermalNoiseWatts_zero_right`,
  `PaperLib.RadioPropagation.thermalNoiseWatts_pos`,
  `PaperLib.RadioPropagation.permissibleInterferenceDBm_def`,
  `PaperLib.RadioPropagation.permissibleInterferenceDBm_zero_snr`,
  `PaperLib.RadioPropagation.permissibleInterferenceDBm_eq_fraction`.
- `PaperLib.RadioPropagation.toDecibel_lt_div_of_pow_lt`,
  `PaperLib.RadioPropagation.div_lt_toDecibel_of_lt_pow`,
  `PaperLib.RadioPropagation.toDecibel_le_div_of_pow_le`,
  `PaperLib.RadioPropagation.div_le_toDecibel_of_le_pow`,
  `PaperLib.RadioPropagation.wattsToDBm_lt_of_pow_lt`,
  `PaperLib.RadioPropagation.lt_wattsToDBm_of_lt_pow`,
  `PaperLib.RadioPropagation.wattsToDBm_le_of_pow_le`,
  `PaperLib.RadioPropagation.le_wattsToDBm_of_le_pow`,
  `PaperLib.RadioPropagation.wattsToDBm_lt_div_of_pow_lt`,
  `PaperLib.RadioPropagation.div_lt_wattsToDBm_of_lt_pow`,
  `PaperLib.RadioPropagation.amplitudeToDecibel_lt_div_of_pow_lt`,
  `PaperLib.RadioPropagation.div_lt_amplitudeToDecibel_of_lt_pow`.

## References

- M. Haenggi and R. K. Ganti, *Interference in Large Wireless Networks*, Now Publishers, 2009,
  `doi:10.1561/9781601982995`.
- M. Haenggi, *Stochastic Geometry for Wireless Networks*, Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139043816`.
* Yunchou Xing, Theodore S. Rappaport, *Terahertz Wireless Communications: Co-sharing for
  Terrestrial and Satellite Systems above 100 GHz*, arXiv:2103.00604 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.RadioPropagation

/-! ### Core Definitions and Normal Forms -/

/-- Power decibel transform $L_{\mathrm{dB}}(x) = 10 \log_{10}(x)$ converting a positive linear
power ratio $x$ to decibels ($\mathrm{dB}$). -/
noncomputable def toDecibel (x : ℝ) : ℝ := 10 * Real.logb 10 x

/-- Definitional unfolding of `PaperLib.RadioPropagation.toDecibel`. -/
theorem toDecibel_def (x : ℝ) : toDecibel x = 10 * Real.logb 10 x := by rfl

@[simp, grind =]
theorem toDecibel_zero : toDecibel 0 = 0 := by
  simp [toDecibel]

@[simp, grind =]
theorem toDecibel_one : toDecibel 1 = 0 := by
  simp [toDecibel]

@[simp, grind =]
theorem toDecibel_ten : toDecibel 10 = 10 := by
  simp [toDecibel]

/-- Inverse power decibel transform $L_{\mathrm{dB}}^{-1}(L) = 10^{L / 10}$ recovering a positive
linear power ratio from a decibel value $L$. -/
noncomputable def fromDecibel (L : ℝ) : ℝ := (10 : ℝ) ^ (L / 10)

/-- Definitional unfolding of `PaperLib.RadioPropagation.fromDecibel`. -/
theorem fromDecibel_def (L : ℝ) : fromDecibel L = (10 : ℝ) ^ (L / 10) := by rfl

@[simp, grind =]
theorem fromDecibel_zero : fromDecibel 0 = 1 := by
  simp [fromDecibel]

@[simp, grind =]
theorem fromDecibel_ten : fromDecibel 10 = 10 := by
  simp [fromDecibel]

/-- Amplitude (field-quantity) decibel transform $A_{\mathrm{dB}}(x) = 20 \log_{10}(x)$ for
root-power ratios such as voltage, electric field, or free-space path-loss ratios. -/
noncomputable def amplitudeToDecibel (x : ℝ) : ℝ := 20 * Real.logb 10 x

/-- Definitional unfolding of `PaperLib.RadioPropagation.amplitudeToDecibel`. -/
theorem amplitudeToDecibel_def (x : ℝ) : amplitudeToDecibel x = 20 * Real.logb 10 x := by rfl

@[simp, grind =]
theorem amplitudeToDecibel_zero : amplitudeToDecibel 0 = 0 := by
  simp [amplitudeToDecibel]

@[simp, grind =]
theorem amplitudeToDecibel_one : amplitudeToDecibel 1 = 0 := by
  simp [amplitudeToDecibel]

@[simp, grind =]
theorem amplitudeToDecibel_ten : amplitudeToDecibel 10 = 20 := by
  simp [amplitudeToDecibel]

/-- Milliwatt-referenced decibel ($\mathrm{dBm}$) power transform
$P_{\mathrm{dBm}}(P) = 10 \log_{10}(1000 P)$ for linear power $P$ in watts. -/
noncomputable def wattsToDBm (P : ℝ) : ℝ := 10 * Real.logb 10 (P * 1000)

/-- Definitional unfolding of `PaperLib.RadioPropagation.wattsToDBm`. -/
theorem wattsToDBm_def (P : ℝ) : wattsToDBm P = 10 * Real.logb 10 (P * 1000) := by rfl

@[simp, grind =]
theorem wattsToDBm_zero : wattsToDBm 0 = 0 := by
  simp [wattsToDBm]

@[simp, grind =]
theorem wattsToDBm_millivatts_one : wattsToDBm (1000 : ℝ)⁻¹ = 0 := by
  simp [wattsToDBm]

@[simp, grind =]
theorem wattsToDBm_one : wattsToDBm 1 = 30 := by
  rw [wattsToDBm_def, one_mul]
  have h : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Inverse $\mathrm{dBm}$-to-watts transform $P_{\mathrm{W}}(P) = 10^{(P - 30) / 10}$
converting power $P$ in $\mathrm{dBm}$ to linear power in watts. -/
noncomputable def dBmToWatts (P : ℝ) : ℝ := (10 : ℝ) ^ ((P - 30) / 10)

/-- Definitional unfolding of `PaperLib.RadioPropagation.dBmToWatts`. -/
theorem dBmToWatts_def (P : ℝ) : dBmToWatts P = (10 : ℝ) ^ ((P - 30) / 10) := by rfl

@[simp, grind =]
theorem dBmToWatts_zero : dBmToWatts 0 = (1000 : ℝ)⁻¹ := by
  rw [dBmToWatts_def]
  have h : ((0 : ℝ) - 30) / 10 = (-3 : ℤ) := by norm_num
  rw [h, Real.rpow_intCast]
  norm_num

@[simp, grind =]
theorem dBmToWatts_thirty : dBmToWatts 30 = 1 := by
  simp [dBmToWatts]

/-- Non-coherent aggregate linear power $P_{\mathrm{tot}}(s, P) = \sum_{i \in s} P_i$ across a
finite index set $s$ of emitters. -/
def noncoherentSumPower {ι : Type*} (s : Finset ι) (P : ι → ℝ) : ℝ := ∑ i ∈ s, P i

/-- Definitional unfolding of `PaperLib.RadioPropagation.noncoherentSumPower`. -/
theorem noncoherentSumPower_def {ι : Type*} (s : Finset ι) (P : ι → ℝ) :
    noncoherentSumPower s P = ∑ i ∈ s, P i := by rfl

@[simp, grind =]
theorem noncoherentSumPower_empty {ι : Type*} (P : ι → ℝ) :
    noncoherentSumPower ∅ P = 0 := by
  simp [noncoherentSumPower]

@[simp, grind =]
theorem noncoherentSumPower_singleton {ι : Type*} (i : ι) (P : ι → ℝ) :
    noncoherentSumPower {i} P = P i := by
  simp [noncoherentSumPower]

@[simp, grind =]
theorem noncoherentSumPower_zero {ι : Type*} (s : Finset ι) :
    noncoherentSumPower s (fun _ => 0) = 0 := by
  simp [noncoherentSumPower]

/-- Thermal noise power $N_{\mathrm{th}}(k_B, \Delta T, B) = k_B \Delta T B$ in watts for
Boltzmann constant $k_B$, noise-equivalent temperature sensitivity $\Delta T$, and bandwidth
$B$. -/
def thermalNoiseWatts (kB ΔT B : ℝ) : ℝ := kB * ΔT * B

/-- Definitional unfolding of `PaperLib.RadioPropagation.thermalNoiseWatts`. -/
theorem thermalNoiseWatts_def (kB ΔT B : ℝ) :
    thermalNoiseWatts kB ΔT B = kB * ΔT * B := by rfl

@[simp, grind =]
theorem thermalNoiseWatts_zero_left (ΔT B : ℝ) : thermalNoiseWatts 0 ΔT B = 0 := by
  simp [thermalNoiseWatts]

@[simp, grind =]
theorem thermalNoiseWatts_zero_mid (kB B : ℝ) : thermalNoiseWatts kB 0 B = 0 := by
  simp [thermalNoiseWatts]

@[simp, grind =]
theorem thermalNoiseWatts_zero_right (kB ΔT : ℝ) : thermalNoiseWatts kB ΔT 0 = 0 := by
  simp [thermalNoiseWatts]

/-- Radiometer permissible interference threshold in $\mathrm{dBm}$,
$I_{\max}(k_B, \Delta T, B, \mathrm{SNR}_{\mathrm{dB}}) =
P_{\mathrm{dBm}}(k_B \Delta T B) - \mathrm{SNR}_{\mathrm{dB}}$. -/
noncomputable def permissibleInterferenceDBm (kB ΔT B snrDB : ℝ) : ℝ :=
  wattsToDBm (thermalNoiseWatts kB ΔT B) - snrDB

/-- Definitional unfolding of `PaperLib.RadioPropagation.permissibleInterferenceDBm`. -/
theorem permissibleInterferenceDBm_def (kB ΔT B snrDB : ℝ) :
    permissibleInterferenceDBm kB ΔT B snrDB =
      wattsToDBm (thermalNoiseWatts kB ΔT B) - snrDB := by rfl

@[simp, grind =]
theorem permissibleInterferenceDBm_zero_snr (kB ΔT B : ℝ) :
    permissibleInterferenceDBm kB ΔT B 0 = wattsToDBm (thermalNoiseWatts kB ΔT B) := by
  simp [permissibleInterferenceDBm]

/-! ### Multiplicative-to-Additive Laws -/

/-- Decibel homomorphism for products of positive power ratios:
$L_{\mathrm{dB}}(x y) = L_{\mathrm{dB}}(x) + L_{\mathrm{dB}}(y)$. -/
theorem toDecibel_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    toDecibel (x * y) = toDecibel x + toDecibel y := by
  rw [toDecibel_def, toDecibel_def, toDecibel_def, Real.logb_mul hx.ne' hy.ne', mul_add]

/-- Decibel homomorphism for quotients of positive power ratios:
$L_{\mathrm{dB}}(x / y) = L_{\mathrm{dB}}(x) - L_{\mathrm{dB}}(y)$. -/
theorem toDecibel_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    toDecibel (x / y) = toDecibel x - toDecibel y := by
  rw [toDecibel_def, toDecibel_def, toDecibel_def, Real.logb_div hx.ne' hy.ne', mul_sub]

/-- Decibel negation law for reciprocals of positive power ratios:
$L_{\mathrm{dB}}(x^{-1}) = -L_{\mathrm{dB}}(x)$. -/
theorem toDecibel_inv {x : ℝ} (hx : 0 < x) :
    toDecibel x⁻¹ = -toDecibel x := by
  rw [← one_div, toDecibel_div zero_lt_one hx, toDecibel_one, zero_sub]

/-- Decibel scaling law for real powers of a positive ratio:
$L_{\mathrm{dB}}(x^p) = p\, L_{\mathrm{dB}}(x)$. -/
theorem toDecibel_rpow {x : ℝ} (hx : 0 < x) (p : ℝ) :
    toDecibel (x ^ p) = p * toDecibel x := by
  rw [toDecibel_def, toDecibel_def, Real.logb_rpow_eq_mul_logb_of_pos hx]
  ring

/-- Decibel scaling law for natural powers of a positive ratio:
$L_{\mathrm{dB}}(x^n) = n\, L_{\mathrm{dB}}(x)$. -/
theorem toDecibel_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    toDecibel (x ^ n) = n * toDecibel x := by
  rw [← Real.rpow_natCast, toDecibel_rpow hx]

/-- Decibel scaling law for integer powers of a positive ratio:
$L_{\mathrm{dB}}(x^k) = k\, L_{\mathrm{dB}}(x)$. -/
theorem toDecibel_zpow {x : ℝ} (hx : 0 < x) (k : ℤ) :
    toDecibel (x ^ k) = k * toDecibel x := by
  rw [← Real.rpow_intCast, toDecibel_rpow hx]

/-- Relation between amplitude decibels and squared power decibels:
$A_{\mathrm{dB}}(x) = L_{\mathrm{dB}}(x^2)$ for $x > 0$. -/
theorem amplitudeToDecibel_eq_toDecibel_sq {x : ℝ} (hx : 0 < x) :
    amplitudeToDecibel x = toDecibel (x ^ 2) := by
  rw [amplitudeToDecibel_def, toDecibel_pow hx 2, toDecibel_def]
  ring

/-- Amplitude decibel homomorphism for products of positive ratios:
$A_{\mathrm{dB}}(x y) = A_{\mathrm{dB}}(x) + A_{\mathrm{dB}}(y)$. -/
theorem amplitudeToDecibel_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    amplitudeToDecibel (x * y) = amplitudeToDecibel x + amplitudeToDecibel y := by
  rw [amplitudeToDecibel_eq_toDecibel_sq (mul_pos hx hy),
    amplitudeToDecibel_eq_toDecibel_sq hx, amplitudeToDecibel_eq_toDecibel_sq hy,
    mul_pow, toDecibel_mul (sq_pos_of_pos hx) (sq_pos_of_pos hy)]

/-- Amplitude decibel homomorphism for quotients of positive ratios:
$A_{\mathrm{dB}}(x / y) = A_{\mathrm{dB}}(x) - A_{\mathrm{dB}}(y)$. -/
theorem amplitudeToDecibel_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    amplitudeToDecibel (x / y) = amplitudeToDecibel x - amplitudeToDecibel y := by
  rw [amplitudeToDecibel_eq_toDecibel_sq (div_pos hx hy),
    amplitudeToDecibel_eq_toDecibel_sq hx, amplitudeToDecibel_eq_toDecibel_sq hy,
    div_pow, toDecibel_div (sq_pos_of_pos hx) (sq_pos_of_pos hy)]

/-- Amplitude decibel negation law for reciprocals:
$A_{\mathrm{dB}}(x^{-1}) = -A_{\mathrm{dB}}(x)$ for $x > 0$. -/
theorem amplitudeToDecibel_inv {x : ℝ} (hx : 0 < x) :
    amplitudeToDecibel x⁻¹ = -amplitudeToDecibel x := by
  rw [← one_div, amplitudeToDecibel_div zero_lt_one hx, amplitudeToDecibel_one, zero_sub]

/-- Amplitude decibel scaling law for natural powers:
$A_{\mathrm{dB}}(x^n) = n\, A_{\mathrm{dB}}(x)$ for $x > 0$. -/
theorem amplitudeToDecibel_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    amplitudeToDecibel (x ^ n) = n * amplitudeToDecibel x := by
  rw [amplitudeToDecibel_eq_toDecibel_sq (pow_pos hx n),
    amplitudeToDecibel_eq_toDecibel_sq hx, ← pow_mul, mul_comm n 2, pow_mul,
    toDecibel_pow (sq_pos_of_pos hx) n]

/-! ### Inverse, Exponential, and dBm Link-Budget Laws -/

/-- Strict positivity of `fromDecibel L` for all $L \in \mathbb{R}$. -/
theorem fromDecibel_pos (L : ℝ) : 0 < fromDecibel L :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Left-inverse identity $L_{\mathrm{dB}}^{-1}(L_{\mathrm{dB}}(x)) = x$ for $x > 0$. -/
@[simp, grind =]
theorem fromDecibel_toDecibel {x : ℝ} (hx : 0 < x) :
    fromDecibel (toDecibel x) = x := by
  rw [fromDecibel_def, toDecibel_def]
  have h : 10 * Real.logb 10 x / 10 = Real.logb 10 x := by ring
  rw [h, Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- Right-inverse identity $L_{\mathrm{dB}}(L_{\mathrm{dB}}^{-1}(L)) = L$ for all
$L \in \mathbb{R}$. -/
@[simp, grind =]
theorem toDecibel_fromDecibel (L : ℝ) :
    toDecibel (fromDecibel L) = L := by
  rw [toDecibel_def, fromDecibel_def, Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- Exponential addition law $L_{\mathrm{dB}}^{-1}(L_1 + L_2) =
L_{\mathrm{dB}}^{-1}(L_1) L_{\mathrm{dB}}^{-1}(L_2)$. -/
theorem fromDecibel_add (L₁ L₂ : ℝ) :
    fromDecibel (L₁ + L₂) = fromDecibel L₁ * fromDecibel L₂ := by
  rw [fromDecibel_def, fromDecibel_def, fromDecibel_def, add_div, Real.rpow_add (by norm_num)]

/-- Exponential subtraction law $L_{\mathrm{dB}}^{-1}(L_1 - L_2) =
L_{\mathrm{dB}}^{-1}(L_1) / L_{\mathrm{dB}}^{-1}(L_2)$. -/
theorem fromDecibel_sub (L₁ L₂ : ℝ) :
    fromDecibel (L₁ - L₂) = fromDecibel L₁ / fromDecibel L₂ := by
  rw [fromDecibel_def, fromDecibel_def, fromDecibel_def, sub_div, Real.rpow_sub (by norm_num)]

/-- Exponential negation law $L_{\mathrm{dB}}^{-1}(-L) = (L_{\mathrm{dB}}^{-1}(L))^{-1}$. -/
theorem fromDecibel_neg (L : ℝ) :
    fromDecibel (-L) = (fromDecibel L)⁻¹ := by
  rw [fromDecibel_def, fromDecibel_def, neg_div, Real.rpow_neg (by norm_num)]

/-- Offset relation $P_{\mathrm{dBm}}(P) = L_{\mathrm{dB}}(P) + 30$ for $P > 0$. -/
theorem wattsToDBm_eq_toDecibel_add {P : ℝ} (hP : 0 < P) :
    wattsToDBm P = toDecibel P + 30 := by
  rw [wattsToDBm_def, ← toDecibel_def, toDecibel_mul hP (by norm_num)]
  have h : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h, toDecibel_pow (by norm_num), toDecibel_ten]
  ring

/-- Strict positivity of `dBmToWatts L` for all $L \in \mathbb{R}$. -/
theorem dBmToWatts_pos (L : ℝ) : 0 < dBmToWatts L :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Expressing `dBmToWatts L` via `fromDecibel (L - 30)`. -/
theorem dBmToWatts_eq_fromDecibel_sub (L : ℝ) :
    dBmToWatts L = fromDecibel (L - 30) := by rfl

/-- Expressing `dBmToWatts L` as `fromDecibel L / 1000`. -/
theorem dBmToWatts_eq_fromDecibel_div (L : ℝ) :
    dBmToWatts L = fromDecibel L / 1000 := by
  rw [dBmToWatts_eq_fromDecibel_sub, fromDecibel_sub]
  have h : fromDecibel 30 = 1000 := by
    rw [fromDecibel_def]
    have h3 : (30 : ℝ) / 10 = (3 : ℕ) := by norm_num
    rw [h3, Real.rpow_natCast]
    norm_num
  rw [h]

/-- Left-inverse identity $P_{\mathrm{W}}(P_{\mathrm{dBm}}(P)) = P$ for $P > 0$. -/
@[simp, grind =]
theorem dBmToWatts_wattsToDBm {P : ℝ} (hP : 0 < P) :
    dBmToWatts (wattsToDBm P) = P := by
  rw [dBmToWatts_eq_fromDecibel_sub, wattsToDBm_eq_toDecibel_add hP]
  have h : toDecibel P + 30 - 30 = toDecibel P := by ring
  rw [h, fromDecibel_toDecibel hP]

/-- Right-inverse identity $P_{\mathrm{dBm}}(P_{\mathrm{W}}(L)) = L$ for all $L \in \mathbb{R}$. -/
@[simp, grind =]
theorem wattsToDBm_dBmToWatts (L : ℝ) :
    wattsToDBm (dBmToWatts L) = L := by
  rw [wattsToDBm_eq_toDecibel_add (dBmToWatts_pos L), dBmToWatts_eq_fromDecibel_sub,
    toDecibel_fromDecibel]
  ring

/-- Multiplicative gain in $\mathrm{dBm}$:
$P_{\mathrm{dBm}}(P g) = P_{\mathrm{dBm}}(P) + L_{\mathrm{dB}}(g)$ for $P, g > 0$. -/
theorem wattsToDBm_mul {P g : ℝ} (hP : 0 < P) (hg : 0 < g) :
    wattsToDBm (P * g) = wattsToDBm P + toDecibel g := by
  rw [wattsToDBm_eq_toDecibel_add (mul_pos hP hg), toDecibel_mul hP hg,
    wattsToDBm_eq_toDecibel_add hP]
  ring

/-- Multiplicative attenuation in $\mathrm{dBm}$:
$P_{\mathrm{dBm}}(P / g) = P_{\mathrm{dBm}}(P) - L_{\mathrm{dB}}(g)$ for $P, g > 0$. -/
theorem wattsToDBm_div {P g : ℝ} (hP : 0 < P) (hg : 0 < g) :
    wattsToDBm (P / g) = wattsToDBm P - toDecibel g := by
  rw [wattsToDBm_eq_toDecibel_add (div_pos hP hg), toDecibel_div hP hg,
    wattsToDBm_eq_toDecibel_add hP]
  ring

/-! ### Strict Monotonicity and Order Isomorphisms -/

/-- Non-strict order equivalence for power decibels on $(0, \infty)$:
$L_{\mathrm{dB}}(x) \le L_{\mathrm{dB}}(y) \iff x \le y$. -/
theorem toDecibel_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    toDecibel x ≤ toDecibel y ↔ x ≤ y := by
  rw [toDecibel_def, toDecibel_def, mul_le_mul_iff_right₀ (by norm_num),
    Real.logb_le_logb (by norm_num) hx hy]

/-- Strict order equivalence for power decibels on $(0, \infty)$:
$L_{\mathrm{dB}}(x) < L_{\mathrm{dB}}(y) \iff x < y$. -/
theorem toDecibel_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    toDecibel x < toDecibel y ↔ x < y := by
  rw [toDecibel_def, toDecibel_def, mul_lt_mul_iff_right₀ (by norm_num),
    Real.logb_lt_logb_iff (by norm_num) hx hy]

/-- Strict monotonicity of `toDecibel` on $(0, \infty)$. -/
theorem toDecibel_strictMonoOn : StrictMonoOn toDecibel (Set.Ioi 0) :=
  fun _ hx _ hy hxy => (toDecibel_lt_iff hx hy).mpr hxy

/-- Strict monotonicity of `fromDecibel` on $\mathbb{R}$. -/
theorem fromDecibel_strictMono : StrictMono fromDecibel := by
  intro L₁ L₂ hL
  rw [fromDecibel_def, fromDecibel_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_right hL (by norm_num))

/-- Galois equivalence $L_{\mathrm{dB}}(x) \le L \iff x \le L_{\mathrm{dB}}^{-1}(L)$ for $x > 0$. -/
theorem toDecibel_le_iff_le_fromDecibel {x : ℝ} (hx : 0 < x) (L : ℝ) :
    toDecibel x ≤ L ↔ x ≤ fromDecibel L := by
  rw [← toDecibel_le_iff hx (fromDecibel_pos L), toDecibel_fromDecibel]

/-- Galois equivalence $L \le L_{\mathrm{dB}}(x) \iff L_{\mathrm{dB}}^{-1}(L) \le x$ for $x > 0$. -/
theorem le_toDecibel_iff_fromDecibel_le {x : ℝ} (hx : 0 < x) (L : ℝ) :
    L ≤ toDecibel x ↔ fromDecibel L ≤ x := by
  rw [← toDecibel_le_iff (fromDecibel_pos L) hx, toDecibel_fromDecibel]

/-- Strict Galois equivalence $L_{\mathrm{dB}}(x) < L \iff x < L_{\mathrm{dB}}^{-1}(L)$
for $x > 0$. -/
theorem toDecibel_lt_iff_lt_fromDecibel {x : ℝ} (hx : 0 < x) (L : ℝ) :
    toDecibel x < L ↔ x < fromDecibel L := by
  rw [← toDecibel_lt_iff hx (fromDecibel_pos L), toDecibel_fromDecibel]

/-- Strict Galois equivalence $L < L_{\mathrm{dB}}(x) \iff L_{\mathrm{dB}}^{-1}(L) < x$
for $x > 0$. -/
theorem lt_toDecibel_iff_fromDecibel_lt {x : ℝ} (hx : 0 < x) (L : ℝ) :
    L < toDecibel x ↔ fromDecibel L < x := by
  rw [← toDecibel_lt_iff (fromDecibel_pos L) hx, toDecibel_fromDecibel]

/-- Non-strict order equivalence for amplitude decibels on $(0, \infty)$:
$A_{\mathrm{dB}}(x) \le A_{\mathrm{dB}}(y) \iff x \le y$. -/
theorem amplitudeToDecibel_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    amplitudeToDecibel x ≤ amplitudeToDecibel y ↔ x ≤ y := by
  rw [amplitudeToDecibel_def, amplitudeToDecibel_def, mul_le_mul_iff_right₀ (by norm_num),
    Real.logb_le_logb (by norm_num) hx hy]

/-- Strict order equivalence for amplitude decibels on $(0, \infty)$:
$A_{\mathrm{dB}}(x) < A_{\mathrm{dB}}(y) \iff x < y$. -/
theorem amplitudeToDecibel_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    amplitudeToDecibel x < amplitudeToDecibel y ↔ x < y := by
  rw [amplitudeToDecibel_def, amplitudeToDecibel_def, mul_lt_mul_iff_right₀ (by norm_num),
    Real.logb_lt_logb_iff (by norm_num) hx hy]

/-- Strict monotonicity of `amplitudeToDecibel` on $(0, \infty)$. -/
theorem amplitudeToDecibel_strictMonoOn : StrictMonoOn amplitudeToDecibel (Set.Ioi 0) :=
  fun _ hx _ hy hxy => (amplitudeToDecibel_lt_iff hx hy).mpr hxy

/-- Non-strict order equivalence for $\mathrm{dBm}$ on $(0, \infty)$:
$P_{\mathrm{dBm}}(P_1) \le P_{\mathrm{dBm}}(P_2) \iff P_1 \le P_2$. -/
theorem wattsToDBm_le_iff {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    wattsToDBm P₁ ≤ wattsToDBm P₂ ↔ P₁ ≤ P₂ := by
  rw [wattsToDBm_eq_toDecibel_add h₁, wattsToDBm_eq_toDecibel_add h₂, add_le_add_iff_right,
    toDecibel_le_iff h₁ h₂]

/-- Strict order equivalence for $\mathrm{dBm}$ on $(0, \infty)$:
$P_{\mathrm{dBm}}(P_1) < P_{\mathrm{dBm}}(P_2) \iff P_1 < P_2$. -/
theorem wattsToDBm_lt_iff {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    wattsToDBm P₁ < wattsToDBm P₂ ↔ P₁ < P₂ := by
  rw [wattsToDBm_eq_toDecibel_add h₁, wattsToDBm_eq_toDecibel_add h₂, add_lt_add_iff_right,
    toDecibel_lt_iff h₁ h₂]

/-- Strict monotonicity of `wattsToDBm` on $(0, \infty)$. -/
theorem wattsToDBm_strictMonoOn : StrictMonoOn wattsToDBm (Set.Ioi 0) :=
  fun _ h₁ _ h₂ h₁₂ => (wattsToDBm_lt_iff h₁ h₂).mpr h₁₂

/-- Strict monotonicity of `dBmToWatts` on $\mathbb{R}$. -/
theorem dBmToWatts_strictMono : StrictMono dBmToWatts := by
  intro L₁ L₂ hL
  rw [dBmToWatts_def, dBmToWatts_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (div_lt_div_of_pos_right (sub_lt_sub_right hL 30) (by norm_num))

/-- Galois equivalence $P_{\mathrm{dBm}}(P) \le L \iff P \le P_{\mathrm{W}}(L)$ for $P > 0$. -/
theorem wattsToDBm_le_iff_le_dBmToWatts {P : ℝ} (hP : 0 < P) (L : ℝ) :
    wattsToDBm P ≤ L ↔ P ≤ dBmToWatts L := by
  rw [← wattsToDBm_le_iff hP (dBmToWatts_pos L), wattsToDBm_dBmToWatts]

/-- Galois equivalence $L \le P_{\mathrm{dBm}}(P) \iff P_{\mathrm{W}}(L) \le P$ for $P > 0$. -/
theorem le_wattsToDBm_iff_dBmToWatts_le {P : ℝ} (hP : 0 < P) (L : ℝ) :
    L ≤ wattsToDBm P ↔ dBmToWatts L ≤ P := by
  rw [← wattsToDBm_le_iff (dBmToWatts_pos L) hP, wattsToDBm_dBmToWatts]

/-- Strict Galois equivalence $P_{\mathrm{dBm}}(P) < L \iff P < P_{\mathrm{W}}(L)$ for $P > 0$. -/
theorem wattsToDBm_lt_iff_lt_dBmToWatts {P : ℝ} (hP : 0 < P) (L : ℝ) :
    wattsToDBm P < L ↔ P < dBmToWatts L := by
  rw [← wattsToDBm_lt_iff hP (dBmToWatts_pos L), wattsToDBm_dBmToWatts]

/-- Strict Galois equivalence $L < P_{\mathrm{dBm}}(P) \iff P_{\mathrm{W}}(L) < P$ for $P > 0$. -/
theorem lt_wattsToDBm_iff_dBmToWatts_lt {P : ℝ} (hP : 0 < P) (L : ℝ) :
    L < wattsToDBm P ↔ dBmToWatts L < P := by
  rw [← wattsToDBm_lt_iff (dBmToWatts_pos L) hP, wattsToDBm_dBmToWatts]

/-! ### Non-Coherent Multi-Emitter Power Aggregation -/

/-- Nonnegativity of `noncoherentSumPower` when all emitter powers are nonnegative. -/
theorem noncoherentSumPower_nonneg {ι : Type*} {s : Finset ι} {P : ι → ℝ}
    (hP : ∀ i ∈ s, 0 ≤ P i) :
    0 ≤ noncoherentSumPower s P :=
  Finset.sum_nonneg hP

/-- Strict positivity of `noncoherentSumPower` over a nonempty emitter set with strictly positive
per-emitter powers. -/
theorem noncoherentSumPower_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {P : ι → ℝ}
    (hP : ∀ i ∈ s, 0 < P i) :
    0 < noncoherentSumPower s P :=
  Finset.sum_pos hP hs

/-- Monotonicity of `noncoherentSumPower` under pointwise power domination. -/
theorem noncoherentSumPower_mono {ι : Type*} {s : Finset ι} {P Q : ι → ℝ}
    (hPQ : ∀ i ∈ s, P i ≤ Q i) :
    noncoherentSumPower s P ≤ noncoherentSumPower s Q :=
  Finset.sum_le_sum hPQ

/-- Additivity of `noncoherentSumPower` under pointwise addition of emitter power profiles. -/
theorem noncoherentSumPower_add {ι : Type*} (s : Finset ι) (P Q : ι → ℝ) :
    noncoherentSumPower s (fun i => P i + Q i) =
      noncoherentSumPower s P + noncoherentSumPower s Q :=
  Finset.sum_add_distrib

/-- Non-coherent sum of identical emitters equals `s.card * c`. -/
theorem noncoherentSumPower_const {ι : Type*} (s : Finset ι) (c : ℝ) :
    noncoherentSumPower s (fun _ => c) = (s.card : ℝ) * c := by
  simp [noncoherentSumPower]

/-- Right-homogeneity of `noncoherentSumPower` under constant scaling. -/
theorem noncoherentSumPower_mul_const {ι : Type*} (s : Finset ι) (P : ι → ℝ) (c : ℝ) :
    noncoherentSumPower s (fun i => P i * c) = noncoherentSumPower s P * c :=
  (Finset.sum_mul s P c).symm

/-- Left-homogeneity of `noncoherentSumPower` under constant scaling. -/
theorem noncoherentSumPower_const_mul {ι : Type*} (s : Finset ι) (c : ℝ) (P : ι → ℝ) :
    noncoherentSumPower s (fun i => c * P i) = c * noncoherentSumPower s P :=
  (Finset.mul_sum s P c).symm

/-- Non-coherent $n$-emitter scaling in $\mathrm{dBm}$:
$P_{\mathrm{dBm}}(n P) = P_{\mathrm{dBm}}(P) + L_{\mathrm{dB}}(n)$ for $P > 0$ and $n \ge 1$. -/
theorem wattsToDBm_mul_nat {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 0 < n) :
    wattsToDBm ((n : ℝ) * P) = wattsToDBm P + toDecibel n := by
  rw [mul_comm, wattsToDBm_mul hP (Nat.cast_pos.mpr hn)]

/-- Non-coherent aggregation over a nonempty finite set of identical emitters in $\mathrm{dBm}$:
$P_{\mathrm{dBm}}(P_{\mathrm{tot}}(s, P)) = P_{\mathrm{dBm}}(P) + L_{\mathrm{dB}}(|s|)$. -/
theorem wattsToDBm_noncoherentSum_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {P : ℝ} (hP : 0 < P) :
    wattsToDBm (noncoherentSumPower s (fun _ => P)) = wattsToDBm P + toDecibel s.card := by
  rw [noncoherentSumPower_const, wattsToDBm_mul_nat hP hs.card_pos]

/-- Non-strict emitter-count capacity equivalence: for $n \ge 1$ identical emitters of power
$P > 0$, $P_{\mathrm{dBm}}(n P) \le I_{\mathrm{thr}}$ iff
$n \le 10^{(I_{\mathrm{thr}} - P_{\mathrm{dBm}}(P)) / 10}$. -/
theorem aggregate_wattsToDBm_le_iff {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 0 < n) (thr : ℝ) :
    wattsToDBm ((n : ℝ) * P) ≤ thr ↔ (n : ℝ) ≤ (10 : ℝ) ^ ((thr - wattsToDBm P) / 10) := by
  rw [wattsToDBm_mul_nat hP hn, add_comm, ← le_sub_iff_add_le,
    toDecibel_le_iff_le_fromDecibel (Nat.cast_pos.mpr hn), fromDecibel_def]

/-- Strict emitter-count capacity equivalence: for $n \ge 1$ identical emitters of power
$P > 0$, $P_{\mathrm{dBm}}(n P) < I_{\mathrm{thr}}$ iff
$n < 10^{(I_{\mathrm{thr}} - P_{\mathrm{dBm}}(P)) / 10}$. -/
theorem aggregate_wattsToDBm_lt_iff {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 0 < n) (thr : ℝ) :
    wattsToDBm ((n : ℝ) * P) < thr ↔ (n : ℝ) < (10 : ℝ) ^ ((thr - wattsToDBm P) / 10) := by
  rw [wattsToDBm_mul_nat hP hn, add_comm, ← lt_sub_iff_add_lt,
    toDecibel_lt_iff_lt_fromDecibel (Nat.cast_pos.mpr hn), fromDecibel_def]

/-! ### Thermal Noise and Radiometer Sensitivity Equivalence -/

/-- Strict positivity of `thermalNoiseWatts kB ΔT B` when $k_B, \Delta T, B > 0$. -/
theorem thermalNoiseWatts_pos {kB ΔT B : ℝ} (hk : 0 < kB) (hT : 0 < ΔT) (hB : 0 < B) :
    0 < thermalNoiseWatts kB ΔT B :=
  mul_pos (mul_pos hk hT) hB

/-- Radiometer sensitivity-fraction equivalence: when $\mathrm{SNR}_{\mathrm{dB}} =
-10 \log_{10}(\eta)$ for $\eta > 0$ (in particular $\eta \in (0, 1]$),
$I_{\max}(k_B, \Delta T, B, \mathrm{SNR}_{\mathrm{dB}}) =
P_{\mathrm{dBm}}(\eta\, k_B \Delta T B)$. -/
theorem permissibleInterferenceDBm_eq_fraction {kB ΔT B η : ℝ}
    (hk : 0 < kB) (hT : 0 < ΔT) (hB : 0 < B) (hη : 0 < η) :
    permissibleInterferenceDBm kB ΔT B (-toDecibel η) =
      wattsToDBm (η * thermalNoiseWatts kB ΔT B) := by
  have hN : 0 < thermalNoiseWatts kB ΔT B := thermalNoiseWatts_pos hk hT hB
  rw [permissibleInterferenceDBm_def, sub_neg_eq_add, mul_comm η, wattsToDBm_mul hN hη]

/-! ### Rational Power-Comparison Certification Lemmas -/

/-- Upper rational bound certification for `toDecibel`: for $x > 0$ and $q \ge 1$,
$x^{10 q} < 10^p \implies L_{\mathrm{dB}}(x) < p / q$. -/
theorem toDecibel_lt_div_of_pow_lt {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : x ^ (10 * q) < (10 : ℝ) ^ p) :
    toDecibel x < (p : ℝ) / q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [toDecibel_def, lt_div_iff₀ hq_pos]
  have hmul : 10 * Real.logb 10 x * q = ((10 * q : ℕ) : ℝ) * Real.logb 10 x := by
    push_cast
    ring
  rw [hmul, ← Real.logb_pow 10 x (10 * q),
    Real.logb_lt_iff_lt_rpow (by norm_num) (pow_pos hx (10 * q)), Real.rpow_intCast]
  exact h

/-- Lower rational bound certification for `toDecibel`: for $x > 0$ and $q \ge 1$,
$10^p < x^{10 q} \implies p / q < L_{\mathrm{dB}}(x)$. -/
theorem div_lt_toDecibel_of_lt_pow {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : (10 : ℝ) ^ p < x ^ (10 * q)) :
    (p : ℝ) / q < toDecibel x := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [toDecibel_def, div_lt_iff₀ hq_pos]
  have hmul : 10 * Real.logb 10 x * q = ((10 * q : ℕ) : ℝ) * Real.logb 10 x := by
    push_cast
    ring
  rw [hmul, ← Real.logb_pow 10 x (10 * q),
    Real.lt_logb_iff_rpow_lt (by norm_num) (pow_pos hx (10 * q)), Real.rpow_intCast]
  exact h

/-- Non-strict upper rational bound certification for `toDecibel`: for $x > 0$ and $q \ge 1$,
$x^{10 q} \le 10^p \implies L_{\mathrm{dB}}(x) \le p / q$. -/
theorem toDecibel_le_div_of_pow_le {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : x ^ (10 * q) ≤ (10 : ℝ) ^ p) :
    toDecibel x ≤ (p : ℝ) / q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [toDecibel_def, le_div_iff₀ hq_pos]
  have hmul : 10 * Real.logb 10 x * q = ((10 * q : ℕ) : ℝ) * Real.logb 10 x := by
    push_cast
    ring
  rw [hmul, ← Real.logb_pow 10 x (10 * q),
    Real.logb_le_iff_le_rpow (by norm_num) (pow_pos hx (10 * q)), Real.rpow_intCast]
  exact h

/-- Non-strict lower rational bound certification for `toDecibel`: for $x > 0$ and $q \ge 1$,
$10^p \le x^{10 q} \implies p / q \le L_{\mathrm{dB}}(x)$. -/
theorem div_le_toDecibel_of_le_pow {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : (10 : ℝ) ^ p ≤ x ^ (10 * q)) :
    (p : ℝ) / q ≤ toDecibel x := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [toDecibel_def, div_le_iff₀ hq_pos]
  have hmul : 10 * Real.logb 10 x * q = ((10 * q : ℕ) : ℝ) * Real.logb 10 x := by
    push_cast
    ring
  rw [hmul, ← Real.logb_pow 10 x (10 * q),
    Real.le_logb_iff_rpow_le (by norm_num) (pow_pos hx (10 * q)), Real.rpow_intCast]
  exact h

/-- Upper integer-dBm certification for `wattsToDBm`: for $P > 0$ and $L \in \mathbb{Z}$,
$(1000 P)^{10} < 10^L \implies P_{\mathrm{dBm}}(P) < L$. -/
theorem wattsToDBm_lt_of_pow_lt {P : ℝ} (hP : 0 < P) {L : ℤ}
    (h : (P * 1000) ^ 10 < (10 : ℝ) ^ L) :
    wattsToDBm P < L := by
  have h' : (P * 1000) ^ (10 * 1) < (10 : ℝ) ^ L := by simpa using h
  have hlt := toDecibel_lt_div_of_pow_lt (mul_pos hP (by norm_num)) (by norm_num : 0 < 1) h'
  simpa [wattsToDBm_def, toDecibel_def] using hlt

/-- Lower integer-dBm certification for `wattsToDBm`: for $P > 0$ and $L \in \mathbb{Z}$,
$10^L < (1000 P)^{10} \implies L < P_{\mathrm{dBm}}(P)$. -/
theorem lt_wattsToDBm_of_lt_pow {P : ℝ} (hP : 0 < P) {L : ℤ}
    (h : (10 : ℝ) ^ L < (P * 1000) ^ 10) :
    (L : ℝ) < wattsToDBm P := by
  have h' : (10 : ℝ) ^ L < (P * 1000) ^ (10 * 1) := by simpa using h
  have hlt := div_lt_toDecibel_of_lt_pow (mul_pos hP (by norm_num)) (by norm_num : 0 < 1) h'
  simpa [wattsToDBm_def, toDecibel_def] using hlt

/-- Non-strict upper integer-dBm certification for `wattsToDBm`: for $P > 0$ and $L \in \mathbb{Z}$,
$(1000 P)^{10} \le 10^L \implies P_{\mathrm{dBm}}(P) \le L$. -/
theorem wattsToDBm_le_of_pow_le {P : ℝ} (hP : 0 < P) {L : ℤ}
    (h : (P * 1000) ^ 10 ≤ (10 : ℝ) ^ L) :
    wattsToDBm P ≤ L := by
  have h' : (P * 1000) ^ (10 * 1) ≤ (10 : ℝ) ^ L := by simpa using h
  have hle := toDecibel_le_div_of_pow_le (mul_pos hP (by norm_num)) (by norm_num : 0 < 1) h'
  simpa [wattsToDBm_def, toDecibel_def] using hle

/-- Non-strict lower integer-dBm certification for `wattsToDBm`: for $P > 0$ and $L \in \mathbb{Z}$,
$10^L \le (1000 P)^{10} \implies L \le P_{\mathrm{dBm}}(P)$. -/
theorem le_wattsToDBm_of_le_pow {P : ℝ} (hP : 0 < P) {L : ℤ}
    (h : (10 : ℝ) ^ L ≤ (P * 1000) ^ 10) :
    (L : ℝ) ≤ wattsToDBm P := by
  have h' : (10 : ℝ) ^ L ≤ (P * 1000) ^ (10 * 1) := by simpa using h
  have hle := div_le_toDecibel_of_le_pow (mul_pos hP (by norm_num)) (by norm_num : 0 < 1) h'
  simpa [wattsToDBm_def, toDecibel_def] using hle

/-- Upper rational-dBm certification for `wattsToDBm`: for $P > 0$ and $q \ge 1$,
$(1000 P)^{10 q} < 10^p \implies P_{\mathrm{dBm}}(P) < p / q$. -/
theorem wattsToDBm_lt_div_of_pow_lt {P : ℝ} (hP : 0 < P) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : (P * 1000) ^ (10 * q) < (10 : ℝ) ^ p) :
    wattsToDBm P < (p : ℝ) / q := by
  rw [wattsToDBm_def, ← toDecibel_def]
  exact toDecibel_lt_div_of_pow_lt (mul_pos hP (by norm_num)) hq h

/-- Lower rational-dBm certification for `wattsToDBm`: for $P > 0$ and $q \ge 1$,
$10^p < (1000 P)^{10 q} \implies p / q < P_{\mathrm{dBm}}(P)$. -/
theorem div_lt_wattsToDBm_of_lt_pow {P : ℝ} (hP : 0 < P) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : (10 : ℝ) ^ p < (P * 1000) ^ (10 * q)) :
    (p : ℝ) / q < wattsToDBm P := by
  rw [wattsToDBm_def, ← toDecibel_def]
  exact div_lt_toDecibel_of_lt_pow (mul_pos hP (by norm_num)) hq h

/-- Upper rational bound certification for `amplitudeToDecibel`: for $x > 0$ and $q \ge 1$,
$x^{20 q} < 10^p \implies A_{\mathrm{dB}}(x) < p / q$. -/
theorem amplitudeToDecibel_lt_div_of_pow_lt {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : x ^ (20 * q) < (10 : ℝ) ^ p) :
    amplitudeToDecibel x < (p : ℝ) / q := by
  rw [amplitudeToDecibel_eq_toDecibel_sq hx]
  have h' : (x ^ 2) ^ (10 * q) < (10 : ℝ) ^ p := by
    rw [← pow_mul]
    have hexp : 2 * (10 * q) = 20 * q := by ring
    rwa [hexp]
  exact toDecibel_lt_div_of_pow_lt (sq_pos_of_pos hx) hq h'

/-- Lower rational bound certification for `amplitudeToDecibel`: for $x > 0$ and $q \ge 1$,
$10^p < x^{20 q} \implies p / q < A_{\mathrm{dB}}(x)$. -/
theorem div_lt_amplitudeToDecibel_of_lt_pow {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : (10 : ℝ) ^ p < x ^ (20 * q)) :
    (p : ℝ) / q < amplitudeToDecibel x := by
  rw [amplitudeToDecibel_eq_toDecibel_sq hx]
  have h' : (10 : ℝ) ^ p < (x ^ 2) ^ (10 * q) := by
    rw [← pow_mul]
    have hexp : 2 * (10 * q) = 20 * q := by ring
    rwa [hexp]
  exact div_lt_toDecibel_of_lt_pow (sq_pos_of_pos hx) hq h'

end PaperLib.RadioPropagation
