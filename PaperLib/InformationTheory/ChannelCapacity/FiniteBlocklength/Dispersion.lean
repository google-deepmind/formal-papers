module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normal-Approximation Channel Dispersion, Quantile Inversion, and Effective-Rate Concavity

Foundational finite-blocklength normal-approximation (second-order) theory for parallel real
additive white Gaussian noise (AWGN) channels:

- **Channel dispersion** (`PaperLib.InformationTheory.channelDispersion`):
  $V(\gamma) = 1 - (1 + \gamma)^{-2}$ with algebraic factorization
  $\gamma(\gamma + 2)/(1 + \gamma)^2$, strict positivity and unit upper bound on $(0, \infty)$,
  exact derivative $V'(\gamma) = 2 / (1 + \gamma)^3$, and strict monotonicity on $(-1, \infty)$.
- **Standardized normal-approximation argument and block error probability**
  (`PaperLib.InformationTheory.fblNormalArg`, `PaperLib.InformationTheory.fblNormalArgScalar`,
  `PaperLib.InformationTheory.fblDecodingError`): base-$2$ dispersion-rate equivalence,
  homogeneous-SNR reduction, rate and blocklength monotonicity regimes relative to the Shannon sum
  capacity $\sum_j \log_2(1 + \gamma_j)$, and Gaussian tail bounds $0 < \varepsilon < 1$.
- **Quantile inversion and achievable rate** (`PaperLib.InformationTheory.fblAchievableRate`):
  exact mutual inversion between `fblDecodingError` and `fblAchievableRate`, threshold equivalence
  $\varepsilon(N, \boldsymbol{\gamma}, R) \le \varepsilon \iff R \le R^*(N, \boldsymbol{\gamma},
  \varepsilon)$, sub-Shannon dispersion backoff for $\varepsilon \in (0, 1/2)$, and positivity
  under small dispersion backoff.
- **SNR monotonicity and strict concavity**
  (`PaperLib.InformationTheory.strictMonoOn_fblNormalArgScalar_snr`,
  `PaperLib.InformationTheory.strictConcaveOn_fblNormalArgScalar_snr`,
  `PaperLib.InformationTheory.strictAntiOn_fblDecodingError_const_snr`): exact first and second
  derivatives of `fblNormalArgScalar` with respect to $\gamma > 0$, proving strict increase and
  strict concavity of the normal-approximation argument and strict decrease of decoding error in
  SNR.
- **Effective throughput strict concavity** (`PaperLib.InformationTheory.fblEffectiveRate`,
  `PaperLib.InformationTheory.strictConcaveOn_fblEffectiveRate`,
  `PaperLib.InformationTheory.strictConcaveOn_affine_one_sub_fblDecodingError`,
  `PaperLib.InformationTheory.concaveOn_one_sub_fblDecodingError`): strict concavity of
  $R \mapsto R(1 - \varepsilon(N, \boldsymbol{\gamma}, R))$ and $(R - c)(1 - \varepsilon)$ on
  $(c, R^*(N, \boldsymbol{\gamma}, \varepsilon_{\mathrm{th}}))$ for
  $\varepsilon_{\mathrm{th}} \in (0, 1/2)$.
- **Non-vacuity and sharpness witnesses**: concrete two-channel non-vacuity witness at
  $N = 100$, $\boldsymbol{\gamma} = (3, 3)$, $\varepsilon_{\mathrm{th}} = 1/4$; failure of
  coordinatewise SNR monotonicity in heterogeneous parallel channels; and failure of effective-rate
  concavity when $\varepsilon_{\mathrm{th}} > 1/2$.

## Main declarations

- `PaperLib.InformationTheory.channelDispersion`,
  `PaperLib.InformationTheory.channelDispersion_def`,
  `PaperLib.InformationTheory.channelDispersion_eq_div`,
  `PaperLib.InformationTheory.channelDispersion_zero`,
  `PaperLib.InformationTheory.channelDispersion_pos`,
  `PaperLib.InformationTheory.channelDispersion_lt_one`,
  `PaperLib.InformationTheory.channelDispersion_mem_Ioo`,
  `PaperLib.InformationTheory.hasDerivAt_channelDispersion`,
  `PaperLib.InformationTheory.strictMonoOn_channelDispersion`.
- `PaperLib.InformationTheory.fblNormalArg`, `PaperLib.InformationTheory.fblNormalArg_def`,
  `PaperLib.InformationTheory.fblNormalArgScalar`,
  `PaperLib.InformationTheory.fblNormalArgScalar_def`,
  `PaperLib.InformationTheory.fblNormalArg_eq_logb`,
  `PaperLib.InformationTheory.fblNormalArg_const`,
  `PaperLib.InformationTheory.hasDerivAt_fblNormalArg_rate`,
  `PaperLib.InformationTheory.strictAnti_fblNormalArg_rate`,
  `PaperLib.InformationTheory.strictMonoOn_fblNormalArg_blocklength_of_lt_shannon`,
  `PaperLib.InformationTheory.strictAntiOn_fblNormalArg_blocklength_of_gt_shannon`,
  `PaperLib.InformationTheory.fblNormalArg_eq_zero_of_eq_shannon`.
- `PaperLib.InformationTheory.fblDecodingError`, `PaperLib.InformationTheory.fblDecodingError_def`,
  `PaperLib.InformationTheory.fblDecodingError_pos`,
  `PaperLib.InformationTheory.fblDecodingError_lt_one`,
  `PaperLib.InformationTheory.strictMono_fblDecodingError_rate`,
  `PaperLib.InformationTheory.strictAntiOn_fblDecodingError_blocklength_of_lt_shannon`,
  `PaperLib.InformationTheory.strictMonoOn_fblDecodingError_blocklength_of_gt_shannon`,
  `PaperLib.InformationTheory.fblDecodingError_eq_half_of_eq_shannon`.
- `PaperLib.InformationTheory.fblAchievableRate`,
  `PaperLib.InformationTheory.fblAchievableRate_def`,
  `PaperLib.InformationTheory.fblAchievableRate_const`,
  `PaperLib.InformationTheory.fblDecodingError_fblAchievableRate`,
  `PaperLib.InformationTheory.fblAchievableRate_fblDecodingError`,
  `PaperLib.InformationTheory.fblDecodingError_le_iff_le_fblAchievableRate`,
  `PaperLib.InformationTheory.fblAchievableRate_lt_shannon_of_lt_half`,
  `PaperLib.InformationTheory.fblAchievableRate_pos_of_small`.
- `PaperLib.InformationTheory.hasDerivAt_fblNormalArgScalar_snr`,
  `PaperLib.InformationTheory.hasDerivAt_deriv_fblNormalArgScalar_snr`,
  `PaperLib.InformationTheory.strictMonoOn_fblNormalArgScalar_snr`,
  `PaperLib.InformationTheory.strictConcaveOn_fblNormalArgScalar_snr`,
  `PaperLib.InformationTheory.strictAntiOn_fblDecodingError_const_snr`.
- `PaperLib.InformationTheory.fblEffectiveRate`, `PaperLib.InformationTheory.fblEffectiveRate_def`,
  `PaperLib.InformationTheory.hasDerivAt_fblEffectiveRate`,
  `PaperLib.InformationTheory.hasDerivAt_deriv_fblEffectiveRate`,
  `PaperLib.InformationTheory.strictConcaveOn_fblEffectiveRate`,
  `PaperLib.InformationTheory.strictConcaveOn_affine_one_sub_fblDecodingError`,
  `PaperLib.InformationTheory.concaveOn_one_sub_fblDecodingError`.
- `PaperLib.InformationTheory.exists_fbl_witness_fin2`,
  `PaperLib.InformationTheory.not_monotone_fblNormalArg_heterogeneous_fin2`,
  `PaperLib.InformationTheory.not_concaveOn_fblEffectiveRate_gt_half`.

## References

* Yuang Chen, Hancheng Lu, Chenwu Zhang, Yansha Deng, Arumugam Nallanathan, *Enhancing xURLLC
  with RSMA-Assisted Massive-MIMO Networks: Performance Analysis and Optimization*,
  arXiv:2402.16027 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace PaperLib.InformationTheory

/-! ### Channel Dispersion -/

section ChannelDispersion

/-- Normal-approximation channel dispersion $V(\gamma) = 1 - (1 + \gamma)^{-2}$ of a real
additive white Gaussian noise channel at signal-to-noise ratio $\gamma \in \mathbb{R}$. -/
def channelDispersion (snr : ℝ) : ℝ :=
  1 - 1 / (1 + snr) ^ 2

/-- Defining formula for `PaperLib.InformationTheory.channelDispersion`. -/
theorem channelDispersion_def (snr : ℝ) :
    channelDispersion snr = 1 - 1 / (1 + snr) ^ 2 := by
  rfl

/-- Rational factorization $V(\gamma) = \gamma(\gamma + 2) / (1 + \gamma)^2$ whenever
$1 + \gamma \neq 0$. -/
theorem channelDispersion_eq_div {snr : ℝ} (hsnr : 1 + snr ≠ 0) :
    channelDispersion snr = snr * (snr + 2) / (1 + snr) ^ 2 := by
  rw [channelDispersion_def]
  field_simp [hsnr]
  ring

/-- At zero signal-to-noise ratio, the channel dispersion vanishes. -/
@[simp, grind =]
theorem channelDispersion_zero : channelDispersion 0 = 0 := by
  simp [channelDispersion_def]

/-- Channel dispersion is strictly positive for strictly positive signal-to-noise ratio
$\gamma > 0$. -/
theorem channelDispersion_pos {snr : ℝ} (hsnr : 0 < snr) : 0 < channelDispersion snr := by
  rw [channelDispersion_eq_div (by linarith)]
  positivity

/-- Channel dispersion is nonnegative for nonnegative signal-to-noise ratio $\gamma \ge 0$. -/
theorem channelDispersion_nonneg {snr : ℝ} (hsnr : 0 ≤ snr) : 0 ≤ channelDispersion snr := by
  rcases eq_or_lt_of_le hsnr with rfl | hpos
  · simp
  · exact (channelDispersion_pos hpos).le

/-- Channel dispersion is strictly less than $1$ for every $\gamma > 0$. -/
theorem channelDispersion_lt_one {snr : ℝ} (hsnr : 0 < snr) : channelDispersion snr < 1 := by
  have hpos : 0 < 1 / (1 + snr) ^ 2 := by positivity
  rw [channelDispersion_def]
  linarith

/-- For every $\gamma > 0$, the channel dispersion lies in $(0, 1)$. -/
theorem channelDispersion_mem_Ioo {snr : ℝ} (hsnr : 0 < snr) :
    channelDispersion snr ∈ Set.Ioo 0 1 :=
  ⟨channelDispersion_pos hsnr, channelDispersion_lt_one hsnr⟩

/-- Derivative $V'(\gamma) = 2 / (1 + \gamma)^3$ of `PaperLib.InformationTheory.channelDispersion`
whenever $1 + \gamma \neq 0$. -/
theorem hasDerivAt_channelDispersion {snr : ℝ} (hsnr : 1 + snr ≠ 0) :
    HasDerivAt channelDispersion (2 / (1 + snr) ^ 3) snr := by
  have hbase : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + snr)) snr := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 snr := by
      simpa using (hasDerivAt_id' snr).const_add 1
    have hsq_eq : (fun x : ℝ ↦ (1 + x) ^ 2) = fun x : ℝ ↦ (1 + x) * (1 + x) :=
      funext fun x ↦ sq (1 + x)
    rw [hsq_eq]
    exact (hlin.fun_mul hlin).congr_deriv (by ring)
  have hquot := (hasDerivAt_const snr (1 : ℝ)).fun_div hbase (pow_ne_zero 2 hsnr)
  refine ((hasDerivAt_const snr (1 : ℝ)).fun_sub hquot).congr_deriv ?_
  field_simp [hsnr]
  ring

/-- `PaperLib.InformationTheory.channelDispersion` is strictly increasing on $(-1, \infty)$. -/
theorem strictMonoOn_channelDispersion : StrictMonoOn channelDispersion (Set.Ioi (-1)) := by
  have hcont : ContinuousOn channelDispersion (Set.Ioi (-1)) := fun x hx ↦
    (hasDerivAt_channelDispersion (by linarith [Set.mem_Ioi.mp hx])).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ioi (-1 : ℝ)),
      HasDerivWithinAt channelDispersion (2 / (1 + x) ^ 3) (interior (Set.Ioi (-1))) x := by
    intro x hx
    rw [interior_Ioi, Set.mem_Ioi] at hx
    exact (hasDerivAt_channelDispersion (by linarith)).hasDerivWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (-1)) hcont hderiv fun x hx ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hx
  have hpos : 0 < 1 + x := by linarith
  positivity

end ChannelDispersion

/-! ### Normal-Approximation Argument and Scalar Form -/

section NormalArg

/-- Normal-approximation standardized argument
$x(N, \boldsymbol{\gamma}, R) = \sqrt{N}\bigl(\sum_j \log(1 + \gamma_j) - R \log 2\bigr) /
\sum_j \sqrt{V(\gamma_j)}$ for blocklength $N$, per-channel SNR profile
$\boldsymbol{\gamma} : \mathrm{Fin}\,n \to \mathbb{R}$, and coding rate $R$ in bits per block. -/
def fblNormalArg {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) : ℝ :=
  (Real.sqrt blocklength * (∑ j, Real.log (1 + snr j) - rate * Real.log 2)) /
    ∑ j, Real.sqrt (channelDispersion (snr j))

/-- Defining formula for `PaperLib.InformationTheory.fblNormalArg`. -/
theorem fblNormalArg_def {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) :
    fblNormalArg blocklength snr rate =
      (Real.sqrt blocklength * (∑ j, Real.log (1 + snr j) - rate * Real.log 2)) /
        ∑ j, Real.sqrt (channelDispersion (snr j)) := by
  rfl

/-- Scalar single-channel normal-approximation standardized argument
$\sqrt{N}(\log(1 + \gamma) - R \log 2) / \sqrt{V(\gamma)}$. -/
def fblNormalArgScalar (blocklength snr rate : ℝ) : ℝ :=
  Real.sqrt blocklength * (Real.log (1 + snr) - rate * Real.log 2) /
    Real.sqrt (channelDispersion snr)

/-- Defining formula for `PaperLib.InformationTheory.fblNormalArgScalar`. -/
theorem fblNormalArgScalar_def (blocklength snr rate : ℝ) :
    fblNormalArgScalar blocklength snr rate =
      Real.sqrt blocklength * (Real.log (1 + snr) - rate * Real.log 2) /
        Real.sqrt (channelDispersion snr) := by
  rfl

/-- At zero blocklength, `PaperLib.InformationTheory.fblNormalArg` evaluates to $0$. -/
@[simp, grind =]
theorem fblNormalArg_zero_blocklength {n : ℕ} (snr : Fin n → ℝ) (rate : ℝ) :
    fblNormalArg 0 snr rate = 0 := by
  simp [fblNormalArg_def]

/-- At zero blocklength, `PaperLib.InformationTheory.fblNormalArgScalar` evaluates to $0$. -/
@[simp, grind =]
theorem fblNormalArgScalar_zero_blocklength (snr rate : ℝ) :
    fblNormalArgScalar 0 snr rate = 0 := by
  simp [fblNormalArgScalar_def]

private lemma sum_sqrt_channelDispersion_pos {n : ℕ} {snr : Fin n → ℝ} (hn : 0 < n)
    (hsnr : ∀ j, 0 < snr j) : 0 < ∑ j, Real.sqrt (channelDispersion (snr j)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (channelDispersion_pos (hsnr j)))
    Finset.univ_nonempty

private lemma sum_sqrt_channelDispersion_div_pos {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j) :
    0 < ∑ j, Real.sqrt (channelDispersion (snr j) / blocklength) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos
    (fun j _ ↦ Real.sqrt_pos.mpr (div_pos (channelDispersion_pos (hsnr j)) hN))
    Finset.univ_nonempty

private lemma sum_log_eq_sum_logb_mul {n : ℕ} (snr : Fin n → ℝ) :
    ∑ j, Real.log (1 + snr j) = (∑ j, Real.logb 2 (1 + snr j)) * Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (div_mul_cancel₀ _ hlog2).symm

/-- Base-$2$ representation of `PaperLib.InformationTheory.fblNormalArg` for positive blocklength
and positive per-channel signal-to-noise ratios. -/
theorem fblNormalArg_eq_logb {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ} (rate : ℝ)
    (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j) :
    fblNormalArg blocklength snr rate =
      (Real.log 2) * (∑ j, Real.logb 2 (1 + snr j) - rate) /
        ∑ j, Real.sqrt (channelDispersion (snr j) / blocklength) := by
  have hsqrtN : Real.sqrt blocklength ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hnum : ∑ j, Real.log (1 + snr j) - rate * Real.log 2 =
      Real.log 2 * (∑ j, Real.logb 2 (1 + snr j) - rate) := by
    rw [sum_log_eq_sum_logb_mul]
    ring
  have hden : ∑ j, Real.sqrt (channelDispersion (snr j) / blocklength) =
      (∑ j, Real.sqrt (channelDispersion (snr j))) / Real.sqrt blocklength := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ Real.sqrt_div (channelDispersion_nonneg (hsnr j).le) _
  rw [fblNormalArg_def, hnum, hden]
  calc (Real.sqrt blocklength * (Real.log 2 * (∑ j, Real.logb 2 (1 + snr j) - rate))) /
        ∑ j, Real.sqrt (channelDispersion (snr j))
      = ((Real.log 2 * (∑ j, Real.logb 2 (1 + snr j) - rate)) * Real.sqrt blocklength) /
          (((∑ j, Real.sqrt (channelDispersion (snr j))) / Real.sqrt blocklength) *
            Real.sqrt blocklength) := by
          rw [div_mul_cancel₀ _ hsqrtN]
          ring
    _ = (Real.log 2 * (∑ j, Real.logb 2 (1 + snr j) - rate)) /
          ((∑ j, Real.sqrt (channelDispersion (snr j))) / Real.sqrt blocklength) :=
          mul_div_mul_right _ _ hsqrtN

/-- Reduction of `PaperLib.InformationTheory.fblNormalArg` to
`PaperLib.InformationTheory.fblNormalArgScalar` when all $n > 0$ channels share a common
signal-to-noise ratio $\gamma$. -/
theorem fblNormalArg_const {n : ℕ} (hn : 0 < n) (blocklength γ rate : ℝ) :
    fblNormalArg blocklength (fun _ : Fin n ↦ γ) rate =
      fblNormalArgScalar blocklength γ (rate / n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [fblNormalArg_def, fblNormalArgScalar_def]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hnum : Real.sqrt blocklength * ((n : ℝ) * Real.log (1 + γ) - rate * Real.log 2) =
      (n : ℝ) * (Real.sqrt blocklength * (Real.log (1 + γ) - (rate / (n : ℝ)) * Real.log 2)) := by
    field_simp [hn_ne]
  rw [hnum, mul_div_mul_left _ _ hn_ne]

/-- At the Shannon sum capacity $R = \sum_j \log_2(1 + \gamma_j)$,
`PaperLib.InformationTheory.fblNormalArg` vanishes. -/
@[simp, grind =]
theorem fblNormalArg_shannon {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) :
    fblNormalArg blocklength snr (∑ j, Real.logb 2 (1 + snr j)) = 0 := by
  rw [fblNormalArg_def, ← sum_log_eq_sum_logb_mul, sub_self, mul_zero, zero_div]

/-- Whenever $R = \sum_j \log_2(1 + \gamma_j)$, `PaperLib.InformationTheory.fblNormalArg`
vanishes. -/
theorem fblNormalArg_eq_zero_of_eq_shannon {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ)
    {rate : ℝ} (hr : rate = ∑ j, Real.logb 2 (1 + snr j)) :
    fblNormalArg blocklength snr rate = 0 := by
  rw [hr, fblNormalArg_shannon]

/-- Derivative of `PaperLib.InformationTheory.fblNormalArg` with respect to the coding rate. -/
theorem hasDerivAt_fblNormalArg_rate {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) :
    HasDerivAt (fblNormalArg blocklength snr)
      (-(Real.sqrt blocklength * Real.log 2 /
        ∑ j, Real.sqrt (channelDispersion (snr j)))) rate := by
  have hsub : HasDerivAt (fun r : ℝ ↦ ∑ j, Real.log (1 + snr j) - r * Real.log 2)
      (-Real.log 2) rate := by
    simpa using ((hasDerivAt_id' rate).mul_const (Real.log 2)).const_sub
      (∑ j, Real.log (1 + snr j))
  refine ((hsub.const_mul (Real.sqrt blocklength)).div_const
    (∑ j, Real.sqrt (channelDispersion (snr j)))).congr_deriv ?_
  ring

/-- Pointwise `deriv` of `PaperLib.InformationTheory.fblNormalArg` with respect to the coding
rate. -/
@[simp]
theorem deriv_fblNormalArg_rate {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) :
    deriv (fblNormalArg blocklength snr) rate =
      -(Real.sqrt blocklength * Real.log 2 / ∑ j, Real.sqrt (channelDispersion (snr j))) :=
  (hasDerivAt_fblNormalArg_rate blocklength snr rate).deriv

/-- For $n > 0$, $N > 0$, and positive per-channel SNRs, `PaperLib.InformationTheory.fblNormalArg`
is strictly decreasing in the coding rate. -/
theorem strictAnti_fblNormalArg_rate {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j) :
    StrictAnti (fblNormalArg blocklength snr) := by
  refine strictAnti_of_hasDerivAt_neg (hasDerivAt_fblNormalArg_rate blocklength snr) fun _ ↦ ?_
  exact neg_lt_zero.mpr (div_pos (mul_pos (Real.sqrt_pos.mpr hN) (Real.log_pos one_lt_two))
    (sum_sqrt_channelDispersion_pos hn hsnr))

/-- Below the Shannon sum capacity ($R < \sum_j \log_2(1 + \gamma_j)$),
`PaperLib.InformationTheory.fblNormalArg` is strictly increasing in blocklength on $(0, \infty)$. -/
theorem strictMonoOn_fblNormalArg_blocklength_of_lt_shannon {n : ℕ} {snr : Fin n → ℝ}
    {rate : ℝ} (hn : 0 < n) (hsnr : ∀ j, 0 < snr j)
    (hr : rate < ∑ j, Real.logb 2 (1 + snr j)) :
    StrictMonoOn (fun blocklength ↦ fblNormalArg blocklength snr rate) (Set.Ioi 0) := by
  have hnum_pos : 0 < ∑ j, Real.log (1 + snr j) - rate * Real.log 2 := by
    rw [sum_log_eq_sum_logb_mul, ← sub_mul]
    exact mul_pos (sub_pos.mpr hr) (Real.log_pos one_lt_two)
  have hden_pos : 0 < ∑ j, Real.sqrt (channelDispersion (snr j)) :=
    sum_sqrt_channelDispersion_pos hn hsnr
  intro N₁ hN₁ _ _ hlt
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hN₁.le hlt) hnum_pos) hden_pos

/-- Above the Shannon sum capacity ($\sum_j \log_2(1 + \gamma_j) < R$),
`PaperLib.InformationTheory.fblNormalArg` is strictly decreasing in blocklength on $(0, \infty)$. -/
theorem strictAntiOn_fblNormalArg_blocklength_of_gt_shannon {n : ℕ} {snr : Fin n → ℝ}
    {rate : ℝ} (hn : 0 < n) (hsnr : ∀ j, 0 < snr j)
    (hr : ∑ j, Real.logb 2 (1 + snr j) < rate) :
    StrictAntiOn (fun blocklength ↦ fblNormalArg blocklength snr rate) (Set.Ioi 0) := by
  have hnum_neg : ∑ j, Real.log (1 + snr j) - rate * Real.log 2 < 0 := by
    rw [sum_log_eq_sum_logb_mul, ← sub_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hr) (Real.log_pos one_lt_two)
  have hden_pos : 0 < ∑ j, Real.sqrt (channelDispersion (snr j)) :=
    sum_sqrt_channelDispersion_pos hn hsnr
  intro N₁ hN₁ _ _ hlt
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_neg_right (Real.sqrt_lt_sqrt hN₁.le hlt) hnum_neg) hden_pos

end NormalArg

/-! ### Decoding Error Probability -/

section DecodingError

/-- Normal-approximation block decoding error probability
$\varepsilon(N, \boldsymbol{\gamma}, R) = Q(x(N, \boldsymbol{\gamma}, R))$. -/
def fblDecodingError {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ (fblNormalArg blocklength snr rate)

/-- Defining formula for `PaperLib.InformationTheory.fblDecodingError`. -/
theorem fblDecodingError_def {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) :
    fblDecodingError blocklength snr rate =
      ProbabilityTheory.gaussianQ (fblNormalArg blocklength snr rate) := by
  rfl

/-- At zero blocklength, the normal-approximation decoding error equals $1 / 2$. -/
@[simp, grind =]
theorem fblDecodingError_zero_blocklength {n : ℕ} (snr : Fin n → ℝ) (rate : ℝ) :
    fblDecodingError 0 snr rate = 1 / 2 := by
  rw [fblDecodingError_def, fblNormalArg_zero_blocklength, ProbabilityTheory.gaussianQ_zero]

/-- The normal-approximation decoding error probability is strictly positive everywhere. -/
theorem fblDecodingError_pos {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) :
    0 < fblDecodingError blocklength snr rate :=
  ProbabilityTheory.gaussianQ_pos _

/-- The normal-approximation decoding error probability is strictly less than $1$ everywhere. -/
theorem fblDecodingError_lt_one {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) :
    fblDecodingError blocklength snr rate < 1 :=
  ProbabilityTheory.gaussianQ_lt_one _

/-- At the Shannon sum capacity $R = \sum_j \log_2(1 + \gamma_j)$, the normal-approximation
decoding error equals $1 / 2$. -/
@[simp, grind =]
theorem fblDecodingError_shannon {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) :
    fblDecodingError blocklength snr (∑ j, Real.logb 2 (1 + snr j)) = 1 / 2 := by
  rw [fblDecodingError_def, fblNormalArg_shannon, ProbabilityTheory.gaussianQ_zero]

/-- Whenever $R = \sum_j \log_2(1 + \gamma_j)$, the normal-approximation decoding error equals
$1 / 2$. -/
theorem fblDecodingError_eq_half_of_eq_shannon {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ)
    {rate : ℝ} (hr : rate = ∑ j, Real.logb 2 (1 + snr j)) :
    fblDecodingError blocklength snr rate = 1 / 2 := by
  rw [hr, fblDecodingError_shannon]

/-- For $n > 0$, $N > 0$, and positive per-channel SNRs,
`PaperLib.InformationTheory.fblDecodingError` is strictly increasing in the coding rate. -/
theorem strictMono_fblDecodingError_rate {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j) :
    StrictMono (fblDecodingError blocklength snr) := fun _ _ hlt ↦
  ProbabilityTheory.strictAnti_gaussianQ (strictAnti_fblNormalArg_rate hn hN hsnr hlt)

/-- Below the Shannon sum capacity, `PaperLib.InformationTheory.fblDecodingError` is strictly
decreasing in blocklength on $(0, \infty)$. -/
theorem strictAntiOn_fblDecodingError_blocklength_of_lt_shannon {n : ℕ} {snr : Fin n → ℝ}
    {rate : ℝ} (hn : 0 < n) (hsnr : ∀ j, 0 < snr j)
    (hr : rate < ∑ j, Real.logb 2 (1 + snr j)) :
    StrictAntiOn (fun blocklength ↦ fblDecodingError blocklength snr rate) (Set.Ioi 0) :=
  fun _ hN₁ _ hN₂ hlt ↦ ProbabilityTheory.strictAnti_gaussianQ
    (strictMonoOn_fblNormalArg_blocklength_of_lt_shannon hn hsnr hr hN₁ hN₂ hlt)

/-- Above the Shannon sum capacity, `PaperLib.InformationTheory.fblDecodingError` is strictly
increasing in blocklength on $(0, \infty)$. -/
theorem strictMonoOn_fblDecodingError_blocklength_of_gt_shannon {n : ℕ} {snr : Fin n → ℝ}
    {rate : ℝ} (hn : 0 < n) (hsnr : ∀ j, 0 < snr j)
    (hr : ∑ j, Real.logb 2 (1 + snr j) < rate) :
    StrictMonoOn (fun blocklength ↦ fblDecodingError blocklength snr rate) (Set.Ioi 0) :=
  fun _ hN₁ _ hN₂ hlt ↦ ProbabilityTheory.strictAnti_gaussianQ
    (strictAntiOn_fblNormalArg_blocklength_of_gt_shannon hn hsnr hr hN₁ hN₂ hlt)

private lemma fblNormalArg_pos_of_fblDecodingError_lt_half {n : ℕ} {blocklength : ℝ}
    {snr : Fin n → ℝ} {rate : ℝ} (h : fblDecodingError blocklength snr rate < 1 / 2) :
    0 < fblNormalArg blocklength snr rate := by
  by_contra hle
  have hge : 1 / 2 ≤ fblDecodingError blocklength snr rate := by
    rw [fblDecodingError_def, ← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ.antitone (not_lt.mp hle)
  exact h.not_ge hge

end DecodingError

/-! ### Quantile Inversion and Achievable Rate -/

section AchievableRate

/-- Normal-approximation achievable rate $R^*(N, \boldsymbol{\gamma}, \varepsilon)$ at
blocklength $N$, per-channel SNR profile $\boldsymbol{\gamma}$, and target decoding error
probability $\varepsilon \in (0, 1)$, inverting $\varepsilon(N, \boldsymbol{\gamma}, R) =
\varepsilon$. -/
def fblAchievableRate {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (eps : ℝ) : ℝ :=
  ∑ j, (Real.logb 2 (1 + snr j) -
    Real.sqrt (channelDispersion (snr j) / blocklength) *
      (-((ProbabilityTheory.gaussianReal 0 1).quantile eps)) / Real.log 2)

/-- Defining formula for `PaperLib.InformationTheory.fblAchievableRate`. -/
theorem fblAchievableRate_def {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (eps : ℝ) :
    fblAchievableRate blocklength snr eps =
      ∑ j, (Real.logb 2 (1 + snr j) -
        Real.sqrt (channelDispersion (snr j) / blocklength) *
          (-((ProbabilityTheory.gaussianReal 0 1).quantile eps)) / Real.log 2) := by
  rfl

/-- Homogeneous-SNR reduction of `PaperLib.InformationTheory.fblAchievableRate`. -/
theorem fblAchievableRate_const (n : ℕ) (blocklength γ eps : ℝ) :
    fblAchievableRate blocklength (fun _ : Fin n ↦ γ) eps =
      (n : ℝ) * (Real.logb 2 (1 + γ) -
        Real.sqrt (channelDispersion γ / blocklength) *
          (-((ProbabilityTheory.gaussianReal 0 1).quantile eps)) / Real.log 2) := by
  rw [fblAchievableRate_def]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- At target error probability $1 / 2$, the normal-approximation achievable rate coincides with
the Shannon sum capacity. -/
@[grind =]
theorem fblAchievableRate_half {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) :
    fblAchievableRate blocklength snr (1 / 2) = ∑ j, Real.logb 2 (1 + snr j) := by
  rw [fblAchievableRate_def]
  simp only [ProbabilityTheory.quantile_gaussianReal_zero_one_half]
  simp

private lemma fblNormalArg_fblAchievableRate {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    (eps : ℝ) (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j) :
    fblNormalArg blocklength snr (fblAchievableRate blocklength snr eps) =
      -((ProbabilityTheory.gaussianReal 0 1).quantile eps) := by
  set z : ℝ := -((ProbabilityTheory.gaussianReal 0 1).quantile eps)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hden : ∑ j, Real.sqrt (channelDispersion (snr j) / blocklength) ≠ 0 :=
    (sum_sqrt_channelDispersion_div_pos hn hN hsnr).ne'
  have hdiff : ∑ j, Real.logb 2 (1 + snr j) - fblAchievableRate blocklength snr eps =
      (∑ j, Real.sqrt (channelDispersion (snr j) / blocklength)) * z / Real.log 2 := by
    rw [fblAchievableRate_def, ← Finset.sum_sub_distrib]
    simp only [sub_sub_cancel]
    rw [← Finset.sum_div, ← Finset.sum_mul]
  rw [fblNormalArg_eq_logb (fblAchievableRate blocklength snr eps) hN hsnr, hdiff]
  field_simp [hlog2, hden]

/-- Evaluating `PaperLib.InformationTheory.fblDecodingError` at
`PaperLib.InformationTheory.fblAchievableRate` recovers the target error probability
$\varepsilon \in (0, 1)$. -/
theorem fblDecodingError_fblAchievableRate {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    {eps : ℝ} (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j)
    (heps0 : 0 < eps) (heps1 : eps < 1) :
    fblDecodingError blocklength snr (fblAchievableRate blocklength snr eps) = eps := by
  rw [fblDecodingError_def, fblNormalArg_fblAchievableRate eps hn hN hsnr]
  exact ProbabilityTheory.gaussianQ_neg_quantile_gaussianReal ⟨heps0, heps1⟩

/-- Evaluating `PaperLib.InformationTheory.fblAchievableRate` at
`PaperLib.InformationTheory.fblDecodingError` recovers the coding rate $R$. -/
theorem fblAchievableRate_fblDecodingError {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    (rate : ℝ) (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j) :
    fblAchievableRate blocklength snr (fblDecodingError blocklength snr rate) = rate := by
  apply (strictMono_fblDecodingError_rate hn hN hsnr).injective
  exact fblDecodingError_fblAchievableRate hn hN hsnr (fblDecodingError_pos blocklength snr rate)
    (fblDecodingError_lt_one blocklength snr rate)

/-- Non-strict threshold equivalence between decoding error $\varepsilon(N, \boldsymbol{\gamma}, R)
\le \varepsilon$ and rate feasibility $R \le R^*(N, \boldsymbol{\gamma}, \varepsilon)$. -/
theorem fblDecodingError_le_iff_le_fblAchievableRate {n : ℕ} {blocklength : ℝ}
    {snr : Fin n → ℝ} {rate eps : ℝ} (hn : 0 < n) (hN : 0 < blocklength)
    (hsnr : ∀ j, 0 < snr j) (heps0 : 0 < eps) (heps1 : eps < 1) :
    fblDecodingError blocklength snr rate ≤ eps ↔
      rate ≤ fblAchievableRate blocklength snr eps := by
  nth_rw 1 [← fblDecodingError_fblAchievableRate hn hN hsnr heps0 heps1]
  exact (strictMono_fblDecodingError_rate hn hN hsnr).le_iff_le

/-- Strict threshold equivalence between decoding error $\varepsilon(N, \boldsymbol{\gamma}, R) <
\varepsilon$ and strict rate feasibility $R < R^*(N, \boldsymbol{\gamma}, \varepsilon)$. -/
theorem fblDecodingError_lt_iff_lt_fblAchievableRate {n : ℕ} {blocklength : ℝ}
    {snr : Fin n → ℝ} {rate eps : ℝ} (hn : 0 < n) (hN : 0 < blocklength)
    (hsnr : ∀ j, 0 < snr j) (heps0 : 0 < eps) (heps1 : eps < 1) :
    fblDecodingError blocklength snr rate < eps ↔
      rate < fblAchievableRate blocklength snr eps := by
  nth_rw 1 [← fblDecodingError_fblAchievableRate hn hN hsnr heps0 heps1]
  exact (strictMono_fblDecodingError_rate hn hN hsnr).lt_iff_lt

/-- For target error probability $\varepsilon \in (0, 1/2)$, the normal-approximation achievable
rate is strictly smaller than the Shannon sum capacity. -/
theorem fblAchievableRate_lt_shannon_of_lt_half {n : ℕ} {blocklength : ℝ}
    {snr : Fin n → ℝ} {eps : ℝ} (hn : 0 < n) (hN : 0 < blocklength)
    (hsnr : ∀ j, 0 < snr j) (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    fblAchievableRate blocklength snr eps < ∑ j, Real.logb 2 (1 + snr j) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq_pos : 0 < -((ProbabilityTheory.gaussianReal 0 1).quantile eps) :=
    neg_pos.mpr (ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero ⟨heps0, heps1⟩)
  have hpen : ∀ j, 0 < Real.sqrt (channelDispersion (snr j) / blocklength) *
      (-((ProbabilityTheory.gaussianReal 0 1).quantile eps)) / Real.log 2 := fun j ↦
    div_pos (mul_pos (Real.sqrt_pos.mpr (div_pos (channelDispersion_pos (hsnr j)) hN)) hq_pos)
      hlog2
  rw [fblAchievableRate_def]
  exact Finset.sum_lt_sum (fun j _ ↦ sub_le_self _ (hpen j).le)
    ⟨⟨0, hn⟩, Finset.mem_univ _, sub_lt_self _ (hpen ⟨0, hn⟩)⟩

/-- Whenever the normalized quantile backoff $-Q^{-1}(\varepsilon)$ does not exceed
$\sqrt{N}\log(1 + \gamma_j)$ on every coordinate, the normal-approximation achievable rate is
strictly positive. -/
theorem fblAchievableRate_pos_of_small {n : ℕ} {blocklength : ℝ}
    {snr : Fin n → ℝ} {eps : ℝ} (hn : 0 < n) (hN : 0 < blocklength)
    (hsnr : ∀ j, 0 < snr j)
    (hsmall : ∀ j, -((ProbabilityTheory.gaussianReal 0 1).quantile eps) ≤
      Real.sqrt blocklength * Real.log (1 + snr j)) :
    0 < fblAchievableRate blocklength snr eps := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrtN : 0 < Real.sqrt blocklength := Real.sqrt_pos.mpr hN
  rw [fblAchievableRate_def]
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  have hlogj : 0 < Real.log (1 + snr j) := Real.log_pos (by linarith [hsnr j])
  have hVj_lt : Real.sqrt (channelDispersion (snr j) / blocklength) <
      1 / Real.sqrt blocklength := by
    rw [Real.sqrt_div (channelDispersion_nonneg (hsnr j).le)]
    refine div_lt_div_of_pos_right ?_ hsqrtN
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (channelDispersion_nonneg (hsnr j).le)
      (channelDispersion_lt_one (hsnr j))
  have hpen_lt : Real.sqrt (channelDispersion (snr j) / blocklength) *
      (-((ProbabilityTheory.gaussianReal 0 1).quantile eps)) < Real.log (1 + snr j) := by
    set z : ℝ := -((ProbabilityTheory.gaussianReal 0 1).quantile eps)
    by_cases hz : 0 < z
    · calc Real.sqrt (channelDispersion (snr j) / blocklength) * z
          < (1 / Real.sqrt blocklength) * z := mul_lt_mul_of_pos_right hVj_lt hz
        _ ≤ (1 / Real.sqrt blocklength) * (Real.sqrt blocklength * Real.log (1 + snr j)) :=
            mul_le_mul_of_nonneg_left (hsmall j) (by positivity)
        _ = Real.log (1 + snr j) := by field_simp [hsqrtN.ne']
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (not_lt.mp hz)).trans_lt hlogj
  have hdiv : Real.sqrt (channelDispersion (snr j) / blocklength) *
      (-((ProbabilityTheory.gaussianReal 0 1).quantile eps)) / Real.log 2 <
      Real.logb 2 (1 + snr j) := by
    rw [Real.logb]
    exact div_lt_div_of_pos_right hpen_lt hlog2
  linarith

/-- Exact characterization of positivity of `PaperLib.InformationTheory.fblAchievableRate` in terms
of the zero-rate decoding error probability. -/
theorem zero_lt_fblAchievableRate_iff {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ} {eps : ℝ}
    (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j)
    (heps0 : 0 < eps) (heps1 : eps < 1) :
    0 < fblAchievableRate blocklength snr eps ↔ fblDecodingError blocklength snr 0 < eps :=
  (fblDecodingError_lt_iff_lt_fblAchievableRate hn hN hsnr heps0 heps1).symm

end AchievableRate

/-! ### SNR Monotonicity and Strict Concavity -/

section SNRConcavity

private lemma fblNormalArgScalar_eq_mul_div_sqrt (blocklength rate : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    fblNormalArgScalar blocklength γ rate =
      Real.sqrt blocklength * ((1 + γ) * (Real.log (1 + γ) - rate * Real.log 2) /
        Real.sqrt (γ * (γ + 2))) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hsqrtV : Real.sqrt (channelDispersion γ) = Real.sqrt (γ * (γ + 2)) / (1 + γ) := by
    rw [channelDispersion_eq_div h1γ.ne', Real.sqrt_div (by positivity), Real.sqrt_sq h1γ.le]
  rw [fblNormalArgScalar_def, hsqrtV, div_div_eq_mul_div, ← mul_div_assoc]
  congr 1
  ring

private lemma hasDerivAt_quad_mul (γ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * (x + 2)) (2 * (1 + γ)) γ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x + 2) 1 γ := by
    simpa using (hasDerivAt_id' γ).add_const 2
  exact ((hasDerivAt_id' γ).fun_mul h1).congr_deriv (by ring)

/-- First derivative of `γ ↦ fblNormalArgScalar blocklength γ rate` with respect to SNR
$\gamma > 0$. -/
theorem hasDerivAt_fblNormalArgScalar_snr (blocklength rate : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun x ↦ fblNormalArgScalar blocklength x rate)
      (Real.sqrt blocklength * (γ * (γ + 2) - Real.log (1 + γ) + rate * Real.log 2) /
        (γ * (γ + 2) * Real.sqrt (γ * (γ + 2)))) γ := by
  have h1γ : 0 < 1 + γ := by linarith
  have hq_pos : 0 < γ * (γ + 2) := by positivity
  set s : ℝ := Real.sqrt (γ * (γ + 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
  have hs_sq : s ^ 2 = γ * (γ + 2) := Real.sq_sqrt hq_pos.le
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 γ := by
    simpa using (hasDerivAt_id' γ).const_add 1
  have hC : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - rate * Real.log 2) (1 / (1 + γ)) γ := by
    simpa using (h1.log h1γ.ne').sub_const (rate * Real.log 2)
  have hA : HasDerivAt (fun x : ℝ ↦ (1 + x) * (Real.log (1 + x) - rate * Real.log 2))
      (Real.log (1 + γ) - rate * Real.log 2 + 1) γ := by
    refine (h1.fun_mul hC).congr_deriv ?_
    field_simp [h1γ.ne']
  have hs_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x * (x + 2))) ((1 + γ) / s) γ := by
    refine (HasDerivAt.sqrt (hasDerivAt_quad_mul γ) hq_pos.ne').congr_deriv ?_
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs_pos.ne') hs_pos.ne']
    ring
  have hquot : HasDerivAt (fun x : ℝ ↦ (1 + x) * (Real.log (1 + x) - rate * Real.log 2) /
      Real.sqrt (x * (x + 2)))
      ((γ * (γ + 2) - Real.log (1 + γ) + rate * Real.log 2) / (γ * (γ + 2) * s)) γ := by
    refine (hA.fun_div hs_d hs_pos.ne').congr_deriv ?_
    rw [div_eq_div_iff (pow_ne_zero 2 hs_pos.ne') (mul_ne_zero hq_pos.ne' hs_pos.ne')]
    have hsq_id : γ * (γ + 2) = (1 + γ) ^ 2 - 1 := by ring
    have hclear : ((Real.log (1 + γ) - rate * Real.log 2 + 1) * s -
        (1 + γ) * (Real.log (1 + γ) - rate * Real.log 2) * ((1 + γ) / s)) *
        (γ * (γ + 2) * s) =
        ((Real.log (1 + γ) - rate * Real.log 2 + 1) * s ^ 2 -
        (1 + γ) ^ 2 * (Real.log (1 + γ) - rate * Real.log 2) * (s / s)) * (γ * (γ + 2)) := by
      ring
    rw [hclear, div_self hs_pos.ne', hs_sq, hsq_id]
    ring
  have hev : (fun x : ℝ ↦ fblNormalArgScalar blocklength x rate) =ᶠ[𝓝 γ]
      fun x : ℝ ↦ Real.sqrt blocklength *
        ((1 + x) * (Real.log (1 + x) - rate * Real.log 2) / Real.sqrt (x * (x + 2))) := by
    filter_upwards [Ioi_mem_nhds hγ] with x hx
    exact fblNormalArgScalar_eq_mul_div_sqrt blocklength rate hx
  exact ((hquot.const_mul (Real.sqrt blocklength)).congr_of_eventuallyEq hev).congr_deriv
    (by ring)

/-- Second derivative of `γ ↦ fblNormalArgScalar blocklength γ rate` with respect to SNR
$\gamma > 0$. -/
theorem hasDerivAt_deriv_fblNormalArgScalar_snr (blocklength rate : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (deriv (fun x ↦ fblNormalArgScalar blocklength x rate))
      (Real.sqrt blocklength *
        (-(1 + γ) ^ 4 + 1 + 3 * (1 + γ) ^ 2 * Real.log (1 + γ) -
          3 * (1 + γ) ^ 2 * rate * Real.log 2) /
        ((1 + γ) * (γ * (γ + 2)) ^ 2 * Real.sqrt (γ * (γ + 2)))) γ := by
  have h1γ : 0 < 1 + γ := by linarith
  have hq_pos : 0 < γ * (γ + 2) := by positivity
  set s : ℝ := Real.sqrt (γ * (γ + 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
  have hs_sq : s ^ 2 = γ * (γ + 2) := Real.sq_sqrt hq_pos.le
  have hP : HasDerivAt (fun x : ℝ ↦ x * (x + 2) - Real.log (1 + x) + rate * Real.log 2)
      ((2 * (1 + γ) ^ 2 - 1) / (1 + γ)) γ := by
    have hlog_d : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + γ)) γ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 γ := by
        simpa using (hasDerivAt_id' γ).const_add 1
      simpa using h1.log h1γ.ne'
    refine (((hasDerivAt_quad_mul γ).fun_sub hlog_d).add_const (rate * Real.log 2)).congr_deriv ?_
    field_simp [h1γ.ne']
  have hs_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x * (x + 2))) ((1 + γ) / s) γ := by
    refine (HasDerivAt.sqrt (hasDerivAt_quad_mul γ) hq_pos.ne').congr_deriv ?_
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs_pos.ne') hs_pos.ne']
    ring
  have hden_d : HasDerivAt (fun x : ℝ ↦ x * (x + 2) * Real.sqrt (x * (x + 2)))
      (3 * (1 + γ) * s) γ := by
    refine ((hasDerivAt_quad_mul γ).fun_mul hs_d).congr_deriv ?_
    calc 2 * (1 + γ) * s + γ * (γ + 2) * ((1 + γ) / s)
        = 2 * (1 + γ) * s + s ^ 2 * ((1 + γ) / s) := by rw [← hs_sq]
      _ = 2 * (1 + γ) * s + s * (s * ((1 + γ) / s)) := by rw [sq, mul_assoc s s]
      _ = 2 * (1 + γ) * s + s * (1 + γ) := by rw [mul_div_cancel₀ _ hs_pos.ne']
      _ = 3 * (1 + γ) * s := by ring
  have hden_ne : γ * (γ + 2) * s ≠ 0 := mul_ne_zero hq_pos.ne' hs_pos.ne'
  have hquot : HasDerivAt
      (fun x : ℝ ↦ (x * (x + 2) - Real.log (1 + x) + rate * Real.log 2) /
        (x * (x + 2) * Real.sqrt (x * (x + 2))))
      ((-(1 + γ) ^ 4 + 1 + 3 * (1 + γ) ^ 2 * Real.log (1 + γ) -
          3 * (1 + γ) ^ 2 * rate * Real.log 2) /
        ((1 + γ) * (γ * (γ + 2)) ^ 2 * s)) γ := by
    refine (hP.fun_div hden_d hden_ne).congr_deriv ?_
    have hdn : ((1 + γ) * (γ * (γ + 2)) ^ 2 * s) ≠ 0 := by positivity
    rw [div_eq_div_iff (pow_ne_zero 2 hden_ne) hdn]
    have hq_id : γ * (γ + 2) = (1 + γ) ^ 2 - 1 := by ring
    have hclear : ((2 * (1 + γ) ^ 2 - 1) / (1 + γ) * (γ * (γ + 2) * s) -
        (γ * (γ + 2) - Real.log (1 + γ) + rate * Real.log 2) * (3 * (1 + γ) * s)) *
        ((1 + γ) * (γ * (γ + 2)) ^ 2 * s) =
        ((2 * (1 + γ) ^ 2 - 1) / (1 + γ) * (1 + γ)) * (γ * (γ + 2)) ^ 3 * s ^ 2 -
        (γ * (γ + 2) - Real.log (1 + γ) + rate * Real.log 2) * (3 * (1 + γ) ^ 2) *
          (γ * (γ + 2)) ^ 2 * s ^ 2 := by
      ring
    rw [hclear, div_mul_cancel₀ _ h1γ.ne', hq_id]
    ring
  have hev : deriv (fun x ↦ fblNormalArgScalar blocklength x rate) =ᶠ[𝓝 γ]
      fun x : ℝ ↦ Real.sqrt blocklength *
        ((x * (x + 2) - Real.log (1 + x) + rate * Real.log 2) /
          (x * (x + 2) * Real.sqrt (x * (x + 2)))) := by
    filter_upwards [Ioi_mem_nhds hγ] with x hx
    rw [(hasDerivAt_fblNormalArgScalar_snr blocklength rate hx).deriv]
    ring
  exact ((hquot.const_mul (Real.sqrt blocklength)).congr_of_eventuallyEq hev).congr_deriv
    (by ring)

private lemma snrQuarticPoly_neg {γ : ℝ} (hγ : 0 < γ) :
    -(1 + γ) ^ 4 + 1 + 3 * (1 + γ) ^ 2 * Real.log (1 + γ) < 0 := by
  let h : ℝ → ℝ := fun u ↦ -u ^ 4 + 1 + 3 * u ^ 2 * Real.log u
  have hh_deriv : ∀ u : ℝ, 0 < u → HasDerivAt h (-4 * u ^ 3 + 6 * u * Real.log u + 3 * u) u :=
    fun u hu ↦ by
      have ha : HasDerivAt (fun v : ℝ ↦ -v ^ 4 + 1) (-4 * u ^ 3) u := by
        simpa using ((hasDerivAt_pow 4 u).neg.add_const 1).congr_deriv (by ring)
      have hb : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2 * Real.log v) (6 * u * Real.log u + 3 * u) u := by
        have hsq : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2) (6 * u) u := by
          simpa using ((hasDerivAt_pow 2 u).const_mul 3).congr_deriv (by ring)
        refine (hsq.mul (Real.hasDerivAt_log hu.ne')).congr_deriv ?_
        field_simp [hu.ne']
      exact (ha.add hb).congr_deriv (by ring)
  have hcont : ContinuousOn h (Set.Ioi 0) :=
    fun u hu ↦ (hh_deriv u (Set.mem_Ioi.mp hu)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn h (Set.Ioi 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) hcont
      (fun u hu ↦ (hh_deriv u (by rwa [interior_Ioi] at hu)).hasDerivWithinAt) fun u hu ↦ ?_
    rw [interior_Ioi, Set.mem_Ioi] at hu
    have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
    have hquad : -4 * u ^ 2 + 6 * (u - 1) + 3 = -((2 * u - 3 / 2) ^ 2 + 3 / 4) := by ring
    have hneg_inner : -4 * u ^ 2 + 6 * Real.log u + 3 < 0 := by
      have hstep : -4 * u ^ 2 + 6 * Real.log u + 3 ≤ -4 * u ^ 2 + 6 * (u - 1) + 3 := by linarith
      rw [hquad] at hstep
      linarith [sq_nonneg (2 * u - 3 / 2)]
    rw [show -4 * u ^ 3 + 6 * u * Real.log u + 3 * u =
      u * (-4 * u ^ 2 + 6 * Real.log u + 3) by ring]
    exact mul_neg_of_pos_of_neg hu hneg_inner
  have h1 : h 1 = 0 := by simp [h]
  rw [← h1]
  exact hanti (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) (by linarith)

/-- For positive blocklength and nonnegative coding rate, `γ ↦ fblNormalArgScalar blocklength γ
rate` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_fblNormalArgScalar_snr {blocklength rate : ℝ} (hN : 0 < blocklength)
    (hr : 0 ≤ rate) :
    StrictMonoOn (fun γ ↦ fblNormalArgScalar blocklength γ rate) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun γ ↦ fblNormalArgScalar blocklength γ rate) (Set.Ioi 0) :=
    fun γ hγ ↦ (hasDerivAt_fblNormalArgScalar_snr blocklength rate hγ)
      |>.continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) hcont
    (fun γ hγ ↦ (hasDerivAt_fblNormalArgScalar_snr blocklength rate
      (by rwa [interior_Ioi] at hγ)).hasDerivWithinAt) fun γ hγ ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hγ
  have hlog_lt : Real.log (1 + γ) < γ * (γ + 2) := by
    have hle : Real.log (1 + γ) ≤ (1 + γ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    nlinarith
  have hrate_nonneg : 0 ≤ rate * Real.log 2 := mul_nonneg hr (Real.log_pos one_lt_two).le
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hN) (by linarith)) (by positivity)

/-- For positive blocklength and nonnegative coding rate, `γ ↦ fblNormalArgScalar blocklength γ
rate` is strictly concave on $(0, \infty)$. -/
theorem strictConcaveOn_fblNormalArgScalar_snr {blocklength rate : ℝ} (hN : 0 < blocklength)
    (hr : 0 ≤ rate) :
    StrictConcaveOn ℝ (Set.Ioi 0) (fun γ ↦ fblNormalArgScalar blocklength γ rate) := by
  have hcont : ContinuousOn (fun γ ↦ fblNormalArgScalar blocklength γ rate) (Set.Ioi 0) :=
    fun γ hγ ↦ (hasDerivAt_fblNormalArgScalar_snr blocklength rate hγ)
      |>.continuousAt.continuousWithinAt
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0) hcont fun γ hγ ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hγ
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (hasDerivAt_deriv_fblNormalArgScalar_snr blocklength rate hγ).deriv]
  have hq : -(1 + γ) ^ 4 + 1 + 3 * (1 + γ) ^ 2 * Real.log (1 + γ) < 0 := snrQuarticPoly_neg hγ
  have hr_nonneg : 0 ≤ 3 * (1 + γ) ^ 2 * rate * Real.log 2 := by
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    positivity
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hN) (by linarith)) (by positivity)

/-- For $n > 0$, positive blocklength, and nonnegative coding rate, the homogeneous-SNR decoding
error `γ ↦ fblDecodingError blocklength (fun _ ↦ γ) rate` is strictly decreasing in SNR on
$(0, \infty)$. -/
theorem strictAntiOn_fblDecodingError_const_snr {n : ℕ} {blocklength rate : ℝ}
    (hn : 0 < n) (hN : 0 < blocklength) (hr : 0 ≤ rate) :
    StrictAntiOn (fun γ ↦ fblDecodingError blocklength (fun _ : Fin n ↦ γ) rate)
      (Set.Ioi 0) := fun γ₁ hγ₁ γ₂ hγ₂ hlt ↦ by
  dsimp only
  rw [fblDecodingError_def, fblDecodingError_def, fblNormalArg_const hn, fblNormalArg_const hn]
  exact ProbabilityTheory.strictAnti_gaussianQ
    (strictMonoOn_fblNormalArgScalar_snr hN (div_nonneg hr (Nat.cast_nonneg n)) hγ₁ hγ₂ hlt)

end SNRConcavity

/-! ### Effective Throughput Strict Concavity -/

section EffectiveRateConcavity

/-- Normal-approximation effective throughput $T(N, \boldsymbol{\gamma}, R) =
R(1 - \varepsilon(N, \boldsymbol{\gamma}, R))$. -/
def fblEffectiveRate {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) : ℝ :=
  rate * (1 - fblDecodingError blocklength snr rate)

/-- Defining formula for `PaperLib.InformationTheory.fblEffectiveRate`. -/
theorem fblEffectiveRate_def {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) :
    fblEffectiveRate blocklength snr rate =
      rate * (1 - fblDecodingError blocklength snr rate) := by
  rfl

/-- At zero coding rate, the effective throughput vanishes. -/
@[simp, grind =]
theorem fblEffectiveRate_zero_rate {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) :
    fblEffectiveRate blocklength snr 0 = 0 := by
  simp [fblEffectiveRate_def]

private lemma hasDerivAt_fblDecodingError_rate {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ)
    (rate : ℝ) :
    HasDerivAt (fblDecodingError blocklength snr)
      ((Real.sqrt blocklength * Real.log 2 / ∑ j, Real.sqrt (channelDispersion (snr j))) *
        ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr rate)) rate := by
  have hcomp := (ProbabilityTheory.hasDerivAt_gaussianQ (fblNormalArg blocklength snr rate)).comp
    rate (hasDerivAt_fblNormalArg_rate blocklength snr rate)
  exact hcomp.congr_deriv (by ring)

private lemma hasDerivAt_affine_one_sub_fblDecodingError {n : ℕ} (blocklength : ℝ)
    (snr : Fin n → ℝ) (c rate : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r - c) * (1 - fblDecodingError blocklength snr r))
      ((1 - fblDecodingError blocklength snr rate) -
        (rate - c) * (Real.sqrt blocklength * Real.log 2 /
          ∑ j, Real.sqrt (channelDispersion (snr j))) *
          ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr rate)) rate := by
  have hsurv := (hasDerivAt_fblDecodingError_rate blocklength snr rate).const_sub 1
  have hrc : HasDerivAt (fun r : ℝ ↦ r - c) 1 rate := by
    simpa using (hasDerivAt_id' rate).sub_const c
  exact (hrc.fun_mul hsurv).congr_deriv (by ring)

private lemma hasDerivAt_deriv_affine_one_sub_fblDecodingError {n : ℕ} (blocklength : ℝ)
    (snr : Fin n → ℝ) (c rate : ℝ) :
    HasDerivAt (deriv (fun r : ℝ ↦ (r - c) * (1 - fblDecodingError blocklength snr r)))
      (-(Real.sqrt blocklength * Real.log 2 / ∑ j, Real.sqrt (channelDispersion (snr j))) *
        ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr rate) *
        (2 + (rate - c) * (Real.sqrt blocklength * Real.log 2 /
          ∑ j, Real.sqrt (channelDispersion (snr j))) *
          fblNormalArg blocklength snr rate)) rate := by
  set β : ℝ := Real.sqrt blocklength * Real.log 2 / ∑ j, Real.sqrt (channelDispersion (snr j))
  have hderiv_eq : deriv (fun r : ℝ ↦ (r - c) * (1 - fblDecodingError blocklength snr r)) =
      fun r : ℝ ↦ (1 - fblDecodingError blocklength snr r) -
        (r - c) * β * ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr r) :=
    funext fun r ↦ (hasDerivAt_affine_one_sub_fblDecodingError blocklength snr c r).deriv
  rw [hderiv_eq]
  have h1 := (hasDerivAt_fblDecodingError_rate blocklength snr rate).const_sub 1
  have hφ : HasDerivAt (fun r : ℝ ↦
      ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr r))
      (fblNormalArg blocklength snr rate * β *
        ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr rate)) rate := by
    have hcomp := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1
      (fblNormalArg blocklength snr rate)).comp rate
      (hasDerivAt_fblNormalArg_rate blocklength snr rate)
    simp only [sub_zero, NNReal.coe_one, div_one] at hcomp
    exact hcomp.congr_deriv (by ring)
  have hrcβ : HasDerivAt (fun r : ℝ ↦ (r - c) * β) β rate := by
    have hrc : HasDerivAt (fun r : ℝ ↦ r - c) 1 rate := by
      simpa using (hasDerivAt_id' rate).sub_const c
    simpa using hrc.mul_const β
  exact (h1.fun_sub (hrcβ.fun_mul hφ)).congr_deriv (by ring)

/-- First derivative of `rate ↦ fblEffectiveRate blocklength snr rate` with respect to coding
rate. -/
theorem hasDerivAt_fblEffectiveRate {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ) (rate : ℝ) :
    HasDerivAt (fblEffectiveRate blocklength snr)
      ((1 - fblDecodingError blocklength snr rate) -
        rate * (Real.sqrt blocklength * Real.log 2 /
          ∑ j, Real.sqrt (channelDispersion (snr j))) *
          ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr rate)) rate := by
  have heq : fblEffectiveRate blocklength snr =
      fun r : ℝ ↦ (r - 0) * (1 - fblDecodingError blocklength snr r) :=
    funext fun r ↦ by simp [fblEffectiveRate_def]
  rw [heq]
  simpa [sub_zero] using hasDerivAt_affine_one_sub_fblDecodingError blocklength snr 0 rate

/-- Second derivative of `rate ↦ fblEffectiveRate blocklength snr rate` with respect to coding
rate. -/
theorem hasDerivAt_deriv_fblEffectiveRate {n : ℕ} (blocklength : ℝ) (snr : Fin n → ℝ)
    (rate : ℝ) :
    HasDerivAt (deriv (fblEffectiveRate blocklength snr))
      (-(Real.sqrt blocklength * Real.log 2 / ∑ j, Real.sqrt (channelDispersion (snr j))) *
        ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr rate) *
        (2 + rate * (Real.sqrt blocklength * Real.log 2 /
          ∑ j, Real.sqrt (channelDispersion (snr j))) *
          fblNormalArg blocklength snr rate)) rate := by
  have heq : fblEffectiveRate blocklength snr =
      fun r : ℝ ↦ (r - 0) * (1 - fblDecodingError blocklength snr r) :=
    funext fun r ↦ by simp [fblEffectiveRate_def]
  rw [heq]
  simpa [sub_zero] using hasDerivAt_deriv_affine_one_sub_fblDecodingError blocklength snr 0 rate

/-- For $n > 0$, positive blocklength, positive per-channel SNRs, target error threshold
$\varepsilon_{\mathrm{th}} \in (0, 1/2)$, and $0 \le c < R^*(N, \boldsymbol{\gamma},
\varepsilon_{\mathrm{th}})$, the affine-weighted survival function
$R \mapsto (R - c)(1 - \varepsilon(N, \boldsymbol{\gamma}, R))$ is strictly concave on
$(c, R^*(N, \boldsymbol{\gamma}, \varepsilon_{\mathrm{th}}))$. -/
theorem strictConcaveOn_affine_one_sub_fblDecodingError {n : ℕ} {blocklength : ℝ}
    {snr : Fin n → ℝ} {epsTh c : ℝ} (hn : 0 < n) (hN : 0 < blocklength)
    (hsnr : ∀ j, 0 < snr j) (heps0 : 0 < epsTh) (heps1 : epsTh < 1 / 2)
    (hc0 : 0 ≤ c) (hc_lt : c < fblAchievableRate blocklength snr epsTh) :
    StrictConcaveOn ℝ (Set.Ioo c (fblAchievableRate blocklength snr epsTh))
      (fun r ↦ (r - c) * (1 - fblDecodingError blocklength snr r)) := by
  set R : ℝ := fblAchievableRate blocklength snr epsTh
  set L : ℝ := R - c
  have hL : 0 < L := sub_pos.mpr hc_lt
  let φ : ℝ → ℝ := fun r ↦ (r - c) * (1 - fblDecodingError blocklength snr r)
  let g : ℝ → ℝ := φ ∘ fun u : ℝ ↦ c + u * L
  have hlin : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ c + u * L) L t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).mul_const L).const_add c
  have hg1 : ∀ t : ℝ, HasDerivAt g
      (((1 - fblDecodingError blocklength snr (c + t * L)) -
        ((c + t * L) - c) * (Real.sqrt blocklength * Real.log 2 /
          ∑ j, Real.sqrt (channelDispersion (snr j))) *
          ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr (c + t * L))) * L)
      t := fun t ↦
    (hasDerivAt_affine_one_sub_fblDecodingError blocklength snr c (c + t * L)).comp t (hlin t)
  have hderiv_g : deriv g = fun t : ℝ ↦ (deriv φ ∘ fun u : ℝ ↦ c + u * L) t * L :=
    funext fun t ↦ by
      rw [(hg1 t).deriv, Function.comp_apply,
        (hasDerivAt_affine_one_sub_fblDecodingError blocklength snr c (c + t * L)).deriv]
  have hg2 : ∀ t : ℝ, HasDerivAt (deriv g)
      ((-(Real.sqrt blocklength * Real.log 2 / ∑ j, Real.sqrt (channelDispersion (snr j))) *
        ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr (c + t * L)) *
        (2 + ((c + t * L) - c) * (Real.sqrt blocklength * Real.log 2 /
          ∑ j, Real.sqrt (channelDispersion (snr j))) *
          fblNormalArg blocklength snr (c + t * L))) * L * L) t := fun t ↦ by
    rw [hderiv_g]
    exact ((hasDerivAt_deriv_affine_one_sub_fblDecodingError blocklength snr c (c + t * L)).comp
      t (hlin t)).mul_const L
  have hg_cont : ContinuousOn g (Set.Ioo 0 1) :=
    fun t _ ↦ (hg1 t).continuousAt.continuousWithinAt
  have hg_conc : StrictConcaveOn ℝ (Set.Ioo 0 1) g := by
    refine strictConcaveOn_of_deriv2_neg (convex_Ioo 0 1) hg_cont fun t ht ↦ ?_
    rw [interior_Ioo, Set.mem_Ioo] at ht
    rw [Function.iterate_succ_apply', Function.iterate_one, (hg2 t).deriv]
    have hr_mem : c + t * L ∈ Set.Ioo c R := by
      refine ⟨by linarith [mul_pos ht.1 hL], ?_⟩
      have hmul : t * L < 1 * L := mul_lt_mul_of_pos_right ht.2 hL
      linarith [show c + L = R by simp [L]]
    have hr0 : c + t * L ∈ Set.Ioo 0 R := Set.Ioo_subset_Ioo_left hc0 hr_mem
    have hβ : 0 < Real.sqrt blocklength * Real.log 2 /
        ∑ j, Real.sqrt (channelDispersion (snr j)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hN) (Real.log_pos one_lt_two))
        (sum_sqrt_channelDispersion_pos hn hsnr)
    have hφ : 0 < ProbabilityTheory.gaussianPDFReal 0 1
        (fblNormalArg blocklength snr (c + t * L)) :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero
    have herr_lt : fblDecodingError blocklength snr (c + t * L) < 1 / 2 :=
      ((fblDecodingError_lt_iff_lt_fblAchievableRate hn hN hsnr heps0 (by linarith)).mpr
        hr0.2).trans heps1
    have harg_pos : 0 < fblNormalArg blocklength snr (c + t * L) :=
      fblNormalArg_pos_of_fblDecodingError_lt_half herr_lt
    have hrc_pos : 0 < (c + t * L) - c := sub_pos.mpr hr_mem.1
    have hfactor : 0 < 2 + ((c + t * L) - c) * (Real.sqrt blocklength * Real.log 2 /
        ∑ j, Real.sqrt (channelDispersion (snr j))) *
        fblNormalArg blocklength snr (c + t * L) := by
      positivity
    have hneg2 : (-(Real.sqrt blocklength * Real.log 2 /
        ∑ j, Real.sqrt (channelDispersion (snr j))) *
        ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr (c + t * L)) *
        (2 + ((c + t * L) - c) * (Real.sqrt blocklength * Real.log 2 /
          ∑ j, Real.sqrt (channelDispersion (snr j))) *
          fblNormalArg blocklength snr (c + t * L))) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) hφ) hfactor
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg2 hL) hL
  refine ⟨convex_Ioo c R, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  set tx : ℝ := (x - c) / L
  set ty : ℝ := (y - c) / L
  have htx : tx ∈ Set.Ioo 0 1 := ⟨div_pos (sub_pos.mpr hx.1) hL,
    (div_lt_one hL).mpr (by linarith [hx.2, show c + L = R by simp [L]])⟩
  have hty : ty ∈ Set.Ioo 0 1 := ⟨div_pos (sub_pos.mpr hy.1) hL,
    (div_lt_one hL).mpr (by linarith [hy.2, show c + L = R by simp [L]])⟩
  have htxy : tx ≠ ty := by
    intro heq
    apply hxy
    have h1 : c + tx * L = c + ty * L := by rw [heq]
    dsimp only [tx, ty] at h1
    rwa [div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne', add_sub_cancel, add_sub_cancel] at h1
  have hx_eq : c + tx * L = x := by
    dsimp only [tx]
    rw [div_mul_cancel₀ _ hL.ne', add_sub_cancel]
  have hy_eq : c + ty * L = y := by
    dsimp only [ty]
    rw [div_mul_cancel₀ _ hL.ne', add_sub_cancel]
  have hmid_eq : c + (a * tx + b * ty) * L = a * x + b * y := by
    calc c + (a * tx + b * ty) * L
        = (a + b) * c + a * (tx * L) + b * (ty * L) := by rw [hab]; ring
      _ = a * (c + tx * L) + b * (c + ty * L) := by ring
      _ = a * x + b * y := by rw [hx_eq, hy_eq]
  have hconc := hg_conc.2 htx hty htxy ha hb hab
  simp only [smul_eq_mul, g, Function.comp_apply, φ, hx_eq, hy_eq, hmid_eq] at hconc
  exact hconc

/-- For $n > 0$, positive blocklength, positive per-channel SNRs, and target error threshold
$\varepsilon_{\mathrm{th}} \in (0, 1/2)$, the effective throughput
`PaperLib.InformationTheory.fblEffectiveRate blocklength snr` is strictly concave on
$(0, R^*(N, \boldsymbol{\gamma}, \varepsilon_{\mathrm{th}}))$. -/
theorem strictConcaveOn_fblEffectiveRate {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    {epsTh : ℝ} (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j)
    (heps0 : 0 < epsTh) (heps1 : epsTh < 1 / 2) :
    StrictConcaveOn ℝ (Set.Ioo 0 (fblAchievableRate blocklength snr epsTh))
      (fblEffectiveRate blocklength snr) := by
  by_cases hpos : 0 < fblAchievableRate blocklength snr epsTh
  · have h := strictConcaveOn_affine_one_sub_fblDecodingError hn hN hsnr heps0 heps1 le_rfl hpos
    have heq : fblEffectiveRate blocklength snr =
        fun r : ℝ ↦ (r - 0) * (1 - fblDecodingError blocklength snr r) :=
      funext fun r ↦ by simp [fblEffectiveRate_def]
    rwa [heq]
  · have hemp : Set.Ioo (0 : ℝ) (fblAchievableRate blocklength snr epsTh) = ∅ :=
      Set.Ioo_eq_empty hpos
    rw [hemp]
    exact ⟨convex_empty, by simp⟩

/-- For $n > 0$, positive blocklength, positive per-channel SNRs, and target error threshold
$\varepsilon_{\mathrm{th}} \in (0, 1/2)$, the survival probability
$R \mapsto 1 - \varepsilon(N, \boldsymbol{\gamma}, R)$ is strictly concave on
$(0, R^*(N, \boldsymbol{\gamma}, \varepsilon_{\mathrm{th}}))$. -/
theorem strictConcaveOn_one_sub_fblDecodingError {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    {epsTh : ℝ} (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j)
    (heps0 : 0 < epsTh) (heps1 : epsTh < 1 / 2) :
    StrictConcaveOn ℝ (Set.Ioo 0 (fblAchievableRate blocklength snr epsTh))
      (fun r ↦ 1 - fblDecodingError blocklength snr r) := by
  set β : ℝ := Real.sqrt blocklength * Real.log 2 / ∑ j, Real.sqrt (channelDispersion (snr j))
  have hderiv_eq : deriv (fun r : ℝ ↦ 1 - fblDecodingError blocklength snr r) =
      fun r : ℝ ↦
        -(β * ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr r)) :=
    funext fun r ↦ ((hasDerivAt_fblDecodingError_rate blocklength snr r).const_sub 1).deriv
  have hderiv2 : ∀ r : ℝ,
      HasDerivAt (deriv (fun r : ℝ ↦ 1 - fblDecodingError blocklength snr r))
        (-(β ^ 2 * fblNormalArg blocklength snr r *
          ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr r))) r := fun r ↦ by
    rw [hderiv_eq]
    have hφ : HasDerivAt (fun x : ℝ ↦
        ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr x))
        (fblNormalArg blocklength snr r * β *
          ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr r)) r := by
      have hcomp := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1
        (fblNormalArg blocklength snr r)).comp r
        (hasDerivAt_fblNormalArg_rate blocklength snr r)
      simp only [sub_zero, NNReal.coe_one, div_one] at hcomp
      exact hcomp.congr_deriv (by ring)
    exact (hφ.const_mul β).neg.congr_deriv (by ring)
  have hcont : ContinuousOn (fun r : ℝ ↦ 1 - fblDecodingError blocklength snr r)
      (Set.Ioo 0 (fblAchievableRate blocklength snr epsTh)) := fun r _ ↦
    ((hasDerivAt_fblDecodingError_rate blocklength snr r).const_sub
      1).continuousAt.continuousWithinAt
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo 0 _) hcont fun r hr ↦ ?_
  rw [interior_Ioo, Set.mem_Ioo] at hr
  rw [Function.iterate_succ_apply', Function.iterate_one, (hderiv2 r).deriv]
  have hβ : 0 < β := div_pos (mul_pos (Real.sqrt_pos.mpr hN) (Real.log_pos one_lt_two))
    (sum_sqrt_channelDispersion_pos hn hsnr)
  have hφ : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (fblNormalArg blocklength snr r) :=
    ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero
  have herr_lt : fblDecodingError blocklength snr r < 1 / 2 :=
    ((fblDecodingError_lt_iff_lt_fblAchievableRate hn hN hsnr heps0 (by linarith)).mpr hr.2).trans
      heps1
  exact neg_lt_zero.mpr (mul_pos (mul_pos (sq_pos_of_pos hβ)
    (fblNormalArg_pos_of_fblDecodingError_lt_half herr_lt)) hφ)

/-- For $n > 0$, positive blocklength, positive per-channel SNRs, and target error threshold
$\varepsilon_{\mathrm{th}} \in (0, 1/2)$, the survival probability
$R \mapsto 1 - \varepsilon(N, \boldsymbol{\gamma}, R)$ is concave on
$(0, R^*(N, \boldsymbol{\gamma}, \varepsilon_{\mathrm{th}}))$. -/
theorem concaveOn_one_sub_fblDecodingError {n : ℕ} {blocklength : ℝ} {snr : Fin n → ℝ}
    {epsTh : ℝ} (hn : 0 < n) (hN : 0 < blocklength) (hsnr : ∀ j, 0 < snr j)
    (heps0 : 0 < epsTh) (heps1 : epsTh < 1 / 2) :
    ConcaveOn ℝ (Set.Ioo 0 (fblAchievableRate blocklength snr epsTh))
      (fun r ↦ 1 - fblDecodingError blocklength snr r) :=
  (strictConcaveOn_one_sub_fblDecodingError hn hN hsnr heps0 heps1).concaveOn

end EffectiveRateConcavity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positivity of `PaperLib.InformationTheory.fblAchievableRate` on the two-channel witness
$N = 100$, $\boldsymbol{\gamma} = (3, 3)$, $\varepsilon_{\mathrm{th}} = 1 / 4$. -/
theorem fblAchievableRate_witness_fin2_pos :
    0 < fblAchievableRate 100 ![3, 3] (1 / 4) := by
  have hsnr : ∀ j : Fin 2, 0 < (![3, 3] : Fin 2 → ℝ) j :=
    fun j ↦ by fin_cases j <;> norm_num
  have hq_lt : -((ProbabilityTheory.gaussianReal 0 1).quantile (1 / 4)) < 2 := by
    apply ProbabilityTheory.strictAnti_gaussianQ.lt_iff_gt.mp
    rw [ProbabilityTheory.gaussianQ_neg_quantile_gaussianReal ⟨by norm_num, by norm_num⟩]
    have hq2 := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 2) (by norm_num)
    have hexp2 : Real.exp (-((2 : ℝ) ^ 2) / 2) < 1 / 2 := by
      have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hexp_eq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have he2 : (2 : ℝ) < Real.exp 2 := by
        rw [hexp_eq]
        nlinarith
      rw [show -((2 : ℝ) ^ 2) / 2 = -(2 : ℝ) by norm_num, Real.exp_neg, one_div]
      exact inv_strictAnti₀ two_pos he2
    linarith
  refine fblAchievableRate_pos_of_small (by norm_num) (by norm_num) hsnr fun j ↦ ?_
  have hj : (![3, 3] : Fin 2 → ℝ) j = 3 := by fin_cases j <;> rfl
  rw [hj]
  have hsqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog4 : (2 : ℝ) < 10 * Real.log (1 + 3) := by
    have h4 : Real.log (1 + 3) = 2 * Real.log 2 := by
      rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h4]
    linarith [Real.log_two_gt_d9]
  rw [hsqrt100]
  exact hq_lt.le.trans hlog4.le

/-- Non-vacuity witness for strict concavity of `PaperLib.InformationTheory.fblEffectiveRate`: at
$n = 2$, $N = 100$, $\boldsymbol{\gamma} = (3, 3)$, and $\varepsilon_{\mathrm{th}} = 1 / 4$, all
regularity and threshold hypotheses hold, $(0, R^*(100, (3, 3), 1/4))$ is nonempty, and
`fblEffectiveRate` is strictly concave on that interval. -/
theorem exists_fbl_witness_fin2 :
    ∃ (blocklength : ℝ) (snr : Fin 2 → ℝ) (epsTh : ℝ),
      0 < blocklength ∧ (∀ j, 0 < snr j) ∧ 0 < epsTh ∧ epsTh < 1 / 2 ∧
        0 < fblAchievableRate blocklength snr epsTh ∧
        StrictConcaveOn ℝ (Set.Ioo 0 (fblAchievableRate blocklength snr epsTh))
          (fblEffectiveRate blocklength snr) := by
  have hsnr : ∀ j : Fin 2, 0 < (![3, 3] : Fin 2 → ℝ) j :=
    fun j ↦ by fin_cases j <;> norm_num
  exact ⟨100, ![3, 3], 1 / 4, by norm_num, hsnr, by norm_num, by norm_num,
    fblAchievableRate_witness_fin2_pos,
    strictConcaveOn_fblEffectiveRate (by norm_num) (by norm_num) hsnr (by norm_num) (by norm_num)⟩

/-- Sharpness witness for heterogeneous multi-channel SNR: increasing the weak antenna SNR from
$1 / 1000$ to $1 / 100$ while holding the strong antenna at $1000$ strictly decreases
`PaperLib.InformationTheory.fblNormalArg` at $N = 1, R = 0$. -/
theorem not_monotone_fblNormalArg_heterogeneous_fin2 :
    fblNormalArg 1 ![1000, 1 / 100] 0 < fblNormalArg 1 ![1000, 1 / 1000] 0 := by
  set L : ℝ := Real.log (1 + 1000) with hL_def
  set a₁ : ℝ := Real.log (1 + 1 / 1000) with ha₁_def
  set a₂ : ℝ := Real.log (1 + 1 / 100) with ha₂_def
  set s₀ : ℝ := Real.sqrt (channelDispersion 1000) with hs₀_def
  set b₁ : ℝ := Real.sqrt (channelDispersion (1 / 1000)) with hb₁_def
  set b₂ : ℝ := Real.sqrt (channelDispersion (1 / 100)) with hb₂_def
  have hlhs : fblNormalArg 1 ![1000, 1 / 100] 0 = (L + a₂) / (s₀ + b₂) := by
    simp [fblNormalArg_def, Fin.sum_univ_two, hL_def, ha₂_def, hs₀_def, hb₂_def]
  have hrhs : fblNormalArg 1 ![1000, 1 / 1000] 0 = (L + a₁) / (s₀ + b₁) := by
    simp [fblNormalArg_def, Fin.sum_univ_two, hL_def, ha₁_def, hs₀_def, hb₁_def]
  rw [hlhs, hrhs]
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (channelDispersion_pos (by norm_num))
  have hb₁_pos : 0 < b₁ := Real.sqrt_pos.mpr (channelDispersion_pos (by norm_num))
  have hb₂_pos : 0 < b₂ := Real.sqrt_pos.mpr (channelDispersion_pos (by norm_num))
  have ha₁_pos : 0 < a₁ := Real.log_pos (by norm_num)
  have ha₂_le : a₂ ≤ 1 / 100 := by
    simpa [ha₂_def] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 100)
  have hs₀_lt : s₀ < 1 := by
    rw [hs₀_def, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (channelDispersion_nonneg (by norm_num))
      (channelDispersion_lt_one (by norm_num))
  have hb₁_lt : b₁ < 1 / 20 := by
    rw [hb₁_def, show (1 / 20 : ℝ) = Real.sqrt ((1 / 20) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_lt_sqrt (channelDispersion_nonneg (by norm_num)) ?_
    rw [channelDispersion_eq_div (by norm_num)]
    norm_num
  have hb₂_gt : 1 / 8 < b₂ := by
    rw [hb₂_def, show (1 / 8 : ℝ) = Real.sqrt ((1 / 8) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [channelDispersion_eq_div (by norm_num)]
    norm_num
  have hL_gt : 1 < L := by
    rw [hL_def, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff_b : 3 / 40 < b₂ - b₁ := by linarith
  have hL_mul : 3 / 40 < L * (b₂ - b₁) := by nlinarith
  have ha₂_mul : a₂ * (s₀ + b₁) ≤ (1 / 100) * (1 + 1 / 20) := by
    have hpos1 : 0 ≤ s₀ + b₁ := by positivity
    have hpos2 : (0 : ℝ) ≤ 1 / 100 := by norm_num
    nlinarith
  have ha₁_mul : 0 < a₁ * (s₀ + b₂) := mul_pos ha₁_pos (by positivity)
  nlinarith

/-- Sharpness witness for the threshold restriction $\varepsilon_{\mathrm{th}} < 1 / 2$: at
$n = 1$, $N = 1$, $\boldsymbol{\gamma} = (3)$, and $\varepsilon_{\mathrm{th}} = Q(-4) > 1/2$,
there exist two rates $r_1 < r_2$ in $(0, R^*(1, (3), \varepsilon_{\mathrm{th}}))$ with
$\varepsilon(1, (3), r_1), \varepsilon(1, (3), r_2) > 1/2$ whose midpoint effective rate is strictly
less than the average of their endpoint effective rates, so `fblEffectiveRate` is not concave on
$(0, R^*(1, (3), \varepsilon_{\mathrm{th}}))$. -/
theorem not_concaveOn_fblEffectiveRate_gt_half :
    ∃ (blocklength : ℝ) (snr : Fin 1 → ℝ) (epsTh r₁ r₂ : ℝ),
      0 < blocklength ∧ (∀ j, 0 < snr j) ∧ 1 / 2 < epsTh ∧ epsTh < 1 ∧
        r₁ ∈ Set.Ioo 0 (fblAchievableRate blocklength snr epsTh) ∧
        r₂ ∈ Set.Ioo 0 (fblAchievableRate blocklength snr epsTh) ∧
        r₁ < r₂ ∧
        1 / 2 < fblDecodingError blocklength snr r₁ ∧
        1 / 2 < fblDecodingError blocklength snr r₂ ∧
        fblEffectiveRate blocklength snr ((r₁ + r₂) / 2) <
          (fblEffectiveRate blocklength snr r₁ + fblEffectiveRate blocklength snr r₂) / 2 ∧
        ¬ ConcaveOn ℝ (Set.Ioo 0 (fblAchievableRate blocklength snr epsTh))
          (fblEffectiveRate blocklength snr) := by
  set snr : Fin 1 → ℝ := ![3]
  set epsTh : ℝ := ProbabilityTheory.gaussianQ (-4)
  set sV3 : ℝ := Real.sqrt (channelDispersion 3)
  have hsV3_pos : 0 < sV3 := Real.sqrt_pos.mpr (channelDispersion_pos (by norm_num))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let rateOf : ℝ → ℝ := fun x ↦ Real.logb 2 4 - x * sV3 / Real.log 2
  set r₁ : ℝ := rateOf (-1)
  set r₂ : ℝ := rateOf (-3)
  set rMid : ℝ := rateOf (-2)
  set rTop : ℝ := rateOf (-4)
  have hsnr : ∀ j : Fin 1, 0 < snr j := fun j ↦ by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    norm_num [snr]
  have harg : ∀ x : ℝ, fblNormalArg 1 snr (rateOf x) = x := fun x ↦ by
    have hsum_log : ∑ j : Fin 1, Real.log (1 + snr j) = Real.log 4 := by
      simp [snr]; norm_num
    have hsum_s : ∑ j : Fin 1, Real.sqrt (channelDispersion (snr j)) = sV3 := by
      simp [snr, sV3]
    rw [fblNormalArg_def, hsum_log, hsum_s, Real.sqrt_one, one_mul]
    simp only [rateOf, Real.logb]
    field_simp [hlog2_pos.ne', hsV3_pos.ne']
    ring
  have herr : ∀ x : ℝ, fblDecodingError 1 snr (rateOf x) = ProbabilityTheory.gaussianQ x :=
    fun x ↦ by rw [fblDecodingError_def, harg x]
  have heps_gt : 1 / 2 < epsTh := by
    rw [← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ (by norm_num)
  have hrTop_eq : fblAchievableRate 1 snr epsTh = rTop := by
    rw [show epsTh = fblDecodingError 1 snr rTop from (herr (-4)).symm]
    exact fblAchievableRate_fblDecodingError rTop (by norm_num) (by norm_num) hsnr
  have hr_anti : ∀ {x₁ x₂ : ℝ}, x₁ < x₂ → rateOf x₂ < rateOf x₁ := fun {x₁ x₂} hlt ↦ by
    dsimp only [rateOf]
    have hmul : x₁ * sV3 / Real.log 2 < x₂ * sV3 / Real.log 2 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hsV3_pos) hlog2_pos
    linarith
  have hr₁_pos : 0 < r₁ := by
    dsimp only [r₁, rateOf]
    have hlog4 : 0 < Real.logb 2 4 := by
      rw [Real.logb]
      exact div_pos (Real.log_pos (by norm_num)) hlog2_pos
    have hneg : (-1 : ℝ) * sV3 / Real.log 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) hlog2_pos
    linarith
  have hr₁_lt_r₂ : r₁ < r₂ := hr_anti (by norm_num)
  have hr₁_mem : r₁ ∈ Set.Ioo 0 (fblAchievableRate 1 snr epsTh) :=
    ⟨hr₁_pos, by rw [hrTop_eq]; exact hr₁_lt_r₂.trans (hr_anti (by norm_num))⟩
  have hr₂_mem : r₂ ∈ Set.Ioo 0 (fblAchievableRate 1 snr epsTh) :=
    ⟨hr₁_pos.trans hr₁_lt_r₂, by rw [hrTop_eq]; exact hr_anti (by norm_num)⟩
  have herr₁_gt : 1 / 2 < fblDecodingError 1 snr r₁ := by
    rw [herr (-1), ← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ (by norm_num)
  have herr₂_gt : 1 / 2 < fblDecodingError 1 snr r₂ := by
    rw [herr (-3), ← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ (by norm_num)
  have hsurv_eq : ∀ y : ℝ, 1 - fblDecodingError 1 snr (rateOf (-y)) =
      ProbabilityTheory.gaussianQ y := fun y ↦ by
    rw [herr (-y), ProbabilityTheory.gaussianQ_neg, sub_sub_cancel]
  have hQ_ratio : 4 * ProbabilityTheory.gaussianQ 2 < ProbabilityTheory.gaussianQ 1 := by
    have hQ2 := ProbabilityTheory.gaussianQ_lt_szarekWerner (x := 2) (by norm_num)
    have hQ1 := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 1
    have hs12 : (3 : ℝ) < Real.sqrt (2 ^ 2 + 8) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs5 : Real.sqrt (1 ^ 2 + 4) < 5 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hφ2_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 2 :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 2 one_ne_zero
    have hφ1_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 1 :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 1 one_ne_zero
    have hQ2_ub : ProbabilityTheory.gaussianQ 2 <
        4 / 9 * ProbabilityTheory.gaussianPDFReal 0 1 2 := by
      calc ProbabilityTheory.gaussianQ 2
          < 4 * ProbabilityTheory.gaussianPDFReal 0 1 2 / (3 * 2 + Real.sqrt (2 ^ 2 + 8)) := hQ2
        _ < 4 * ProbabilityTheory.gaussianPDFReal 0 1 2 / 9 :=
            div_lt_div_of_pos_left (mul_pos (by norm_num) hφ2_pos) (by norm_num) (by linarith)
        _ = 4 / 9 * ProbabilityTheory.gaussianPDFReal 0 1 2 := by ring
    have hQ1_lb : 4 / 7 * ProbabilityTheory.gaussianPDFReal 0 1 1 <
        ProbabilityTheory.gaussianQ 1 := by
      calc 4 / 7 * ProbabilityTheory.gaussianPDFReal 0 1 1
          = 2 * ProbabilityTheory.gaussianPDFReal 0 1 1 / (7 / 2) := by ring
        _ < 2 * ProbabilityTheory.gaussianPDFReal 0 1 1 / (Real.sqrt (1 ^ 2 + 4) + 1) :=
            div_lt_div_of_pos_left (mul_pos (by norm_num) hφ1_pos) (by positivity) (by linarith)
        _ < ProbabilityTheory.gaussianQ 1 := hQ1
    have hφ_ratio : 4 * ProbabilityTheory.gaussianPDFReal 0 1 2 <
        ProbabilityTheory.gaussianPDFReal 0 1 1 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one]
      have hsq2pi : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      have hexp32 : 4 < Real.exp (3 / 2) := by
        have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have he3 : (4 : ℝ) ^ 2 < Real.exp 3 := by
          have h1 : (4 : ℝ) ^ 2 < (2.7 : ℝ) ^ 3 := by norm_num
          have h2 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
            pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
          have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
            rw [← Real.exp_natCast_mul]
            norm_num
          linarith
        have hsqrt3 : Real.sqrt (Real.exp 3) = Real.exp (3 / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
          norm_num
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← hsqrt3]
        exact Real.sqrt_lt_sqrt (by norm_num) he3
      have hmul : 4 * Real.exp (-((2 : ℝ) ^ 2 / 2)) < Real.exp (-((1 : ℝ) ^ 2 / 2)) := by
        have h1 : Real.exp (-((1 : ℝ) ^ 2 / 2)) =
            Real.exp (3 / 2) * Real.exp (-((2 : ℝ) ^ 2 / 2)) := by
          rw [← Real.exp_add]
          congr 1
          norm_num
        rw [h1]
        exact mul_lt_mul_of_pos_right hexp32 (Real.exp_pos _)
      nlinarith
    linarith
  have hmid_lt : fblEffectiveRate 1 snr ((r₁ + r₂) / 2) <
      (fblEffectiveRate 1 snr r₁ + fblEffectiveRate 1 snr r₂) / 2 := by
    have hmid_eq : (r₁ + r₂) / 2 = rMid := by
      dsimp only [r₁, r₂, rMid, rateOf]
      ring
    rw [hmid_eq, fblEffectiveRate_def, fblEffectiveRate_def, fblEffectiveRate_def,
      hsurv_eq 2, hsurv_eq 1, hsurv_eq 3]
    have hterm3 : 0 < r₂ * ProbabilityTheory.gaussianQ 3 :=
      mul_pos (hr₁_pos.trans hr₁_lt_r₂) (ProbabilityTheory.gaussianQ_pos 3)
    have hrMid_lt : rMid < 2 * r₁ := by
      have hlog4 : 0 < Real.logb 2 4 := by
        rw [Real.logb]
        exact div_pos (Real.log_pos (by norm_num)) hlog2_pos
      have hrMid_nf : rMid = Real.logb 2 4 + 2 * (sV3 / Real.log 2) := by
        dsimp only [rMid, rateOf]; ring
      have hr1_nf : 2 * r₁ = 2 * Real.logb 2 4 + 2 * (sV3 / Real.log 2) := by
        dsimp only [r₁, rateOf]; ring
      linarith
    have hQ2_pos : 0 < ProbabilityTheory.gaussianQ 2 := ProbabilityTheory.gaussianQ_pos 2
    have hstep1 : 2 * (rMid * ProbabilityTheory.gaussianQ 2) <
        4 * (r₁ * ProbabilityTheory.gaussianQ 2) := by nlinarith
    have hstep2 : 4 * (r₁ * ProbabilityTheory.gaussianQ 2) <
        r₁ * ProbabilityTheory.gaussianQ 1 := by
      have := mul_lt_mul_of_pos_left hQ_ratio hr₁_pos
      linarith
    linarith
  have hnot_conc : ¬ ConcaveOn ℝ (Set.Ioo 0 (fblAchievableRate 1 snr epsTh))
      (fblEffectiveRate 1 snr) := by
    intro hc
    have hconc := hc.2 hr₁_mem hr₂_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    rw [show 1 / 2 * r₁ + 1 / 2 * r₂ = (r₁ + r₂) / 2 by ring] at hconc
    linarith
  exact ⟨1, snr, epsTh, r₁, r₂, by norm_num, hsnr, heps_gt,
    ProbabilityTheory.gaussianQ_lt_one (-4), hr₁_mem, hr₂_mem,
    hr₁_lt_r₂, herr₁_gt, herr₂_gt, hmid_lt, hnot_conc⟩

end Witnesses

end PaperLib.InformationTheory

end
