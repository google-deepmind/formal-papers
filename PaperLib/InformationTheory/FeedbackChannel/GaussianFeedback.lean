module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Feedback Channels: Linear Estimation, Ternary MAP Decoding, and Block Error Scaling

Foundational estimation, detection, and block-error scaling primitives for scalar additive white
Gaussian noise (AWGN) channels with feedback:

- **Scalar AWGN linear estimation (LMMSE and MVUE)** and multi-round variance and effective
  signal-to-noise ratio (SNR) recursions: optimal LMMSE and MVUE gains (`awgnLmmseGain`,
  `awgnMvueGain`), posterior error variances (`awgnLmmsePostVar`, `awgnMvuePostVar`), exact
  pushforward residual distributions under `ProbabilityTheory.gaussianReal`
  (`gaussianReal_lmmse_residual`, `gaussianReal_mvue_residual`), closed-form $r$-round residual
  variances (`linearFeedbackVarLMMSE`, `linearFeedbackVarMVUE`), and effective $D$-round SNRs
  (`effectiveSnrLMMSE`, `effectiveSnrMVUE`) with strict LMMSE dominance for $D \ge 2$.
- **Symmetric ternary constellation $\{-1, 0, +1\}$ over AWGN**: prior $\{p/2, 1 - p, p/2\}$,
  log-likelihood MAP decision threshold `ternaryMapThreshold` with positivity for $p \le 2/3$,
  three-region MAP decoder `ternaryMapDecoder` (reducing to binary antipodal detection when
  $p \ge 1$ or $\gamma \le 0$), and exact Gaussian-tail error probability formula
  `ternaryMapErrProb_eq`.
- **Independent sub-block product error scaling**: $l$-fold block error probability
  $p_L = 1 - (1 - p_K)^l$ (`productBlockErrProb`), basic bounds and monotonicity, union bound
  $1 - (1 - p_K)^l \le l\, p_K$, asymptotic limit $p_L \to 1$ as $l \to \infty$, and exact
  identification with the product-measure event $\exists r \in \mathrm{Fin}\, l,\, \omega_r \in E$
  (`measureReal_exists_mem_pi_eq_productBlockErrProb`).

## Main declarations

- `InformationTheory.awgnLmmseGain`, `InformationTheory.awgnLmmseGain_def`,
  `InformationTheory.awgnLmmsePostVar`, `InformationTheory.awgnLmmsePostVar_def`,
  `InformationTheory.awgnLmmsePostVar_pos`, `InformationTheory.awgnLmmsePostVar_eq_div_snr`,
  `InformationTheory.awgnMvueGain`, `InformationTheory.awgnMvueGain_def`,
  `InformationTheory.awgnMvuePostVar`, `InformationTheory.awgnMvuePostVar_def`,
  `InformationTheory.awgnMvuePostVar_pos`, `InformationTheory.gaussianReal_lmmse_residual`,
  `InformationTheory.gaussianReal_mvue_residual`.
- `InformationTheory.linearFeedbackVarLMMSE`, `InformationTheory.linearFeedbackVarLMMSE_zero`,
  `InformationTheory.linearFeedbackVarLMMSE_succ`, `InformationTheory.linearFeedbackVarLMMSE_eq`,
  `InformationTheory.linearFeedbackVarMVUE`, `InformationTheory.linearFeedbackVarMVUE_zero`,
  `InformationTheory.linearFeedbackVarMVUE_one`,
  `InformationTheory.linearFeedbackVarMVUE_succ_succ`,
  `InformationTheory.linearFeedbackVarMVUE_eq_succ`, `InformationTheory.effectiveSnrLMMSE`,
  `InformationTheory.effectiveSnrLMMSE_def`, `InformationTheory.effectiveSnrMVUE`,
  `InformationTheory.effectiveSnrMVUE_def`,
  `InformationTheory.effectiveSnrLMMSE_sub_effectiveSnrMVUE`,
  `InformationTheory.effectiveSnrMVUE_lt_effectiveSnrLMMSE`.
- `InformationTheory.ternaryMapThreshold`, `InformationTheory.ternaryMapThreshold_def`,
  `InformationTheory.ternaryMapThreshold_pos_of_le_two_thirds`,
  `InformationTheory.ternaryMapDecoder`, `InformationTheory.ternaryMapDecoder_def`,
  `InformationTheory.ternaryMapErrProb`, `InformationTheory.ternaryMapErrProb_def`,
  `InformationTheory.ternaryMapErrProb_nonneg`, `InformationTheory.ternaryMapErrProb_le_one`,
  `InformationTheory.ternaryMapErrProb_eq`,
  `InformationTheory.ternaryMapErrProb_eq_of_le_two_thirds`.
- `InformationTheory.productBlockErrProb`, `InformationTheory.productBlockErrProb_def`,
  `InformationTheory.productBlockErrProb_zero`, `InformationTheory.productBlockErrProb_one`,
  `InformationTheory.productBlockErrProb_nonneg`, `InformationTheory.productBlockErrProb_le_one`,
  `InformationTheory.productBlockErrProb_le_mul`,
  `InformationTheory.productBlockErrProb_mono_left`,
  `InformationTheory.productBlockErrProb_mono_right`,
  `InformationTheory.tendsto_productBlockErrProb_atTop_one`,
  `InformationTheory.measureReal_exists_mem_pi_eq_productBlockErrProb`.

## References

* Sravan Kumar Ankireddy, Krishna Narayanan, Hyeji Kim, *LightCode: Light Analytical and Neural
  Codes for Channels with Feedback*, arXiv:2403.10751 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace InformationTheory

/-! ### Scalar AWGN linear estimation (LMMSE and MVUE) -/

/-- Optimal linear minimum mean-square error (LMMSE) estimator gain
$\sqrt{P}\, v_X / (P\, v_X + v_N)$ for observing $\sqrt{P}\, X + N$ with signal variance $v_X$
and noise variance $v_N$. -/
noncomputable def awgnLmmseGain (P vX vN : ℝ) : ℝ :=
  √P * vX / (P * vX + vN)

/-- Definitional unfolding of `awgnLmmseGain`. -/
theorem awgnLmmseGain_def (P vX vN : ℝ) :
    awgnLmmseGain P vX vN = √P * vX / (P * vX + vN) := rfl

/-- Posterior error variance $v_X v_N / (P\, v_X + v_N)$ of the scalar AWGN LMMSE estimator. -/
noncomputable def awgnLmmsePostVar (P vX vN : ℝ) : ℝ :=
  vX * vN / (P * vX + vN)

/-- Definitional unfolding of `awgnLmmsePostVar`. -/
theorem awgnLmmsePostVar_def (P vX vN : ℝ) :
    awgnLmmsePostVar P vX vN = vX * vN / (P * vX + vN) := rfl

/-- Strict positivity of the LMMSE posterior variance when $P \ge 0$, $v_X > 0$, and $v_N > 0$. -/
theorem awgnLmmsePostVar_pos {P vX vN : ℝ} (hP : 0 ≤ P) (hvX : 0 < vX) (hvN : 0 < vN) :
    0 < awgnLmmsePostVar P vX vN := by
  rw [awgnLmmsePostVar_def]
  positivity

/-- SNR-normalized form $v_X / (1 + P\, v_X / v_N)$ of the LMMSE posterior variance for
$v_N \ne 0$. -/
theorem awgnLmmsePostVar_eq_div_snr (P vX : ℝ) {vN : ℝ} (hvN : vN ≠ 0) :
    awgnLmmsePostVar P vX vN = vX / (1 + P * vX / vN) := by
  rw [awgnLmmsePostVar_def]
  by_cases hden : P * vX + vN = 0
  · have h1 : 1 + P * vX / vN = 0 := by
      rw [← div_self hvN, ← add_div, div_eq_zero_iff]
      exact Or.inl (by linarith)
    simp [hden, h1]
  · have h1 : 1 + P * vX / vN ≠ 0 := by
      intro hzero
      apply hden
      have hmul := congrArg (· * vN) hzero
      rw [add_mul, one_mul, div_mul_cancel₀ _ hvN, zero_mul] at hmul
      linarith
    field_simp
    ring

/-- Minimum-variance unbiased estimator (MVUE) gain $1 / \sqrt{P}$ for observing
$\sqrt{P}\, X + N$. -/
noncomputable def awgnMvueGain (P : ℝ) : ℝ :=
  1 / √P

/-- Definitional unfolding of `awgnMvueGain`. -/
theorem awgnMvueGain_def (P : ℝ) :
    awgnMvueGain P = 1 / √P := rfl

/-- Error variance $v_N / P$ of the scalar AWGN MVUE estimator. -/
noncomputable def awgnMvuePostVar (P vN : ℝ) : ℝ :=
  vN / P

/-- Definitional unfolding of `awgnMvuePostVar`. -/
theorem awgnMvuePostVar_def (P vN : ℝ) :
    awgnMvuePostVar P vN = vN / P := rfl

/-- Strict positivity of the MVUE error variance when $P > 0$ and $v_N > 0$. -/
theorem awgnMvuePostVar_pos {P vN : ℝ} (hP : 0 < P) (hvN : 0 < vN) :
    0 < awgnMvuePostVar P vN := by
  rw [awgnMvuePostVar_def]
  exact div_pos hvN hP

private lemma gaussianReal_prod_map_linear (v₁ v₂ : ℝ≥0) {a b : ℝ} (v : ℝ≥0)
    (hveq : (v : ℝ) = a ^ 2 * v₁ + b ^ 2 * v₂) :
    ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map
      (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) = gaussianReal 0 v := by
  have hmap : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map
      (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      ((gaussianReal 0 v₁).map (fun x ↦ 0 + a * x)) ∗
        ((gaussianReal 0 v₂).map (fun y ↦ 0 + b * y)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  rw [hmap, TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    gaussianReal_conv_gaussianReal]
  simp only [mul_zero, add_zero]
  congr 1
  ext
  simpa using hveq.symm

/-- The LMMSE estimation residual $k (\sqrt{P}\, X + N) - X$ for independent centered Gaussians
$X \sim \mathcal{N}(0, v_X)$ and $N \sim \mathcal{N}(0, v_N)$ follows
$\mathcal{N}(0, \mathrm{awgnLmmsePostVar}(P, v_X, v_N))$. -/
theorem gaussianReal_lmmse_residual {P vX vN : ℝ} (hP : 0 < P) (hvX : 0 < vX) (hvN : 0 < vN) :
    ((gaussianReal 0 ⟨vX, hvX.le⟩).prod (gaussianReal 0 ⟨vN, hvN.le⟩)).map
      (fun p : ℝ × ℝ ↦ awgnLmmseGain P vX vN * (√P * p.1 + p.2) - p.1) =
      gaussianReal 0 ⟨awgnLmmsePostVar P vX vN,
        (div_pos (mul_pos hvX hvN) (add_pos (mul_pos hP hvX) hvN)).le⟩ := by
  have hfun : (fun p : ℝ × ℝ ↦ awgnLmmseGain P vX vN * (√P * p.1 + p.2) - p.1) =
      fun p : ℝ × ℝ ↦ (awgnLmmseGain P vX vN * √P - 1) * p.1 + awgnLmmseGain P vX vN * p.2 := by
    funext p
    ring
  rw [hfun]
  refine gaussianReal_prod_map_linear ⟨vX, hvX.le⟩ ⟨vN, hvN.le⟩ _ ?_
  change awgnLmmsePostVar P vX vN =
    (awgnLmmseGain P vX vN * √P - 1) ^ 2 * vX + awgnLmmseGain P vX vN ^ 2 * vN
  rw [awgnLmmseGain_def, awgnLmmsePostVar_def]
  have hden : P * vX + vN ≠ 0 := (add_pos (mul_pos hP hvX) hvN).ne'
  have hsq : √P ^ 2 = P := Real.sq_sqrt hP.le
  field_simp
  rw [hsq]
  ring

/-- The MVUE estimation residual $P^{-1/2} (\sqrt{P}\, X + N) - X$ for independent centered
Gaussians $X \sim \mathcal{N}(0, v_X)$ and $N \sim \mathcal{N}(0, v_N)$ follows
$\mathcal{N}(0, \mathrm{awgnMvuePostVar}(P, v_N))$. -/
theorem gaussianReal_mvue_residual {P vX vN : ℝ} (hP : 0 < P) (hvX : 0 ≤ vX) (hvN : 0 < vN) :
    ((gaussianReal 0 ⟨vX, hvX⟩).prod (gaussianReal 0 ⟨vN, hvN.le⟩)).map
      (fun p : ℝ × ℝ ↦ awgnMvueGain P * (√P * p.1 + p.2) - p.1) =
      gaussianReal 0 ⟨awgnMvuePostVar P vN, (div_pos hvN hP).le⟩ := by
  have hfun : (fun p : ℝ × ℝ ↦ awgnMvueGain P * (√P * p.1 + p.2) - p.1) =
      fun p : ℝ × ℝ ↦ (awgnMvueGain P * √P - 1) * p.1 + awgnMvueGain P * p.2 := by
    funext p
    ring
  rw [hfun]
  refine gaussianReal_prod_map_linear ⟨vX, hvX⟩ ⟨vN, hvN.le⟩ _ ?_
  change awgnMvuePostVar P vN = (awgnMvueGain P * √P - 1) ^ 2 * vX + awgnMvueGain P ^ 2 * vN
  rw [awgnMvueGain_def, awgnMvuePostVar_def]
  have hsP : √P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hsq : √P ^ 2 = P := Real.sq_sqrt hP.le
  rw [one_div_mul_cancel hsP, sub_self, sq, mul_zero, zero_mul, zero_add, div_pow, one_pow, hsq,
    one_div_mul_eq_div]

/-! ### Multi-round residual variances and effective SNRs -/

/-- Recursive residual variance after $r$ rounds of LMMSE feedback at per-round SNR $S$:
$\sigma_0^2 = 1$ and $\sigma_{r+1}^2 = \sigma_r^2 / (1 + S)$. -/
noncomputable def linearFeedbackVarLMMSE (S : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => linearFeedbackVarLMMSE S r / (1 + S)

/-- Base value of `linearFeedbackVarLMMSE` at round $0$. -/
@[simp]
theorem linearFeedbackVarLMMSE_zero (S : ℝ) :
    linearFeedbackVarLMMSE S 0 = 1 := rfl

/-- One-step recursion for `linearFeedbackVarLMMSE`. -/
@[simp]
theorem linearFeedbackVarLMMSE_succ (S : ℝ) (r : ℕ) :
    linearFeedbackVarLMMSE S (r + 1) = linearFeedbackVarLMMSE S r / (1 + S) := rfl

/-- Closed-form expression $\sigma_r^2 = (1 + S)^{-r}$ for the $r$-round LMMSE residual
variance. -/
theorem linearFeedbackVarLMMSE_eq (S : ℝ) (r : ℕ) :
    linearFeedbackVarLMMSE S r = (1 + S)⁻¹ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [linearFeedbackVarLMMSE_succ, ih, div_eq_mul_inv, pow_succ]

/-- Recursive residual variance after $r$ rounds when round $1$ uses MVUE ($\sigma_1^2 = S^{-1}$)
and subsequent rounds use LMMSE ($\sigma_{r+1}^2 = \sigma_r^2 / (1 + S)$). -/
noncomputable def linearFeedbackVarMVUE (S : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => S⁻¹
  | r + 1 => linearFeedbackVarMVUE S r / (1 + S)

/-- Base value of `linearFeedbackVarMVUE` at round $0$. -/
@[simp]
theorem linearFeedbackVarMVUE_zero (S : ℝ) :
    linearFeedbackVarMVUE S 0 = 1 := rfl

/-- First-round MVUE residual variance $S^{-1}$. -/
@[simp]
theorem linearFeedbackVarMVUE_one (S : ℝ) :
    linearFeedbackVarMVUE S 1 = S⁻¹ := rfl

/-- Subsequent-round LMMSE recursion for `linearFeedbackVarMVUE`. -/
@[simp]
theorem linearFeedbackVarMVUE_succ_succ (S : ℝ) (r : ℕ) :
    linearFeedbackVarMVUE S (r + 2) = linearFeedbackVarMVUE S (r + 1) / (1 + S) := rfl

/-- Closed-form expression $\sigma_{r+1}^2 = (S (1 + S)^r)^{-1}$ for the $(r+1)$-round MVUE
residual variance. -/
theorem linearFeedbackVarMVUE_eq_succ (S : ℝ) (r : ℕ) :
    linearFeedbackVarMVUE S (r + 1) = (S * (1 + S) ^ r)⁻¹ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [linearFeedbackVarMVUE_succ_succ, ih, div_eq_mul_inv, ← mul_inv, mul_assoc, ← pow_succ]

/-- Effective $D$-round signal-to-noise ratio $(1 + S)^D - 1$ achieved by LMMSE feedback at
per-round SNR $S$. -/
def effectiveSnrLMMSE (S : ℝ) (D : ℕ) : ℝ :=
  (1 + S) ^ D - 1

/-- Definitional unfolding of `effectiveSnrLMMSE`. -/
theorem effectiveSnrLMMSE_def (S : ℝ) (D : ℕ) :
    effectiveSnrLMMSE S D = (1 + S) ^ D - 1 := rfl

/-- Effective $D$-round signal-to-noise ratio $S (1 + S)^{D - 1}$ achieved by MVUE-initialized
feedback at per-round SNR $S$. -/
def effectiveSnrMVUE (S : ℝ) (D : ℕ) : ℝ :=
  S * (1 + S) ^ (D - 1)

/-- Definitional unfolding of `effectiveSnrMVUE`. -/
theorem effectiveSnrMVUE_def (S : ℝ) (D : ℕ) :
    effectiveSnrMVUE S D = S * (1 + S) ^ (D - 1) := rfl

/-- Exact effective-SNR gap between LMMSE and MVUE-initialized feedback over $D \ge 1$ rounds:
$\mathrm{SNR}_{\mathrm{LMMSE}}(D) - \mathrm{SNR}_{\mathrm{MVUE}}(D) = (1 + S)^{D - 1} - 1$. -/
theorem effectiveSnrLMMSE_sub_effectiveSnrMVUE (S : ℝ) {D : ℕ} (hD : 1 ≤ D) :
    effectiveSnrLMMSE S D - effectiveSnrMVUE S D = (1 + S) ^ (D - 1) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hD
  simp only [effectiveSnrLMMSE_def, effectiveSnrMVUE_def, Nat.add_sub_cancel, pow_succ]
  ring

/-- For positive per-round SNR $S > 0$ and $D \ge 2$ rounds, MVUE-initialized feedback achieves
strictly lower effective SNR than LMMSE feedback. -/
theorem effectiveSnrMVUE_lt_effectiveSnrLMMSE {S : ℝ} (hS : 0 < S) {D : ℕ} (hD : 2 ≤ D) :
    effectiveSnrMVUE S D < effectiveSnrLMMSE S D := by
  have h1 : 1 < (1 + S) ^ (D - 1) := one_lt_pow₀ (by linarith) (by omega)
  have hsub := effectiveSnrLMMSE_sub_effectiveSnrMVUE S (D := D) (by omega)
  linarith

/-! ### Symmetric ternary constellation {-1, 0, +1} over AWGN -/

/-- Normalized MAP decision threshold $\gamma(p, S) = \frac{1}{2\sqrt{p}} + \frac{\sqrt{p}}{S}
\log \frac{2(1 - p)}{p}$ for the symmetric ternary constellation $\{-1, 0, +1\}$ with prior
$\{p/2, 1 - p, p/2\}$ at SNR $S$. -/
noncomputable def ternaryMapThreshold (p S : ℝ) : ℝ :=
  1 / (2 * √p) + √p / S * Real.log (2 * (1 - p) / p)

/-- Definitional unfolding of `ternaryMapThreshold`. -/
theorem ternaryMapThreshold_def (p S : ℝ) :
    ternaryMapThreshold p S = 1 / (2 * √p) + √p / S * Real.log (2 * (1 - p) / p) := rfl

/-- When $0 < p \le 2/3$ and $S > 0$, the MAP decision threshold `ternaryMapThreshold p S` is
strictly positive. -/
theorem ternaryMapThreshold_pos_of_le_two_thirds {p S : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 2 / 3)
    (hS : 0 < S) : 0 < ternaryMapThreshold p S := by
  rw [ternaryMapThreshold_def]
  have hsqrt : 0 < √p := Real.sqrt_pos.mpr hp0
  have hterm1 : 0 < 1 / (2 * √p) := by positivity
  have hlog_arg : 1 ≤ 2 * (1 - p) / p := (one_le_div hp0).mpr (by linarith)
  have hlog : 0 ≤ Real.log (2 * (1 - p) / p) := Real.log_nonneg hlog_arg
  have hterm2 : 0 ≤ √p / S * Real.log (2 * (1 - p) / p) := by positivity
  linarith

/-- Maximum a posteriori (MAP) symbol decoder on $\mathbb{R}$ for the symmetric ternary
constellation $\{-1, 0, +1\}$ with prior $\{p/2, 1 - p, p/2\}$ at SNR $S$. When $p \ge 1$
(so symbol $0$ has zero prior weight) or $\mathrm{ternaryMapThreshold}(p, S) \le 0$, the
decoder reduces to binary sign detection in $\{-1, +1\}$. -/
noncomputable def ternaryMapDecoder (p S : ℝ) (z : ℝ) : ℤ :=
  if p < 1 ∧ 0 < ternaryMapThreshold p S then
    if ternaryMapThreshold p S * √S < z then 1
    else if z < -ternaryMapThreshold p S * √S then -1
    else 0
  else
    if 0 < z then 1 else -1

/-- Definitional unfolding of `ternaryMapDecoder`. -/
theorem ternaryMapDecoder_def (p S z : ℝ) :
    ternaryMapDecoder p S z =
      if p < 1 ∧ 0 < ternaryMapThreshold p S then
        if ternaryMapThreshold p S * √S < z then 1
        else if z < -ternaryMapThreshold p S * √S then -1
        else 0
      else
        if 0 < z then 1 else -1 := rfl

/-- Average symbol error probability of `ternaryMapDecoder p S` under prior $\{p/2, 1 - p, p/2\}$
and unit-variance AWGN observation $Z \sim \mathcal{N}(\pm\sqrt{S/p}, 1)$ or $\mathcal{N}(0, 1)$. -/
noncomputable def ternaryMapErrProb (p S : ℝ) : ℝ :=
  (1 - p) * (gaussianReal 0 1).real {z | ternaryMapDecoder p S z ≠ 0} +
    (p / 2) * (gaussianReal (√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ 1} +
    (p / 2) * (gaussianReal (-√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ -1}

/-- Definitional unfolding of `ternaryMapErrProb`. -/
theorem ternaryMapErrProb_def (p S : ℝ) :
    ternaryMapErrProb p S =
      (1 - p) * (gaussianReal 0 1).real {z | ternaryMapDecoder p S z ≠ 0} +
        (p / 2) * (gaussianReal (√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ 1} +
        (p / 2) * (gaussianReal (-√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ -1} := rfl

/-- Nonnegativity of `ternaryMapErrProb p S` for any valid prior weight $p \in [0, 1]$. -/
theorem ternaryMapErrProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : ℝ) :
    0 ≤ ternaryMapErrProb p S := by
  rw [ternaryMapErrProb_def]
  have h0 : 0 ≤ (gaussianReal 0 1).real {z | ternaryMapDecoder p S z ≠ 0} := measureReal_nonneg
  have h1 : 0 ≤ (gaussianReal (√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ 1} :=
    measureReal_nonneg
  have h2 : 0 ≤ (gaussianReal (-√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ -1} :=
    measureReal_nonneg
  positivity

/-- Upper bound `ternaryMapErrProb p S ≤ 1` for any valid prior weight $p \in [0, 1]$. -/
theorem ternaryMapErrProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : ℝ) :
    ternaryMapErrProb p S ≤ 1 := by
  rw [ternaryMapErrProb_def]
  have h0 : (gaussianReal 0 1).real {z | ternaryMapDecoder p S z ≠ 0} ≤ 1 := measureReal_le_one
  have h1 : (gaussianReal (√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ 1} ≤ 1 :=
    measureReal_le_one
  have h2 : (gaussianReal (-√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ -1} ≤ 1 :=
    measureReal_le_one
  have h1p : 0 ≤ 1 - p := by linarith
  have hp2 : 0 ≤ p / 2 := by linarith
  calc
    (1 - p) * (gaussianReal 0 1).real {z | ternaryMapDecoder p S z ≠ 0} +
        (p / 2) * (gaussianReal (√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ 1} +
        (p / 2) * (gaussianReal (-√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ -1}
      ≤ (1 - p) * 1 + (p / 2) * 1 + (p / 2) * 1 := by gcongr
    _ = 1 := by ring

private lemma gaussianReal_one_map_neg (m : ℝ) :
    (gaussianReal m 1).map (fun z : ℝ ↦ 0 + (-1 : ℝ) * z) = gaussianReal (-m) 1 := by
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · ext
    simp

private lemma measureReal_Iio_gaussianReal_zero_one (t : ℝ) :
    (gaussianReal 0 1).real (Iio (-t)) = ProbabilityTheory.gaussianQ t := by
  have hpre : Iio (-t) = (fun z : ℝ ↦ 0 + (-1 : ℝ) * z) ⁻¹' Ioi t := by
    ext z
    simp
  rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    gaussianReal_one_map_neg 0, neg_zero, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]

private lemma measureReal_Iic_gaussianReal_one (m t : ℝ) :
    (gaussianReal m 1).real (Iic t) = ProbabilityTheory.gaussianQ (m - t) := by
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m one_ne_zero t]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one]
  rw [← TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    ← ProbabilityTheory.gaussianQ_eq_cdf_neg]

private lemma measureReal_Ici_neg_gaussianReal_one (m t : ℝ) :
    (gaussianReal (-m) 1).real (Ici (-t)) = ProbabilityTheory.gaussianQ (m - t) := by
  have hpre : Ici (-t) = (fun z : ℝ ↦ 0 + (-1 : ℝ) * z) ⁻¹' Iic t := by
    ext z
    simp
  rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    gaussianReal_one_map_neg (-m), neg_neg, measureReal_Iic_gaussianReal_one]

private lemma ternaryMapDecoder_of_pos {p S : ℝ} (hp1 : p < 1)
    (hγ : 0 < ternaryMapThreshold p S) (z : ℝ) :
    ternaryMapDecoder p S z =
      if ternaryMapThreshold p S * √S < z then 1
      else if z < -(ternaryMapThreshold p S * √S) then -1
      else 0 := by
  simp only [ternaryMapDecoder_def, hp1, hγ, and_self, ↓reduceIte, neg_mul]

/-- Exact Gaussian-tail expression for the ternary MAP symbol error probability whenever
$0 < p < 1$, $S > 0$, and $\gamma = \mathrm{ternaryMapThreshold}(p, S) > 0$:
$$P_e = 2(1 - p)\, Q(\gamma \sqrt{S}) + p\, Q\left(\left(\frac{1}{\sqrt{p}} - \gamma\right)
\sqrt{S}\right).$$ -/
theorem ternaryMapErrProb_eq {p S : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hS : 0 < S)
    (hγ : 0 < ternaryMapThreshold p S) :
    ternaryMapErrProb p S =
      2 * (1 - p) * gaussianQ (ternaryMapThreshold p S * √S) +
        p * gaussianQ ((1 / √p - ternaryMapThreshold p S) * √S) := by
  set γ : ℝ := ternaryMapThreshold p S
  set t : ℝ := γ * √S
  have ht_pos : 0 < t := mul_pos hγ (Real.sqrt_pos.mpr hS)
  have hs0 : {z | ternaryMapDecoder p S z ≠ 0} = Ioi t ∪ Iio (-t) := by
    ext z
    change ternaryMapDecoder p S z ≠ 0 ↔ t < z ∨ z < -t
    rw [ternaryMapDecoder_of_pos hp1 hγ]
    dsimp only [t, γ]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · simp [h1, h2]
  have hs1 : {z | ternaryMapDecoder p S z ≠ 1} = Iic t := by
    ext z
    change ternaryMapDecoder p S z ≠ 1 ↔ z ≤ t
    rw [ternaryMapDecoder_of_pos hp1 hγ]
    dsimp only [t, γ]
    split_ifs with h1 h2
    · simp [h1]
    · simp [not_lt.mp h1]
    · simp [not_lt.mp h1]
  have hs2 : {z | ternaryMapDecoder p S z ≠ -1} = Ici (-t) := by
    ext z
    change ternaryMapDecoder p S z ≠ -1 ↔ -t ≤ z
    rw [ternaryMapDecoder_of_pos hp1 hγ]
    dsimp only [t, γ]
    split_ifs with h1 h2
    · simp
      linarith
    · simp [h2]
    · simp [not_lt.mp h2]
  have hdisj : Disjoint (Ioi t) (Iio (-t)) :=
    Set.disjoint_iff.mpr fun z ⟨(hz1 : t < z), (hz2 : z < -t)⟩ ↦ by linarith
  have hm0 : (gaussianReal 0 1).real {z | ternaryMapDecoder p S z ≠ 0} =
      gaussianQ t + gaussianQ t := by
    rw [hs0, measureReal_union hdisj measurableSet_Iio,
      ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi t,
      measureReal_Iio_gaussianReal_zero_one t]
  have hm1 : (gaussianReal (√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ 1} =
      gaussianQ (√(S / p) - t) := by
    rw [hs1, measureReal_Iic_gaussianReal_one]
  have hm2 : (gaussianReal (-√(S / p)) 1).real {z | ternaryMapDecoder p S z ≠ -1} =
      gaussianQ (√(S / p) - t) := by
    rw [hs2, measureReal_Ici_neg_gaussianReal_one]
  have hmean : √(S / p) - t = (1 / √p - γ) * √S := by
    rw [Real.sqrt_div' S hp0.le]
    dsimp only [t]
    ring
  rw [ternaryMapErrProb_def, hm0, hm1, hm2, hmean]
  ring

/-- Exact Gaussian-tail expression for the ternary MAP symbol error probability in the regime
$0 < p \le 2/3$ and $S > 0$. -/
theorem ternaryMapErrProb_eq_of_le_two_thirds {p S : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 2 / 3)
    (hS : 0 < S) :
    ternaryMapErrProb p S =
      2 * (1 - p) * gaussianQ (ternaryMapThreshold p S * √S) +
        p * gaussianQ ((1 / √p - ternaryMapThreshold p S) * √S) :=
  ternaryMapErrProb_eq hp0 (by linarith) hS (ternaryMapThreshold_pos_of_le_two_thirds hp0 hp1 hS)

/-! ### Independent sub-block product error scaling -/

/-- Overall error probability $p_L = 1 - (1 - p_K)^l$ across $l$ independent sub-blocks, each
failing with probability $p_K$. -/
def productBlockErrProb (pK : ℝ) (l : ℕ) : ℝ :=
  1 - (1 - pK) ^ l

/-- Definitional unfolding of `productBlockErrProb`. -/
theorem productBlockErrProb_def (pK : ℝ) (l : ℕ) :
    productBlockErrProb pK l = 1 - (1 - pK) ^ l := rfl

/-- Zero sub-blocks incur zero error probability. -/
@[simp, grind =]
theorem productBlockErrProb_zero (pK : ℝ) :
    productBlockErrProb pK 0 = 0 := by
  simp [productBlockErrProb]

/-- A single sub-block has overall error probability equal to $p_K$. -/
@[simp, grind =]
theorem productBlockErrProb_one (pK : ℝ) :
    productBlockErrProb pK 1 = pK := by
  simp [productBlockErrProb]

/-- Nonnegativity of `productBlockErrProb pK l` when $0 \le p_K \le 1$. -/
theorem productBlockErrProb_nonneg {pK : ℝ} (hp0 : 0 ≤ pK) (hp1 : pK ≤ 1) (l : ℕ) :
    0 ≤ productBlockErrProb pK l := by
  rw [productBlockErrProb_def]
  have hpow : (1 - pK) ^ l ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

/-- Upper bound `productBlockErrProb pK l ≤ 1` when $p_K \le 1$. -/
theorem productBlockErrProb_le_one {pK : ℝ} (hp1 : pK ≤ 1) (l : ℕ) :
    productBlockErrProb pK l ≤ 1 := by
  rw [productBlockErrProb_def]
  have hpow : 0 ≤ (1 - pK) ^ l := pow_nonneg (by linarith) l
  linarith

/-- Union bound $1 - (1 - p_K)^l \le l\, p_K$ for $p_K \le 1$ and $l \in \mathbb{N}$. -/
theorem productBlockErrProb_le_mul {pK : ℝ} (hp1 : pK ≤ 1) (l : ℕ) :
    productBlockErrProb pK l ≤ l * pK := by
  rw [productBlockErrProb_def]
  have hbern := one_add_mul_le_pow (a := -pK) (by linarith) l
  rw [show 1 + -pK = 1 - pK by ring] at hbern
  linarith

/-- Monotonicity of `productBlockErrProb` in the sub-block error probability $p_K \le 1$. -/
theorem productBlockErrProb_mono_left {p₁ p₂ : ℝ} (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) (l : ℕ) :
    productBlockErrProb p₁ l ≤ productBlockErrProb p₂ l := by
  rw [productBlockErrProb_def, productBlockErrProb_def]
  have hpow : (1 - p₂) ^ l ≤ (1 - p₁) ^ l :=
    pow_le_pow_left₀ (by linarith) (by linarith) l
  linarith

/-- Monotonicity of `productBlockErrProb` in the number of sub-blocks $l$ for $0 \le p_K \le 1$. -/
theorem productBlockErrProb_mono_right {pK : ℝ} (hp0 : 0 ≤ pK) (hp1 : pK ≤ 1) {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) : productBlockErrProb pK l₁ ≤ productBlockErrProb pK l₂ := by
  rw [productBlockErrProb_def, productBlockErrProb_def]
  have hpow : (1 - pK) ^ l₂ ≤ (1 - pK) ^ l₁ :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hl
  linarith

/-- As the number of independent sub-blocks $l \to \infty$ with $0 < p_K \le 1$, the block error
probability $1 - (1 - p_K)^l$ converges to $1$. -/
theorem tendsto_productBlockErrProb_atTop_one {pK : ℝ} (hp0 : 0 < pK) (hp1 : pK ≤ 1) :
    Filter.Tendsto (productBlockErrProb pK) Filter.atTop (nhds 1) := by
  have hpow : Tendsto (fun l : ℕ ↦ (1 - pK) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  rw [sub_zero] at hsub
  exact hsub.congr fun l ↦ (productBlockErrProb_def pK l).symm

/-- Under the $l$-fold product probability measure $\mu^{\otimes l}$, the probability that at
least one coordinate falls into a measurable error event $E$ equals
`productBlockErrProb (μ.real E) l`. -/
theorem measureReal_exists_mem_pi_eq_productBlockErrProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (l : ℕ) {E : Set Ω} (hE : MeasurableSet E) :
    (Measure.pi (fun _ : Fin l ↦ μ)).real {ω : Fin l → Ω | ∃ r : Fin l, ω r ∈ E} =
      productBlockErrProb (μ.real E) l := by
  have hcompl : {ω : Fin l → Ω | ∃ r : Fin l, ω r ∈ E}ᶜ =
      Set.pi Set.univ (fun _ : Fin l ↦ Eᶜ) := by
    ext ω
    simp
  have hmeas_compl : MeasurableSet ({ω : Fin l → Ω | ∃ r : Fin l, ω r ∈ E}ᶜ) := by
    rw [hcompl]
    exact MeasurableSet.univ_pi fun _ ↦ hE.compl
  rw [← compl_compl {ω : Fin l → Ω | ∃ r : Fin l, ω r ∈ E},
    probReal_compl_eq_one_sub hmeas_compl, hcompl, measureReal_def,
    Measure.pi_pi (fun _ : Fin l ↦ μ) (fun _ : Fin l ↦ Eᶜ),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub hE,
    productBlockErrProb_def]

end InformationTheory
