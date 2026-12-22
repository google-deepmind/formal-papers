module

public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Independence.InfinitePi

/-!
# Giles's Multilevel Monte Carlo Complexity Theorem, Geometric Meshes, and Optimality

This module establishes Giles's Multilevel Monte Carlo (MLMC) complexity theorem (Giles 2008,
2015), geometric mesh scaling and bias-driven level selection, measure-theoretic realizations via
`ProbabilityTheory.randomMLMCEstimator`, Lagrange first-order optimality, relative-tolerance
rescaling, Monte Carlo vs.\ MLMC exponent gaps, and integer-rounding sharpness.

## Main declarations

- `ProbabilityTheory.mlmcMeshSize`, `ProbabilityTheory.gilesLevelCount`,
  `ProbabilityTheory.gilesEnvelopeSampleCount`, `ProbabilityTheory.gilesCostFactor`,
  `ProbabilityTheory.mlmcLagrange`.
- `ProbabilityTheory.sum_rpow_mul_le_of_neg`, `ProbabilityTheory.sum_rpow_mul_of_zero`,
  `ProbabilityTheory.sum_rpow_mul_le_of_pos`, `ProbabilityTheory.sum_range_two_pow_mul_le_of_neg`,
  `ProbabilityTheory.sum_range_two_pow_mul_eq_of_zero`,
  `ProbabilityTheory.sum_range_two_pow_mul_le_of_pos`,
  `ProbabilityTheory.exists_mlmcLevel_bias_lt`,
  `ProbabilityTheory.exists_mlmcLevel_bias_lt_of_le_one`,
  `ProbabilityTheory.rpow_neg_div_le_gilesCostFactor`.
- `ProbabilityTheory.giles_mlmc_complexity_bounds`,
  `ProbabilityTheory.giles_randomMLMCEstimator_complexity`,
  `ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity`,
  `ProbabilityTheory.exists_randomMLMCEstimator_complexity`,
  `ProbabilityTheory.exists_randomMLMCEstimator_complexity_lt`,
  `ProbabilityTheory.exists_dyadic_mlmcOptimalSampleCount_complexity`.
- `ProbabilityTheory.giles_relative_mlmc_complexity`,
  `ProbabilityTheory.giles_relative_randomMLMCEstimator_complexity`,
  `ProbabilityTheory.hasDerivAt_mlmcLagrange`,
  `ProbabilityTheory.deriv_mlmcLagrange_eq_zero_iff_mlmcOptimalSampleReal`,
  `ProbabilityTheory.exists_gilesCostFactor_le_mcCost`,
  `ProbabilityTheory.not_exists_uniform_mlmcTotalCost_eq_inv_sq`.

## References

- M. B. Giles, *Multilevel Monte Carlo Path Simulation*, Operations Research 56 (2008), 607–617.
- M. B. Giles, *Multilevel Monte Carlo Methods*, Acta Numerica 24 (2015), 259–328.
* Dmitry Logashenko, Alexander Litvinenko, Raul Tempone, Gabriel Wittum, *Estimation of
  uncertainties in the density driven flow in fractured porous media using MLMC*,
  arXiv:2404.18003 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Finset MeasureTheory

section GeometricMeshAndParameters

/-- Geometric mesh step size $h_\ell(h_0, M) = h_0 M^{-\ell}$ at refinement level
$\ell \in \mathbb{N}$ for base step size $h_0 \in \mathbb{R}$ and refinement factor
$M \in \mathbb{R}$. -/
@[expose] noncomputable def mlmcMeshSize (h₀ M : ℝ) (l : ℕ) : ℝ := h₀ * M⁻¹ ^ l

/-- Definitional expansion of `ProbabilityTheory.mlmcMeshSize`. -/
lemma mlmcMeshSize_def (h₀ M : ℝ) (l : ℕ) : mlmcMeshSize h₀ M l = h₀ * M⁻¹ ^ l := rfl

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcMeshSize`. -/
lemma mlmcMeshSize_apply (h₀ M : ℝ) (l : ℕ) : mlmcMeshSize h₀ M l = h₀ * M⁻¹ ^ l := rfl

/-- At base level $\ell = 0$, `ProbabilityTheory.mlmcMeshSize` equals $h_0$. -/
@[simp] lemma mlmcMeshSize_zero (h₀ M : ℝ) : mlmcMeshSize h₀ M 0 = h₀ := by
  simp [mlmcMeshSize_apply]

/-- Adjacent-level recurrence $h_{\ell + 1}(h_0, M) = h_\ell(h_0, M) M^{-1}$. -/
@[simp] lemma mlmcMeshSize_succ (h₀ M : ℝ) (l : ℕ) :
    mlmcMeshSize h₀ M (l + 1) = mlmcMeshSize h₀ M l * M⁻¹ := by
  simp [mlmcMeshSize_apply, pow_succ, mul_assoc]

/-- Strict positivity of `ProbabilityTheory.mlmcMeshSize` for $h_0 > 0$ and $M > 0$. -/
lemma mlmcMeshSize_pos {h₀ M : ℝ} (hh₀ : 0 < h₀) (hM : 0 < M) (l : ℕ) :
    0 < mlmcMeshSize h₀ M l := mul_pos hh₀ (pow_pos (inv_pos.mpr hM) l)

/-- Base-step upper bound $h_\ell(h_0, M) \le h_0$ for $h_0 \ge 0$ and $M \ge 1$. -/
lemma mlmcMeshSize_le_base {h₀ M : ℝ} (hh₀ : 0 ≤ h₀) (hM : 1 ≤ M) (l : ℕ) :
    mlmcMeshSize h₀ M l ≤ h₀ :=
  mul_le_of_le_one_right hh₀
    (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hM)) (inv_le_one_of_one_le₀ hM))

/-- Antitonicity of `ProbabilityTheory.mlmcMeshSize` in $\ell$ for $h_0 \ge 0$, $M \ge 1$. -/
lemma mlmcMeshSize_antitone {h₀ M : ℝ} (hh₀ : 0 ≤ h₀) (hM : 1 ≤ M) :
    Antitone (mlmcMeshSize h₀ M) := fun _ _ hab ↦ mul_le_mul_of_nonneg_left
  (pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hM)) (inv_le_one_of_one_le₀ hM) hab) hh₀

/-- Real-power factorization $(h_0 M^{-\ell})^\theta = h_0^\theta M^{-\theta \ell}$ for
$h_0 \ge 0$ and $M > 0$. -/
lemma mlmcMeshSize_rpow_eq {h₀ M : ℝ} (hh₀ : 0 ≤ h₀) (hM : 0 < M) (θ : ℝ) (l : ℕ) :
    (mlmcMeshSize h₀ M l) ^ θ = h₀ ^ θ * M ^ (-θ * (l : ℝ)) := by
  have h1 : M⁻¹ ^ l = M ^ (-(l : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, neg_one_mul]
  rw [mlmcMeshSize_apply, Real.mul_rpow hh₀ (pow_nonneg (inv_nonneg.mpr hM.le) l), h1,
    ← Real.rpow_mul hM.le]; congr 2; ring

/-- For $h_0 > 0$, $M \ge 1$, $\theta \ge 0$, $\ell \mapsto (h_0 M^{-\ell})^\theta$ is antitone. -/
lemma mlmcMeshSize_rpow_antitone {h₀ M : ℝ} (hh₀ : 0 < h₀) (hM : 1 ≤ M) {θ : ℝ} (hθ : 0 ≤ θ) :
    Antitone (fun l ↦ (mlmcMeshSize h₀ M l) ^ θ) := fun _ b hab ↦ Real.rpow_le_rpow
  (mlmcMeshSize_pos hh₀ (zero_lt_one.trans_le hM) b).le (mlmcMeshSize_antitone hh₀.le hM hab) hθ

/-- For $h_0 > 0$, $M \ge 1$, $\theta \le 0$, $\ell \mapsto (h_0 M^{-\ell})^\theta$ is monotone. -/
lemma mlmcMeshSize_rpow_monotone_of_nonpos {h₀ M : ℝ} (hh₀ : 0 < h₀) (hM : 1 ≤ M)
    {θ : ℝ} (hθ : θ ≤ 0) :
    Monotone (fun l ↦ (mlmcMeshSize h₀ M l) ^ θ) := fun _ b hab ↦ Real.rpow_le_rpow_of_nonpos
  (mlmcMeshSize_pos hh₀ (zero_lt_one.trans_le hM) b) (mlmcMeshSize_antitone hh₀.le hM hab) hθ

/-- Giles's finest discretization level index
$L(\alpha, c_1, \varepsilon) =
\lfloor \log_2(\sqrt{2}\,\max(c_1, 1) / \varepsilon) / \alpha \rfloor_+ + 1$,
ensuring weak bias strictly below $\varepsilon / \sqrt{2}$. -/
@[expose] noncomputable def gilesLevelCount (α c₁ ε : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α) + 1

/-- Definitional expansion of `ProbabilityTheory.gilesLevelCount`. -/
lemma gilesLevelCount_def (α c₁ ε : ℝ) :
    gilesLevelCount α c₁ ε = Nat.floor (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α) + 1 :=
  rfl

/-- Definitional evaluation formula for `ProbabilityTheory.gilesLevelCount`. -/
@[simp, grind =]
lemma gilesLevelCount_apply (α c₁ ε : ℝ) :
    gilesLevelCount α c₁ ε = Nat.floor (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α) + 1 :=
  rfl

/-- `ProbabilityTheory.gilesLevelCount` is always at least $1$. -/
lemma gilesLevelCount_pos (α c₁ ε : ℝ) : 1 ≤ gilesLevelCount α c₁ ε := by
  rw [gilesLevelCount_apply]; omega

/-- Weak-bias decay bound for `ProbabilityTheory.gilesLevelCount`: for $\alpha > 0$,
$\varepsilon > 0$, and any $c_1 \in \mathbb{R}$,
$c_1 2^{-\alpha L(\alpha, c_1, \varepsilon)} < \varepsilon / \sqrt{2}$. -/
theorem mul_two_pow_neg_gilesLevelCount_lt {α : ℝ} (hα : 0 < α) (c₁ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ)) < ε / Real.sqrt 2 := by
  have hM : 0 < max c₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right c₁ 1)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have harg : 0 < Real.sqrt 2 * max c₁ 1 / ε := div_pos (mul_pos hsqrt2 hM) hε
  have hlt : Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α < (gilesLevelCount α c₁ ε : ℝ) := by
    rw [gilesLevelCount_apply, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hpow : Real.sqrt 2 * max c₁ 1 / ε < (2 : ℝ) ^ (α * (gilesLevelCount α c₁ ε : ℝ)) := by
    have hm := Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_iff₀' hα).mp hlt)
    rwa [Real.rpow_logb zero_lt_two (by norm_num) harg] at hm
  have hpos_pow : 0 < (2 : ℝ) ^ (α * (gilesLevelCount α c₁ ε : ℝ)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hinv : (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ)) < ε / (Real.sqrt 2 * max c₁ 1) := by
    rw [show -α * (gilesLevelCount α c₁ ε : ℝ) = -(α * (gilesLevelCount α c₁ ε : ℝ)) by ring,
      Real.rpow_neg zero_le_two, lt_div_iff₀ (mul_pos hsqrt2 hM), inv_mul_lt_iff₀ hpos_pow]
    have h1 := mul_lt_mul_of_pos_right hpow hε
    rwa [div_mul_cancel₀ _ hε.ne'] at h1
  have hmax_lt : max c₁ 1 * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ)) < ε / Real.sqrt 2 :=
    (mul_lt_mul_of_pos_left hinv hM).trans_eq (by field_simp [hM.ne', hsqrt2.ne'])
  exact (mul_le_mul_of_nonneg_right (le_max_left c₁ 1)
    (Real.rpow_nonneg zero_le_two _)).trans_lt hmax_lt

/-- Exponential upper bound on $2^{L(\alpha, c_1, \varepsilon)}$ whenever $\alpha > 0$ and
$0 < \varepsilon \le \sqrt{2}\,\max(c_1, 1)$. -/
theorem two_pow_gilesLevelCount_le {α : ℝ} (hα : 0 < α) (c₁ : ℝ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ Real.sqrt 2 * max c₁ 1) :
    (2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ) ≤ 2 * (Real.sqrt 2 * max c₁ 1 / ε) ^ (1 / α) := by
  have harg_ge : 1 ≤ Real.sqrt 2 * max c₁ 1 / ε := (one_le_div hε0).mpr hε1
  have hx_nn : 0 ≤ Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α :=
    div_nonneg (Real.logb_nonneg one_lt_two harg_ge) hα.le
  have hL_le : (gilesLevelCount α c₁ ε : ℝ) ≤ Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α + 1 := by
    rw [gilesLevelCount_apply, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hx_nn]
  calc (2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ)
      ≤ (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α + 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hL_le
    _ = 2 * ((2 : ℝ) ^ Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε)) ^ (1 / α) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm 2, div_eq_mul_one_div,
          Real.rpow_mul zero_le_two]
    _ = 2 * (Real.sqrt 2 * max c₁ 1 / ε) ^ (1 / α) := by
        rw [Real.rpow_logb zero_lt_two (by norm_num) (zero_lt_one.trans_le harg_ge)]

/-- Explicit logarithmic growth bound for `ProbabilityTheory.gilesLevelCount` on
$\varepsilon \in (0, e^{-1})$. -/
theorem gilesLevelCount_add_one_le {α : ℝ} (hα : 0 < α) (c₁ : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    (gilesLevelCount α c₁ ε : ℝ) + 1 ≤
      ((1 + Real.log (Real.sqrt 2 * max c₁ 1)) / (α * Real.log 2) + 2) * (-Real.log ε) := by
  have hε0 := hε.1; have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hC1_gt : 1 < Real.sqrt 2 * max c₁ 1 := by nlinarith [le_max_right c₁ 1]
  have hx_nn : 0 ≤ Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α :=
    div_nonneg (Real.logb_nonneg one_lt_two ((one_le_div hε0).mpr (hε1.le.trans hC1_gt.le))) hα.le
  have hneg_log_gt : 1 < -Real.log ε := by
    have hlog_lt := Real.log_lt_log hε0 hε.2; rw [Real.log_exp] at hlog_lt; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogC_pos : 0 ≤ Real.log (Real.sqrt 2 * max c₁ 1) := (Real.log_pos hC1_gt).le
  have hL_le : (gilesLevelCount α c₁ ε : ℝ) + 1 ≤
      Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α + 2 := by
    rw [gilesLevelCount_apply, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hx_nn]
  have hlogb_eq : Real.logb 2 (Real.sqrt 2 * max c₁ 1 / ε) / α =
      (-Real.log ε) / (α * Real.log 2) + Real.log (Real.sqrt 2 * max c₁ 1) / (α * Real.log 2) := by
    rw [Real.logb, Real.log_div (zero_lt_one.trans hC1_gt).ne' hε0.ne']; ring
  have hmul : Real.log (Real.sqrt 2 * max c₁ 1) / (α * Real.log 2) + 2 ≤
      (Real.log (Real.sqrt 2 * max c₁ 1) / (α * Real.log 2) + 2) * (-Real.log ε) :=
    le_mul_of_one_le_right (by positivity) hneg_log_gt.le
  linarith [show ((1 + Real.log (Real.sqrt 2 * max c₁ 1)) / (α * Real.log 2) + 2) *
    (-Real.log ε) = (-Real.log ε) / (α * Real.log 2) +
    (Real.log (Real.sqrt 2 * max c₁ 1) / (α * Real.log 2) + 2) * (-Real.log ε) by ring]

/-- Existential logarithmic bound for `ProbabilityTheory.gilesLevelCount` on
$\varepsilon \in (0, e^{-1})$. -/
theorem exists_gilesLevelCount_add_one_le_mul_neg_log {α : ℝ} (hα : 0 < α) (c₁ : ℝ) :
    ∃ K > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (gilesLevelCount α c₁ ε : ℝ) + 1 ≤ K * (-Real.log ε) := by
  have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hC1_gt : 1 < Real.sqrt 2 * max c₁ 1 := by nlinarith [le_max_right c₁ 1]
  have hlogC_pos : 0 < Real.log (Real.sqrt 2 * max c₁ 1) := Real.log_pos hC1_gt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨(1 + Real.log (Real.sqrt 2 * max c₁ 1)) / (α * Real.log 2) + 2, by positivity,
    fun _ hε ↦ gilesLevelCount_add_one_le hα c₁ hε⟩

/-- Giles's discrete sample count allocation using the upper geometric envelopes
$\max(c_2, 1) 2^{-\beta \ell}$ and $\max(c_3, 1) 2^{w \ell}$ across levels
$0 \le \ell \le L(\alpha, c_1, \varepsilon)$. -/
@[expose] noncomputable def gilesEnvelopeSampleCount (α β w c₁ c₂ c₃ ε : ℝ) : ℕ → ℕ :=
  mlmcOptimalSampleCount (gilesLevelCount α c₁ ε + 1) (ε ^ 2)
    (fun ℓ ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (fun ℓ ↦ max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.gilesEnvelopeSampleCount`. -/
lemma gilesEnvelopeSampleCount_def (α β w c₁ c₂ c₃ ε : ℝ) :
    gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε =
      mlmcOptimalSampleCount (gilesLevelCount α c₁ ε + 1) (ε ^ 2)
        (fun ℓ ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
        (fun ℓ ↦ max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ))) :=
  rfl

/-- Definitional evaluation formula for `ProbabilityTheory.gilesEnvelopeSampleCount`. -/
@[simp, grind =]
lemma gilesEnvelopeSampleCount_apply (α β w c₁ c₂ c₃ ε : ℝ) (ℓ : ℕ) :
    gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ =
      mlmcOptimalSampleCount (gilesLevelCount α c₁ ε + 1) (ε ^ 2)
        (fun k ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (k : ℝ)))
        (fun k ↦ max c₃ 1 * (2 : ℝ) ^ (w * (k : ℝ))) ℓ :=
  rfl

/-- Strict positivity $N_\ell \ge 1$ of `ProbabilityTheory.gilesEnvelopeSampleCount` at every
active level $0 \le \ell \le L(\alpha, c_1, \varepsilon)$ when $\varepsilon \neq 0$. -/
lemma gilesEnvelopeSampleCount_pos (α β w c₁ c₂ c₃ : ℝ) {ε : ℝ} (hε : ε ≠ 0) {ℓ : ℕ}
    (hℓ : ℓ ≤ gilesLevelCount α c₁ ε) :
    1 ≤ gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ := by
  rw [gilesEnvelopeSampleCount_apply]
  refine mlmcOptimalSampleCount_pos (Nat.le_add_left 1 _) (sq_pos_of_ne_zero hε)
    (fun _ _ ↦ mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1))
      (Real.rpow_pos_of_pos zero_lt_two _))
    (fun _ _ ↦ mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right c₃ 1))
      (Real.rpow_pos_of_pos zero_lt_two _))
    (Nat.lt_succ_of_le hℓ)

/-- Giles's asymptotic complexity cost factor across the three variance-vs-work regimes:
$\varepsilon^{-2}$ when $w < \beta$, $\varepsilon^{-2} (\log \varepsilon)^2$ when $\beta = w$,
and $\varepsilon^{-(2 + (w - \beta) / \alpha)}$ when $\beta < w$. -/
@[expose] noncomputable def gilesCostFactor (α β w ε : ℝ) : ℝ :=
  if w < β then ε ^ (-(2 : ℝ))
  else if β = w then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
  else ε ^ (-(2 + (w - β) / α))

/-- Definitional expansion of `ProbabilityTheory.gilesCostFactor`. -/
lemma gilesCostFactor_def (α β w ε : ℝ) :
    gilesCostFactor α β w ε =
      if w < β then ε ^ (-(2 : ℝ))
      else if β = w then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
      else ε ^ (-(2 + (w - β) / α)) :=
  rfl

/-- Definitional evaluation formula for `ProbabilityTheory.gilesCostFactor`. -/
@[simp, grind =]
lemma gilesCostFactor_apply (α β w ε : ℝ) :
    gilesCostFactor α β w ε =
      if w < β then ε ^ (-(2 : ℝ))
      else if β = w then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
      else ε ^ (-(2 + (w - β) / α)) :=
  rfl

/-- Evaluation of `ProbabilityTheory.gilesCostFactor` in the variance-dominated regime
$w < \beta$. -/
theorem gilesCostFactor_of_lt (α : ℝ) {β w : ℝ} (h : w < β) (ε : ℝ) :
    gilesCostFactor α β w ε = ε ^ (-(2 : ℝ)) := by rw [gilesCostFactor_apply]; split_ifs; rfl

/-- Evaluation of `ProbabilityTheory.gilesCostFactor` in the balanced regime $\beta = w$. -/
theorem gilesCostFactor_of_eq (α : ℝ) {β w : ℝ} (h : β = w) (ε : ℝ) :
    gilesCostFactor α β w ε = ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2 := by
  subst h; rw [gilesCostFactor_apply]; split_ifs with hlt heq <;> [exact (lt_irrefl _ hlt).elim;
    rfl; exact (heq rfl).elim]

/-- Evaluation of `ProbabilityTheory.gilesCostFactor` in the work-dominated regime $\beta < w$. -/
theorem gilesCostFactor_of_gt (α : ℝ) {β w : ℝ} (h : β < w) (ε : ℝ) :
    gilesCostFactor α β w ε = ε ^ (-(2 + (w - β) / α)) := by
  rw [gilesCostFactor_apply]; split_ifs with hlt heq <;> [exact (lt_asymm h hlt).elim;
    exact (h.ne heq).elim; rfl]

/-- Nonnegativity of `ProbabilityTheory.gilesCostFactor` for $\varepsilon \ge 0$. -/
lemma gilesCostFactor_nonneg (α β w : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ gilesCostFactor α β w ε := by
  rw [gilesCostFactor_apply]; split_ifs <;>
    [exact Real.rpow_nonneg hε _; exact mul_nonneg (Real.rpow_nonneg hε _) (sq_nonneg _);
      exact Real.rpow_nonneg hε _]

/-- Strict positivity of `ProbabilityTheory.gilesCostFactor` for $\varepsilon > 0$ with
$\varepsilon \neq 1$. -/
lemma gilesCostFactor_pos (α β w : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≠ 1) :
    0 < gilesCostFactor α β w ε := by
  rw [gilesCostFactor_apply]; split_ifs <;> [exact Real.rpow_pos_of_pos hε0 _;
    exact mul_pos (Real.rpow_pos_of_pos hε0 _)
      (sq_pos_of_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hε0 hε1));
    exact Real.rpow_pos_of_pos hε0 _]

end GeometricMeshAndParameters

section GeometricSumsAndLevelSelection

private lemma rpow_mul_natCast_eq {M : ℝ} (hM : 0 ≤ M) (θ : ℝ) (l : ℕ) :
    M ^ (θ * (l : ℝ)) = (M ^ θ) ^ l := by
  rw [Real.rpow_mul hM, Real.rpow_natCast]

/-- Geometric sum upper bound in the decaying regime $\theta < 0$: for $M > 1$,
$\sum_{\ell=0}^L M^{\theta \ell} \le \frac{1}{1 - M^\theta}$. -/
theorem sum_rpow_mul_le_of_neg {M : ℝ} (hM : 1 < M) {θ : ℝ} (hθ : θ < 0) (L : ℕ) :
    ∑ l ∈ range (L + 1), M ^ (θ * (l : ℝ)) ≤ 1 / (1 - M ^ θ) := by
  have hM0 : 0 ≤ M := (zero_lt_one.trans hM).le
  have hr_pos : 0 < M ^ θ := Real.rpow_pos_of_pos (zero_lt_one.trans hM) θ
  have hr_lt : M ^ θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hM hθ
  rw [sum_congr rfl fun l _ ↦ rpow_mul_natCast_eq hM0 θ l, geom_sum_eq hr_lt.ne (L + 1),
    ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_pos hr_pos (L + 1)]) (sub_pos.mpr hr_lt).le

/-- Geometric sum evaluation in the balanced regime $\theta = 0$:
$\sum_{\ell=0}^L M^{0 \cdot \ell} = L + 1$. -/
theorem sum_rpow_mul_of_zero (M : ℝ) (L : ℕ) :
    ∑ l ∈ range (L + 1), M ^ ((0 : ℝ) * (l : ℝ)) = (L + 1 : ℝ) := by simp

/-- Geometric sum upper bound in the growing regime $\theta > 0$: for $M > 1$,
$\sum_{\ell=0}^L M^{\theta \ell} \le \frac{M^{\theta L}}{1 - M^{-\theta}}$. -/
theorem sum_rpow_mul_le_of_pos {M : ℝ} (hM : 1 < M) {θ : ℝ} (hθ : 0 < θ) (L : ℕ) :
    ∑ l ∈ range (L + 1), M ^ (θ * (l : ℝ)) ≤ M ^ (θ * (L : ℝ)) / (1 - M ^ (-θ)) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hr_pos : 0 < M ^ θ := Real.rpow_pos_of_pos hM0 θ
  have hr_gt : 1 < M ^ θ := Real.one_lt_rpow hM hθ
  rw [sum_congr rfl fun l _ ↦ rpow_mul_natCast_eq hM0.le θ l, geom_sum_eq hr_gt.ne' (L + 1),
    rpow_mul_natCast_eq hM0.le θ L, Real.rpow_neg hM0.le]
  have h_sub_pos : 0 < M ^ θ - 1 := sub_pos.mpr hr_gt
  have h_den_pos : 0 < 1 - (M ^ θ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt)
  refine (div_le_div_of_nonneg_right (sub_one_lt ((M ^ θ) ^ (L + 1))).le h_sub_pos.le).trans_eq ?_
  rw [pow_succ]; field_simp [hr_pos.ne', h_sub_pos.ne', h_den_pos.ne']

/-- Finite geometric sum upper bound for negative base-$2$ exponent $r < 0$:
$\sum_{\ell=0}^L 2^{r \ell} \le (1 - 2^r)^{-1}$. -/
theorem sum_range_two_pow_mul_le_of_neg (L : ℕ) {r : ℝ} (hr : r < 0) :
    ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ (r * (ℓ : ℝ)) ≤ (1 - (2 : ℝ) ^ r)⁻¹ := by
  simpa [one_div] using sum_rpow_mul_le_of_neg one_lt_two hr L

/-- Exact finite sum evaluation at exponent $r = 0$: $\sum_{\ell=0}^L 2^{0 \cdot \ell} = L + 1$. -/
theorem sum_range_two_pow_mul_eq_of_zero (L : ℕ) :
    ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ ((0 : ℝ) * (ℓ : ℝ)) = (L : ℝ) + 1 := by simp

/-- Finite geometric sum upper bound for positive base-$2$ exponent $r > 0$:
$\sum_{\ell=0}^L 2^{r \ell} \le \frac{2^r}{2^r - 1} 2^{r L}$. -/
theorem sum_range_two_pow_mul_le_of_pos (L : ℕ) {r : ℝ} (hr : 0 < r) :
    ∑ ℓ ∈ range (L + 1), (2 : ℝ) ^ (r * (ℓ : ℝ)) ≤
      ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) * (2 : ℝ) ^ (r * (L : ℝ)) := by
  have hr_pos : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos zero_lt_two r
  have hsub : (2 : ℝ) ^ r - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow one_lt_two hr).ne'
  have hden : 1 - (2 : ℝ) ^ (-r) ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hr)).ne'
  refine (sum_rpow_mul_le_of_pos one_lt_two hr L).trans_eq ?_
  rw [Real.rpow_neg zero_le_two]; field_simp [hr_pos.ne', hsub, hden]

private lemma mlmcLevel_prev_rpow_le {c₁ α h₀ M ε : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hε : 0 < ε) {k : ℕ}
    (hk : ε / Real.sqrt 2 ≤ c₁ * (h₀ * M⁻¹ ^ k) ^ α) :
    M ^ (α * (k : ℝ)) ≤ Real.sqrt 2 * c₁ * h₀ ^ α / ε := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  rw [← mlmcMeshSize_apply, mlmcMeshSize_rpow_eq hh₀.le hM0 α k, neg_mul,
    Real.rpow_neg hM0.le] at hk
  have hMak_pos : 0 < M ^ (α * (k : ℝ)) := Real.rpow_pos_of_pos hM0 _
  refine (le_div_iff₀ hε).mpr ((mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mp hk) hMak_pos.le).trans_eq ?_)
  field_simp [hMak_pos.ne']

/-- Bias-driven level selection for any tolerance $\varepsilon > 0$: given $c_1, \alpha, h_0 > 0$
and $M > 1$, there exists a finest level $L \in \mathbb{N}$ such that
$c_1 (h_0 M^{-L})^\alpha < \varepsilon / \sqrt{2}$,
$\bigl(c_1 (h_0 M^{-L})^\alpha\bigr)^2 < \varepsilon^2 / 2$, either $L = 0$ (when
$c_1 h_0^\alpha < \varepsilon / \sqrt{2}$) or $L \ge 1$ with
$\varepsilon / \sqrt{2} \le c_1 (h_0 M^{-(L-1)})^\alpha$, and tight bounds hold for both
$M^{\gamma L}$ (uniformly in $\gamma > 0$) and $L + 1$. -/
theorem exists_mlmcLevel_bias_lt {c₁ α h₀ M ε : ℝ}
    (hc₁ : 0 < c₁) (hα : 0 < α) (hh₀ : 0 < h₀) (hM : 1 < M) (hε : 0 < ε) :
    ∃ L : ℕ,
      c₁ * (h₀ * M⁻¹ ^ L) ^ α < ε / Real.sqrt 2 ∧
      (c₁ * (h₀ * M⁻¹ ^ L) ^ α) ^ 2 < ε ^ 2 / 2 ∧
      ((L = 0 ∧ c₁ * h₀ ^ α < ε / Real.sqrt 2) ∨
        (1 ≤ L ∧ ε / Real.sqrt 2 ≤ c₁ * (h₀ * M⁻¹ ^ (L - 1)) ^ α)) ∧
      (∀ {γ : ℝ}, 0 < γ →
        M ^ (γ * (L : ℝ)) ≤
          max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α) * ε ^ (-(γ / α)))) ∧
      (L + 1 : ℝ) ≤
        max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
          max 0 (-Real.log ε / (α * Real.log M)) := by
  classical
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hMa_gt : 1 < M ^ α := Real.one_lt_rpow hM hα
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  have h_ex : ∃ l : ℕ, c₁ * (h₀ * M⁻¹ ^ l) ^ α < ε / Real.sqrt 2 := by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (Real.sqrt 2 * c₁ * h₀ ^ α / ε) hMa_gt
    have hpow_pos : 0 < (M ^ α) ^ l := pow_pos (zero_lt_one.trans hMa_gt) l
    have h_eq : (h₀ * M⁻¹ ^ l) ^ α = h₀ ^ α / (M ^ α) ^ l := by
      rw [← mlmcMeshSize_apply, mlmcMeshSize_rpow_eq hh₀.le hM0 α l,
        show -α * (l : ℝ) = -(α * (l : ℝ)) by ring, Real.rpow_neg hM0.le,
        rpow_mul_natCast_eq hM0.le α l, div_eq_mul_inv]
    refine ⟨l, ?_⟩; rw [h_eq, lt_div_iff₀ hsqrt2]
    have h1 : (Real.sqrt 2 * c₁ * h₀ ^ α) / (M ^ α) ^ l < ((M ^ α) ^ l * ε) / (M ^ α) ^ l :=
      div_lt_div_of_pos_right ((div_lt_iff₀ hε).mp hl) hpow_pos
    rw [mul_div_cancel_left₀ ε hpow_pos.ne'] at h1; linarith [show
      c₁ * (h₀ ^ α / (M ^ α) ^ l) * Real.sqrt 2 = (Real.sqrt 2 * c₁ * h₀ ^ α) / (M ^ α) ^ l by ring]
  let L := Nat.find h_ex
  have hL_spec : c₁ * (h₀ * M⁻¹ ^ L) ^ α < ε / Real.sqrt 2 := Nat.find_spec h_ex
  have hL_sq : (c₁ * (h₀ * M⁻¹ ^ L) ^ α) ^ 2 < ε ^ 2 / 2 := by
    have hsq := pow_lt_pow_left₀ hL_spec
      (mul_nonneg hc₁.le (Real.rpow_nonneg (mlmcMeshSize_pos hh₀ hM0 L).le _)) two_ne_zero
    rwa [div_pow, Real.sq_sqrt zero_le_two] at hsq
  have h_prev_case : (L = 0 ∧ c₁ * h₀ ^ α < ε / Real.sqrt 2) ∨
      (1 ≤ L ∧ ε / Real.sqrt 2 ≤ c₁ * (h₀ * M⁻¹ ^ (L - 1)) ^ α) := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · exact Or.inl ⟨hL0, by simpa [hL0] using hL_spec⟩
    · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
      exact Or.inr ⟨hL1, le_of_not_gt (Nat.find_min h_ex (Nat.sub_lt hL1 zero_lt_one))⟩
  have h_pow_prev : 1 ≤ L → M ^ (α * ((L - 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 * c₁ * h₀ ^ α / ε :=
    fun hL1 ↦ mlmcLevel_prev_rpow_le hh₀ hM hε
      (le_of_not_gt (Nat.find_min h_ex (Nat.sub_lt hL1 zero_lt_one)))
  refine ⟨L, hL_spec, hL_sq, h_prev_case, ?_, ?_⟩
  · intro γ hγ; rcases eq_or_ne L 0 with hL0 | hL0
    · simp [hL0]
    · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
      have h_rpow_le := Real.rpow_le_rpow (Real.rpow_pos_of_pos hM0 _).le
        (h_pow_prev hL1) (div_pos hγ hα).le
      rw [show (M ^ (α * ((L - 1 : ℕ) : ℝ))) ^ (γ / α) = M ^ (γ * ((L - 1 : ℕ) : ℝ)) from by
            rw [← Real.rpow_mul hM0.le]; congr 1; field_simp [hα.ne'],
          show (Real.sqrt 2 * c₁ * h₀ ^ α / ε) ^ (γ / α) =
              (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α) * ε ^ (-(γ / α)) from by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hε.le),
              Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]] at h_rpow_le
      have hL_cast : (L : ℝ) = 1 + ((L - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L = 1 + (L - 1))
      rw [show M ^ (γ * (L : ℝ)) = M ^ γ * M ^ (γ * ((L - 1 : ℕ) : ℝ)) from by
        rw [hL_cast, mul_add, mul_one, Real.rpow_add hM0], mul_assoc]
      exact (mul_le_mul_of_nonneg_left h_rpow_le (Real.rpow_pos_of_pos hM0 γ).le).trans
        (le_max_right _ _)
  · rcases eq_or_ne L 0 with hL0 | hL0
    · simpa [hL0] using (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
    · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
      have h_log_le := Real.log_le_log (Real.rpow_pos_of_pos hM0 _) (h_pow_prev hL1)
      rw [Real.log_rpow hM0, Real.log_div (by positivity) hε.ne'] at h_log_le
      have hden_pos : 0 < α * Real.log M := mul_pos hα (Real.log_pos hM)
      have hk_le : ((L - 1 : ℕ) : ℝ) ≤ Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) +
          (-Real.log ε / (α * Real.log M)) := by
        have h_mul : ((L - 1 : ℕ) : ℝ) * (α * Real.log M) ≤
            Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) - Real.log ε := by linarith
        exact ((le_div_iff₀ hden_pos).mpr h_mul).trans_eq (by ring)
      rw [show (L + 1 : ℝ) = ((L - 1 : ℕ) : ℝ) + 2 from by
        exact_mod_cast (by omega : L + 1 = (L - 1) + 2)]
      exact (by linarith : ((L - 1 : ℕ) : ℝ) + 2 ≤ _).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Bias-driven level selection when $\varepsilon \in (0, 1]$: produces $L \in \mathbb{N}$
with $c_1 (h_0 M^{-L})^\alpha < \varepsilon / \sqrt{2}$,
$\bigl(c_1 (h_0 M^{-L})^\alpha\bigr)^2 < \varepsilon^2 / 2$, a uniform factor bound
$M^{\gamma L} \le C_\gamma \varepsilon^{-\gamma / \alpha}$ for every $\gamma > 0$, and a
logarithmic level bound $L + 1 \le C_{\log}(-\log \varepsilon)$ whenever
$\varepsilon < e^{-1}$. -/
theorem exists_mlmcLevel_bias_lt_of_le_one {c₁ α h₀ M ε : ℝ}
    (hc₁ : 0 < c₁) (hα : 0 < α) (hh₀ : 0 < h₀) (hM : 1 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L : ℕ,
      c₁ * (h₀ * M⁻¹ ^ L) ^ α < ε / Real.sqrt 2 ∧
      (c₁ * (h₀ * M⁻¹ ^ L) ^ α) ^ 2 < ε ^ 2 / 2 ∧
      (∀ {γ : ℝ}, 0 < γ →
        M ^ (γ * (L : ℝ)) ≤
          max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) * ε ^ (-(γ / α))) ∧
      (ε < Real.exp (-1) →
        (L + 1 : ℝ) ≤
          (max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
            1 / (α * Real.log M)) * (-Real.log ε)) := by
  obtain ⟨L, hL_bias, hL_sq, _, hL_rpow, hL_lin⟩ := exists_mlmcLevel_bias_lt hc₁ hα hh₀ hM hε0
  refine ⟨L, hL_bias, hL_sq, fun {γ} hγ ↦ ?_, fun hε_exp ↦ ?_⟩
  · have h_base : 1 ≤ ε ^ (-(γ / α)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (neg_nonpos.mpr (div_pos hγ hα).le)
    have h_max_ge : 1 ≤ max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) := le_max_left _ _
    exact (hL_rpow hγ).trans (max_le
      (by simpa [one_mul] using mul_le_mul h_max_ge h_base zero_le_one (zero_le_one.trans h_max_ge))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hε0 _).le))
  · have h_neg_log_gt : 1 < -Real.log ε := by
      have := (Real.log_lt_iff_lt_exp hε0).mpr hε_exp; linarith
    have hden_pos : 0 < α * Real.log M := mul_pos hα (Real.log_pos hM)
    have h_max0 : max 0 (-Real.log ε / (α * Real.log M)) =
        (1 / (α * Real.log M)) * (-Real.log ε) := by
      rw [max_eq_right (div_nonneg (by linarith) hden_pos.le)]; ring
    have h_mul1 := le_mul_of_one_le_right (zero_le_one.trans
      (le_max_left 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2)))
      h_neg_log_gt.le
    linarith [hL_lin, h_max0]

/-- Ceiling dominance inequality: when $\alpha \ge \min(\beta, w) / 2$ with $\alpha > 0$
and $\varepsilon \in (0, e^{-1})$, the ceiling overhead exponent $w / \alpha$ is dominated by
`ProbabilityTheory.gilesCostFactor`:
$\varepsilon^{-w / \alpha} \le g(\alpha, \beta, w, \varepsilon)$. -/
theorem rpow_neg_div_le_gilesCostFactor {α β w : ℝ} (hα : 0 < α)
    (hα_min : min β w / 2 ≤ α) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    ε ^ (-(w / α)) ≤ gilesCostFactor α β w ε := by
  have hε0 := hε.1; have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
  have hneg_log_gt : 1 < -Real.log ε := by
    have hlog_lt := Real.log_lt_log hε0 hε.2; rw [Real.log_exp] at hlog_lt; linarith
  have hsq_log : 1 ≤ (Real.log ε) ^ 2 := by
    simpa [neg_sq] using one_le_pow₀ (n := 2) hneg_log_gt.le
  rcases lt_trichotomy w β with hlt | rfl | hgt
  · rw [gilesCostFactor_of_lt α hlt]; exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
      (neg_le_neg ((div_le_iff₀ hα).mpr (by linarith [min_eq_right hlt.le])))
  · rw [gilesCostFactor_of_eq α rfl]; exact (Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
      (neg_le_neg ((div_le_iff₀ hα).mpr (by linarith [min_self w])))).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hε0.le _) hsq_log)
  · rw [gilesCostFactor_of_gt α hgt]
    have hβα : β / α ≤ 2 := (div_le_iff₀ hα).mpr (by linarith [min_eq_left hgt.le])
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
      (neg_le_neg (by rw [show w / α = β / α + (w - β) / α by ring]; linarith))

end GeometricSumsAndLevelSelection

section GilesComplexityAndMeasureBridge

/-- Explicit theoretical MSE bound $< \varepsilon^2$ for
`ProbabilityTheory.gilesLevelCount` and `ProbabilityTheory.gilesEnvelopeSampleCount`. -/
theorem mlmcTheoreticalMSE_gilesEnvelopeSampleCount_lt
    {α β w c₁ c₂ c₃ ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {V : ℕ → ℝ} {B : ℕ → ℝ}
    (hV : ∀ ℓ ≤ gilesLevelCount α c₁ ε, 0 ≤ V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hB : |B (gilesLevelCount α c₁ ε)| ≤ c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ))) :
    mlmcTheoreticalMSE (gilesLevelCount α c₁ ε + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ : ℝ)) V
        (B (gilesLevelCount α c₁ ε)) < ε ^ 2 := by
  let L := gilesLevelCount α c₁ ε; let m := gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε
  let Vtilde : ℕ → ℝ := fun ℓ ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ))
  have hvar_tilde : mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Vtilde ≤ ε ^ 2 / 2 :=
    mlmcTotalVariance_mlmcOptimalSampleCount_le (Nat.le_add_left 1 L) (sq_pos_of_ne_zero hε.ne')
      (fun _ _ ↦ mul_pos (zero_lt_one.trans_le (le_max_right _ _))
        (Real.rpow_pos_of_pos zero_lt_two _))
      (fun _ _ ↦ mul_pos (zero_lt_one.trans_le (le_max_right _ _))
        (Real.rpow_pos_of_pos zero_lt_two _))
  have hvar_le : mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V ≤
      mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Vtilde := sum_le_sum fun ℓ hℓ ↦
    div_le_div_of_nonneg_right ((hV ℓ (Nat.lt_succ_iff.mp (mem_range.mp hℓ))).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg zero_le_two _)))
      (Nat.cast_nonneg _)
  have hbias_sq : B L ^ 2 < ε ^ 2 / 2 := by
    have hsq := pow_lt_pow_left₀ (hB.trans_lt (mul_two_pow_neg_gilesLevelCount_lt hα c₁ hε))
      (abs_nonneg _) two_ne_zero
    rwa [sq_abs, div_pow, Real.sq_sqrt zero_le_two] at hsq
  rw [mlmcTheoreticalMSE_apply]; linarith

private lemma two_pow_gilesLevelCount_rpow_le {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (c₁ : ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) :
    ((2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ)) ^ p ≤
      (2 * (Real.sqrt 2 * max c₁ 1) ^ (1 / α)) ^ p * ε ^ (-(p / α)) := by
  have hε0 := hε.1; have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hC1_gt : 1 < Real.sqrt 2 * max c₁ 1 := by nlinarith [le_max_right c₁ 1]
  have h2L : (2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ) ≤
      (2 * (Real.sqrt 2 * max c₁ 1) ^ (1 / α)) * ε ^ (-(1 / α)) :=
    (two_pow_gilesLevelCount_le hα c₁ hε0 (hε1.le.trans hC1_gt.le)).trans_eq (by
      rw [Real.div_rpow (by positivity) hε0.le, Real.rpow_neg hε0.le, div_eq_mul_inv]; ring)
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2L hp.le
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le,
    show -(1 / α) * p = -(p / α) by ring] at h1

private lemma gilesCost_term1_le {α β w M₂ M₃ A K : ℝ}
    (hM₂ : 0 < M₂) (hM₃ : 0 < M₃) (hA : 0 < A) (hK : 0 < K) (L : ℝ → ℕ)
    (hL_log : β = w → ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), (L ε : ℝ) + 1 ≤ K * (-Real.log ε))
    (hL_diff : β < w → ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (2 : ℝ) ^ ((w - β) * (L ε : ℝ)) ≤ A * ε ^ (-((w - β) / α))) :
    ∃ C₁ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (2 / ε ^ 2) * (∑ ℓ ∈ range (L ε + 1),
        Real.sqrt (M₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) * (M₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))))) ^ 2 ≤
        C₁ * gilesCostFactor α β w ε := by
  have hsqrt_eq : ∀ ℓ : ℕ, Real.sqrt (M₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) *
      (M₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)))) =
      Real.sqrt (M₂ * M₃) * (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ)) := fun ℓ ↦ by
    have hprod : M₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)) * (M₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))) =
        (M₂ * M₃) * ((2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        mul_mul_mul_comm, ← Real.rpow_add zero_lt_two]; congr 2; push_cast; ring
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg zero_le_two _)]
  have h_inv_sq : ∀ {ε : ℝ}, 0 < ε → 2 / ε ^ 2 = 2 * ε ^ (-(2 : ℝ)) := fun {ε} hε ↦ by
    rw [Real.rpow_neg hε.le, Real.rpow_two, div_eq_mul_inv]
  rcases lt_trichotomy w β with hlt | heq | hgt
  · have hden : 0 < 1 - (2 : ℝ) ^ ((w - β) / 2) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    refine ⟨2 * M₂ * M₃ * ((1 - (2 : ℝ) ^ ((w - β) / 2))⁻¹) ^ 2, by positivity, fun ε hε ↦ ?_⟩
    have hεr : 0 ≤ ε ^ (-(2 : ℝ)) := Real.rpow_nonneg hε.1.le _
    rw [gilesCostFactor_of_lt α hlt, sum_congr rfl fun ℓ _ ↦ hsqrt_eq ℓ, ← mul_sum, mul_pow,
      Real.sq_sqrt (by positivity), h_inv_sq hε.1]
    have hS_sq := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.rpow_nonneg zero_le_two _)
      (sum_range_two_pow_mul_le_of_neg (L ε) (r := (w - β) / 2) (by linarith)) 2
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hS_sq (by positivity)).trans_eq (by ring)
  · refine ⟨2 * M₂ * M₃ * K ^ 2, by positivity, fun ε hε ↦ ?_⟩
    have hεr : 0 ≤ ε ^ (-(2 : ℝ)) := Real.rpow_nonneg hε.1.le _
    rw [gilesCostFactor_of_eq α heq.symm, sum_congr rfl fun ℓ _ ↦ hsqrt_eq ℓ]
    have hsqrt_sq : Real.sqrt (M₂ * M₃) ^ 2 = M₂ * M₃ := Real.sq_sqrt (by positivity)
    simp only [show (w - β) / 2 = 0 by linarith, zero_mul, Real.rpow_zero, mul_one, sum_const,
      card_range, nsmul_eq_mul, mul_pow, Nat.cast_add, Nat.cast_one, hsqrt_sq, h_inv_sq hε.1]
    have hL_sq : ((L ε : ℝ) + 1) ^ 2 ≤ K ^ 2 * (Real.log ε) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (hL_log heq.symm ε hε) 2).trans_eq (by ring)
    rw [mul_comm _ (M₂ * M₃), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hL_sq (by positivity)).trans_eq (by ring)
  · have hden : 0 < (2 : ℝ) ^ ((w - β) / 2) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow one_lt_two (by linarith))
    let R := (2 : ℝ) ^ ((w - β) / 2) / ((2 : ℝ) ^ ((w - β) / 2) - 1)
    have hR : 0 < R := div_pos (Real.rpow_pos_of_pos zero_lt_two _) hden
    refine ⟨2 * M₂ * M₃ * R ^ 2 * A, by positivity, fun ε hε ↦ ?_⟩
    have hεr : 0 ≤ ε ^ (-(2 : ℝ)) := Real.rpow_nonneg hε.1.le _
    rw [gilesCostFactor_of_gt α hgt, sum_congr rfl fun ℓ _ ↦ hsqrt_eq ℓ, ← mul_sum, mul_pow,
      Real.sq_sqrt (by positivity), h_inv_sq hε.1]
    have hS_sq := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.rpow_nonneg zero_le_two _)
      (sum_range_two_pow_mul_le_of_pos (L ε) (r := (w - β) / 2) (by linarith)) 2
    have hpow_sq : ((2 : ℝ) ^ (((w - β) / 2) * (L ε : ℝ))) ^ 2 =
        (2 : ℝ) ^ ((w - β) * (L ε : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
    have h1 : 2 * ε ^ (-(2 : ℝ)) * (M₂ * M₃ * (∑ x ∈ range (L ε + 1),
        (2 : ℝ) ^ (((w - β) / 2) * (x : ℝ))) ^ 2) ≤
        2 * M₂ * M₃ * R ^ 2 * ε ^ (-(2 : ℝ)) * (2 : ℝ) ^ ((w - β) * (L ε : ℝ)) := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hS_sq (by positivity)).trans_eq
        (by rw [mul_pow, hpow_sq]; ring)
    have h2 := mul_le_mul_of_nonneg_left (hL_diff hgt ε hε)
      (by positivity : 0 ≤ 2 * M₂ * M₃ * R ^ 2 * ε ^ (-(2 : ℝ)))
    refine h1.trans (h2.trans_eq ?_)
    rw [show 2 * M₂ * M₃ * R ^ 2 * ε ^ (-(2 : ℝ)) * (A * ε ^ (-((w - β) / α))) =
      2 * M₂ * M₃ * R ^ 2 * A * (ε ^ (-(2 : ℝ)) * ε ^ (-((w - β) / α))) by ring,
      ← Real.rpow_add hε.1]; congr 2; ring

private lemma gilesCost_term2_le {α β w M₃ A : ℝ} (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α) (hM₃ : 0 < M₃) (hA : 0 < A) (L : ℝ → ℕ)
    (hL_w : ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (2 : ℝ) ^ (w * (L ε : ℝ)) ≤ A * ε ^ (-(w / α))) :
    ∃ C₂ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∑ ℓ ∈ range (L ε + 1), M₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)) ≤ C₂ * gilesCostFactor α β w ε := by
  have hden : 0 < (2 : ℝ) ^ w - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hw)
  let C₂ := M₃ * ((2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1)) * A
  refine ⟨C₂, by positivity, fun ε hε ↦ ?_⟩
  have h1 : ∑ ℓ ∈ range (L ε + 1), M₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)) ≤
      M₃ * ((2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1)) * (2 : ℝ) ^ (w * (L ε : ℝ)) := by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_range_two_pow_mul_le_of_pos (L ε) hw)
      (by positivity)).trans_eq (by ring)
  refine h1.trans ((mul_le_mul_of_nonneg_left (hL_w ε hε) (by positivity)).trans ?_)
  exact (mul_le_mul_of_nonneg_left (rpow_neg_div_le_gilesCostFactor hα hα_min hε)
    (by positivity)).trans_eq' (by dsimp [C₂]; ring)

/-- Explicit uniform cost upper bound for `ProbabilityTheory.gilesEnvelopeSampleCount` across
$\varepsilon \in (0, e^{-1})$, with $c_4 > 0$ depending only on $(\alpha, \beta, w, c_1, c_2, c_3)$.
-/
theorem exists_mlmcTotalCost_gilesEnvelopeSampleCount_le
    {α β w : ℝ} (hα : 0 < α) (hw : 0 < w) (hα_min : min β w / 2 ≤ α)
    (c₁ c₂ c₃ : ℝ) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∀ C : ℕ → ℝ,
      (∀ ℓ ≤ gilesLevelCount α c₁ ε, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))) →
      mlmcTotalCost (gilesLevelCount α c₁ ε + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ : ℝ)) C ≤
        c₄ * gilesCostFactor α β w ε := by
  have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hC1_gt : 1 < Real.sqrt 2 * max c₁ 1 := by nlinarith [le_max_right c₁ 1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogC1_pos : 0 < Real.log (Real.sqrt 2 * max c₁ 1) := Real.log_pos hC1_gt
  let A := 2 * (Real.sqrt 2 * max c₁ 1) ^ (1 / α)
  let K := (1 + Real.log (Real.sqrt 2 * max c₁ 1)) / (α * Real.log 2) + 2
  have hM₂_pos : 0 < max c₂ 1 := zero_lt_one.trans_le (le_max_right c₂ 1)
  have hM₃_pos : 0 < max c₃ 1 := zero_lt_one.trans_le (le_max_right c₃ 1)
  have hL_pow : ∀ {p : ℝ}, 0 < p → ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (2 : ℝ) ^ (p * (gilesLevelCount α c₁ ε : ℝ)) ≤ A ^ p * ε ^ (-(p / α)) := by
    intro p hp ε hε
    have heq : (2 : ℝ) ^ (p * (gilesLevelCount α c₁ ε : ℝ)) =
        ((2 : ℝ) ^ (gilesLevelCount α c₁ ε : ℝ)) ^ p := by
      rw [← Real.rpow_mul zero_le_two, mul_comm]
    rw [heq]; exact two_pow_gilesLevelCount_rpow_le hα hp c₁ hε
  obtain ⟨C₁, hC₁_pos, hterm1⟩ := gilesCost_term1_le (β := β) (w := w) hM₂_pos hM₃_pos
    (Real.rpow_pos_of_pos (by positivity) (w - β)) (by positivity) (gilesLevelCount α c₁)
    (fun _ ε hε ↦ gilesLevelCount_add_one_le hα c₁ hε) (fun hgt ↦ hL_pow (sub_pos.mpr hgt))
  obtain ⟨C₂, hC₂_pos, hterm2⟩ := gilesCost_term2_le hα hw hα_min hM₃_pos
    (Real.rpow_pos_of_pos (by positivity) w) (gilesLevelCount α c₁) (hL_pow hw)
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun ε hε C hC ↦ ?_⟩
  let L := gilesLevelCount α c₁ ε; let m := gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε
  let Ctilde : ℕ → ℝ := fun ℓ ↦ max c₃ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ))
  have hcost_C_le : mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤
      mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Ctilde := sum_le_sum fun ℓ hℓ ↦
    mul_le_mul_of_nonneg_left ((hC ℓ (Nat.lt_succ_iff.mp (mem_range.mp hℓ))).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg zero_le_two _)))
      (Nat.cast_nonneg _)
  have hcost_tilde_le : mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Ctilde ≤
      (2 / ε ^ 2) * (∑ ℓ ∈ range (L + 1),
        Real.sqrt (max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)) * Ctilde ℓ)) ^ 2 +
      ∑ ℓ ∈ range (L + 1), Ctilde ℓ :=
    mlmcTotalCost_mlmcOptimalSampleCount_le (sq_nonneg ε)
      (L := L + 1) (V := fun ℓ ↦ max c₂ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ))) (C := Ctilde)
      (fun _ _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two _))
      (fun _ _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two _))
  linarith [hcost_C_le, hcost_tilde_le, hterm1 ε hε, hterm2 ε hε]

/-- **Giles's Multilevel Monte Carlo Complexity Theorem (abstract deterministic form)**:
given weak bias decay $|B_\ell| \le c_1 2^{-\alpha \ell}$, variance bound
$0 \le V_\ell \le c_2 2^{-\beta \ell}$, and work growth $0 \le C_\ell \le c_3 2^{w \ell}$
with $\alpha, w > 0$, $\beta \in \mathbb{R}$, and $\alpha \ge \min(\beta, w) / 2$, there exists a
uniform constant $c_4 > 0$ such that for every $\varepsilon \in (0, e^{-1})$ there exist a finest
level $L$ and positive sample counts $m_\ell \ge 1$ ($0 \le \ell \le L$) achieving theoretical MSE
$< \varepsilon^2$ at total computational cost $\le c_4\,g(\alpha, \beta, w, \varepsilon)$. -/
theorem giles_mlmc_complexity_bounds
    {α β w c₁ c₂ c₃ : ℝ} (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α) {V C B : ℕ → ℝ}
    (hV : ∀ ℓ, 0 ≤ V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)))
    (hB : ∀ ℓ, |B ℓ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V (B L) < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤
            c₄ * gilesCostFactor α β w ε := by
  obtain ⟨c₄, hc₄_pos, hcost⟩ :=
    exists_mlmcTotalCost_gilesEnvelopeSampleCount_le hα hw hα_min c₁ c₂ c₃
  exact ⟨c₄, hc₄_pos, fun ε hε ↦ ⟨gilesLevelCount α c₁ ε, gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε,
    fun _ hℓ ↦ gilesEnvelopeSampleCount_pos α β w c₁ c₂ c₃ hε.1.ne' hℓ,
    mlmcTheoreticalMSE_gilesEnvelopeSampleCount_lt hα hε.1 (fun ℓ _ ↦ hV ℓ) (hB _),
    hcost ε hε C (fun ℓ _ ↦ hC ℓ)⟩⟩

/-- Single-tolerance measure-theoretic MSE bound $< \varepsilon^2$ for
`ProbabilityTheory.randomMLMCEstimator` under `ProbabilityTheory.gilesLevelCount` and
`ProbabilityTheory.gilesEnvelopeSampleCount`. -/
theorem meanSquaredError_randomMLMCEstimator_gilesEnvelopeSampleCount_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α β w c₁ c₂ c₃ ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Y : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ}
    (hintG : Integrable g μ)
    (hintGHat : ∀ ℓ ≤ gilesLevelCount α c₁ ε, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ ≤ gilesLevelCount α c₁ ε,
      ∀ n < gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range (gilesLevelCount α c₁ ε + 1)).sigma
      (fun ℓ ↦ range (gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ ≤ gilesLevelCount α c₁ ε,
      ∀ n < gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ ≤ gilesLevelCount α c₁ ε,
      ∀ n < gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε ℓ,
      variance (Y ℓ n) μ = V ℓ)
    (hV : ∀ ℓ ≤ gilesLevelCount α c₁ ε, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hB : |∫ ω, (gHat (gilesLevelCount α c₁ ε) ω - g ω) ∂μ| ≤
      c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ ε : ℝ))) :
    meanSquaredError
        (randomMLMCEstimator (gilesLevelCount α c₁ ε + 1)
          (gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε) Y)
        (∫ ω, g ω ∂μ) μ < ε ^ 2 := by
  let L := gilesLevelCount α c₁ ε; let m := gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε
  have hm_pos : ∀ ℓ < L + 1, 0 < m ℓ :=
    fun _ hℓ ↦ gilesEnvelopeSampleCount_pos α β w c₁ c₂ c₃ hε.ne' (Nat.lt_succ_iff.mp hℓ)
  rw [meanSquaredError_randomMLMCEstimator_eq_mlmcTheoreticalMSE (Nat.le_add_left 1 L) hm_pos
    (fun ℓ hℓ ↦ hintGHat ℓ (Nat.lt_succ_iff.mp hℓ)) hintG
    (fun ℓ hℓ ↦ hmem ℓ (Nat.lt_succ_iff.mp hℓ)) hindep
    (fun ℓ hℓ ↦ hmean ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hvar ℓ (Nat.lt_succ_iff.mp hℓ))]
  exact mlmcTheoreticalMSE_gilesEnvelopeSampleCount_lt hα hε
    (fun ℓ hℓ ↦ ⟨(hvar ℓ hℓ 0 (hm_pos ℓ (Nat.lt_succ_of_le hℓ))) ▸ variance_nonneg _ μ, hV ℓ hℓ⟩)
    (B := fun k ↦ ∫ ω, (gHat k ω - g ω) ∂μ) hB

/-- **Giles's Multilevel Monte Carlo Complexity Theorem (measure-theoretic probability-space
form)**: on a probability space $(\Omega, \mu)$, for level approximations $(\widehat{g}_\ell)$ to
$g \in L^1(\mu)$ and pairwise independent $L^2(\mu)$ level samples $(Y_{\ell, n})$ satisfying
$\mathbb{E}_\mu[Y_{\ell, n}] = \mathbb{E}_\mu[\Delta_\ell \widehat{g}]$,
$\mathrm{Var}_\mu(Y_{\ell, n}) = V_\ell \le c_2 2^{-\beta \ell}$,
$|\mathbb{E}_\mu[\widehat{g}_\ell - g]| \le c_1 2^{-\alpha \ell}$, and level costs
$0 \le C_\ell \le c_3 2^{w \ell}$ with $\alpha, w > 0$, $\beta \in \mathbb{R}$, and
$\alpha \ge \min(\beta, w) / 2$, there exists $c_4 > 0$ such that for all
$\varepsilon \in (0, e^{-1})$, some $(L, m)$ with $m_\ell \ge 1$ achieves
$\mathrm{MSE}(\widehat{Q}^{\mathrm{ML}}_{L+1, m}(Y), \mathbb{E}_\mu[g]; \mu) < \varepsilon^2$ and
$\mathcal{C}_{L+1}(m, C) \le c_4\,g(\alpha, \beta, w, \varepsilon)$. -/
theorem giles_randomMLMCEstimator_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α β w c₁ c₂ c₃ : ℝ} (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Y : ℕ → ℕ → Ω → ℝ} {V C : ℕ → ℝ}
    (hintG : Integrable g μ) (hintGHat : ∀ ℓ, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ n, MemLp (Y ℓ n) 2 μ)
    (hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ n, variance (Y ℓ n) μ = V ℓ)
    (hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          meanSquaredError (randomMLMCEstimator (L + 1) m Y) (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤ c₄ * gilesCostFactor α β w ε := by
  obtain ⟨c₄, hc₄_pos, hcost⟩ :=
    exists_mlmcTotalCost_gilesEnvelopeSampleCount_le hα hw hα_min c₁ c₂ c₃
  exact ⟨c₄, hc₄_pos, fun ε hε ↦ ⟨gilesLevelCount α c₁ ε, gilesEnvelopeSampleCount α β w c₁ c₂ c₃ ε,
    fun _ hℓ ↦ gilesEnvelopeSampleCount_pos α β w c₁ c₂ c₃ hε.1.ne' hℓ,
    meanSquaredError_randomMLMCEstimator_gilesEnvelopeSampleCount_lt hα hε.1 hintG
      (fun ℓ _ ↦ hintGHat ℓ) (fun ℓ _ n _ ↦ hmem ℓ n) (hindep.set_pairwise _)
      (fun ℓ _ n _ ↦ hmean ℓ n) (fun ℓ _ n _ ↦ hvar ℓ n) (fun ℓ _ ↦ hV ℓ) (hB _),
    hcost ε hε C (fun ℓ _ ↦ hC ℓ)⟩⟩

private lemma mesh_rpow_eq_two_pow {h₀ M : ℝ} (hh₀ : 0 < h₀) (hM : 1 < M) (r : ℝ) (l : ℕ) :
    (h₀ * M⁻¹ ^ l) ^ r = h₀ ^ r * (2 : ℝ) ^ (-(r * Real.logb 2 M) * (l : ℝ)) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  rw [← mlmcMeshSize_apply, mlmcMeshSize_rpow_eq hh₀.le hM0 r l]
  congr 1; rw [← Real.rpow_logb zero_lt_two (by norm_num) hM0]
  rw [← Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hM0]
  congr 1; ring

private lemma exists_mlmcOptimalSampleCount_complexity_aux
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hγ : 0 < γ) (hmin : min β γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β) / α))) := by
  let κ := Real.logb 2 M; have hκ : 0 < κ := Real.logb_pos one_lt_two hM
  let α' := α * κ; let β' := β * κ; let w' := γ * κ
  let c₁' := c₁ * h₀ ^ α; let c₂' := c₂ * h₀ ^ β; let c₃' := c₃ * h₀ ^ (-γ)
  have hα' : 0 < α' := mul_pos hα hκ; have hw' : 0 < w' := mul_pos hγ hκ
  have hc₁' : 0 < c₁' := mul_pos hc₁ (Real.rpow_pos_of_pos hh₀ α)
  have hc₂' : 0 < c₂' := mul_pos hc₂ (Real.rpow_pos_of_pos hh₀ β)
  have hc₃' : 0 < c₃' := mul_pos hc₃ (Real.rpow_pos_of_pos hh₀ (-γ))
  have hα'_min : min β' w' / 2 ≤ α' := by
    rw [show min β' w' / 2 = (min β γ / 2) * κ by rw [← min_mul_of_nonneg β γ hκ.le]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hκ.le
  let A_fn : ℝ → ℝ := fun p ↦ max 1 (2 ^ p * (Real.sqrt 2 * c₁' * (1 : ℝ) ^ α') ^ (p / α'))
  let hL_spec := fun ε (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) ↦
    exists_mlmcLevel_bias_lt_of_le_one hc₁' hα' zero_lt_one one_lt_two hε.1
      (hε.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))).le
  classical
  let L : ℝ → ℕ := fun ε ↦ if h : ε ∈ Set.Ioo 0 (Real.exp (-1)) then (hL_spec ε h).choose else 0
  have hL_pow : ∀ {p : ℝ}, 0 < p → ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (2 : ℝ) ^ (p * (L ε : ℝ)) ≤ A_fn p * ε ^ (-(p / α')) := fun hp ε hε ↦ by
    dsimp only [L]; rw [dite_eq_left_of_eq_true (eq_true hε)]
    exact (hL_spec ε hε).choose_spec.2.2.1 hp
  obtain ⟨C₁, hC₁_pos, hterm1⟩ := gilesCost_term1_le (β := β') (w := w') hc₂' hc₃'
    (zero_lt_one.trans_le (le_max_left _ _ : 1 ≤ A_fn (w' - β')))
    (add_pos (zero_lt_one.trans_le (le_max_left _ _))
      (one_div_pos.mpr (mul_pos hα' (Real.log_pos one_lt_two))))
    L (fun _ ε hε ↦ by
      dsimp only [L]; rw [dite_eq_left_of_eq_true (eq_true hε)]
      exact (hL_spec ε hε).choose_spec.2.2.2 hε.2)
    (fun hgt ↦ hL_pow (sub_pos.mpr hgt))
  obtain ⟨C₂, hC₂_pos, hterm2⟩ := gilesCost_term2_le hα' hw' hα'_min hc₃'
    (zero_lt_one.trans_le (le_max_left _ _ : 1 ≤ A_fn w')) L (hL_pow hw')
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun ε hε0 hε1 ↦ ?_⟩
  have hB' : ∀ l, |B l| ≤ c₁' * (2 : ℝ) ^ (-α' * (l : ℝ)) := fun l ↦
    (hB l).trans_eq (by rw [mesh_rpow_eq_two_pow hh₀ hM α l, mul_assoc])
  have hV' : ∀ l, V l ≤ c₂' * (2 : ℝ) ^ (-β' * (l : ℝ)) := fun l ↦
    (hV l).2.trans_eq (by rw [mesh_rpow_eq_two_pow hh₀ hM β l, mul_assoc])
  have hC' : ∀ l, C l ≤ c₃' * (2 : ℝ) ^ (w' * (l : ℝ)) := fun l ↦ (hC l).2.trans_eq (by
    rw [mesh_rpow_eq_two_pow hh₀ hM (-γ) l, ← mul_assoc]
    congr 2; dsimp [w', κ]; ring)
  have hbias_sq : (B (L ε)) ^ 2 < ε ^ 2 / 2 := by
    have hL_bias : c₁' * (2 : ℝ) ^ (-α' * (L ε : ℝ)) < ε / Real.sqrt 2 := by
      have h := (hL_spec ε ⟨hε0, hε1⟩).choose_spec.1
      have hL_eq : L ε = (hL_spec ε ⟨hε0, hε1⟩).choose := by simp [L, hε0, hε1]
      rw [← hL_eq] at h
      have heq : (1 * (2 : ℝ)⁻¹ ^ (L ε)) ^ α' = (2 : ℝ) ^ (-α' * (L ε : ℝ)) := by
        rw [← mlmcMeshSize_apply, mlmcMeshSize_rpow_eq zero_le_one zero_lt_two α',
          Real.one_rpow, one_mul]
      rwa [heq] at h
    have hsq := pow_lt_pow_left₀ ((hB' (L ε)).trans_lt hL_bias) (abs_nonneg _) two_ne_zero
    rwa [sq_abs, div_pow, Real.sq_sqrt zero_le_two] at hsq
  have hacc := isAcceptableMLMCMSE_mlmcOptimalSampleCount_of_bias_sq_lt (Nat.succ_pos (L ε))
    (sq_pos_of_pos hε0) (fun l _ ↦ (hV l).1) (fun l _ ↦ (hC l).1) hbias_sq
  have hcost_raw := mlmcTotalCost_mlmcOptimalSampleCount_le (sq_nonneg ε)
    (L := L ε + 1) (V := V) (C := C) (fun l _ ↦ (hV l).1.le) (fun l _ ↦ (hC l).1.le)
  have hsqrt_le : (∑ l ∈ range (L ε + 1), Real.sqrt (V l * C l)) ^ 2 ≤
      (∑ l ∈ range (L ε + 1), Real.sqrt (c₂' * (2 : ℝ) ^ (-β' * (l : ℝ)) *
        (c₃' * (2 : ℝ) ^ (w' * (l : ℝ))))) ^ 2 := pow_le_pow_left₀
    (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (sum_le_sum fun l _ ↦
      Real.sqrt_le_sqrt (mul_le_mul (hV' l) (hC' l) (hC l).1.le (by positivity))) 2
  have ht1 := (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans (hterm1 ε ⟨hε0, hε1⟩)
  have ht2 := (sum_le_sum fun l _ ↦ hC' l).trans (hterm2 ε ⟨hε0, hε1⟩)
  have hgf : gilesCostFactor α' β' w' ε = if γ < β then ε ^ (-2 : ℝ)
      else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2 else ε ^ (-2 - (γ - β) / α) := by
    rcases lt_trichotomy γ β with hlt | heq | hgt
    · rw [gilesCostFactor_of_lt α' (mul_lt_mul_of_pos_right hlt hκ),
        ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    · subst heq; rw [gilesCostFactor_of_eq α' rfl,
        ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · rw [gilesCostFactor_of_gt α' (mul_lt_mul_of_pos_right hgt hκ), ite_eq_right_iff.mpr fun h ↦
        (not_lt.mpr hgt.le h).elim, ite_eq_right_iff.mpr fun h ↦ (hgt.ne h).elim]
      congr 1; dsimp [α', β', w']; field_simp [hκ.ne']; ring
  refine ⟨L ε, hacc, ?_⟩; rw [← hgf]; linarith

/-- Giles three-regime MLMC complexity theorem in the variance-dominated regime $\gamma < \beta$. -/
theorem exists_mlmcOptimalSampleCount_complexity_of_gamma_lt_beta
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hγ : 0 < γ) (hγβ : γ < β) (hγ_le : γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤ c₄ * ε ^ (-2 : ℝ) := by
  simpa [hγβ] using exists_mlmcOptimalSampleCount_complexity_aux hh₀ hM hc₁ hc₂ hc₃ hα hγ
    ((min_eq_right hγβ.le).trans_le hγ_le) hB hV hC

/-- Giles three-regime MLMC complexity theorem in the balanced regime $\beta = \gamma$. -/
theorem exists_mlmcOptimalSampleCount_complexity_of_beta_eq_gamma
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hγ : 0 < γ) (hβγ : β = γ) (hγ_le : γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by
  simpa [hβγ] using exists_mlmcOptimalSampleCount_complexity_aux hh₀ hM hc₁ hc₂ hc₃ hα hγ
    (by simpa [hβγ] using hγ_le) hB hV hC

/-- Giles three-regime MLMC complexity theorem in the cost-dominated regime $\beta < \gamma$. -/
theorem exists_mlmcOptimalSampleCount_complexity_of_beta_lt_gamma
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hβγ : β < γ) (hβ_le : β ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * ε ^ (-2 - (γ - β) / α) := by
  simpa [not_lt.mpr hβγ.le, hβγ.ne] using exists_mlmcOptimalSampleCount_complexity_aux
    hh₀ hM hc₁ hc₂ hc₃ hα (hβ.trans hβγ) ((min_eq_left hβγ.le).trans_le hβ_le) hB hV hC

/-- Giles's unified three-regime MLMC complexity theorem on geometric meshes with $h_0 > 0$ and
$M > 1$. -/
theorem exists_mlmcOptimalSampleCount_complexity
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β) / α))) := by
  have _ := hβ
  exact exists_mlmcOptimalSampleCount_complexity_aux hh₀ hM hc₁ hc₂ hc₃ hα hγ hmin hB hV hC

/-- Strict probability-space MSE bound `< ε` for `ProbabilityTheory.randomMLMCEstimator` derived
from `ProbabilityTheory.IsAcceptableMLMCMSE`. -/
theorem meanSquaredError_randomMLMCEstimator_lt_of_isAcceptableMLMCMSE
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 1 ≤ L) {N : ℕ → ℕ} (hN : ∀ ℓ < L, 0 < N ℓ)
    {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V : ℕ → ℝ} {ε : ℝ}
    (hintQHat : ∀ ℓ < L, Integrable (qHat ℓ) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ < L, ∀ n < N ℓ, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, variance (Y ℓ n) μ = V ℓ)
    (hacc : IsAcceptableMLMCMSE L N V (∫ ω, (qHat (L - 1) ω - Q ω) ∂μ) ε) :
    meanSquaredError (randomMLMCEstimator L N Y) (∫ ω, Q ω ∂μ) μ < ε := by
  rw [meanSquaredError_randomMLMCEstimator_eq_mlmcTheoreticalMSE hL hN hintQHat hintQ hmem
    hindep hmean hvar]
  exact (isAcceptableMLMCMSE_def L N V _ ε).mp hacc

/-- Strict MSE `< ε^2` probability-space Giles three-regime MLMC complexity theorem for
`ProbabilityTheory.randomMLMCEstimator`. -/
theorem exists_randomMLMCEstimator_complexity_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2 * α)
    {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V C : ℕ → ℝ}
    (hintQHat : ∀ l, Integrable (qHat l) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ l n, MemLp (Y l n) 2 μ)
    (hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ l n, ∫ ω, Y l n ω ∂μ = ∫ ω, mlmcLevelDiff qHat l ω ∂μ)
    (hvar : ∀ l n, variance (Y l n) μ = V l)
    (hB : ∀ l, |∫ ω, (qHat l ω - Q ω) ∂μ| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        meanSquaredError (randomMLMCEstimator (L + 1) N Y) (∫ ω, Q ω ∂μ) μ < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β) / α))) := by
  obtain ⟨c₄, hc₄, h⟩ :=
    exists_mlmcOptimalSampleCount_complexity hh₀ hM hc₁ hc₂ hc₃ hα hβ hγ hmin hB hV hC
  refine ⟨c₄, hc₄, fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨L, hacc, hcost⟩ := h ε hε0 hε1
  have hN : ∀ ℓ < L + 1, 0 < mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C ℓ :=
    fun ℓ hℓ ↦ mlmcOptimalSampleCount_pos (Nat.succ_pos L) (sq_pos_of_pos hε0)
      (fun l _ ↦ (hV l).1) (fun l _ ↦ (hC l).1) hℓ
  exact ⟨L, meanSquaredError_randomMLMCEstimator_lt_of_isAcceptableMLMCMSE (Nat.succ_pos L)
    hN (fun l _ ↦ hintQHat l) hintQ (fun l _ n _ ↦ hmem l n)
    (fun _ _ _ _ hne ↦ hindep hne) (fun l _ n _ ↦ hmean l n)
    (fun l _ n _ ↦ hvar l n) (by simpa using hacc), hcost⟩

/-- Measure-theoretic Giles three-regime MLMC complexity theorem for
`ProbabilityTheory.randomMLMCEstimator` on a probability space, achieving MSE $\le \varepsilon^2$
together with the three-regime total cost bound. -/
theorem exists_randomMLMCEstimator_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2 * α)
    {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V C : ℕ → ℝ}
    (hintQHat : ∀ l, Integrable (qHat l) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ l n, MemLp (Y l n) 2 μ)
    (hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ l n, ∫ ω, Y l n ω ∂μ = ∫ ω, mlmcLevelDiff qHat l ω ∂μ)
    (hvar : ∀ l n, variance (Y l n) μ = V l)
    (hB : ∀ l, |∫ ω, (qHat l ω - Q ω) ∂μ| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        meanSquaredError (randomMLMCEstimator (L + 1) N Y) (∫ ω, Q ω ∂μ) μ ≤ ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β) / α))) := by
  obtain ⟨c₄, hc₄, h⟩ := exists_randomMLMCEstimator_complexity_lt hh₀ hM hc₁ hc₂ hc₃ hα hβ hγ
    hmin hintQHat hintQ hmem hindep hmean hvar hB hV hC
  exact ⟨c₄, hc₄, fun ε hε0 hε1 ↦ by
    obtain ⟨L, hmse, hcost⟩ := h ε hε0 hε1; exact ⟨L, hmse.le, hcost⟩⟩

/-- Unified dyadic mesh specialization ($h_\ell = 2^{-\ell}$, $B_\ell = 2^{-\ell}$,
$V_\ell = 2^{-\beta \ell}$, $C_\ell = 2^{\gamma \ell}$, $\alpha = 1$) of Giles's three-regime
MLMC complexity theorem for any $\beta, \gamma > 0$ with $\min(\beta, \gamma) \le 2$. -/
theorem exists_dyadic_mlmcOptimalSampleCount_complexity {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let V := fun l ↦ (mlmcMeshSize 1 2 l) ^ β
        let C := fun l ↦ (mlmcMeshSize 1 2 l) ^ (-γ)
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (mlmcMeshSize 1 2 L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β)))) := by
  have hB : ∀ l, |mlmcMeshSize 1 2 l| ≤ 1 * (1 * (2 : ℝ)⁻¹ ^ l) ^ (1 : ℝ) := fun l ↦ by
    rw [abs_of_pos (mlmcMeshSize_pos zero_lt_one zero_lt_two l), mlmcMeshSize_apply,
      Real.rpow_one, one_mul, one_mul]
  have hV : ∀ (r : ℝ) (l : ℕ), 0 < (mlmcMeshSize 1 2 l) ^ r ∧
      (mlmcMeshSize 1 2 l) ^ r ≤ 1 * (1 * (2 : ℝ)⁻¹ ^ l) ^ r := fun r l ↦
    ⟨Real.rpow_pos_of_pos (mlmcMeshSize_pos zero_lt_one zero_lt_two l) r,
      by rw [mlmcMeshSize_apply, one_mul, one_mul]⟩
  simpa [div_one] using exists_mlmcOptimalSampleCount_complexity
    zero_lt_one one_lt_two zero_lt_one zero_lt_one zero_lt_one zero_lt_one hβ hγ
    (by linarith : min β γ ≤ 2 * (1 : ℝ)) hB (hV β) (hV (-γ))

end GilesComplexityAndMeasureBridge

section LagrangeRelativeAndExponentGap

/-- The MLMC cost--variance Lagrangian
$\mathcal{L}_L(n, V, C, \lambda, v_{\mathrm{target}}) =
\mathcal{C}_L(n, C) + \lambda(\mathcal{V}_L(n, V) - v_{\mathrm{target}})$. -/
@[expose] noncomputable def mlmcLagrange (L : ℕ) (n V C : ℕ → ℝ) (lam targetVar : ℝ) : ℝ :=
  mlmcTotalCost L n C + lam * (mlmcTotalVariance L n V - targetVar)

/-- Definitional expansion of `ProbabilityTheory.mlmcLagrange`. -/
lemma mlmcLagrange_def (L : ℕ) (n V C : ℕ → ℝ) (lam targetVar : ℝ) :
    mlmcLagrange L n V C lam targetVar =
      mlmcTotalCost L n C + lam * (mlmcTotalVariance L n V - targetVar) :=
  rfl

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcLagrange`. -/
@[simp, grind =]
lemma mlmcLagrange_apply (L : ℕ) (n V C : ℕ → ℝ) (lam targetVar : ℝ) :
    mlmcLagrange L n V C lam targetVar =
      (∑ ℓ ∈ range L, n ℓ * C ℓ) + lam * ((∑ ℓ ∈ range L, V ℓ / n ℓ) - targetVar) :=
  rfl

/-- Coordinate derivative of `ProbabilityTheory.mlmcLagrange` with respect to $n_\ell$ for
$0 \le \ell < L$ and $x \neq 0$:
$\frac{\partial}{\partial x} \mathcal{L}_L(n[\ell \mapsto x], V, C, \lambda, v_{\mathrm{target}}) =
C_\ell - \lambda V_\ell / x^2$. -/
theorem hasDerivAt_mlmcLagrange {L ℓ : ℕ} (hℓ : ℓ < L) (n V C : ℕ → ℝ) (lam targetVar : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ mlmcLagrange L (Function.update n ℓ y) V C lam targetVar)
      (C ℓ - lam * V ℓ / x ^ 2) x := by
  have hℓ_mem : ℓ ∈ range L := mem_range.mpr hℓ
  have h_eq : (fun y : ℝ ↦ mlmcLagrange L (Function.update n ℓ y) V C lam targetVar) =
      fun y : ℝ ↦ (y * C ℓ + ∑ k ∈ (range L).erase ℓ, n k * C k) +
        lam * ((V ℓ / y + ∑ k ∈ (range L).erase ℓ, V k / n k) - targetVar) := by
    ext y; simp only [mlmcLagrange_apply, ← add_sum_erase (range L) _ hℓ_mem, Function.update_self]
    congr 2
    · exact sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (mem_erase.mp hk).1]
    · congr 2; exact sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [h_eq]
  have hd_cost : HasDerivAt (fun y : ℝ ↦ y * C ℓ + ∑ k ∈ (range L).erase ℓ, n k * C k) (C ℓ) x := by
    simpa using ((hasDerivAt_id x).mul_const (C ℓ)).add_const (∑ k ∈ (range L).erase ℓ, n k * C k)
  have hd_inv : HasDerivAt (fun y : ℝ ↦ V ℓ / y) (-(V ℓ / x ^ 2)) x := by
    simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hx).const_mul (V ℓ)
  have hd_var : HasDerivAt (fun y : ℝ ↦
      lam * ((V ℓ / y + ∑ k ∈ (range L).erase ℓ, V k / n k) - targetVar))
      (-(lam * V ℓ / x ^ 2)) x :=
    (((hd_inv.add_const _).sub_const _).const_mul lam).congr_deriv (by ring)
  exact (hd_cost.add hd_var).congr_deriv (by ring)

/-- Exact formula for `deriv` of `ProbabilityTheory.mlmcLagrange` in coordinate $\ell < L$ at
$x \neq 0$. -/
theorem deriv_mlmcLagrange_eq {L ℓ : ℕ} (hℓ : ℓ < L) (n V C : ℕ → ℝ) (lam targetVar : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    deriv (fun y ↦ mlmcLagrange L (Function.update n ℓ y) V C lam targetVar) x =
      C ℓ - lam * V ℓ / x ^ 2 :=
  (hasDerivAt_mlmcLagrange hℓ n V C lam targetVar hx).deriv

/-- First-order criticality characterization of `ProbabilityTheory.mlmcLagrange`: for
$0 \le \ell < L$, $x > 0$, $\lambda \ge 0$, $V_\ell \ge 0$, and $C_\ell > 0$, the partial
derivative vanishes at $x$ if and only if $x = \sqrt{\lambda V_\ell / C_\ell}$. -/
theorem deriv_mlmcLagrange_eq_zero_iff {L ℓ : ℕ} (hℓ : ℓ < L) (n V C : ℕ → ℝ)
    {lam targetVar x : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) (hV : 0 ≤ V ℓ) (hC : 0 < C ℓ) :
    deriv (fun y ↦ mlmcLagrange L (Function.update n ℓ y) V C lam targetVar) x = 0 ↔
      x = Real.sqrt (lam * V ℓ / C ℓ) := by
  rw [deriv_mlmcLagrange_eq hℓ n V C lam targetVar hx.ne', sub_eq_zero]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hnn : 0 ≤ lam * V ℓ / C ℓ := div_nonneg (mul_nonneg hlam hV) hC.le
  constructor
  · intro heq
    have hsq : x ^ 2 = lam * V ℓ / C ℓ := by
      have : C ℓ * x ^ 2 = lam * V ℓ := (eq_div_iff hx2).mp heq; field_simp [hC.ne']; linarith
    rw [← hsq, Real.sqrt_sq hx.le]
  · intro hsqrt
    have hsq : x ^ 2 = lam * V ℓ / C ℓ := by rw [hsqrt, Real.sq_sqrt hnn]
    have : C ℓ * x ^ 2 = lam * V ℓ := by rw [hsq, mul_div_cancel₀ _ hC.ne']
    field_simp [hx2, hC.ne']; linarith

/-- Identification of the Lagrange first-order critical point with
`ProbabilityTheory.mlmcOptimalSampleReal` at the Giles optimal multiplier
$\lambda^* = \bigl(\frac{2}{\varepsilon} \sum_{k=0}^{L-1} \sqrt{V_k C_k}\bigr)^2$. -/
theorem deriv_mlmcLagrange_eq_zero_iff_mlmcOptimalSampleReal
    {L ℓ : ℕ} (hℓ : ℓ < L) (n V C : ℕ → ℝ) {ε targetVar x : ℝ} (hε : 0 < ε)
    (hVℓ : 0 ≤ V ℓ) (hCℓ : 0 < C ℓ) (hx : 0 < x) :
    deriv (fun y ↦ mlmcLagrange L (Function.update n ℓ y) V C
      (((2 / ε) * ∑ k ∈ range L, Real.sqrt (V k * C k)) ^ 2) targetVar) x = 0 ↔
      x = mlmcOptimalSampleReal L ε V C ℓ := by
  rw [deriv_mlmcLagrange_eq_zero_iff hℓ n V C hx (sq_nonneg _) hVℓ hCℓ]
  have hpref : 0 ≤ (2 / ε) * ∑ k ∈ range L, Real.sqrt (V k * C k) :=
    mul_nonneg (div_nonneg zero_le_two hε.le) (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  have hsq : ((2 / ε) * ∑ k ∈ range L, Real.sqrt (V k * C k)) ^ 2 * V ℓ / C ℓ =
      (((2 / ε) * ∑ k ∈ range L, Real.sqrt (V k * C k)) * Real.sqrt (V ℓ / C ℓ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hVℓ hCℓ.le)]; field_simp [hCℓ.ne']
  rw [hsq, Real.sqrt_sq (mul_nonneg hpref (Real.sqrt_nonneg _)), mlmcOptimalSampleReal_apply]
  constructor <;> intro h <;> linarith

/-- Multiplier derivative of `ProbabilityTheory.mlmcLagrange`:
$\frac{\partial}{\partial \lambda} \mathcal{L}_L(n, V, C, \lambda, v_{\mathrm{target}}) =
\mathcal{V}_L(n, V) - v_{\mathrm{target}}$. -/
theorem hasDerivAt_mlmcLagrange_multiplier (L : ℕ) (n V C : ℕ → ℝ) (lam targetVar : ℝ) :
    HasDerivAt (fun l ↦ mlmcLagrange L n V C l targetVar)
      (mlmcTotalVariance L n V - targetVar) lam := by
  simpa [mlmcLagrange_def] using ((hasDerivAt_id lam).mul_const
    (mlmcTotalVariance L n V - targetVar)).const_add (mlmcTotalCost L n C)

/-- Relative-tolerance rescaling of Giles's MLMC complexity theorem: for reference scale $E_0 > 0$,
achieving theoretical MSE $< (\varepsilon E_0)^2$ (equivalently relative MSE $< \varepsilon^2$)
retains total computational cost $\le c_4\,g(\alpha, \beta, w, \varepsilon)$ for all
$\varepsilon \in (0, e^{-1})$. -/
theorem giles_relative_mlmc_complexity
    {E₀ α β w c₁ c₂ c₃ : ℝ} (hE₀ : 0 < E₀) (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α) {V C B : ℕ → ℝ}
    (hV : ∀ ℓ, 0 ≤ V ℓ ∧ V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ)))
    (hB : ∀ ℓ, |B ℓ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V (B L) < (ε * E₀) ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤ c₄ * gilesCostFactor α β w ε := by
  have hV' : ∀ ℓ, 0 ≤ V ℓ / E₀ ^ 2 ∧ V ℓ / E₀ ^ 2 ≤ (c₂ / E₀ ^ 2) * (2 : ℝ) ^ (-β * (ℓ : ℝ)) :=
    fun ℓ ↦ ⟨div_nonneg (hV ℓ).1 (sq_nonneg E₀),
      (div_le_div_of_nonneg_right (hV ℓ).2 (sq_nonneg E₀)).trans_eq (by ring)⟩
  have hB' : ∀ ℓ, |B ℓ / E₀| ≤ (c₁ / E₀) * (2 : ℝ) ^ (-α * (ℓ : ℝ)) := fun ℓ ↦ by
    rw [abs_div, abs_of_pos hE₀]
    exact (div_le_div_of_nonneg_right (hB ℓ) hE₀.le).trans_eq (by ring)
  obtain ⟨c₄, hc₄_pos, hmain⟩ := giles_mlmc_complexity_bounds hα hw hα_min hV' hC hB'
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩; obtain ⟨L, m, hm_pos, hmse', hcost⟩ := hmain ε hε
  refine ⟨L, m, hm_pos, ?_, hcost⟩
  have hscaled : mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V (B L) = E₀ ^ 2 *
      mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ V ℓ / E₀ ^ 2) (B L / E₀) := by
    simp only [mlmcTheoreticalMSE_apply, mlmcTotalVariance_apply, mul_add, mul_sum]
    congr 1; exacts [sum_congr rfl fun ℓ _ ↦ by field_simp [hE₀.ne'], by field_simp [hE₀.ne']]
  rw [hscaled, mul_pow, mul_comm (ε ^ 2) (E₀ ^ 2)]
  exact mul_lt_mul_of_pos_left hmse' (sq_pos_of_pos hE₀)

/-- Relative-tolerance measure-theoretic version of Giles's complexity theorem for
`ProbabilityTheory.randomMLMCEstimator` with scaling $E_0 > 0$. -/
theorem giles_relative_randomMLMCEstimator_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E₀ α β w c₁ c₂ c₃ : ℝ} (hE₀ : 0 < E₀) (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Y : ℕ → ℕ → Ω → ℝ} {V C : ℕ → ℝ}
    (hintG : Integrable g μ) (hintGHat : ∀ ℓ, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ n, MemLp (Y ℓ n) 2 μ)
    (hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ n, variance (Y ℓ n) μ = V ℓ)
    (hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          meanSquaredError (randomMLMCEstimator (L + 1) m Y) (∫ ω, g ω ∂μ) μ < (ε * E₀) ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤ c₄ * gilesCostFactor α β w ε := by
  obtain ⟨c₄, hc₄_pos, hrel⟩ := giles_relative_mlmc_complexity hE₀ hα hw hα_min
    (fun ℓ ↦ ⟨(hvar ℓ 0) ▸ variance_nonneg _ μ, hV ℓ⟩) hC hB
  refine ⟨c₄, hc₄_pos, fun ε hε ↦ ?_⟩; obtain ⟨L, m, hm_pos, hmse, hcost⟩ := hrel ε hε
  refine ⟨L, m, hm_pos, ?_, hcost⟩
  rwa [meanSquaredError_randomMLMCEstimator_eq_mlmcTheoreticalMSE (Nat.le_add_left 1 L)
    (fun ℓ hℓ ↦ hm_pos ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ _ ↦ hintGHat ℓ) hintG
    (fun ℓ _ n _ ↦ hmem ℓ n) (hindep.set_pairwise _)
    (fun ℓ _ n _ ↦ hmean ℓ n) (fun ℓ _ n _ ↦ hvar ℓ n)]

/-- Strict MLMC-vs-MC complexity exponent gap in the work-dominated regime: for $\alpha, \beta > 0$,
$2 + (w - \beta) / \alpha < 2 + w / \alpha$. -/
theorem mlmc_exponent_lt_mc_exponent {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (w : ℝ) :
    2 + (w - β) / α < 2 + w / α := by linarith [div_lt_div_of_pos_right (sub_lt_self w hβ) hα]

/-- Strict MLMC-vs-MC complexity exponent gap in the variance-dominated regime: for $\alpha, w > 0$,
$2 < 2 + w / \alpha$. -/
theorem two_lt_mc_exponent {α w : ℝ} (hα : 0 < α) (hw : 0 < w) : 2 < 2 + w / α := by
  linarith [div_pos hw hα]

/-- Asymptotic domination of `ProbabilityTheory.gilesCostFactor` by standard Monte Carlo cost
$\varepsilon^{-(2 + w / \alpha)}$ across all three regimes on $\varepsilon \in (0, e^{-1})$. -/
theorem exists_gilesCostFactor_le_mcCost {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    ∃ c > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      gilesCostFactor α β w ε ≤ c * ε ^ (-(2 + w / α)) := by
  rcases lt_trichotomy w β with hlt | heq | hgt
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩; rw [gilesCostFactor_of_lt α hlt, one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hε.1
      (lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))).le
      (neg_le_neg (two_lt_mc_exponent hα hw).le)
  · have hδ : 0 < w / (2 * α) := div_pos hw (mul_pos zero_lt_two hα)
    let c := (1 / (w / (2 * α))) ^ 2
    refine ⟨c, sq_pos_of_pos (one_div_pos.mpr hδ), fun ε hε ↦ ?_⟩
    have hε0 := hε.1; have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [gilesCostFactor_of_eq α heq.symm]
    have hlog_le : -Real.log ε ≤ (ε⁻¹) ^ (w / (2 * α)) / (w / (2 * α)) := by
      simpa [Real.log_inv] using Real.log_le_rpow_div (inv_nonneg.mpr hε0.le) hδ
    have hsq_eq : ((ε⁻¹) ^ (w / (2 * α)) / (w / (2 * α))) ^ 2 = c * ε ^ (-(w / α)) := by
      rw [div_pow, ← Real.rpow_natCast ((ε⁻¹) ^ _), ← Real.rpow_mul (inv_nonneg.mpr hε0.le),
        Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le,
        show (w / (2 * α)) * (2 : ℕ) = w / α by norm_num; ring, div_eq_mul_one_div]
      dsimp [c]; ring
    have hlog_sq : (Real.log ε) ^ 2 ≤ c * ε ^ (-(w / α)) := by
      simpa [neg_sq, hsq_eq] using
        pow_le_pow_left₀ (neg_nonneg.mpr (Real.log_nonpos hε0.le hε1.le)) hlog_le 2
    refine (mul_le_mul_of_nonneg_left hlog_sq (Real.rpow_nonneg hε0.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hε0]; congr 2; ring
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩; rw [gilesCostFactor_of_gt α hgt, one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hε.1
      (lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))).le
      (neg_le_neg (mlmc_exponent_lt_mc_exponent hα hβ w).le)

end LagrangeRelativeAndExponentGap

section WitnessesAndSharpness

open scoped ENNReal

private noncomputable def rademacherMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)
private lemma isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure :=
  ⟨by simp [rademacherMeasure, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩
private lemma integrable_rademacherMeasure (f : ℝ → ℝ) : Integrable f rademacherMeasure :=
  ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))
private lemma integral_rademacherMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  rw [rademacherMeasure, integral_add_measure ((integrable_dirac (by simp)).smul_measure
    (by norm_num)) ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; norm_num
private lemma variance_id_rademacherMeasure : variance (id : ℝ → ℝ) rademacherMeasure = 1 := by
  have := isProbabilityMeasure_rademacherMeasure
  have hmean : ∫ y, y ∂rademacherMeasure = 0 := by rw [integral_rademacherMeasure]; norm_num
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, hmean, sub_zero, integral_rademacherMeasure]; norm_num

-- Non-degenerate Rademacher infinite-product MLMC witness for the probability-space theorem.
example {α β w : ℝ} (hα : 0 < α) (hw : 0 < w) (hα_min : min β w / 2 ≤ α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (g : Ω → ℝ) (gHat : ℕ → Ω → ℝ) (Y : ℕ → ℕ → Ω → ℝ) (V C : ℕ → ℝ),
      Integrable g μ ∧ (∀ ℓ, Integrable (gHat ℓ) μ) ∧ (∀ ℓ n, MemLp (Y ℓ n) 2 μ) ∧
      Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ) ∧
      (∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ) ∧
      (∀ ℓ n, variance (Y ℓ n) μ = V ℓ) ∧
      (∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ 1 * (2 : ℝ) ^ (-α * (ℓ : ℝ))) ∧
      (∀ ℓ, 0 < V ℓ ∧ V ℓ ≤ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ))) ∧
      (∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ))) ∧
      ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
        ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          meanSquaredError (randomMLMCEstimator (L + 1) m Y) (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) C ≤ c₄ * gilesCostFactor α β w ε := by
  have := isProbabilityMeasure_rademacherMeasure
  let μ : Measure ((Σ _ : ℕ, ℕ) → ℝ) := Measure.infinitePi (fun _ ↦ rademacherMeasure)
  let g : ((Σ _ : ℕ, ℕ) → ℝ) → ℝ := fun _ ↦ 0
  let gHat : ℕ → ((Σ _ : ℕ, ℕ) → ℝ) → ℝ := fun ℓ _ ↦ (2 : ℝ) ^ (-α * (ℓ : ℝ))
  let f : ℕ → ℝ → ℝ := fun ℓ t ↦
    (2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ)) * t + ∫ x, mlmcLevelDiff gHat ℓ x ∂μ
  let Y : ℕ → ℕ → ((Σ _ : ℕ, ℕ) → ℝ) → ℝ := fun ℓ n ω ↦ f ℓ (ω ⟨ℓ, n⟩)
  let V : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ (-β * (ℓ : ℝ))
  let C : ℕ → ℝ := fun ℓ ↦ (2 : ℝ) ^ (w * (ℓ : ℝ))
  have hmp : ∀ p : Σ _ : ℕ, ℕ, MeasurePreserving (Function.eval p) μ rademacherMeasure :=
    fun p ↦ measurePreserving_eval_infinitePi (fun _ ↦ rademacherMeasure) p
  have hindep_coord : iIndepFun (fun (p : Σ _ : ℕ, ℕ) ω ↦ ω p) μ :=
    iIndepFun_infinitePi (X := fun (_ : Σ _ : ℕ, ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hmem_coord : ∀ p : Σ _ : ℕ, ℕ, MemLp (fun ω : (Σ _ : ℕ, ℕ) → ℝ ↦ ω p) 2 μ := fun p ↦
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable |>.mpr
      (integrable_rademacherMeasure _)).comp_measurePreserving (hmp p)
  have hmem : ∀ ℓ n, MemLp (Y ℓ n) 2 μ :=
    fun ℓ n ↦ ((hmem_coord ⟨ℓ, n⟩).const_mul _).add (memLp_const _)
  have hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ) :=
    fun p q hpq ↦ (hindep_coord.indepFun hpq).comp
      (show Measurable (f p.1) by fun_prop) (show Measurable (f q.1) by fun_prop)
  have hmean_coord : ∀ p : Σ _ : ℕ, ℕ, ∫ ω, ω p ∂μ = 0 := fun p ↦ by
    have h := integral_map (μ := μ) (φ := Function.eval p) (f := id)
      (measurable_pi_apply p).aemeasurable measurable_id.aestronglyMeasurable
    rw [(hmp p).map_eq, integral_rademacherMeasure] at h
    rw [show (∫ ω, ω p ∂μ) = ∫ ω, id (Function.eval p ω) ∂μ from rfl, ← h]; norm_num
  have hmean : ∀ ℓ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff gHat ℓ ω ∂μ := fun ℓ n ↦ by
    rw [integral_add (((hmem_coord ⟨ℓ, n⟩).integrable one_le_two).const_mul _) (integrable_const _),
      integral_const_mul, hmean_coord ⟨ℓ, n⟩, mul_zero, zero_add, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hvar : ∀ ℓ n, variance (Y ℓ n) μ = V ℓ := fun ℓ n ↦ by
    have hvar_coord : variance (fun ω : (Σ _ : ℕ, ℕ) → ℝ ↦ ω ⟨ℓ, n⟩) μ = 1 := by
      rw [← variance_id_rademacherMeasure, ← (hmp ⟨ℓ, n⟩).map_eq, variance_map
        measurable_id.aemeasurable (measurable_pi_apply (⟨ℓ, n⟩ : Σ _ : ℕ, ℕ)).aemeasurable]; rfl
    have hsq : ((2 : ℝ) ^ (-(β / 2) * (ℓ : ℝ))) ^ 2 = (2 : ℝ) ^ (-β * (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]; congr 1; ring
    rw [variance_add_const ((measurable_pi_apply (⟨ℓ, n⟩ : Σ _ : ℕ, ℕ)).const_mul _
      ).aemeasurable.aestronglyMeasurable, variance_const_mul, hvar_coord, mul_one, hsq]
  have hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ 1 * (2 : ℝ) ^ (-α * (ℓ : ℝ)) := fun ℓ ↦ by
    simp [gHat, g, abs_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hV_pos : ∀ ℓ, 0 < V ℓ ∧ V ℓ ≤ 1 * (2 : ℝ) ^ (-β * (ℓ : ℝ)) :=
    fun ℓ ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, (one_mul _).ge⟩
  have hC : ∀ ℓ, 0 ≤ C ℓ ∧ C ℓ ≤ 1 * (2 : ℝ) ^ (w * (ℓ : ℝ)) :=
    fun ℓ ↦ ⟨Real.rpow_nonneg zero_le_two _, (one_mul _).ge⟩
  exact ⟨(Σ _ : ℕ, ℕ) → ℝ, inferInstance, μ, inferInstance, g, gHat, Y, V, C,
    integrable_const 0, fun _ ↦ integrable_const _, hmem, hindep, hmean, hvar, hB, hV_pos, hC,
    giles_randomMLMCEstimator_complexity hα hw hα_min (integrable_const 0)
      (fun _ ↦ integrable_const _) hmem hindep hmean hvar hB (fun ℓ ↦ (hV_pos ℓ).2) hC⟩

private lemma giles_mlmc_pow_witness {α β w : ℝ} (hα : 0 < α) (hw : 0 < w)
    (hα_min : min β w / 2 ≤ α) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
      mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (-β * (ℓ : ℝ)))
        ((2 : ℝ) ^ (-α * (L : ℝ))) < ε ^ 2 ∧
      mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (w * (ℓ : ℝ))) ≤
        c₄ * gilesCostFactor α β w ε :=
  giles_mlmc_complexity_bounds (c₁ := 1) (c₂ := 1) (c₃ := 1) hα hw hα_min
    (fun _ ↦ ⟨Real.rpow_nonneg zero_le_two _, (one_mul _).ge⟩)
    (fun _ ↦ ⟨Real.rpow_nonneg zero_le_two _, (one_mul _).ge⟩)
    (fun _ ↦ by rw [abs_of_nonneg (Real.rpow_nonneg zero_le_two _), one_mul])

-- Regime 1 (w < β), Regime 2 (β = w), and Regime 3 (β < w) non-vacuity witnesses.
example : ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
    mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)))
      ((2 : ℝ) ^ (-(1 : ℝ) * (L : ℝ))) < ε ^ 2 ∧
    mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ ((1 : ℝ) * (ℓ : ℝ))) ≤
      c₄ * ε ^ (-(2 : ℝ)) := by
  simpa [gilesCostFactor_of_lt 1 (by norm_num : (1 : ℝ) < 2)] using
    giles_mlmc_pow_witness (α := 1) (β := 2) (w := 1) one_pos one_pos (by norm_num)
example : ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
    mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)))
      ((2 : ℝ) ^ (-(1 : ℝ) * (L : ℝ))) < ε ^ 2 ∧
    mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ ((2 : ℝ) * (ℓ : ℝ))) ≤
      c₄ * (ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2) := by
  simpa [gilesCostFactor_of_eq 1 rfl] using
    giles_mlmc_pow_witness (α := 1) (β := 2) (w := 2) one_pos zero_lt_two (by norm_num)
example : ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ, (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
    mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)))
      ((2 : ℝ) ^ (-(1 : ℝ) * (L : ℝ))) < ε ^ 2 ∧
    mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ ((2 : ℝ) * (ℓ : ℝ))) ≤
      c₄ * ε ^ (-(3 : ℝ)) := by
  have h := giles_mlmc_pow_witness (α := 1) (β := 1) (w := 2) one_pos zero_lt_two (by norm_num)
  simp only [gilesCostFactor_of_gt 1 (by norm_num : (1 : ℝ) < 2),
    show -(2 + ((2 : ℝ) - 1) / 1) = -(3 : ℝ) by norm_num] at h; exact h

-- Concrete dyadic mesh realizations (h_l = 2^{-l}, α = 1) in all three complexity regimes.
example : ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) → ∃ L : ℕ,
    (let V := fun l ↦ (mlmcMeshSize 1 2 l) ^ (2 : ℝ)
    let C := fun l ↦ (mlmcMeshSize 1 2 l) ^ (-1 : ℝ)
    let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
    IsAcceptableMLMCMSE (L + 1) N V (mlmcMeshSize 1 2 L) (ε ^ 2) ∧
      mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤ c₄ * ε ^ (-2 : ℝ)) := by
  simpa [show (1 : ℝ) < 2 by norm_num] using
    exists_dyadic_mlmcOptimalSampleCount_complexity zero_lt_two zero_lt_one (by norm_num)
example : ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) → ∃ L : ℕ,
    (let V := fun l ↦ (mlmcMeshSize 1 2 l) ^ (1 : ℝ)
    let C := fun l ↦ (mlmcMeshSize 1 2 l) ^ (-1 : ℝ)
    let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
    IsAcceptableMLMCMSE (L + 1) N V (mlmcMeshSize 1 2 L) (ε ^ 2) ∧
      mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤ c₄ * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2)) := by
  simpa using exists_dyadic_mlmcOptimalSampleCount_complexity one_pos one_pos (by norm_num)
example : ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) → ∃ L : ℕ,
    (let V := fun l ↦ (mlmcMeshSize 1 2 l) ^ (1 : ℝ)
    let C := fun l ↦ (mlmcMeshSize 1 2 l) ^ (-2 : ℝ)
    let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
    IsAcceptableMLMCMSE (L + 1) N V (mlmcMeshSize 1 2 L) (ε ^ 2) ∧
      mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤ c₄ * ε ^ (-3 : ℝ)) := by
  simpa [show (-2 : ℝ) - (2 - 1) = -3 by norm_num, show ¬ (2 : ℝ) < 1 by norm_num,
    show (1 : ℝ) ≠ 2 by norm_num] using
    exists_dyadic_mlmcOptimalSampleCount_complexity one_pos zero_lt_two (by norm_num)

/-- Sharpness counterexample: integer-valued sample counts $m_\ell \in \mathbb{N}$ prevent exact
uniform equality $\mathcal{C}_{L+1}(m, \ell \mapsto 2^{3\ell}) = c_4 \varepsilon^{-2}$ across
$\varepsilon \in (0, e^{-1})$, tested at $\varepsilon_1 = 1/3$ and
$\varepsilon_2 = (3 \cdot 2^{1/4})^{-1}$ via irrationality of $\sqrt{2}$. -/
theorem not_exists_uniform_mlmcTotalCost_eq_inv_sq :
    ¬ ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)), ∃ L : ℕ, ∃ m : ℕ → ℕ,
      mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) (fun ℓ ↦ (2 : ℝ) ^ (3 * ℓ : ℕ)) =
        c₄ * ε ^ (-(2 : ℝ)) := by
  rintro ⟨c₄, hc₄_pos, hfor⟩
  have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
  let ε₂ : ℝ := 1 / (3 * (2 : ℝ) ^ ((1 : ℝ) / 4))
  have h2_q : 1 < (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_lt_rpow one_lt_two (by norm_num)
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₂_lt : ε₂ < 1 / 3 := by
    dsimp [ε₂]; rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
  obtain ⟨L₁, m₁, hm₁⟩ := hfor (1 / 3) ⟨by norm_num, hexp_inv⟩
  obtain ⟨L₂, m₂, hm₂⟩ := hfor ε₂ ⟨hε₂_pos, hε₂_lt.trans hexp_inv⟩
  let N₁ := ∑ ℓ ∈ range (L₁ + 1), m₁ ℓ * 2 ^ (3 * ℓ)
  let N₂ := ∑ ℓ ∈ range (L₂ + 1), m₂ ℓ * 2 ^ (3 * ℓ)
  have hN₁ : (N₁ : ℝ) = 9 * c₄ := by
    have h1 : (1 / 3 : ℝ) ^ (-(2 : ℝ)) = 9 := by
      rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]; norm_num
    have hN₁_eq : (N₁ : ℝ) = mlmcTotalCost (L₁ + 1) (fun ℓ ↦ (m₁ ℓ : ℝ))
        (fun ℓ ↦ (2 : ℝ) ^ (3 * ℓ : ℕ)) := by rw [mlmcTotalCost_apply]; push_cast [N₁]; rfl
    rw [hN₁_eq, hm₁, h1, mul_comm]
  have hN₂ : (N₂ : ℝ) = (N₁ : ℝ) * Real.sqrt 2 := by
    have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two, Real.sqrt_eq_rpow]
      congr 1; norm_num
    have h2 : ε₂ ^ (-(2 : ℝ)) = 9 * Real.sqrt 2 := by
      rw [Real.rpow_neg hε₂_pos.le, show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
      dsimp [ε₂]; rw [one_div, inv_pow, inv_inv, mul_pow, hsq]; norm_num
    have hN₂_eq : (N₂ : ℝ) = mlmcTotalCost (L₂ + 1) (fun ℓ ↦ (m₂ ℓ : ℝ))
        (fun ℓ ↦ (2 : ℝ) ^ (3 * ℓ : ℕ)) := by rw [mlmcTotalCost_apply]; push_cast [N₂]; rfl
    rw [hN₂_eq, hm₂, h2, hN₁]; ring
  have hN₁_ne : N₁ ≠ 0 := fun h0 ↦ by linarith [show (9 * c₄ : ℝ) = 0 by rw [← hN₁, h0]; simp]
  exact irrational_sqrt_two ⟨(N₂ / N₁ : ℚ),
    by push_cast; field_simp [Nat.cast_ne_zero.mpr hN₁_ne]; exact hN₂⟩

end WitnessesAndSharpness
end ProbabilityTheory
