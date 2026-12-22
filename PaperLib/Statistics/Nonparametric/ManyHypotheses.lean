/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Many-Hypotheses Chi-Squared Minimax Lower Bounds (KLP / Lepski–Serdyukova Lemma)

General many-hypotheses minimax lower bounds for $L^r$ estimation risk ($r \ge 1$) on arbitrary
measurable sample spaces $(\Omega, \mathcal{F})$ and pseudometric target spaces $(E, d)$,
formalizing the likelihood-ratio second-moment inequality of Kerkyacharian, Lepski, and Picard
(2007/2008) in the form used by Lepski and Serdyukova (2014, Lemma 4). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Working in $\mathbb{R}_{\ge 0}^\infty$ (`ProbabilityTheory.estimatorLpERisk`) avoids Bochner
totalization defaults at $\infty$ and requires no integrability restrictions on candidate
estimators $\hat{\theta}$ beyond measurability of the distance to the null target $t_0$. An explicit
real-valued Bochner corollary (`ProbabilityTheory.minimax_risk_ge_of_many_hypotheses_chiSq`) is
also provided when $L^r$-integrability and boundedness hold.

## Main definitions

- `ProbabilityTheory.klpMinimaxFactor`: the constant $\frac{1}{2}(1 - \sqrt{(c - 1) / (c + 3)})$.
- `ProbabilityTheory.estimatorLpERisk`, `ProbabilityTheory.estimatorLpRisk`: extended-real and
  real $L^r$-risk functionals $(\mathbb{E}_P[d(\hat{\theta}, \theta)^r])^{1/r}$.

## Main results

- `ProbabilityTheory.klpMinimaxFactor_one`, `ProbabilityTheory.klpMinimaxFactor_pos`,
  `ProbabilityTheory.klpMinimaxFactor_le_half`, `ProbabilityTheory.klpMinimaxFactor_le_max`:
  positivity, upper bound `≤ 1 / 2`, and the KLP envelope inequality.
- `ProbabilityTheory.estimatorLpERisk_self`, `ProbabilityTheory.estimatorLpERisk_const`,
  `ProbabilityTheory.estimatorLpRisk_self`, `ProbabilityTheory.estimatorLpRisk_const`,
  `ProbabilityTheory.ofReal_estimatorLpRisk_eq_estimatorLpERisk`,
  `ProbabilityTheory.toReal_estimatorLpERisk_eq`: oracle, constant-estimator, and `ℝ≥0∞`/`ℝ` bridge
  identities for $L^r$ estimation risk.
- `ProbabilityTheory.many_hypotheses_chiSq_lower_bound`,
  `ProbabilityTheory.many_hypotheses_chiSq_lower_bound_lintegral`: core $N$-hypothesis minimax
  lower bound for an individual estimator under a likelihood-ratio second-moment bound
  $\mathbb{E}_{P_0}[(\frac{1}{N} \sum_j Z_j)^2] \le c$.
- `ProbabilityTheory.minimax_erisk_ge_of_many_hypotheses_chiSq`,
  `ProbabilityTheory.minimax_erisk_ge_of_many_hypotheses_chiSq_measurable`,
  `ProbabilityTheory.minimax_risk_ge_of_many_hypotheses_chiSq`: minimax `⨅`/`⨆` lower bounds over
  nonempty estimator classes.
- `ProbabilityTheory.many_hypotheses_klp_gaussian_two_witness`,
  `ProbabilityTheory.many_hypotheses_sharpness_equal_targets`,
  `ProbabilityTheory.many_hypotheses_sharpness_singular_dirac`: non-vacuity and sharpness
  witnesses.

## References

- G. Kerkyacharian, O. Lepski, and D. Picard, "Nonlinear estimation in anisotropic multiindex
  denoising. Sparse case", *Theory Probab. Appl.* **52** (2007/2008), 58–77,
  `doi:10.4213/tvp9`.
- O. Lepski and N. Serdyukova, "Adaptive estimation under single-index constraint in a regression
  model", *Ann. Statist.* **42** (2014), no. 1, 1–28, `doi:10.1214/13-aos1152`.
- A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer Series in Statistics,
  Springer, New York, 2008, `doi:10.1007/b13794`.
- M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, `doi:10.1017/9781108627771`.
* Nora Serdyukova, *Pointwise minimax lower bounds under a multi-index constraint: the price of
  an unknown orientation*, arXiv:2610.19208 (2026) (source licensed under CC BY 4.0).

## Tags

nonparametric statistics, minimax lower bound, chi-squared divergence, many hypotheses, Lepski
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. KLP minimax constant and envelope inequality -/

section MinimaxFactor

/-- Constant $\frac{1}{2}\big(1 - \sqrt{(c - 1)/(c + 3)}\big)$ appearing in the
many-hypotheses $\chi^2$ minimax lower bound of Kerkyacharian–Lepski–Picard. -/
@[expose] noncomputable def klpMinimaxFactor (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.sqrt ((c - 1) / (c + 3)))

/-- Definitional unfolding of `ProbabilityTheory.klpMinimaxFactor`. -/
lemma klpMinimaxFactor_def (c : ℝ) :
    klpMinimaxFactor c = (1 / 2 : ℝ) * (1 - Real.sqrt ((c - 1) / (c + 3))) := rfl

/-- At `c = 1` (zero likelihood-ratio variance), `klpMinimaxFactor 1 = 1 / 2`. -/
@[simp, grind =]
lemma klpMinimaxFactor_one : klpMinimaxFactor 1 = 1 / 2 := by
  simp [klpMinimaxFactor_def]

/-- For `1 ≤ c`, `klpMinimaxFactor c` is strictly positive. -/
theorem klpMinimaxFactor_pos {c : ℝ} (hc : 1 ≤ c) : 0 < klpMinimaxFactor c := by
  rw [klpMinimaxFactor_def]
  have hc3 : 0 < c + 3 := by linarith
  have hlt : (c - 1) / (c + 3) < 1 := (div_lt_one hc3).2 (by linarith)
  have hsqrt : Real.sqrt ((c - 1) / (c + 3)) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  linarith

/-- For every `c : ℝ`, `klpMinimaxFactor c` is at most `1 / 2`. -/
theorem klpMinimaxFactor_le_half (c : ℝ) : klpMinimaxFactor c ≤ 1 / 2 := by
  rw [klpMinimaxFactor_def]
  have hsqrt : 0 ≤ Real.sqrt ((c - 1) / (c + 3)) := Real.sqrt_nonneg _
  linarith

/-- Core analytical envelope inequality for the KLP minimax constant: for all `c ≥ 1` and `m : ℝ`,
`klpMinimaxFactor c ≤ max m (1 - m - Real.sqrt ((c - 1) * m * (1 - m)))`. -/
theorem klpMinimaxFactor_le_max {c : ℝ} (hc : 1 ≤ c) (m : ℝ) :
    klpMinimaxFactor c ≤ max m (1 - m - Real.sqrt ((c - 1) * m * (1 - m))) := by
  set α : ℝ := klpMinimaxFactor c
  have hα_pos : 0 < α := klpMinimaxFactor_pos hc
  have hα_half : α ≤ 1 / 2 := klpMinimaxFactor_le_half c
  rcases le_or_gt α m with hm | hm
  · exact hm.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hc3 : 0 < c + 3 := by linarith
    have hsub_nonneg : 0 ≤ 1 - 2 * α := by linarith
    have h12α : 1 - 2 * α = Real.sqrt ((c - 1) / (c + 3)) := by
      simp only [α, klpMinimaxFactor_def]; ring
    have hsq : (1 - 2 * α) ^ 2 = (c - 1) / (c + 3) := by
      rw [h12α, Real.sq_sqrt (div_nonneg (by linarith) hc3.le)]
    have hα_prod : (c - 1) * α * (1 - α) = (1 - 2 * α) ^ 2 := by
      have h4 : 4 * α * (1 - α) = 1 - (1 - 2 * α) ^ 2 := by ring
      rw [hsq] at h4
      have hdiv : 4 * α * (1 - α) = 4 / (c + 3) := by
        calc 4 * α * (1 - α) = 1 - (c - 1) / (c + 3) := h4
          _ = 4 / (c + 3) := by field_simp [hc3.ne']; ring
      have hprod : α * (1 - α) = 1 / (c + 3) := by
        linear_combination hdiv / 4
      rw [mul_assoc, hprod, hsq]; ring
    have hm_prod_le : m * (1 - m) ≤ α * (1 - α) := by
      nlinarith [show α * (1 - α) - m * (1 - m) = (1 / 2 - m) ^ 2 - (1 / 2 - α) ^ 2 by ring]
    have hrad_le : (c - 1) * m * (1 - m) ≤ (1 - 2 * α) ^ 2 := by
      calc (c - 1) * m * (1 - m)
          = (c - 1) * (m * (1 - m)) := mul_assoc _ _ _
        _ ≤ (c - 1) * (α * (1 - α)) := mul_le_mul_of_nonneg_left hm_prod_le (by linarith)
        _ = (1 - 2 * α) ^ 2 := by rw [← mul_assoc]; exact hα_prod
    have hsqrt_le : Real.sqrt ((c - 1) * m * (1 - m)) ≤ 1 - 2 * α :=
      (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq hsub_nonneg)
    linarith

end MinimaxFactor

/-! ### 2. Extended-real and real $L^r$ estimation risks -/

section EstimatorLpRisk

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

/-- Extended-real $L^r$ estimation risk `(∫⁻ ω, ENNReal.ofReal (dist (θhat ω) θ ^ r) ∂P) ^ (1 / r)`,
valued in `ℝ≥0∞` so unbounded estimators and heavy-tailed models avoid Bochner totalization
artifacts. -/
@[expose]
noncomputable def estimatorLpERisk (P : Measure Ω) (θ : E) (r : ℝ) (θhat : Ω → E) : ℝ≥0∞ :=
  (∫⁻ ω, ENNReal.ofReal (dist (θhat ω) θ ^ r) ∂P) ^ (1 / r)

/-- Definitional unfolding of `ProbabilityTheory.estimatorLpERisk`. -/
lemma estimatorLpERisk_def (P : Measure Ω) (θ : E) (r : ℝ) (θhat : Ω → E) :
    estimatorLpERisk P θ r θhat =
      (∫⁻ ω, ENNReal.ofReal (dist (θhat ω) θ ^ r) ∂P) ^ (1 / r) := rfl

/-- The oracle constant estimator equal to the target `θ` has zero extended-real $L^r$ risk
for every `r > 0`. -/
@[simp, grind =]
lemma estimatorLpERisk_self (P : Measure Ω) (θ : E) {r : ℝ} (hr : 0 < r) :
    estimatorLpERisk P θ r (fun _ ↦ θ) = 0 := by
  rw [estimatorLpERisk_def]
  simp only [dist_self, Real.zero_rpow hr.ne', ENNReal.ofReal_zero, lintegral_zero]
  exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)

/-- A constant estimator `fun _ ↦ θ₀` under a probability measure has extended-real $L^r$ risk
`ENNReal.ofReal (dist θ₀ θ)` for every `r > 0`. -/
theorem estimatorLpERisk_const (P : Measure Ω) [IsProbabilityMeasure P] (θ₀ θ : E) {r : ℝ}
    (hr : 0 < r) :
    estimatorLpERisk P θ r (fun _ ↦ θ₀) = ENNReal.ofReal (dist θ₀ θ) := by
  rw [estimatorLpERisk_def, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg dist_nonneg _) (by positivity),
    ← Real.rpow_mul dist_nonneg, mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Real-valued $L^r$ estimation risk `(∫ ω, dist (θhat ω) θ ^ r ∂P) ^ (1 / r)`. -/
@[expose]
noncomputable def estimatorLpRisk (P : Measure Ω) (θ : E) (r : ℝ) (θhat : Ω → E) : ℝ :=
  (∫ ω, dist (θhat ω) θ ^ r ∂P) ^ (1 / r)

/-- Definitional unfolding of `ProbabilityTheory.estimatorLpRisk`. -/
lemma estimatorLpRisk_def (P : Measure Ω) (θ : E) (r : ℝ) (θhat : Ω → E) :
    estimatorLpRisk P θ r θhat = (∫ ω, dist (θhat ω) θ ^ r ∂P) ^ (1 / r) := rfl

/-- The oracle constant estimator equal to the target `θ` has zero real $L^r$ risk for every
`r > 0`. -/
@[simp, grind =]
lemma estimatorLpRisk_self (P : Measure Ω) (θ : E) {r : ℝ} (hr : 0 < r) :
    estimatorLpRisk P θ r (fun _ ↦ θ) = 0 := by
  rw [estimatorLpRisk_def]
  simp only [dist_self, Real.zero_rpow hr.ne', integral_zero]
  exact Real.zero_rpow (one_div_pos.mpr hr).ne'

/-- A constant estimator `fun _ ↦ θ₀` under a probability measure has real $L^r$ risk
`dist θ₀ θ` for every `r > 0`. -/
theorem estimatorLpRisk_const (P : Measure Ω) [IsProbabilityMeasure P] (θ₀ θ : E) {r : ℝ}
    (hr : 0 < r) :
    estimatorLpRisk P θ r (fun _ ↦ θ₀) = dist θ₀ θ := by
  rw [estimatorLpRisk_def, integral_const, probReal_univ, one_smul,
    ← Real.rpow_mul dist_nonneg, mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Under $L^r$-integrability and `0 < r`, `ENNReal.ofReal (estimatorLpRisk P θ r θhat)` equals
`estimatorLpERisk P θ r θhat`. -/
theorem ofReal_estimatorLpRisk_eq_estimatorLpERisk {P : Measure Ω} {θ : E} {r : ℝ} (hr : 0 < r)
    {θhat : Ω → E} (hint : Integrable (fun ω ↦ dist (θhat ω) θ ^ r) P) :
    ENNReal.ofReal (estimatorLpRisk P θ r θhat) = estimatorLpERisk P θ r θhat := by
  rw [estimatorLpRisk_def, estimatorLpERisk_def,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _)
      (by positivity)]
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _)]

/-- Under $L^r$-integrability and `0 < r`, `estimatorLpERisk` is finite and its `.toReal` value
equals `estimatorLpRisk`. -/
theorem toReal_estimatorLpERisk_eq {P : Measure Ω} {θ : E} {r : ℝ} (hr : 0 < r) {θhat : Ω → E}
    (hint : Integrable (fun ω ↦ dist (θhat ω) θ ^ r) P) :
    estimatorLpERisk P θ r θhat ≠ ⊤ ∧
      (estimatorLpERisk P θ r θhat).toReal = estimatorLpRisk P θ r θhat := by
  rw [← ofReal_estimatorLpRisk_eq_estimatorLpERisk hr hint]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ?_⟩
  exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _) _

end EstimatorLpRisk

/-! ### 3. Core many-hypotheses likelihood-ratio lower bound -/

section CoreBound

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

private lemma ofReal_mul_integral_le_estimatorLpERisk {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : E} {r lam : ℝ} (hr : 1 ≤ r) (hlam : 0 < lam) {θhat : Ω → E} {g : Ω → ℝ}
    (hg_meas : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hg1 : ∀ ω, g ω ≤ 1)
    (hg_le : ∀ ω, g ω ≤ dist (θhat ω) θ / lam) :
    ENNReal.ofReal (lam * ∫ ω, g ω ∂P) ≤ estimatorLpERisk P θ r θhat := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hg_int : Integrable g P :=
    Integrable.of_mem_Icc (0 : ℝ) 1 hg_meas.aemeasurable (ae_of_all _ fun ω ↦ ⟨hg0 ω, hg1 ω⟩)
  have hcomp := eLpNorm'_le_eLpNorm'_of_exponent_le (μ := P) zero_lt_one hr
    hg_meas.aestronglyMeasurable
  have hlhs : eLpNorm' g 1 P = ENNReal.ofReal (∫ ω, g ω ∂P) := by
    rw [eLpNorm', one_div_one, ENNReal.rpow_one]
    have heq : (fun ω ↦ ‖g ω‖ₑ ^ (1 : ℝ)) = fun ω ↦ ENNReal.ofReal (g ω) := by
      ext ω; rw [ENNReal.rpow_one, Real.eNorm_eq_ofReal (hg0 ω)]
    simp_rw [heq]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg0)).symm
  have hrhs_le : eLpNorm' g r P ≤ ENNReal.ofReal lam⁻¹ * estimatorLpERisk P θ r θhat := by
    rw [eLpNorm']
    have hpt : (fun ω ↦ ‖g ω‖ₑ ^ r) ≤
        fun ω ↦ ENNReal.ofReal (lam⁻¹ ^ r) * ENNReal.ofReal (dist (θhat ω) θ ^ r) := fun ω ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal (hg0 ω), ENNReal.ofReal_rpow_of_nonneg (hg0 ω) hr_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_pos.mpr hlam).le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc g ω ^ r ≤ (dist (θhat ω) θ / lam) ^ r :=
            Real.rpow_le_rpow (hg0 ω) (hg_le ω) hr_pos.le
        _ = (lam⁻¹ * dist (θhat ω) θ) ^ r := by rw [div_eq_inv_mul]
        _ = lam⁻¹ ^ r * dist (θhat ω) θ ^ r :=
            Real.mul_rpow (inv_pos.mpr hlam).le dist_nonneg
    calc (∫⁻ ω, ‖g ω‖ₑ ^ r ∂P) ^ (1 / r)
        ≤ (∫⁻ ω, ENNReal.ofReal (lam⁻¹ ^ r) * ENNReal.ofReal (dist (θhat ω) θ ^ r) ∂P) ^
            (1 / r) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
      _ = (ENNReal.ofReal (lam⁻¹ ^ r) * ∫⁻ ω, ENNReal.ofReal (dist (θhat ω) θ ^ r) ∂P) ^
            (1 / r) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal lam⁻¹ * estimatorLpERisk P θ r θhat := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (inv_pos.mpr hlam).le _)
              (by positivity),
            ← Real.rpow_mul (inv_pos.mpr hlam).le, mul_one_div_cancel hr_pos.ne',
            Real.rpow_one, estimatorLpERisk_def]
  have hmul : ENNReal.ofReal lam * ENNReal.ofReal (∫ ω, g ω ∂P) ≤
      ENNReal.ofReal lam * (ENNReal.ofReal lam⁻¹ * estimatorLpERisk P θ r θhat) :=
    mul_le_mul_of_nonneg_left (hlhs ▸ hcomp.trans hrhs_le) (OrderBot.bot_le _)
  rw [← ENNReal.ofReal_mul hlam.le, ← mul_assoc, ← ENNReal.ofReal_mul hlam.le,
    mul_inv_cancel₀ hlam.ne', ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

private lemma integral_z_eq_one {P₀ Pj : Measure Ω}
    [IsProbabilityMeasure Pj] {z : Ω → ℝ} (hz_nn : ∀ ω, 0 ≤ z ω)
    (hz_dens : Pj = P₀.withDensity (fun ω ↦ ENNReal.ofReal (z ω)))
    (hz_int : Integrable z P₀) :
    ∫ ω, z ω ∂P₀ = 1 := by
  have h1 : ENNReal.ofReal (∫ ω, z ω ∂P₀) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hz_int (ae_of_all _ hz_nn),
      ← setLIntegral_univ, ← withDensity_apply _ .univ, ← hz_dens, measure_univ]
  exact (ENNReal.ofReal_eq_one).mp h1

private lemma integral_one_sub_u_eq {P₀ Pj : Measure Ω}
    {z : Ω → ℝ} (hz_meas : Measurable z) (hz_nn : ∀ ω, 0 ≤ z ω)
    (hz_dens : Pj = P₀.withDensity (fun ω ↦ ENNReal.ofReal (z ω)))
    (hz_int : Integrable z P₀) {u : Ω → ℝ} (hu_meas : Measurable u)
    (hu0 : ∀ ω, 0 ≤ u ω) (hu1 : ∀ ω, u ω ≤ 1) :
    ∫ ω, (1 - u ω) ∂Pj = ∫ ω, z ω * (1 - u ω) ∂P₀ := by
  have hv_meas : Measurable (fun ω ↦ 1 - u ω) := measurable_const.sub hu_meas
  have hv_nn : ∀ ω, 0 ≤ 1 - u ω := fun ω ↦ sub_nonneg.mpr (hu1 ω)
  have hv_int_j : Integrable (fun ω ↦ 1 - u ω) Pj := by
    have : IsFiniteMeasure Pj := by
      rw [hz_dens]; refine isFiniteMeasure_withDensity ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hz_int (ae_of_all _ hz_nn)]
      exact ENNReal.ofReal_ne_top
    exact Integrable.of_mem_Icc (0 : ℝ) 1 hv_meas.aemeasurable
      (ae_of_all _ fun ω ↦ ⟨hv_nn ω, by linarith [hu0 ω]⟩)
  have hzv_int : Integrable (fun ω ↦ z ω * (1 - u ω)) P₀ := by
    refine hz_int.mono' (hz_meas.mul hv_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hz_nn ω) (hv_nn ω))]
    exact mul_le_of_le_one_right (hz_nn ω) (by linarith [hu0 ω])
  have hlin : ENNReal.ofReal (∫ ω, (1 - u ω) ∂Pj) =
      ENNReal.ofReal (∫ ω, z ω * (1 - u ω) ∂P₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hv_int_j (ae_of_all _ hv_nn),
      ofReal_integral_eq_lintegral_ofReal hzv_int
        (ae_of_all _ fun ω ↦ mul_nonneg (hz_nn ω) (hv_nn ω)),
      hz_dens]
    have hwd := lintegral_withDensity_eq_lintegral_mul P₀ hz_meas.ennreal_ofReal
      (hv_meas.ennreal_ofReal)
    refine hwd.trans (lintegral_congr fun ω ↦ ?_)
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hz_nn ω)]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hv_nn)
    (integral_nonneg fun ω ↦ mul_nonneg (hz_nn ω) (hv_nn ω))).mp hlin

private lemma centered_cov_sq_le_of_unit_mean_unit_interval {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {Zbar u : Ω → ℝ} {c : ℝ}
    (hZbar_memLp : MemLp Zbar 2 P₀) (hZbar_one : ∫ ω, Zbar ω ∂P₀ = 1)
    (hZbar_sq : ∫ ω, Zbar ω ^ 2 ∂P₀ ≤ c)
    (hu_memLp : MemLp u 2 P₀) (hu0 : ∀ ω, 0 ≤ u ω) (hu1 : ∀ ω, u ω ≤ 1) :
    (∫ ω, Zbar ω * u ω ∂P₀ - ∫ ω, u ω ∂P₀) ^ 2 ≤
      (c - 1) * (∫ ω, u ω ∂P₀) * (1 - ∫ ω, u ω ∂P₀) := by
  set m₀ : ℝ := ∫ ω, u ω ∂P₀
  have hZbar_int : Integrable Zbar P₀ := hZbar_memLp.integrable one_le_two
  have hu_int : Integrable u P₀ := hu_memLp.integrable one_le_two
  have hZu_int : Integrable (fun ω ↦ Zbar ω * u ω) P₀ := hZbar_memLp.integrable_mul hu_memLp
  have hmul_c := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (hZbar_memLp.sub (memLp_const 1)) (hu_memLp.sub (memLp_const m₀))
  simp only [Pi.sub_apply] at hmul_c
  have hlhs_eq : ∫ ω, (Zbar ω - 1) * (u ω - m₀) ∂P₀ = ∫ ω, Zbar ω * u ω ∂P₀ - m₀ := by
    have hi_zm : Integrable (fun ω ↦ Zbar ω * u ω - m₀ * Zbar ω) P₀ :=
      (hZu_int.sub (hZbar_int.const_mul m₀)).congr (ae_of_all _ fun ω ↦ Pi.sub_apply _ _ ω)
    have hi_zmu : Integrable (fun ω ↦ Zbar ω * u ω - m₀ * Zbar ω - u ω) P₀ :=
      (hi_zm.sub hu_int).congr (ae_of_all _ fun ω ↦ Pi.sub_apply _ _ ω)
    have hexp : (fun ω ↦ (Zbar ω - 1) * (u ω - m₀)) =
        fun ω ↦ Zbar ω * u ω - m₀ * Zbar ω - u ω + m₀ := by
      ext ω; ring
    rw [hexp, integral_add hi_zmu (integrable_const m₀), integral_sub hi_zm hu_int,
      integral_sub hZu_int (hZbar_int.const_mul m₀), integral_const_mul, hZbar_one,
      integral_const, probReal_univ, smul_eq_mul]
    change ∫ ω, Zbar ω * u ω ∂P₀ - m₀ * 1 - m₀ + 1 * m₀ = _
    ring
  have hvarZ : ∫ ω, (Zbar ω - 1) ^ 2 ∂P₀ ≤ c - 1 := by
    have hi_z2 : Integrable (fun ω ↦ Zbar ω ^ 2) P₀ := hZbar_memLp.integrable_sq
    have hi_sub : Integrable (fun ω ↦ Zbar ω ^ 2 - 2 * Zbar ω) P₀ :=
      (hi_z2.sub (hZbar_int.const_mul 2)).congr (ae_of_all _ fun ω ↦ Pi.sub_apply _ _ ω)
    have hexp : (fun ω ↦ (Zbar ω - 1) ^ 2) = fun ω ↦ Zbar ω ^ 2 - 2 * Zbar ω + 1 := by
      ext ω; ring
    rw [hexp, integral_add hi_sub (integrable_const 1),
      integral_sub hi_z2 (hZbar_int.const_mul 2), integral_const_mul, hZbar_one,
      integral_const, probReal_univ, smul_eq_mul]
    linarith
  have hvaru : ∫ ω, (u ω - m₀) ^ 2 ∂P₀ ≤ m₀ * (1 - m₀) := by
    have hu2_int : Integrable (fun ω ↦ u ω ^ 2) P₀ := hu_memLp.integrable_sq
    have hi_2mu : Integrable (fun ω ↦ 2 * m₀ * u ω) P₀ :=
      (hu_int.const_mul (2 * m₀)).congr (ae_of_all _ fun ω ↦ by simp [mul_assoc])
    have hi_sub : Integrable (fun ω ↦ u ω ^ 2 - 2 * m₀ * u ω) P₀ :=
      (hu2_int.sub hi_2mu).congr (ae_of_all _ fun ω ↦ Pi.sub_apply _ _ ω)
    have hexp : (fun ω ↦ (u ω - m₀) ^ 2) = fun ω ↦ u ω ^ 2 - 2 * m₀ * u ω + m₀ ^ 2 := by
      ext ω; ring
    have hu2_le : ∫ ω, u ω ^ 2 ∂P₀ ≤ m₀ := by
      refine integral_mono hu2_int hu_int fun ω ↦ ?_
      nlinarith [hu0 ω, hu1 ω]
    have h2mu : ∫ ω, 2 * m₀ * u ω ∂P₀ = 2 * m₀ * m₀ := by
      simpa [mul_assoc] using integral_const_mul (2 * m₀) u (μ := P₀)
    rw [hexp, integral_add hi_sub (integrable_const (m₀ ^ 2)),
      integral_sub hu2_int hi_2mu, h2mu, integral_const, probReal_univ, smul_eq_mul]
    linarith
  have hvarZ_nn : 0 ≤ ∫ ω, (Zbar ω - 1) ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hvaru_nn : 0 ≤ ∫ ω, (u ω - m₀) ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hlhs_eq] at hmul_c
  calc (∫ ω, Zbar ω * u ω ∂P₀ - m₀) ^ 2
      ≤ (∫ ω, (Zbar ω - 1) ^ 2 ∂P₀) * (∫ ω, (u ω - m₀) ^ 2 ∂P₀) := hmul_c
    _ ≤ (c - 1) * (m₀ * (1 - m₀)) := mul_le_mul hvarZ hvaru hvaru_nn (by linarith)
    _ = (c - 1) * m₀ * (1 - m₀) := by ring

/-- **General many-hypotheses $\chi^2$ minimax lower bound (KLP / Lepski–Serdyukova lemma)**:
given a null probability measure `P₀`, `N ≥ 1` alternative probability measures `P j` with
nonnegative likelihood ratios `Z j = d(P j)/dP₀`, separation `lam ≤ dist (t j) t₀`, and
second-moment bound `∫ ω, ((N : ℝ)⁻¹ * ∑ j, Z j ω) ^ 2 ∂P₀ ≤ c`, every estimator `θhat` with
measurable `ω ↦ dist (θhat ω) t₀` satisfies
`klpMinimaxFactor c * lam ≤ max (estimatorLpERisk P₀ t₀ r θhat)`
`(⨆ j, estimatorLpERisk (P j) (t j) r θhat)`
for all `r ≥ 1`. Notice `1 ≤ c` follows automatically from `∫ Z̄² ≥ (∫ Z̄)² = 1`. -/
theorem many_hypotheses_chiSq_lower_bound {N : ℕ} (hN : 0 < N)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (P : Fin N → Measure Ω) (hP : ∀ j, IsProbabilityMeasure (P j))
    (Z : Fin N → Ω → ℝ) (hZ_meas : ∀ j, Measurable (Z j)) (hZ_nn : ∀ j ω, 0 ≤ Z j ω)
    (hZ_dens : ∀ j, P j = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Z j ω)))
    {t₀ : E} {t : Fin N → E} {lam r c : ℝ} (hlam : 0 ≤ lam) (hr : 1 ≤ r)
    (hsep : ∀ j, lam ≤ dist (t j) t₀)
    (hZ_int : Integrable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) P₀)
    (hZ_bound : ∫ ω, ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2 ∂P₀ ≤ c)
    (θhat : Ω → E) (hmeas : Measurable fun ω ↦ dist (θhat ω) t₀) :
    ENNReal.ofReal (klpMinimaxFactor c * lam) ≤
      max (estimatorLpERisk P₀ t₀ r θhat) (⨆ j : Fin N, estimatorLpERisk (P j) (t j) r θhat) := by
  -- Step 1: Verify unit expectation for `Zbar` and deduce `1 ≤ c` via Cauchy–Schwarz.
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Zbar : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω
  have hZbar_meas : Measurable Zbar :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ hZ_meas j)
  have hZbar_memLp : MemLp Zbar 2 P₀ :=
    (memLp_two_iff_integrable_sq hZbar_meas.aestronglyMeasurable).mpr hZ_int
  have hZbar_int : Integrable Zbar P₀ := hZbar_memLp.integrable one_le_two
  have hZj_int : ∀ j : Fin N, Integrable (Z j) P₀ := fun j ↦ by
    refine (hZbar_int.const_mul (N : ℝ)).mono' (hZ_meas j).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hZ_nn j ω)]
    have hle_sum : Z j ω ≤ ∑ k : Fin N, Z k ω :=
      Finset.single_le_sum (fun k _ ↦ hZ_nn k ω) (Finset.mem_univ j)
    calc Z j ω ≤ ∑ k : Fin N, Z k ω := hle_sum
      _ = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ k : Fin N, Z k ω) := by
          field_simp [hNpos.ne']
  have hZj_one : ∀ j : Fin N, ∫ ω, Z j ω ∂P₀ = 1 := fun j ↦ by
    have _ := hP j
    exact integral_z_eq_one (hZ_nn j) (hZ_dens j) (hZj_int j)
  have hZbar_one : ∫ ω, Zbar ω ∂P₀ = 1 := by
    simp only [Zbar, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hZj_int j]
    simp_rw [hZj_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ hNpos.ne']
  have hc : 1 ≤ c := by
    have hcs1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hZbar_memLp
      (memLp_const (1 : ℝ))
    simp only [mul_one, hZbar_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs1
    exact hcs1.trans hZ_bound
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  -- Step 2: Truncate the normalized null error into `[0, 1]` and bound it under `P₀` and `P j`.
  let u : Ω → ℝ := fun ω ↦ min 1 (dist (θhat ω) t₀ / lam)
  have hu_meas : Measurable u := measurable_const.min (hmeas.div_const lam)
  have hu0 : ∀ ω, 0 ≤ u ω := fun ω ↦ le_min zero_le_one (div_nonneg dist_nonneg hlam_pos.le)
  have hu1 : ∀ ω, u ω ≤ 1 := fun ω ↦ min_le_left _ _
  have hu_le0 : ∀ ω, u ω ≤ dist (θhat ω) t₀ / lam := fun ω ↦ min_le_right _ _
  have hu_lej : ∀ j ω, 1 - u ω ≤ dist (θhat ω) (t j) / lam := fun j ω ↦ by
    rcases le_or_gt 1 (dist (θhat ω) t₀ / lam) with hd | hd
    · have : u ω = 1 := min_eq_left hd
      rw [this, sub_self]
      exact div_nonneg dist_nonneg hlam_pos.le
    · have : u ω = dist (θhat ω) t₀ / lam := min_eq_right hd.le
      rw [this, one_sub_div hlam_pos.ne']
      refine div_le_div_of_nonneg_right ?_ hlam_pos.le
      have htri := dist_triangle (t j) (θhat ω) t₀
      rw [dist_comm (t j) (θhat ω)] at htri
      linarith [hsep j]
  have hu_memLp : MemLp u 2 P₀ :=
    MemLp.of_bound hu_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hu0 ω)]; exact hu1 ω)
  -- Step 3: Change measure to `P₀` and apply centered Cauchy–Schwarz + the KLP envelope.
  set m₀ : ℝ := ∫ ω, u ω ∂P₀
  have hZu_int : Integrable (fun ω ↦ Zbar ω * u ω) P₀ := hZbar_memLp.integrable_mul hu_memLp
  have hcs : (∫ ω, Zbar ω * u ω ∂P₀ - m₀) ^ 2 ≤ (c - 1) * m₀ * (1 - m₀) :=
    centered_cov_sq_le_of_unit_mean_unit_interval hZbar_memLp hZbar_one hZ_bound hu_memLp hu0 hu1
  have hcov_upper : ∫ ω, Zbar ω * u ω ∂P₀ ≤ m₀ + Real.sqrt ((c - 1) * m₀ * (1 - m₀)) := by
    have hsqrt := Real.le_sqrt_of_sq_le hcs
    linarith
  have havg_alt :
      (N : ℝ)⁻¹ * ∑ j : Fin N, ∫ ω, (1 - u ω) ∂(P j) = 1 - ∫ ω, Zbar ω * u ω ∂P₀ := by
    have hterm : ∀ j : Fin N, ∫ ω, (1 - u ω) ∂(P j) = ∫ ω, Z j ω * (1 - u ω) ∂P₀ :=
      fun j ↦ integral_one_sub_u_eq (hZ_meas j) (hZ_nn j) (hZ_dens j) (hZj_int j)
        hu_meas hu0 hu1
    have hprod_int : ∀ j : Fin N, Integrable (fun ω ↦ Z j ω * (1 - u ω)) P₀ := fun j ↦ by
      refine (hZj_int j).mono'
        ((hZ_meas j).mul (measurable_const.sub hu_meas)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hZ_nn j ω) (sub_nonneg.mpr (hu1 ω)))]
      exact mul_le_of_le_one_right (hZ_nn j ω) (by linarith [hu0 ω])
    simp_rw [hterm]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hprod_int j, ← integral_const_mul]
    have hfun : (fun ω ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω * (1 - u ω)) =
        fun ω ↦ Zbar ω - Zbar ω * u ω := by
      ext ω
      simp only [Zbar, ← Finset.sum_mul]
      ring
    rw [hfun, integral_sub hZbar_int hZu_int, hZbar_one]
  have havg_ge :
      1 - m₀ - Real.sqrt ((c - 1) * m₀ * (1 - m₀)) ≤
        (N : ℝ)⁻¹ * ∑ j : Fin N, ∫ ω, (1 - u ω) ∂(P j) := by
    linarith
  -- Step 4: Convert the surviving branch from truncated `L¹` expectation to `Lʳ` risk.
  have hklp := (klpMinimaxFactor_le_max hc (m := m₀)).trans
    (max_le_max_left m₀ havg_ge)
  rcases le_max_iff.mp hklp with hm_ge | havg_ge'
  · refine le_max_of_le_left ?_
    have h0 : ENNReal.ofReal (lam * m₀) ≤ estimatorLpERisk P₀ t₀ r θhat :=
      ofReal_mul_integral_le_estimatorLpERisk hr hlam_pos hu_meas hu0 hu1 hu_le0
    exact (ENNReal.ofReal_le_ofReal (by
      rw [mul_comm (klpMinimaxFactor c) lam]
      exact mul_le_mul_of_nonneg_left hm_ge hlam_pos.le)).trans h0
  · refine le_max_of_le_right ?_
    set Msup : ℝ≥0∞ := ⨆ j : Fin N, estimatorLpERisk (P j) (t j) r θhat
    by_cases htop : Msup = ⊤
    · rw [htop]; exact le_top
    · have hfin : ∀ j : Fin N, ENNReal.ofReal (lam * ∫ ω, (1 - u ω) ∂(P j)) ≤ Msup := fun j ↦ by
        have _ := hP j
        have hv_meas : Measurable (fun ω ↦ 1 - u ω) := measurable_const.sub hu_meas
        have hj := ofReal_mul_integral_le_estimatorLpERisk (P := P j) hr hlam_pos
          (g := fun ω ↦ 1 - u ω) hv_meas (fun ω ↦ sub_nonneg.mpr (hu1 ω))
          (fun ω ↦ by linarith [hu0 ω]) (hu_lej j)
        exact hj.trans (le_iSup (fun j' ↦ estimatorLpERisk (P j') (t j') r θhat) j)
      have hreal : ∀ j : Fin N, lam * ∫ ω, (1 - u ω) ∂(P j) ≤ Msup.toReal := fun j ↦
        (ENNReal.ofReal_le_iff_le_toReal htop).mp (hfin j)
      have hsum_le :
          lam * ((N : ℝ)⁻¹ * ∑ j : Fin N, ∫ ω, (1 - u ω) ∂(P j)) ≤ Msup.toReal := by
        calc lam * ((N : ℝ)⁻¹ * ∑ j : Fin N, ∫ ω, (1 - u ω) ∂(P j))
            = (N : ℝ)⁻¹ * (lam * ∑ j : Fin N, ∫ ω, (1 - u ω) ∂(P j)) := by ring
          _ = (N : ℝ)⁻¹ * ∑ j : Fin N, lam * ∫ ω, (1 - u ω) ∂(P j) := by
              rw [Finset.mul_sum]
          _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, Msup.toReal := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hreal j)
                (inv_nonneg.mpr hNpos.le)
          _ = Msup.toReal := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      have hfinal : klpMinimaxFactor c * lam ≤ Msup.toReal :=
        (mul_le_mul_of_nonneg_left havg_ge' hlam_pos.le).trans' (by rw [mul_comm]) |>.trans
          hsum_le
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr hfinal

/-- Extended-Lebesgue-integral variant of `many_hypotheses_chiSq_lower_bound`: a finite
`lintegral` bound `∫⁻ ω, ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ j, Z j ω) ^ 2) ∂P₀ ≤ ENNReal.ofReal c`
automatically supplies $L^2(P_0)$-integrability. -/
theorem many_hypotheses_chiSq_lower_bound_lintegral {N : ℕ} (hN : 0 < N)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (P : Fin N → Measure Ω) (hP : ∀ j, IsProbabilityMeasure (P j))
    (Z : Fin N → Ω → ℝ) (hZ_meas : ∀ j, Measurable (Z j)) (hZ_nn : ∀ j ω, 0 ≤ Z j ω)
    (hZ_dens : ∀ j, P j = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Z j ω)))
    {t₀ : E} {t : Fin N → E} {lam r c : ℝ} (hlam : 0 ≤ lam) (hr : 1 ≤ r) (hc : 0 ≤ c)
    (hsep : ∀ j, lam ≤ dist (t j) t₀)
    (hZ_bound : ∫⁻ ω, ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) ∂P₀ ≤
      ENNReal.ofReal c)
    (θhat : Ω → E) (hmeas : Measurable fun ω ↦ dist (θhat ω) t₀) :
    ENNReal.ofReal (klpMinimaxFactor c * lam) ≤
      max (estimatorLpERisk P₀ t₀ r θhat) (⨆ j : Fin N, estimatorLpERisk (P j) (t j) r θhat) := by
  have hsq_meas : Measurable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) :=
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ hZ_meas j)).pow_const 2
  have hZ_int : Integrable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) P₀ :=
    (lintegral_ofReal_ne_top_iff_integrable hsq_meas.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ_bound)
  have hZ_real : ∫ ω, ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2 ∂P₀ ≤ c := by
    rw [← ENNReal.ofReal_le_ofReal_iff hc,
      ofReal_integral_eq_lintegral_ofReal hZ_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hZ_bound
  exact many_hypotheses_chiSq_lower_bound hN P₀ P hP Z hZ_meas hZ_nn hZ_dens hlam hr hsep
    hZ_int hZ_real θhat hmeas

end CoreBound

/-! ### 4. Minimax inf-sup lower bounds over parameter sets and estimator classes -/

section MinimaxBounds

variable {β Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

/-- **Many-hypotheses $\chi^2$ minimax lower bound (extended-real $L^r$ risk)**: over any
parameter set `Θ` containing `θ₀` and `θ j` (`j : Fin N`), and any nonempty class `Estim` of
estimators with measurable `ω ↦ dist (θhat ω) (T θ₀)`,
`ENNReal.ofReal (klpMinimaxFactor c * lam) ≤`
`⨅ θhat : Estim, ⨆ θ' : Θ, estimatorLpERisk (P θ'.1) (T θ'.1) r θhat.1`. -/
theorem minimax_erisk_ge_of_many_hypotheses_chiSq {Θ : Set β} (P : β → Measure Ω)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {N : ℕ} (hN : 0 < N) {θ₀ : β} (hθ₀ : θ₀ ∈ Θ) {θ : Fin N → β} (hθ : ∀ j, θ j ∈ Θ)
    (Z : Fin N → Ω → ℝ) (hZ_meas : ∀ j, Measurable (Z j)) (hZ_nn : ∀ j ω, 0 ≤ Z j ω)
    (hZ_dens : ∀ j, P (θ j) = (P θ₀).withDensity (fun ω ↦ ENNReal.ofReal (Z j ω)))
    {lam r c : ℝ} (hlam : 0 ≤ lam) (hr : 1 ≤ r) (hsep : ∀ j, lam ≤ dist (T (θ j)) (T θ₀))
    (hZ_int : Integrable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) (P θ₀))
    (hZ_bound : ∫ ω, ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2 ∂(P θ₀) ≤ c)
    {Estim : Set (Ω → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, Measurable fun ω ↦ dist (θhat ω) (T θ₀)) :
    ENNReal.ofReal (klpMinimaxFactor c * lam) ≤
      ⨅ θhat : Estim, ⨆ θ' : Θ, estimatorLpERisk (P θ'.val) (T θ'.val) r θhat.val := by
  have _ : Nonempty Estim := hEstim.to_subtype
  have _ : IsProbabilityMeasure (P θ₀) := hP θ₀ hθ₀
  have hPj : ∀ j, IsProbabilityMeasure (P (θ j)) := fun j ↦ hP (θ j) (hθ j)
  refine le_ciInf fun θhat ↦ ?_
  have hcore := many_hypotheses_chiSq_lower_bound hN (P θ₀) (fun j ↦ P (θ j)) hPj Z hZ_meas
    hZ_nn hZ_dens hlam hr hsep hZ_int hZ_bound θhat.val (hmeas θhat.val θhat.property)
  refine hcore.trans (max_le ?_ (iSup_le fun j ↦ ?_))
  · exact le_iSup (fun θ' : Θ ↦ estimatorLpERisk (P θ'.val) (T θ'.val) r θhat.val) ⟨θ₀, hθ₀⟩
  · exact le_iSup (fun θ' : Θ ↦ estimatorLpERisk (P θ'.val) (T θ'.val) r θhat.val) ⟨θ j, hθ j⟩

/-- Specialization of `minimax_erisk_ge_of_many_hypotheses_chiSq` to the class of all measurable
estimators `Estim = {θhat : Ω → E | Measurable θhat}` when `[MeasurableSpace E]` carries
`[OpensMeasurableSpace E]`. -/
theorem minimax_erisk_ge_of_many_hypotheses_chiSq_measurable [MeasurableSpace E]
    [OpensMeasurableSpace E] {Θ : Set β} (P : β → Measure Ω)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {N : ℕ} (hN : 0 < N) {θ₀ : β} (hθ₀ : θ₀ ∈ Θ) {θ : Fin N → β} (hθ : ∀ j, θ j ∈ Θ)
    (Z : Fin N → Ω → ℝ) (hZ_meas : ∀ j, Measurable (Z j)) (hZ_nn : ∀ j ω, 0 ≤ Z j ω)
    (hZ_dens : ∀ j, P (θ j) = (P θ₀).withDensity (fun ω ↦ ENNReal.ofReal (Z j ω)))
    {lam r c : ℝ} (hlam : 0 ≤ lam) (hr : 1 ≤ r) (hsep : ∀ j, lam ≤ dist (T (θ j)) (T θ₀))
    (hZ_int : Integrable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) (P θ₀))
    (hZ_bound : ∫ ω, ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2 ∂(P θ₀) ≤ c) :
    ENNReal.ofReal (klpMinimaxFactor c * lam) ≤
      ⨅ θhat : {θhat : Ω → E | Measurable θhat},
        ⨆ θ' : Θ, estimatorLpERisk (P θ'.val) (T θ'.val) r θhat.val :=
  minimax_erisk_ge_of_many_hypotheses_chiSq P hP T hN hθ₀ hθ Z hZ_meas hZ_nn hZ_dens hlam hr
    hsep hZ_int hZ_bound ⟨fun _ ↦ T θ₀, measurable_const⟩ fun _ hθhat ↦
      (continuous_id.dist continuous_const).measurable.comp hθhat

/-- Real-valued Bochner-integral corollary of `minimax_erisk_ge_of_many_hypotheses_chiSq` when every
estimator in `Estim` is $L^r$-integrable across `Θ` and has bounded worst-case risk. -/
theorem minimax_risk_ge_of_many_hypotheses_chiSq {Θ : Set β} (P : β → Measure Ω)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {N : ℕ} (hN : 0 < N) {θ₀ : β} (hθ₀ : θ₀ ∈ Θ) {θ : Fin N → β} (hθ : ∀ j, θ j ∈ Θ)
    (Z : Fin N → Ω → ℝ) (hZ_meas : ∀ j, Measurable (Z j)) (hZ_nn : ∀ j ω, 0 ≤ Z j ω)
    (hZ_dens : ∀ j, P (θ j) = (P θ₀).withDensity (fun ω ↦ ENNReal.ofReal (Z j ω)))
    {lam r c : ℝ} (hlam : 0 ≤ lam) (hr : 1 ≤ r) (hsep : ∀ j, lam ≤ dist (T (θ j)) (T θ₀))
    (hZ_int : Integrable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) (P θ₀))
    (hZ_bound : ∫ ω, ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2 ∂(P θ₀) ≤ c)
    {Estim : Set (Ω → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, Measurable fun ω ↦ dist (θhat ω) (T θ₀))
    (hint : ∀ θhat ∈ Estim, ∀ θ' ∈ Θ, Integrable (fun ω ↦ dist (θhat ω) (T θ') ^ r) (P θ'))
    (hbdd : ∀ θhat ∈ Estim,
      BddAbove (range fun θ' : Θ ↦ estimatorLpRisk (P θ'.val) (T θ'.val) r θhat)) :
    klpMinimaxFactor c * lam ≤
      ⨅ θhat : Estim, ⨆ θ' : Θ, estimatorLpRisk (P θ'.val) (T θ'.val) r θhat.val := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have _ : Nonempty Estim := hEstim.to_subtype
  have _ : IsProbabilityMeasure (P θ₀) := hP θ₀ hθ₀
  have hPj : ∀ j, IsProbabilityMeasure (P (θ j)) := fun j ↦ hP (θ j) (hθ j)
  refine le_ciInf fun θhat ↦ ?_
  have hcore := many_hypotheses_chiSq_lower_bound hN (P θ₀) (fun j ↦ P (θ j)) hPj Z hZ_meas
    hZ_nn hZ_dens hlam hr hsep hZ_int hZ_bound θhat.val (hmeas θhat.val θhat.property)
  have htoReal : ∀ θ' ∈ Θ,
      estimatorLpERisk (P θ') (T θ') r θhat.val =
        ENNReal.ofReal (estimatorLpRisk (P θ') (T θ') r θhat.val) := fun θ' hθ' ↦
    (ofReal_estimatorLpRisk_eq_estimatorLpERisk hr_pos (hint θhat.val θhat.property θ' hθ')).symm
  have hsup_le :
      max (estimatorLpERisk (P θ₀) (T θ₀) r θhat.val)
          (⨆ j : Fin N, estimatorLpERisk (P (θ j)) (T (θ j)) r θhat.val) ≤
        ENNReal.ofReal (⨆ θ' : Θ, estimatorLpRisk (P θ'.val) (T θ'.val) r θhat.val) := by
    refine max_le ?_ (iSup_le fun j ↦ ?_)
    · rw [htoReal θ₀ hθ₀]
      exact ENNReal.ofReal_le_ofReal (le_ciSup (hbdd θhat.val θhat.property) ⟨θ₀, hθ₀⟩)
    · rw [htoReal (θ j) (hθ j)]
      exact ENNReal.ofReal_le_ofReal (le_ciSup (hbdd θhat.val θhat.property) ⟨θ j, hθ j⟩)
  have hcomb := hcore.trans hsup_le
  have hnonneg : 0 ≤ ⨆ θ' : Θ, estimatorLpRisk (P θ'.val) (T θ'.val) r θhat.val := by
    refine le_ciSup_of_le (hbdd θhat.val θhat.property) ⟨θ₀, hθ₀⟩ ?_
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _) _
  by_cases hklp_nn : 0 ≤ klpMinimaxFactor c * lam
  · exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hcomb
  · exact le_trans (le_of_not_ge hklp_nn) hnonneg

end MinimaxBounds

/-! ### 5. Gaussian multi-hypothesis non-vacuity and sharpness witnesses -/

section Witnesses

private lemma gaussianPDFReal_shift_div (μ y : ℝ) :
    gaussianPDFReal μ 1 y / gaussianPDFReal 0 1 y = Real.exp (μ * y - μ ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hpi : (√(2 * π))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_div_mul_left _ _ hpi, ← Real.exp_sub]
  congr 1; ring

private lemma gaussianReal_eq_withDensity_ratio (μ : ℝ) :
    gaussianReal μ 1 = (gaussianReal 0 1).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (μ * y - μ ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero μ one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1)
      (Measurable.ennreal_ofReal (by fun_prop))]
  congr 1; ext y
  simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y),
    ← gaussianPDFReal_shift_div μ y,
    mul_div_cancel₀ _ (gaussianPDFReal_pos 0 1 y one_ne_zero).ne']

private lemma gaussian_sq_moment (a b : ℝ) :
    Integrable (fun y ↦ Real.exp (a * y - a ^ 2 / 2) * Real.exp (b * y - b ^ 2 / 2))
        (gaussianReal 0 1) ∧
      ∫ y, Real.exp (a * y - a ^ 2 / 2) * Real.exp (b * y - b ^ 2 / 2) ∂(gaussianReal 0 1) =
        Real.exp (a * b) := by
  have hfn : (fun y ↦ Real.exp (a * y - a ^ 2 / 2) * Real.exp (b * y - b ^ 2 / 2)) =
      fun y ↦ Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.exp ((a + b) * y) := by
    ext y; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hfn]
  refine ⟨(integrable_exp_mul_gaussianReal (a + b)).const_mul _, ?_⟩
  have hmgf : ∫ y, Real.exp ((a + b) * y) ∂(gaussianReal 0 1) =
      Real.exp ((a + b) ^ 2 / 2) := by
    simpa [mgf, id] using congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) (a + b)
  rw [integral_const_mul, hmgf, ← Real.exp_add]
  congr 1; ring

/-- **Positive `N = 2` Gaussian location witness for all `r ≥ 1`**: for unit-variance Gaussian
observations `gaussianReal θ 1` (`θ ∈ ℝ`) and symmetric alternatives `θ₁ = 1`, `θ₂ = -1` around
`θ₀ = 0`, the averaged likelihood ratio `Z̄(y) = (1/2)(e^{y - 1/2} + e^{-y - 1/2})` satisfies
`∫ Z̄² dN(0,1) = (exp 1 + exp (-1)) / 2 ≤ exp 1`, yielding a strictly positive minimax $L^r$ lower
bound `klpMinimaxFactor (Real.exp 1) ≤ ...` over all Borel measurable estimators. -/
theorem many_hypotheses_klp_gaussian_two_witness {r : ℝ} (hr : 1 ≤ r) :
    let Θ : Set ℝ := univ
    let Estim : Set (ℝ → ℝ) := {θhat | Measurable θhat}
    0 < klpMinimaxFactor (Real.exp 1) ∧
    ENNReal.ofReal (klpMinimaxFactor (Real.exp 1)) ≤
      ⨅ θhat : Estim, ⨆ θ' : Θ, estimatorLpERisk (gaussianReal θ'.val 1) θ'.val r θhat.val := by
  intro Θ Estim
  have hc_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine ⟨klpMinimaxFactor_pos hc_ge, ?_⟩
  let θ : Fin 2 → ℝ := ![1, -1]
  let Z : Fin 2 → ℝ → ℝ := fun j y ↦ Real.exp (θ j * y - θ j ^ 2 / 2)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ by fun_prop
  have hZ_nn : ∀ j y, 0 ≤ Z j y := fun j y ↦ (Real.exp_pos _).le
  have hZ_dens : ∀ j, gaussianReal (θ j) 1 =
      (gaussianReal 0 1).withDensity (fun y ↦ ENNReal.ofReal (Z j y)) :=
    fun j ↦ gaussianReal_eq_withDensity_ratio (θ j)
  have hsep : ∀ j : Fin 2, (1 : ℝ) ≤ dist (θ j) 0 := fun j ↦ by
    fin_cases j <;> simp [θ]
  have hterm : ∀ i j : Fin 2,
      Integrable (fun y ↦ Z i y * Z j y) (gaussianReal 0 1) ∧
        ∫ y, Z i y * Z j y ∂(gaussianReal 0 1) = Real.exp (θ i * θ j) :=
    fun i j ↦ gaussian_sq_moment (θ i) (θ j)
  have hfun : (fun y ↦ ((2 : ℝ)⁻¹ * ∑ j : Fin 2, Z j y) ^ 2) =
      fun y ↦ (1 / 4 : ℝ) * ((Z 0 y * Z 0 y + Z 0 y * Z 1 y) +
        (Z 1 y * Z 0 y + Z 1 y * Z 1 y)) := by
    ext y; rw [Fin.sum_univ_two]; ring
  have hZ_int : Integrable (fun y ↦ ((2 : ℝ)⁻¹ * ∑ j : Fin 2, Z j y) ^ 2)
      (gaussianReal 0 1) := by
    rw [hfun]
    exact (((hterm 0 0).1.add (hterm 0 1).1).add ((hterm 1 0).1.add (hterm 1 1).1)).const_mul _
  have hZ_bound : ∫ y, ((2 : ℝ)⁻¹ * ∑ j : Fin 2, Z j y) ^ 2 ∂(gaussianReal 0 1) ≤
      Real.exp 1 := by
    have hi0 : Integrable (fun y ↦ Z 0 y * Z 0 y + Z 0 y * Z 1 y) (gaussianReal 0 1) :=
      ((hterm 0 0).1.add (hterm 0 1).1).congr (ae_of_all _ fun y ↦ Pi.add_apply _ _ y)
    have hi1 : Integrable (fun y ↦ Z 1 y * Z 0 y + Z 1 y * Z 1 y) (gaussianReal 0 1) :=
      ((hterm 1 0).1.add (hterm 1 1).1).congr (ae_of_all _ fun y ↦ Pi.add_apply _ _ y)
    rw [hfun, integral_const_mul, integral_add hi0 hi1,
      integral_add (hterm 0 0).1 (hterm 0 1).1,
      integral_add (hterm 1 0).1 (hterm 1 1).1,
      (hterm 0 0).2, (hterm 0 1).2, (hterm 1 0).2, (hterm 1 1).2]
    have hvals : θ 0 = 1 ∧ θ 1 = -1 := ⟨rfl, rfl⟩
    rw [hvals.1, hvals.2]
    have hexp_le : Real.exp (-1 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hres := minimax_erisk_ge_of_many_hypotheses_chiSq_measurable
    (fun θ' : ℝ ↦ gaussianReal θ' 1) (fun _ _ ↦ inferInstance) id (N := 2) zero_lt_two
    (mem_univ (0 : ℝ)) (fun j ↦ mem_univ (θ j)) Z hZ_meas hZ_nn hZ_dens
    zero_le_one hr hsep (by simpa using hZ_int) (by simpa using hZ_bound)
  simpa only [id_eq, mul_one] using hres

/-- **Sharpness of target separation**: when `Θ = {0}` so `dist (T θ₁) (T θ₀) = 0`, the constant
measurable estimator `0` achieves `0` extended-real $L^r$-risk for every `r ≥ 1`. -/
theorem many_hypotheses_sharpness_equal_targets {r : ℝ} (hr : 0 < r) :
    let Θ : Set ℝ := {0}
    let Estim : Set (ℝ → ℝ) := {θhat | Measurable θhat}
    (⨅ θhat : Estim, ⨆ θ' : Θ, estimatorLpERisk (gaussianReal θ'.val 1) θ'.val r θhat.val) = 0 := by
  intro Θ Estim
  refine le_antisymm ?_ (OrderBot.bot_le _)
  refine ciInf_le_of_le (OrderBot.bddBelow _) ⟨fun _ ↦ 0, measurable_const⟩ ?_
  refine iSup_le fun θ' ↦ ?_
  rw [mem_singleton_iff.mp θ'.property, estimatorLpERisk_def]
  simp only [dist_self, Real.zero_rpow hr.ne', ENNReal.ofReal_zero, lintegral_zero]
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)]

/-- **Sharpness of the density / absolute-continuity hypothesis**: for mutually singular Dirac
measures `P₀ = Measure.dirac 0` and `P₁ = Measure.dirac 1` with `dist 1 0 = 1`, no nonnegative
density `Z` realizes `P₁ = P₀.withDensity Z`, and the identity estimator `id` achieves `0`
$L^r$-risk under both `P₀` and `P₁`. -/
theorem many_hypotheses_sharpness_singular_dirac {r : ℝ} (hr : 0 < r) :
    let P₀ : Measure ℝ := Measure.dirac 0
    let P₁ : Measure ℝ := Measure.dirac 1
    (¬ P₁ ≪ P₀) ∧
      max (estimatorLpERisk P₀ 0 r id) (estimatorLpERisk P₁ 1 r id) = 0 := by
  intro P₀ P₁
  refine ⟨fun hac ↦ ?_, ?_⟩
  · have h0 : P₀ {1} = 0 := by simp [P₀]
    have h1 : P₁ {1} = 1 := by simp [P₁]
    exact one_ne_zero (h1.symm.trans (hac h0))
  · have hdir : ∀ (a : ℝ), estimatorLpERisk (Measure.dirac a) a r id = 0 := fun a ↦ by
      have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (dist (id x) a ^ r)) :=
        ((continuous_id.dist continuous_const).measurable.pow_const r).ennreal_ofReal
      rw [estimatorLpERisk_def, lintegral_dirac' _ hm]
      simp only [id_eq, dist_self, Real.zero_rpow hr.ne', ENNReal.ofReal_zero]
      rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)]
    rw [hdir 0, hdir 1, max_self]

end Witnesses

end ProbabilityTheory
