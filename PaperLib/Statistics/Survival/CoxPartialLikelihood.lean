module

public import PaperLib.Statistics.Survival.Defs

import Mathlib.Analysis.Convex.Deriv

/-!
# Proportional Hazards, Risk-Set Softmax Weights, and Concavity of the Cox Partial Log-Likelihood

Semiparametric Cox proportional-hazards geometry on real Borel measures and real inner product
spaces $(E, \langle \cdot, \cdot \rangle)$ without any finite-dimensionality restriction on $E$.
Multiplicative scaling of cumulative hazards corresponds to raising a baseline survival function
$S_{\mu_0}$ to a positive relative-risk power $\theta = \exp\langle \beta, z \rangle$. Conditioning
at each uncensored event time on the risk set $R_i(t) = \{j \in \iota : t_i \le t_j\}$ produces the
Breslow--Cox partial log-likelihood $\ell(\beta)$, score vector $U(\beta)$, and observed information
quadratic form $\mathcal{I}(\beta)[v]$, whose global concavity, strict concavity, and maximum
partial likelihood uniqueness follow from softmax risk-set covariance structure.

## Main declarations

- `ProbabilityTheory.HasProportionalHazards`, `ProbabilityTheory.coxRelativeRisk`: proportional
  hazards relation $S_\mu(t) = S_{\mu_0}(t)^\theta$ ($\theta > 0$) and inner-product relative risk
  $\exp\langle \beta, z \rangle$.
- `ProbabilityTheory.coxRiskSet`, `ProbabilityTheory.coxRiskSum`,
  `ProbabilityTheory.coxRiskWeight`, `ProbabilityTheory.coxRiskMean`: risk sets, partition
  functions, softmax risk-set probability weights, and weighted covariate means.
- `ProbabilityTheory.coxPartialLogLikelihood`, `ProbabilityTheory.coxScore`,
  `ProbabilityTheory.coxInfoQuadForm`: Breslow--Cox partial log-likelihood, score vector, and
  observed information quadratic form on an arbitrary real inner product space.
- `ProbabilityTheory.concaveOn_coxPartialLogLikelihood`,
  `ProbabilityTheory.coxScore_eq_zero_iff_forall_le`: global concavity of the partial
  log-likelihood and exact score-zero characterization of global maximizers.
- `ProbabilityTheory.IsRiskSetSpanning`,
  `ProbabilityTheory.forall_coxInfoQuadForm_pos_iff_isRiskSetSpanning`,
  `ProbabilityTheory.strictConcaveOn_coxPartialLogLikelihood`,
  `ProbabilityTheory.eq_of_coxScore_eq_zero`: risk-set difference spanning condition, parameter-free
  positive-definiteness equivalence, strict concavity, and uniqueness of score-zero maximizers.
- `ProbabilityTheory.coxPosWitnessCovariates`, `ProbabilityTheory.coxNegWitnessCovariates`:
  explicit positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` with three observations.

## References

* Narayanaswamy Balakrishnan, María Jaenada, Leandro Pardo, *Robust inference for an
  interval-monitored step-stress experiment under proportional hazards*, arXiv:2402.06358 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace ProbabilityTheory

/-! ### Proportional hazards relation and inner-product relative risk -/

section ProportionalHazards
/-- Proportional hazards relation between real measures $\mu$ and $\mu_0$ with positive hazard
multiplier $\theta > 0$: $S_\mu(t) = S_{\mu_0}(t)^\theta$ for every $t \in \mathbb{R}$. -/
def HasProportionalHazards (μ μ₀ : Measure ℝ) (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ t : ℝ, survivalFun μ t = survivalFun μ₀ t ^ θ

/-- Definitional equality for `HasProportionalHazards`. -/
theorem hasProportionalHazards_def (μ μ₀ : Measure ℝ) (θ : ℝ) :
    HasProportionalHazards μ μ₀ θ = (0 < θ ∧ ∀ t : ℝ, survivalFun μ t = survivalFun μ₀ t ^ θ) := by
  rfl

/-- Characterization of `HasProportionalHazards μ μ₀ θ`. -/
@[simp, grind =]
theorem hasProportionalHazards_iff {μ μ₀ : Measure ℝ} {θ : ℝ} :
    HasProportionalHazards μ μ₀ θ ↔ 0 < θ ∧ ∀ t : ℝ, survivalFun μ t = survivalFun μ₀ t ^ θ :=
  Iff.rfl

/-- The hazard multiplier in `HasProportionalHazards μ μ₀ θ` is strictly positive. -/
theorem HasProportionalHazards.pos {μ μ₀ : Measure ℝ} {θ : ℝ}
    (h : HasProportionalHazards μ μ₀ θ) : 0 < θ := h.1

/-- Pointwise power relation $S_\mu(t) = S_{\mu_0}(t)^\theta$ under `HasProportionalHazards`. -/
theorem HasProportionalHazards.survivalFun_eq {μ μ₀ : Measure ℝ} {θ : ℝ}
    (h : HasProportionalHazards μ μ₀ θ) (t : ℝ) :
    survivalFun μ t = survivalFun μ₀ t ^ θ := h.2 t

/-- Reflexivity of `HasProportionalHazards` with unit hazard multiplier $\theta = 1$. -/
theorem HasProportionalHazards.refl (μ : Measure ℝ) : HasProportionalHazards μ μ 1 :=
  ⟨one_pos, fun t ↦ (Real.rpow_one (survivalFun μ t)).symm⟩

/-- Symmetry of `HasProportionalHazards` with reciprocal hazard multiplier $\theta^{-1}$. -/
theorem HasProportionalHazards.symm {μ μ₀ : Measure ℝ} {θ : ℝ}
    (h : HasProportionalHazards μ μ₀ θ) : HasProportionalHazards μ₀ μ θ⁻¹ := by
  refine ⟨inv_pos.mpr h.pos, fun t ↦ ?_⟩
  rw [h.survivalFun_eq t, ← Real.rpow_mul (survivalFun_nonneg μ₀ t),
    mul_inv_cancel₀ h.pos.ne', Real.rpow_one]

/-- Multiplicative transitivity of `HasProportionalHazards`: if $\mu_1$ has multiplier $\theta_1$
relative to $\mu_0$ and $\mu_2$ has multiplier $\theta_2$ relative to $\mu_1$, then $\mu_2$ has
multiplier $\theta_1 \theta_2$ relative to $\mu_0$. -/
theorem HasProportionalHazards.trans {μ₁ μ₀ μ₂ : Measure ℝ} {θ₁ θ₂ : ℝ}
    (h₁ : HasProportionalHazards μ₁ μ₀ θ₁) (h₂ : HasProportionalHazards μ₂ μ₁ θ₂) :
    HasProportionalHazards μ₂ μ₀ (θ₁ * θ₂) := by
  refine ⟨mul_pos h₁.pos h₂.pos, fun t ↦ ?_⟩
  rw [h₂.survivalFun_eq t, h₁.survivalFun_eq t, ← Real.rpow_mul (survivalFun_nonneg μ₀ t)]

/-- Under proportional hazards, strict positivity of survival is preserved at every point. -/
theorem HasProportionalHazards.survivalFun_pos_iff {μ μ₀ : Measure ℝ} {θ : ℝ}
    (h : HasProportionalHazards μ μ₀ θ) (t : ℝ) :
    0 < survivalFun μ t ↔ 0 < survivalFun μ₀ t :=
  ⟨fun hμ ↦ h.symm.survivalFun_eq t ▸ Real.rpow_pos_of_pos hμ θ⁻¹,
    fun hμ₀ ↦ h.survivalFun_eq t ▸ Real.rpow_pos_of_pos hμ₀ θ⟩

/-- Multiplicative cumulative-hazard scaling $\Lambda_\mu(t) = \theta \Lambda_{\mu_0}(t)$ under
`HasProportionalHazards μ μ₀ θ` (both where $S_{\mu_0}(t) > 0$ and unconditionally on `ℝ`). -/
theorem HasProportionalHazards.cumHazardFun_eq {μ μ₀ : Measure ℝ} {θ : ℝ}
    (h : HasProportionalHazards μ μ₀ θ) (t : ℝ) :
    cumHazardFun μ t = θ * cumHazardFun μ₀ t := by
  rw [cumHazardFun_def, cumHazardFun_def, h.survivalFun_eq t]
  rcases (survivalFun_nonneg μ₀ t).eq_or_lt with hzero | hpos
  · rw [← hzero, Real.zero_rpow h.pos.ne', Real.log_zero, neg_zero, mul_zero]
  · rw [Real.log_rpow hpos θ, mul_neg]

/-- Stochastic monotonicity in the hazard multiplier: if $\mu_1$ and $\mu_2$ have proportional
hazards multipliers $\theta_1 \le \theta_2$ relative to $\mu_0$, then
$S_{\mu_2}(t) \le S_{\mu_1}(t)$ for all $t \in \mathbb{R}$. -/
theorem HasProportionalHazards.survivalFun_le_of_le {μ₁ μ₂ μ₀ : Measure ℝ} {θ₁ θ₂ : ℝ}
    (h₁ : HasProportionalHazards μ₁ μ₀ θ₁) (h₂ : HasProportionalHazards μ₂ μ₀ θ₂)
    (hθ : θ₁ ≤ θ₂) (t : ℝ) :
    survivalFun μ₂ t ≤ survivalFun μ₁ t := by
  rw [h₁.survivalFun_eq t, h₂.survivalFun_eq t]
  exact Real.rpow_le_rpow_of_exponent_ge' (survivalFun_nonneg μ₀ t) (survivalFun_le_one μ₀ t)
    h₁.pos.le hθ

/-- Strassen coupling consequence of proportional-hazards ordering for probability measures. -/
theorem HasProportionalHazards.exists_isCoupling_ae_fst_le_snd_of_le {μ₁ μ₂ μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {θ₁ θ₂ : ℝ}
    (h₁ : HasProportionalHazards μ₁ μ₀ θ₁) (h₂ : HasProportionalHazards μ₂ μ₀ θ₂)
    (hθ : θ₁ ≤ θ₂) :
    ∃ π : Measure (ℝ × ℝ), TauCeti.IsCoupling π μ₂ μ₁ ∧ ∀ᵐ z ∂π, z.1 ≤ z.2 :=
  (exists_isCoupling_ae_fst_le_snd_iff_survivalFun_le μ₂ μ₁).mpr (h₁.survivalFun_le_of_le h₂ hθ)

/-- Exponential realization of proportional hazards: for $r_0 > 0$ and $\theta > 0$,
$\mathrm{Exp}(\theta r_0)$ has multiplier $\theta$ relative to $\mathrm{Exp}(r_0)$. -/
theorem hasProportionalHazards_expMeasure {r₀ θ : ℝ} (hr₀ : 0 < r₀) (hθ : 0 < θ) :
    HasProportionalHazards (expMeasure (θ * r₀)) (expMeasure r₀) θ := by
  refine ⟨hθ, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [survivalFun_expMeasure_of_neg (mul_pos hθ hr₀) ht,
      survivalFun_expMeasure_of_neg hr₀ ht, Real.one_rpow]
  · rw [survivalFun_expMeasure_of_nonneg (mul_pos hθ hr₀) ht,
      survivalFun_expMeasure_of_nonneg hr₀ ht, ← Real.exp_mul]
    congr 1; ring

/-- Negative witness on probability measures: distinct Dirac point masses `Measure.dirac a` and
`Measure.dirac b` ($a < b$) never satisfy `HasProportionalHazards`. -/
theorem not_hasProportionalHazards_dirac_of_lt {a b : ℝ} (hab : a < b) (θ : ℝ) :
    ¬ HasProportionalHazards (Measure.dirac a) (Measure.dirac b) θ := fun h ↦ by
  have hmid := h.survivalFun_eq ((a + b) / 2)
  rw [survivalFun_dirac, survivalFun_dirac, ite_eq_right (by linarith),
    ite_eq_left (by linarith), Real.one_rpow] at hmid
  exact zero_ne_one hmid
end ProportionalHazards

section RelativeRisk
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product relative risk (Cox hazard multiplier) $r(\beta, z) = \exp\langle \beta, z \rangle$
for a parameter vector $\beta \in E$ and covariate vector $z \in E$. -/
noncomputable def coxRelativeRisk (β z : E) : ℝ := Real.exp (inner ℝ β z)

/-- Definitional expansion of `coxRelativeRisk`. -/
theorem coxRelativeRisk_def (β z : E) : coxRelativeRisk β z = Real.exp (inner ℝ β z) := by rfl

/-- At parameter vector `0`, the Cox relative risk equals `1`. -/
@[simp, grind =]
theorem coxRelativeRisk_zero_left (z : E) : coxRelativeRisk (0 : E) z = 1 := by
  rw [coxRelativeRisk_def, inner_zero_left, Real.exp_zero]

/-- At covariate vector `0`, the Cox relative risk equals `1`. -/
@[simp, grind =]
theorem coxRelativeRisk_zero_right (β : E) : coxRelativeRisk β (0 : E) = 1 := by
  rw [coxRelativeRisk_def, inner_zero_right, Real.exp_zero]

/-- The Cox relative risk $\exp\langle \beta, z \rangle$ is strictly positive everywhere. -/
theorem coxRelativeRisk_pos (β z : E) : 0 < coxRelativeRisk β z := Real.exp_pos _

/-- The Cox relative risk $\exp\langle \beta, z \rangle$ is everywhere nonzero. -/
theorem coxRelativeRisk_ne_zero (β z : E) : coxRelativeRisk β z ≠ 0 :=
  (coxRelativeRisk_pos β z).ne'

/-- Logarithm of the Cox relative risk recovers the linear predictor `inner ℝ β z`. -/
@[simp, grind =]
theorem log_coxRelativeRisk (β z : E) : Real.log (coxRelativeRisk β z) = inner ℝ β z :=
  Real.log_exp _

/-- Additivity in the parameter vector becomes multiplication of Cox relative risks. -/
theorem coxRelativeRisk_add_left (β₁ β₂ z : E) :
    coxRelativeRisk (β₁ + β₂) z = coxRelativeRisk β₁ z * coxRelativeRisk β₂ z := by
  rw [coxRelativeRisk_def, coxRelativeRisk_def, coxRelativeRisk_def, inner_add_left, Real.exp_add]

/-- Additivity in the covariate vector becomes multiplication of Cox relative risks. -/
theorem coxRelativeRisk_add_right (β z₁ z₂ : E) :
    coxRelativeRisk β (z₁ + z₂) = coxRelativeRisk β z₁ * coxRelativeRisk β z₂ := by
  rw [coxRelativeRisk_def, coxRelativeRisk_def, coxRelativeRisk_def, inner_add_right, Real.exp_add]

/-- Negating the parameter vector inverts the Cox relative risk. -/
theorem coxRelativeRisk_neg_left (β z : E) :
    coxRelativeRisk (-β) z = (coxRelativeRisk β z)⁻¹ := by
  rw [coxRelativeRisk_def, coxRelativeRisk_def, inner_neg_left, Real.exp_neg]

/-- Negating the covariate vector inverts the Cox relative risk. -/
theorem coxRelativeRisk_neg_right (β z : E) :
    coxRelativeRisk β (-z) = (coxRelativeRisk β z)⁻¹ := by
  rw [coxRelativeRisk_def, coxRelativeRisk_def, inner_neg_right, Real.exp_neg]

/-- Subtracting parameter vectors divides the corresponding Cox relative risks. -/
theorem coxRelativeRisk_sub_left (β₁ β₂ z : E) :
    coxRelativeRisk (β₁ - β₂) z = coxRelativeRisk β₁ z / coxRelativeRisk β₂ z := by
  rw [coxRelativeRisk_def, coxRelativeRisk_def, coxRelativeRisk_def, inner_sub_left, Real.exp_sub]

/-- Subtracting covariate vectors divides the corresponding Cox relative risks. -/
theorem coxRelativeRisk_sub_right (β z₁ z₂ : E) :
    coxRelativeRisk β (z₁ - z₂) = coxRelativeRisk β z₁ / coxRelativeRisk β z₂ := by
  rw [coxRelativeRisk_def, coxRelativeRisk_def, coxRelativeRisk_def, inner_sub_right, Real.exp_sub]

/-- For every baseline rate $r_0 > 0$ and $\beta, z \in E$, $\mathrm{Exp}(r_0 r(\beta, z))$
satisfies `HasProportionalHazards` relative to $\mathrm{Exp}(r_0)$ with multiplier $r(\beta, z)$. -/
theorem hasProportionalHazards_expMeasure_coxRelativeRisk {r₀ : ℝ} (hr₀ : 0 < r₀) (β z : E) :
    HasProportionalHazards (expMeasure (r₀ * coxRelativeRisk β z)) (expMeasure r₀)
      (coxRelativeRisk β z) := by
  rw [mul_comm r₀ (coxRelativeRisk β z)]
  exact hasProportionalHazards_expMeasure hr₀ (coxRelativeRisk_pos β z)
end RelativeRisk

/-! ### Risk sets, softmax weights, partial log-likelihood, score, and observed information -/

section RiskSet
variable {ι : Type*} [Fintype ι]

/-- Risk set $R_i(t) = \{j \in \iota : t_i \le t_j\}$ at observed time $t_i$. -/
noncomputable def coxRiskSet (t : ι → ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ t i ≤ t j

/-- Definitional expansion of `coxRiskSet`. -/
theorem coxRiskSet_def (t : ι → ℝ) (i : ι) :
    coxRiskSet t i = Finset.univ.filter fun j ↦ t i ≤ t j := by rfl

/-- Membership characterization for `coxRiskSet t i`. -/
@[simp, grind =]
theorem mem_coxRiskSet_iff {t : ι → ℝ} {i j : ι} :
    j ∈ coxRiskSet t i ↔ t i ≤ t j := by simp [coxRiskSet_def]

/-- Every observation $i$ belongs to its own risk set $R_i(t)$. -/
theorem mem_coxRiskSet_self (t : ι → ℝ) (i : ι) : i ∈ coxRiskSet t i :=
  mem_coxRiskSet_iff.mpr le_rfl

/-- Every risk set $R_i(t)$ is nonempty, witnessed by $i \in R_i(t)$. -/
theorem coxRiskSet_nonempty (t : ι → ℝ) (i : ι) : (coxRiskSet t i).Nonempty :=
  ⟨i, mem_coxRiskSet_self t i⟩

/-- Antitonicity of risk sets: $t_{i'} \le t_i$ implies $R_i(t) \subseteq R_{i'}(t)$. -/
theorem coxRiskSet_anti {t : ι → ℝ} {i i' : ι} (h : t i' ≤ t i) :
    coxRiskSet t i ⊆ coxRiskSet t i' :=
  fun _ hj ↦ mem_coxRiskSet_iff.mpr (h.trans (mem_coxRiskSet_iff.mp hj))

/-- Tied observed times $t_i = t_{i'}$ share the identical risk set $R_i(t) = R_{i'}(t)$. -/
theorem coxRiskSet_eq_of_eq {t : ι → ℝ} {i i' : ι} (h : t i = t i') :
    coxRiskSet t i = coxRiskSet t i' := by ext j; simp [h]
end RiskSet

section PartialLikelihoodDefs
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Risk-set partition function $S^{(0)}_i(\beta) = \sum_{j \in R_i(t)} \exp\langle \beta, z_j
\rangle$. -/
noncomputable def coxRiskSum (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) : ℝ :=
  ∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ β (z j))

/-- Definitional expansion of `coxRiskSum`. -/
theorem coxRiskSum_def (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) :
    coxRiskSum t z β i = ∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ β (z j)) := by rfl

/-- Expresses `coxRiskSum` as the sum of `coxRelativeRisk β (z j)` over `coxRiskSet t i`. -/
theorem coxRiskSum_eq_sum_coxRelativeRisk (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) :
    coxRiskSum t z β i = ∑ j ∈ coxRiskSet t i, coxRelativeRisk β (z j) := by rfl

/-- Tied observed times $t_i = t_{i'}$ share the same partition function $S^{(0)}_i(\beta)$. -/
theorem coxRiskSum_eq_of_eq {t : ι → ℝ} (z : ι → E) (β : E) {i i' : ι} (h : t i = t i') :
    coxRiskSum t z β i = coxRiskSum t z β i' := by
  rw [coxRiskSum_def, coxRiskSum_def, coxRiskSet_eq_of_eq h]

/-- At parameter vector `0`, `coxRiskSum` equals the risk-set cardinality. -/
@[simp, grind =]
theorem coxRiskSum_zero_beta (t : ι → ℝ) (z : ι → E) (i : ι) :
    coxRiskSum t z (0 : E) i = (coxRiskSet t i).card := by simp [coxRiskSum_def]

/-- For identically zero covariates, `coxRiskSum` equals the risk-set cardinality. -/
@[simp, grind =]
theorem coxRiskSum_zero_covariate (t : ι → ℝ) (β : E) (i : ι) :
    coxRiskSum t (0 : ι → E) β i = (coxRiskSet t i).card := by simp [coxRiskSum_def]

/-- Softmax risk-set probability weight $w_{ij}(\beta) = \exp\langle \beta, z_j \rangle /
S^{(0)}_i(\beta)$ for $j \in R_i(t)$, extended by $0$ outside $R_i(t)$. -/
noncomputable def coxRiskWeight (t : ι → ℝ) (z : ι → E) (β : E) (i j : ι) : ℝ := by
  classical
  exact if j ∈ coxRiskSet t i then Real.exp (inner ℝ β (z j)) / coxRiskSum t z β i else 0

/-- Definitional expansion of `coxRiskWeight`. -/
theorem coxRiskWeight_def (t : ι → ℝ) (z : ι → E) (β : E) (i j : ι)
    [Decidable (j ∈ coxRiskSet t i)] :
    coxRiskWeight t z β i j =
      if j ∈ coxRiskSet t i then Real.exp (inner ℝ β (z j)) / coxRiskSum t z β i else 0 := by
  dsimp only [coxRiskWeight]; split_ifs <;> rfl

/-- Decidability-free conditional formula for `coxRiskWeight` via $t_i \le t_j$. -/
theorem coxRiskWeight_eq_ite (t : ι → ℝ) (z : ι → E) (β : E) (i j : ι) :
    coxRiskWeight t z β i j =
      if t i ≤ t j then Real.exp (inner ℝ β (z j)) / coxRiskSum t z β i else 0 := by
  classical rw [coxRiskWeight_def]; by_cases h : t i ≤ t j <;> simp [h]

/-- Evaluation of `coxRiskWeight` inside the risk set `j ∈ coxRiskSet t i`. -/
@[simp, grind =]
theorem coxRiskWeight_of_mem {t : ι → ℝ} {z : ι → E} {β : E} {i j : ι}
    (hj : j ∈ coxRiskSet t i) :
    coxRiskWeight t z β i j = Real.exp (inner ℝ β (z j)) / coxRiskSum t z β i := by
  classical rw [coxRiskWeight_def, ite_eq_left hj]

/-- Evaluation of `coxRiskWeight` outside the risk set `j ∉ coxRiskSet t i`. -/
@[simp, grind =]
theorem coxRiskWeight_of_notMem {t : ι → ℝ} {z : ι → E} {β : E} {i j : ι}
    (hj : j ∉ coxRiskSet t i) :
    coxRiskWeight t z β i j = 0 := by
  classical rw [coxRiskWeight_def, ite_eq_right hj]

/-- Risk-set weighted covariate mean $\bar{z}_i(\beta) = \sum_{j \in R_i(t)} w_{ij}(\beta) z_j$. -/
noncomputable def coxRiskMean (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) : E :=
  ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j • z j

/-- Definitional expansion of `coxRiskMean`. -/
theorem coxRiskMean_def (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) :
    coxRiskMean t z β i = ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j • z j := by rfl

/-- For identically zero covariates, `coxRiskMean` vanishes. -/
@[simp, grind =]
theorem coxRiskMean_zero_covariate (t : ι → ℝ) (β : E) (i : ι) :
    coxRiskMean t (0 : ι → E) β i = 0 := by simp [coxRiskMean_def]

/-- Breslow--Cox partial log-likelihood
$\ell(\beta) = \sum_{\delta_i = \mathrm{true}}
(\langle \beta, z_i \rangle - \log S^{(0)}_i(\beta))$. -/
noncomputable def coxPartialLogLikelihood (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β : E) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
    (inner ℝ β (z i) - Real.log (coxRiskSum t z β i))

/-- Definitional expansion of `coxPartialLogLikelihood`. -/
theorem coxPartialLogLikelihood_def (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β : E) :
    coxPartialLogLikelihood t δ z β =
      ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
        (inner ℝ β (z i) - Real.log (coxRiskSum t z β i)) := by rfl

/-- Under all-censored observations (`δ = fun _ ↦ false`), `coxPartialLogLikelihood` vanishes. -/
@[simp, grind =]
theorem coxPartialLogLikelihood_false (t : ι → ℝ) (z : ι → E) (β : E) :
    coxPartialLogLikelihood t (fun _ ↦ false) z β = 0 := by simp [coxPartialLogLikelihood_def]

/-- At parameter vector `0`, `coxPartialLogLikelihood` equals `-∑ log |R_i(t)|` over uncensored
events. -/
@[simp, grind =]
theorem coxPartialLogLikelihood_zero_beta (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) :
    coxPartialLogLikelihood t δ z 0 =
      -∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true), Real.log (coxRiskSet t i).card := by
  rw [coxPartialLogLikelihood_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_zero_left, coxRiskSum_zero_beta, zero_sub]

/-- Breslow--Cox partial-likelihood score vector
$U(\beta) = \sum_{\delta_i = \mathrm{true}} (z_i - \bar{z}_i(\beta))$. -/
noncomputable def coxScore (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β : E) : E :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true), (z i - coxRiskMean t z β i)

/-- Definitional expansion of `coxScore`. -/
theorem coxScore_def (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β : E) :
    coxScore t δ z β =
      ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true), (z i - coxRiskMean t z β i) := by rfl

/-- Under all-censored observations (`δ = fun _ ↦ false`), `coxScore` vanishes. -/
@[simp, grind =]
theorem coxScore_false (t : ι → ℝ) (z : ι → E) (β : E) :
    coxScore t (fun _ ↦ false) z β = 0 := by simp [coxScore_def]

/-- For identically zero covariates, `coxScore` vanishes. -/
@[simp, grind =]
theorem coxScore_zero_covariate (t : ι → ℝ) (δ : ι → Bool) (β : E) :
    coxScore t δ (0 : ι → E) β = 0 := by simp [coxScore_def]

/-- Observed information quadratic form
$\mathcal{I}(\beta)[v] = \sum_{\delta_i = \mathrm{true}} \sum_{j \in R_i(t)}
w_{ij}(\beta) \langle v, z_j - \bar{z}_i(\beta) \rangle^2$. -/
noncomputable def coxInfoQuadForm (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
    ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * (inner ℝ v (z j - coxRiskMean t z β i)) ^ 2

/-- Definitional expansion of `coxInfoQuadForm`. -/
theorem coxInfoQuadForm_def (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    coxInfoQuadForm t δ z β v =
      ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
        ∑ j ∈ coxRiskSet t i,
          coxRiskWeight t z β i j * (inner ℝ v (z j - coxRiskMean t z β i)) ^ 2 := by rfl

/-- Under all-censored observations (`δ = fun _ ↦ false`), `coxInfoQuadForm` vanishes. -/
@[simp, grind =]
theorem coxInfoQuadForm_false (t : ι → ℝ) (z : ι → E) (β v : E) :
    coxInfoQuadForm t (fun _ ↦ false) z β v = 0 := by simp [coxInfoQuadForm_def]

/-- In direction `0`, `coxInfoQuadForm` vanishes. -/
@[simp, grind =]
theorem coxInfoQuadForm_zero_right (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β : E) :
    coxInfoQuadForm t δ z β 0 = 0 := by simp [coxInfoQuadForm_def]

/-- Evenness of `coxInfoQuadForm` in its direction argument: $\mathcal{I}(\beta)[-v] =
\mathcal{I}(\beta)[v]$. -/
@[simp, grind =]
theorem coxInfoQuadForm_neg_right (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    coxInfoQuadForm t δ z β (-v) = coxInfoQuadForm t δ z β v := by
  rw [coxInfoQuadForm_def, coxInfoQuadForm_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_neg_left, neg_sq]

/-- Quadratic homogeneity $\mathcal{I}(\beta)[c v] = c^2 \mathcal{I}(\beta)[v]$ in $v \in E$. -/
theorem coxInfoQuadForm_smul_right (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β : E) (c : ℝ)
    (v : E) :
    coxInfoQuadForm t δ z β (c • v) = c ^ 2 * coxInfoQuadForm t δ z β v := by
  rw [coxInfoQuadForm_def, coxInfoQuadForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left]; ring
end PartialLikelihoodDefs

/-! ### Simplex properties, covariate translation invariance, and risk-set variance identity -/

section SimplexShiftVariance
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every risk-set partition function $S^{(0)}_i(\beta)$ is strictly positive. -/
theorem coxRiskSum_pos (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) :
    0 < coxRiskSum t z β i := by
  rw [coxRiskSum_def]
  exact (Real.exp_pos (inner ℝ β (z i))).trans_le
    (Finset.single_le_sum (f := fun j ↦ Real.exp (inner ℝ β (z j)))
      (fun j _ ↦ (Real.exp_pos _).le) (mem_coxRiskSet_self t i))

/-- Every risk-set partition function $S^{(0)}_i(\beta)$ is nonzero. -/
theorem coxRiskSum_ne_zero (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) :
    coxRiskSum t z β i ≠ 0 := (coxRiskSum_pos t z β i).ne'

/-- Softmax risk-set weights are strictly positive on $R_i(t)$. -/
theorem coxRiskWeight_pos_of_mem {t : ι → ℝ} (z : ι → E) (β : E) {i j : ι}
    (hj : j ∈ coxRiskSet t i) :
    0 < coxRiskWeight t z β i j := by
  rw [coxRiskWeight_of_mem hj]
  exact div_pos (Real.exp_pos _) (coxRiskSum_pos t z β i)

/-- Softmax risk-set weights are everywhere nonnegative. -/
theorem coxRiskWeight_nonneg (t : ι → ℝ) (z : ι → E) (β : E) (i j : ι) :
    0 ≤ coxRiskWeight t z β i j := by
  by_cases hj : j ∈ coxRiskSet t i
  · exact (coxRiskWeight_pos_of_mem z β hj).le
  · rw [coxRiskWeight_of_notMem hj]

/-- Softmax risk-set weights sum to $1$ across $R_i(t)$. -/
@[simp, grind =]
theorem sum_coxRiskWeight_eq_one (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) :
    ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j = 1 := by
  have hcongr : ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j =
      ∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ β (z j)) / coxRiskSum t z β i :=
    Finset.sum_congr rfl fun j hj ↦ coxRiskWeight_of_mem hj
  rw [hcongr, ← Finset.sum_div, ← coxRiskSum_def, div_self (coxRiskSum_ne_zero t z β i)]

/-- Softmax risk-set weights also sum to $1$ across the full index type $\iota$. -/
theorem sum_univ_coxRiskWeight_eq_one (t : ι → ℝ) (z : ι → E) (β : E) (i : ι) :
    ∑ j : ι, coxRiskWeight t z β i j = 1 := by
  rw [← sum_coxRiskWeight_eq_one t z β i]
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
    coxRiskWeight_of_notMem hj).symm

/-- Every softmax risk-set weight is bounded above by $1$. -/
theorem coxRiskWeight_le_one (t : ι → ℝ) (z : ι → E) (β : E) (i j : ι) :
    coxRiskWeight t z β i j ≤ 1 := by
  by_cases hj : j ∈ coxRiskSet t i
  · rw [← sum_coxRiskWeight_eq_one t z β i]
    exact Finset.single_le_sum (fun k _ ↦ coxRiskWeight_nonneg t z β i k) hj
  · rw [coxRiskWeight_of_notMem hj]; exact zero_le_one

/-- Projection of `coxRiskMean` in the right slot of `inner`. -/
theorem inner_coxRiskMean_left (t : ι → ℝ) (z : ι → E) (β v : E) (i : ι) :
    inner ℝ v (coxRiskMean t z β i) =
      ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * inner ℝ v (z j) := by
  rw [coxRiskMean_def, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_right v (z j) (coxRiskWeight t z β i j)

/-- Projection of `coxRiskMean` in the left slot of `inner`. -/
theorem inner_coxRiskMean_right (t : ι → ℝ) (z : ι → E) (β v : E) (i : ι) :
    inner ℝ (coxRiskMean t z β i) v =
      ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * inner ℝ (z j) v := by
  rw [coxRiskMean_def, sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left (z j) v (coxRiskWeight t z β i j)

/-- Projection of `coxScore` against a direction vector $v \in E$. -/
theorem inner_coxScore_right (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    inner ℝ (coxScore t δ z β) v =
      ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
        (inner ℝ (z i) v - inner ℝ (coxRiskMean t z β i) v) := by
  rw [coxScore_def, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ inner_sub_left (z i) (coxRiskMean t z β i) v

/-- Shifting all covariates by $c \in E$ multiplies $S^{(0)}_i(\beta)$ by $\exp\langle \beta, c
\rangle$. -/
theorem coxRiskSum_add_const (t : ι → ℝ) (z : ι → E) (c β : E) (i : ι) :
    coxRiskSum t (fun j ↦ z j + c) β i = Real.exp (inner ℝ β c) * coxRiskSum t z β i := by
  rw [coxRiskSum_def, coxRiskSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_add_right, Real.exp_add, mul_comm]

/-- Softmax risk-set weights are invariant under common covariate shifts $z_j \mapsto z_j + c$. -/
@[simp]
theorem coxRiskWeight_add_const (t : ι → ℝ) (z : ι → E) (c β : E) (i j : ι) :
    coxRiskWeight t (fun k ↦ z k + c) β i j = coxRiskWeight t z β i j := by
  by_cases hj : j ∈ coxRiskSet t i
  · rw [coxRiskWeight_of_mem hj, coxRiskWeight_of_mem hj, coxRiskSum_add_const,
      inner_add_right, Real.exp_add, mul_comm (Real.exp (inner ℝ β (z j))),
      mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  · rw [coxRiskWeight_of_notMem hj, coxRiskWeight_of_notMem hj]

/-- Shifting all covariates by $c \in E$ equivariantly shifts `coxRiskMean` by $c$. -/
@[simp]
theorem coxRiskMean_add_const (t : ι → ℝ) (z : ι → E) (c β : E) (i : ι) :
    coxRiskMean t (fun j ↦ z j + c) β i = coxRiskMean t z β i + c := by
  calc
    coxRiskMean t (fun j ↦ z j + c) β i
        = ∑ j ∈ coxRiskSet t i, (coxRiskWeight t z β i j • z j + coxRiskWeight t z β i j • c) := by
          rw [coxRiskMean_def]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [coxRiskWeight_add_const, smul_add]
    _ = coxRiskMean t z β i + (∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j) • c := by
          rw [Finset.sum_add_distrib, ← coxRiskMean_def, Finset.sum_smul]
    _ = coxRiskMean t z β i + c := by rw [sum_coxRiskWeight_eq_one, one_smul]

/-- The Breslow--Cox partial log-likelihood is invariant under common covariate translations. -/
@[simp]
theorem coxPartialLogLikelihood_add_const (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (c β : E) :
    coxPartialLogLikelihood t δ (fun j ↦ z j + c) β = coxPartialLogLikelihood t δ z β := by
  rw [coxPartialLogLikelihood_def, coxPartialLogLikelihood_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coxRiskSum_add_const, inner_add_right,
    Real.log_mul (Real.exp_ne_zero _) (coxRiskSum_ne_zero t z β i), Real.log_exp]
  ring

/-- The Breslow--Cox score vector is invariant under common covariate translations. -/
@[simp]
theorem coxScore_add_const (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (c β : E) :
    coxScore t δ (fun j ↦ z j + c) β = coxScore t δ z β := by
  rw [coxScore_def, coxScore_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coxRiskMean_add_const, add_sub_add_right_eq_sub]

/-- The observed information quadratic form is invariant under common covariate translations. -/
@[simp]
theorem coxInfoQuadForm_add_const (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (c β v : E) :
    coxInfoQuadForm t δ (fun j ↦ z j + c) β v = coxInfoQuadForm t δ z β v := by
  rw [coxInfoQuadForm_def, coxInfoQuadForm_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coxRiskWeight_add_const, coxRiskMean_add_const, add_sub_add_right_eq_sub]

/-- Risk-set variance (second-moment decomposition) identity:
$\sum_{j \in R_i(t)} w_{ij}(\beta) \langle v, z_j - \bar{z}_i(\beta) \rangle^2 =
\sum_{j \in R_i(t)} w_{ij}(\beta) \langle v, z_j \rangle^2 -
\langle v, \bar{z}_i(\beta) \rangle^2$. -/
theorem sum_coxRiskWeight_inner_sub_sq (t : ι → ℝ) (z : ι → E) (β v : E) (i : ι) :
    ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * (inner ℝ v (z j - coxRiskMean t z β i)) ^ 2 =
      (∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * (inner ℝ v (z j)) ^ 2) -
        (inner ℝ v (coxRiskMean t z β i)) ^ 2 := by
  set m := inner ℝ v (coxRiskMean t z β i)
  have hm : ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * inner ℝ v (z j) = m :=
    (inner_coxRiskMean_left t z β v i).symm
  have hexp : ∀ j ∈ coxRiskSet t i,
      coxRiskWeight t z β i j * (inner ℝ v (z j - coxRiskMean t z β i)) ^ 2 =
        coxRiskWeight t z β i j * (inner ℝ v (z j)) ^ 2 -
          (2 * m * (coxRiskWeight t z β i j * inner ℝ v (z j)) -
            coxRiskWeight t z β i j * m ^ 2) := fun j _ ↦ by rw [inner_sub_right]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hm, sum_coxRiskWeight_eq_one]
  ring

/-- Nonnegativity of each per-subject risk-set weighted covariate variance. -/
theorem sum_coxRiskWeight_inner_sub_sq_nonneg (t : ι → ℝ) (z : ι → E) (β v : E) (i : ι) :
    0 ≤ ∑ j ∈ coxRiskSet t i,
      coxRiskWeight t z β i j * (inner ℝ v (z j - coxRiskMean t z β i)) ^ 2 :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (coxRiskWeight_nonneg t z β i j) (sq_nonneg _)

/-- Second-moment representation of `coxInfoQuadForm` via `sum_coxRiskWeight_inner_sub_sq`. -/
theorem coxInfoQuadForm_eq_sum_sub_sq (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    coxInfoQuadForm t δ z β v =
      ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
        ((∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * (inner ℝ v (z j)) ^ 2) -
          (inner ℝ v (coxRiskMean t z β i)) ^ 2) := by
  rw [coxInfoQuadForm_def]
  exact Finset.sum_congr rfl fun i _ ↦ sum_coxRiskWeight_inner_sub_sq t z β v i

/-- Positive semidefiniteness of the observed information quadratic form:
$\mathcal{I}(\beta)[v] \ge 0$ for all $\beta, v \in E$. -/
theorem coxInfoQuadForm_nonneg (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    0 ≤ coxInfoQuadForm t δ z β v := by
  rw [coxInfoQuadForm_def]
  exact Finset.sum_nonneg fun i _ ↦ sum_coxRiskWeight_inner_sub_sq_nonneg t z β v i
end SimplexShiftVariance

/-! ### Directional derivatives, global concavity, and score-zero global optimality -/

section DirectionalDerivativesAndConcavity
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_line_eq (β v w : E) :
    (fun s : ℝ ↦ inner ℝ (β + s • v) w) = fun s : ℝ ↦ inner ℝ β w + s * inner ℝ v w := by
  ext r; rw [inner_add_left, real_inner_smul_left]

private lemma hasDerivAt_inner_line (β v w : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (β + s • v) w) (inner ℝ v w) s := by
  rw [inner_line_eq]
  exact (((hasDerivAt_id s).mul_const (inner ℝ v w)).const_add (inner ℝ β w)).congr_deriv
    (one_mul (inner ℝ v w))

private lemma hasDerivAt_exp_inner_line (β v w : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (inner ℝ (β + s • v) w))
      (Real.exp (inner ℝ (β + s • v) w) * inner ℝ v w) s :=
  (hasDerivAt_inner_line β v w s).exp

private lemma contDiff_inner_line (β v w : E) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ inner ℝ (β + s • v) w) := by
  rw [inner_line_eq]; fun_prop

private lemma contDiff_coxRiskSum_line (t : ι → ℝ) (z : ι → E) (β v : E) (i : ι) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ coxRiskSum t z (β + s • v) i) :=
  ContDiff.sum fun j _ ↦ (contDiff_inner_line β v (z j)).exp

private lemma line_combo_eq (x y : E) {a b : ℝ} (hab : a + b = 1) :
    x + b • (y - x) = a • x + b • y := by
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq, sub_smul, one_smul, smul_sub]
  abel

/-- First derivative of `coxRiskSum` along an affine line $s \mapsto \beta + s v$. -/
theorem hasDerivAt_coxRiskSum_line (t : ι → ℝ) (z : ι → E) (β v : E) (i : ι) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coxRiskSum t z (β + s • v) i)
      (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • v) (z j)) * inner ℝ v (z j)) s := by
  have hfun : (fun s : ℝ ↦ coxRiskSum t z (β + s • v) i) =
      ∑ j ∈ coxRiskSet t i, fun s : ℝ ↦ Real.exp (inner ℝ (β + s • v) (z j)) := by
    ext r; simp [coxRiskSum_def]
  rw [hfun]
  exact HasDerivAt.sum fun j _ ↦ hasDerivAt_exp_inner_line β v (z j) s

/-- First derivative of $\log S^{(0)}_i(\beta + s v)$, equal to $\langle \bar{z}_i(\beta + s v), v
\rangle$. -/
theorem hasDerivAt_log_coxRiskSum_line (t : ι → ℝ) (z : ι → E) (β v : E) (i : ι) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (coxRiskSum t z (β + s • v) i))
      (inner ℝ (coxRiskMean t z (β + s • v) i) v) s := by
  refine ((hasDerivAt_coxRiskSum_line t z β v i s).log
    (coxRiskSum_ne_zero t z (β + s • v) i)).congr_deriv ?_
  rw [Finset.sum_div, real_inner_comm, inner_coxRiskMean_left]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [coxRiskWeight_of_mem hj, mul_div_right_comm]

/-- First directional derivative of `coxPartialLogLikelihood` along $s \mapsto \beta + s v$:
$\frac{\mathrm{d}}{\mathrm{d}s} \ell(\beta + s v) = \langle U(\beta + s v), v \rangle$. -/
theorem hasDerivAt_coxPartialLogLikelihood_line (t : ι → ℝ) (δ : ι → Bool) (z : ι → E)
    (β v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v))
      (inner ℝ (coxScore t δ z (β + s • v)) v) s := by
  have hfun : (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
        fun s : ℝ ↦ inner ℝ (β + s • v) (z i) - Real.log (coxRiskSum t z (β + s • v) i) := by
    ext r; simp [coxPartialLogLikelihood_def]
  rw [hfun, inner_coxScore_right]
  refine HasDerivAt.sum fun i _ ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ inner ℝ (β + s • v) (z i)) (inner ℝ (z i) v) s :=
    real_inner_comm v (z i) ▸ hasDerivAt_inner_line β v (z i) s
  exact hlin.sub (hasDerivAt_log_coxRiskSum_line t z β v i s)

/-- Directional derivative of `coxPartialLogLikelihood` at $s = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}s}\right|_{s=0} \ell(\beta + s v) =
\langle U(\beta), v \rangle$. -/
theorem hasDerivAt_coxPartialLogLikelihood_line_zero (t : ι → ℝ) (δ : ι → Bool) (z : ι → E)
    (β v : E) :
    HasDerivAt (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v))
      (inner ℝ (coxScore t δ z β) v) 0 := by
  simpa using hasDerivAt_coxPartialLogLikelihood_line t δ z β v 0

/-- Derivative of $s \mapsto \langle \bar{z}_i(\beta + s v), v \rangle$, equal to the risk-set
variance along $v$. -/
theorem hasDerivAt_inner_coxRiskMean_line (t : ι → ℝ) (z : ι → E) (β v : E) (i : ι) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (coxRiskMean t z (β + s • v) i) v)
      (∑ j ∈ coxRiskSet t i,
        coxRiskWeight t z (β + s • v) i j *
          (inner ℝ v (z j - coxRiskMean t z (β + s • v) i)) ^ 2) s := by
  let g₁ : ℝ → ℝ := fun r ↦
    ∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + r • v) (z j)) * inner ℝ v (z j)
  let g₀ : ℝ → ℝ := fun r ↦ coxRiskSum t z (β + r • v) i
  have hfun : (fun r : ℝ ↦ inner ℝ (coxRiskMean t z (β + r • v) i) v) = g₁ / g₀ := by
    ext r
    rw [Pi.div_apply, real_inner_comm, inner_coxRiskMean_left]
    simp only [g₁, g₀, Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [coxRiskWeight_of_mem hj, mul_div_right_comm]
  have hg₁ : HasDerivAt g₁
      (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • v) (z j)) * (inner ℝ v (z j)) ^ 2) s := by
    have hg₁_eq : g₁ = ∑ j ∈ coxRiskSet t i,
        fun r : ℝ ↦ Real.exp (inner ℝ (β + r • v) (z j)) * inner ℝ v (z j) := by ext r; simp [g₁]
    rw [hg₁_eq]
    refine HasDerivAt.sum fun j _ ↦ ?_
    simpa [sq, mul_assoc] using (hasDerivAt_exp_inner_line β v (z j) s).mul_const (inner ℝ v (z j))
  have hne : g₀ s ≠ 0 := coxRiskSum_ne_zero t z (β + s • v) i
  rw [hfun]
  refine (hg₁.div (hasDerivAt_coxRiskSum_line t z β v i s) hne).congr_deriv ?_
  have hq : ((∑ j ∈ coxRiskSet t i,
        Real.exp (inner ℝ (β + s • v) (z j)) * (inner ℝ v (z j)) ^ 2) * g₀ s - g₁ s * g₁ s) /
      g₀ s ^ 2 =
      (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • v) (z j)) * (inner ℝ v (z j)) ^ 2) /
        g₀ s - (g₁ s / g₀ s) ^ 2 := by field_simp [hne]
  have hmean : g₁ s / g₀ s = inner ℝ v (coxRiskMean t z (β + s • v) i) := by
    have := congrFun hfun s
    rw [Pi.div_apply, real_inner_comm] at this
    exact this.symm
  rw [hq, sum_coxRiskWeight_inner_sub_sq, Finset.sum_div, hmean]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [coxRiskWeight_of_mem hj, mul_div_right_comm]

/-- Directional derivative of the projected score along $s \mapsto \beta + s v$:
$\frac{\mathrm{d}}{\mathrm{d}s} \langle U(\beta + s v), v \rangle =
-\mathcal{I}(\beta + s v)[v]$. -/
theorem hasDerivAt_inner_coxScore_line (t : ι → ℝ) (δ : ι → Bool) (z : ι → E)
    (β v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v)
      (-coxInfoQuadForm t δ z (β + s • v) v) s := by
  have hfun : (fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
        fun s : ℝ ↦ inner ℝ (z i) v - inner ℝ (coxRiskMean t z (β + s • v) i) v := by
    ext r; simp [inner_coxScore_right]
  rw [hfun, coxInfoQuadForm_def, ← Finset.sum_neg_distrib]
  exact HasDerivAt.sum fun i _ ↦
    (hasDerivAt_inner_coxRiskMean_line t z β v i s).const_sub (inner ℝ (z i) v)

/-- Derivative of $s \mapsto \langle U(\beta + s v), v \rangle$ at $s = 0$, equal to
$-\mathcal{I}(\beta)[v]$. -/
theorem hasDerivAt_inner_coxScore_line_zero (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v)
      (-coxInfoQuadForm t δ z β v) 0 := by
  simpa using hasDerivAt_inner_coxScore_line t δ z β v 0

/-- Every one-dimensional slice $s \mapsto \ell(\beta + s v)$ is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_coxPartialLogLikelihood_line (t : ι → ℝ) (δ : ι → Bool) (z : ι → E)
    (β v : E) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v)) :=
  ContDiff.sum fun i _ ↦ (contDiff_inner_line β v (z i)).sub
    ((contDiff_coxRiskSum_line t z β v i).log fun s ↦ coxRiskSum_ne_zero t z (β + s • v) i)

/-- Every score projection $s \mapsto \langle U(\beta + s v), v \rangle$ is smooth ($C^\infty$) on
`ℝ`. -/
theorem contDiff_inner_coxScore_line (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v) := by
  have heq : (fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v) =
      fun s : ℝ ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ δ i = true),
        (inner ℝ (z i) v -
          (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • v) (z j)) * inner ℝ v (z j)) /
            coxRiskSum t z (β + s • v) i) := by
    ext s
    rw [inner_coxScore_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm v (coxRiskMean t z (β + s • v) i), inner_coxRiskMean_left, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [coxRiskWeight_of_mem hj, mul_div_right_comm]
  rw [heq]
  refine ContDiff.sum fun i _ ↦ contDiff_const.sub ?_
  refine (ContDiff.sum fun j _ ↦ (contDiff_inner_line β v (z j)).exp.mul contDiff_const).div
    (contDiff_coxRiskSum_line t z β v i) fun s ↦ coxRiskSum_ne_zero t z (β + s • v) i

/-- The projected score $s \mapsto \langle U(\beta + s v), v \rangle$ is antitone on `ℝ`. -/
theorem antitone_inner_coxScore_line (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    Antitone (fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v) := by
  refine antitone_of_deriv_nonpos
    (fun s ↦ (hasDerivAt_inner_coxScore_line t δ z β v s).differentiableAt) fun s ↦ ?_
  rw [(hasDerivAt_inner_coxScore_line t δ z β v s).deriv]
  exact neg_nonpos.mpr (coxInfoQuadForm_nonneg t δ z (β + s • v) v)

/-- Concavity of the one-dimensional slice $s \mapsto \ell(\beta + s v)$ on `ℝ`. -/
theorem concaveOn_coxPartialLogLikelihood_line (t : ι → ℝ) (δ : ι → Bool) (z : ι → E)
    (β v : E) :
    ConcaveOn ℝ Set.univ (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v)) := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v)) :=
    fun s ↦ (hasDerivAt_coxPartialLogLikelihood_line t δ z β v s).differentiableAt
  have hderiv : deriv (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v)) =
      fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v :=
    funext fun s ↦ (hasDerivAt_coxPartialLogLikelihood_line t δ z β v s).deriv
  exact Antitone.concaveOn_univ_of_deriv hdiff (hderiv ▸ antitone_inner_coxScore_line t δ z β v)

/-- Global concavity of the Breslow--Cox partial log-likelihood $\ell$ on $E$. -/
theorem concaveOn_coxPartialLogLikelihood (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) :
    ConcaveOn ℝ Set.univ (coxPartialLogLikelihood t δ z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa [line_combo_eq x y hab] using
    (concaveOn_coxPartialLogLikelihood_line t δ z x (y - x)).2
      (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab

/-- Segment concavity inequality for `coxPartialLogLikelihood` on $\lambda \in [0, 1]$:
$(1 - \lambda)\ell(\beta_0) + \lambda \ell(\beta_1) \le
\ell((1 - \lambda)\beta_0 + \lambda \beta_1)$. -/
theorem coxPartialLogLikelihood_combo_ge (t : ι → ℝ) (δ : ι → Bool) (z : ι → E)
    (β₀ β₁ : E) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (1 - lam) * coxPartialLogLikelihood t δ z β₀ + lam * coxPartialLogLikelihood t δ z β₁ ≤
      coxPartialLogLikelihood t δ z ((1 - lam) • β₀ + lam • β₁) := by
  simpa [smul_eq_mul] using (concaveOn_coxPartialLogLikelihood t δ z).2
    (mem_univ β₀) (mem_univ β₁) (sub_nonneg.mpr hlam.2) hlam.1 (sub_add_cancel 1 lam)

/-- First-order gradient upper bound for the concave partial log-likelihood:
$\ell(\beta) \le \ell(\beta_0) + \langle U(\beta_0), \beta - \beta_0 \rangle$. -/
theorem coxPartialLogLikelihood_le_add_inner_coxScore (t : ι → ℝ) (δ : ι → Bool) (z : ι → E)
    (β₀ β : E) :
    coxPartialLogLikelihood t δ z β ≤
      coxPartialLogLikelihood t δ z β₀ + inner ℝ (coxScore t δ z β₀) (β - β₀) := by
  let v := β - β₀
  let ψ : ℝ → ℝ := fun s ↦ coxPartialLogLikelihood t δ z (β₀ + s • v)
  let ψ' : ℝ → ℝ := fun s ↦ inner ℝ (coxScore t δ z (β₀ + s • v)) v
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    (Differentiable.continuous fun s ↦
      (hasDerivAt_coxPartialLogLikelihood_line t δ z β₀ v s).differentiableAt).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hcont
    fun s _ ↦ hasDerivAt_coxPartialLogLikelihood_line t δ z β₀ v s
  have hanti : ψ' ξ ≤ ψ' 0 := antitone_inner_coxScore_line t δ z β₀ v hξ.1.le
  have hψ1 : ψ 1 = coxPartialLogLikelihood t δ z β := by simp [ψ, v]
  have hψ0 : ψ 0 = coxPartialLogLikelihood t δ z β₀ := by simp [ψ]
  have hψ'0 : ψ' 0 = inner ℝ (coxScore t δ z β₀) (β - β₀) := by simp [ψ', v]
  rw [sub_zero, div_one, hψ1, hψ0] at hslope
  rw [hslope, hψ'0] at hanti
  linarith

/-- Score-zero characterization of global maximizers: $U(\beta_0) = 0$ if and only if
$\ell(\beta) \le \ell(\beta_0)$ for every $\beta \in E$. -/
theorem coxScore_eq_zero_iff_forall_le (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β₀ : E) :
    coxScore t δ z β₀ = 0 ↔
      ∀ β : E, coxPartialLogLikelihood t δ z β ≤ coxPartialLogLikelihood t δ z β₀ := by
  refine ⟨fun hzero β ↦ ?_, fun hmax ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp ?_⟩
  · have hbound := coxPartialLogLikelihood_le_add_inner_coxScore t δ z β₀ β
    rwa [hzero, inner_zero_left, add_zero] at hbound
  · let u := coxScore t δ z β₀
    have hismax : IsMaxOn (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β₀ + s • u))
        Set.univ 0 := fun s _ ↦ by simpa using hmax (β₀ + s • u)
    exact (hismax.isLocalMax univ_mem).hasDerivAt_eq_zero
      (hasDerivAt_coxPartialLogLikelihood_line_zero t δ z β₀ u)

/-- Reformulation of `coxScore_eq_zero_iff_forall_le` in terms of `IsMaxOn` on `Set.univ`. -/
theorem coxScore_eq_zero_iff_isMaxOn (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β₀ : E) :
    coxScore t δ z β₀ = 0 ↔ IsMaxOn (coxPartialLogLikelihood t δ z) Set.univ β₀ := by
  rw [coxScore_eq_zero_iff_forall_le]
  exact ⟨fun h β _ ↦ h β, fun h β ↦ h (mem_univ β)⟩
end DirectionalDerivativesAndConcavity

/-! ### Risk-set difference spanning, strict concavity, and uniqueness -/

section RiskSetSpanningAndStrictConcavity
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Risk-set difference spanning condition on $(t, \delta, z)$: for every nonzero vector
$v \in E \setminus \{0\}$, there exist $i$ with $\delta_i = \mathrm{true}$ and $j \in R_i(t)$ such
that $\langle v, z_j - z_i \rangle \ne 0$. -/
def IsRiskSetSpanning (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) : Prop :=
  ∀ v : E, v ≠ 0 → ∃ i : ι, δ i = true ∧ ∃ j ∈ coxRiskSet t i, inner ℝ v (z j - z i) ≠ 0

/-- Definitional equality for `IsRiskSetSpanning`. -/
theorem isRiskSetSpanning_def (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) :
    IsRiskSetSpanning t δ z =
      (∀ v : E, v ≠ 0 → ∃ i : ι, δ i = true ∧ ∃ j ∈ coxRiskSet t i, inner ℝ v (z j - z i) ≠ 0) := by
  rfl

/-- Characterization of `IsRiskSetSpanning t δ z`. -/
@[simp, grind =]
theorem isRiskSetSpanning_iff {t : ι → ℝ} {δ : ι → Bool} {z : ι → E} :
    IsRiskSetSpanning t δ z ↔
      ∀ v : E, v ≠ 0 → ∃ i : ι, δ i = true ∧ ∃ j ∈ coxRiskSet t i, inner ℝ v (z j - z i) ≠ 0 :=
  Iff.rfl

/-- `IsRiskSetSpanning` is invariant under common covariate shifts $z_j \mapsto z_j + c$. -/
theorem isRiskSetSpanning_add_const (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (c : E) :
    IsRiskSetSpanning t δ (fun j ↦ z j + c) ↔ IsRiskSetSpanning t δ z := by
  simp only [isRiskSetSpanning_iff, add_sub_add_right_eq_sub]

/-- Parameter-independent kernel characterization of `coxInfoQuadForm`: $\mathcal{I}(\beta)[v] = 0$
if and only if $\langle v, z_j - z_i \rangle = 0$ for every uncensored $i$ and $j \in R_i(t)$. -/
theorem coxInfoQuadForm_eq_zero_iff (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    coxInfoQuadForm t δ z β v = 0 ↔
      ∀ i : ι, δ i = true → ∀ j ∈ coxRiskSet t i, inner ℝ v (z j - z i) = 0 := by
  rw [coxInfoQuadForm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sum_coxRiskWeight_inner_sub_sq_nonneg t z β v i]
  refine ⟨fun h i hi j hj ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi_mem : i ∈ Finset.univ.filter (fun k ↦ δ k = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (coxRiskWeight_nonneg t z β i k) (sq_nonneg _)).mp (h i hi_mem)
    have h_zero : ∀ k ∈ coxRiskSet t i, inner ℝ v (z k - coxRiskMean t z β i) = 0 := fun k hk ↦ by
      rcases mul_eq_zero.mp (hsum k hk) with hw | hsq
      · exact absurd hw (coxRiskWeight_pos_of_mem z β hk).ne'
      · exact sq_eq_zero_iff.mp hsq
    have hj0 := h_zero j hj
    have hi0 := h_zero i (mem_coxRiskSet_self t i)
    rw [inner_sub_right] at hj0 hi0 ⊢
    linarith
  · have hi' : δ i = true := (Finset.mem_filter.mp hi).2
    have hconst : ∀ k ∈ coxRiskSet t i, inner ℝ v (z k) = inner ℝ v (z i) := fun k hk ↦
      sub_eq_zero.mp (by rw [← inner_sub_right]; exact h i hi' k hk)
    have hmean : inner ℝ v (coxRiskMean t z β i) = inner ℝ v (z i) := by
      rw [inner_coxRiskMean_left]
      calc
        ∑ k ∈ coxRiskSet t i, coxRiskWeight t z β i k * inner ℝ v (z k)
            = ∑ k ∈ coxRiskSet t i, coxRiskWeight t z β i k * inner ℝ v (z i) :=
              Finset.sum_congr rfl fun k hk ↦ by rw [hconst k hk]
        _ = (∑ k ∈ coxRiskSet t i, coxRiskWeight t z β i k) * inner ℝ v (z i) :=
              (Finset.sum_mul _ _ _).symm
        _ = inner ℝ v (z i) := by rw [sum_coxRiskWeight_eq_one, one_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inner_sub_right, hmean, hconst j hj, sub_self, zero_pow two_ne_zero, mul_zero]

/-- Strict positivity characterization of $\mathcal{I}(\beta)[v]$ at a direction $v \in E$. -/
theorem coxInfoQuadForm_pos_iff (t : ι → ℝ) (δ : ι → Bool) (z : ι → E) (β v : E) :
    0 < coxInfoQuadForm t δ z β v ↔
      ∃ i : ι, δ i = true ∧ ∃ j ∈ coxRiskSet t i, inner ℝ v (z j - z i) ≠ 0 := by
  have hpos_iff : 0 < coxInfoQuadForm t δ z β v ↔ coxInfoQuadForm t δ z β v ≠ 0 :=
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (coxInfoQuadForm_nonneg t δ z β v) hne.symm⟩
  rw [hpos_iff, not_iff_comm, coxInfoQuadForm_eq_zero_iff]
  push Not; rfl

/-- Parameter-independent equivalence: at every $\beta \in E$, $\mathcal{I}(\beta)$ is positive
definite on $E \setminus \{0\}$ if and only if $(t, \delta, z)$ satisfies `IsRiskSetSpanning`. -/
theorem forall_coxInfoQuadForm_pos_iff_isRiskSetSpanning (t : ι → ℝ) (δ : ι → Bool) (z : ι → E)
    (β : E) :
    (∀ v : E, v ≠ 0 → 0 < coxInfoQuadForm t δ z β v) ↔ IsRiskSetSpanning t δ z := by
  rw [isRiskSetSpanning_iff]
  exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ coxInfoQuadForm_pos_iff t δ z β v

/-- Under `IsRiskSetSpanning`, $s \mapsto \langle U(\beta + s v), v \rangle$ is strictly antitone on
`ℝ` along every nonzero direction $v \ne 0$. -/
theorem strictAnti_inner_coxScore_line {t : ι → ℝ} {δ : ι → Bool} {z : ι → E}
    (hspan : IsRiskSetSpanning t δ z) (β : E) {v : E} (hv : v ≠ 0) :
    StrictAnti (fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v) := by
  refine strictAnti_of_deriv_neg fun s ↦ ?_
  rw [(hasDerivAt_inner_coxScore_line t δ z β v s).deriv]
  exact neg_neg_of_pos
    ((forall_coxInfoQuadForm_pos_iff_isRiskSetSpanning t δ z (β + s • v)).mpr hspan v hv)

/-- Strict concavity of every nonconstant slice $s \mapsto \ell(\beta + s v)$ ($v \ne 0$) under
`IsRiskSetSpanning`. -/
theorem strictConcaveOn_coxPartialLogLikelihood_line {t : ι → ℝ} {δ : ι → Bool} {z : ι → E}
    (hspan : IsRiskSetSpanning t δ z) (β : E) {v : E} (hv : v ≠ 0) :
    StrictConcaveOn ℝ Set.univ (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v)) := by
  have hcont : Continuous (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v)) :=
    Differentiable.continuous fun s ↦
      (hasDerivAt_coxPartialLogLikelihood_line t δ z β v s).differentiableAt
  have hderiv : deriv (fun s : ℝ ↦ coxPartialLogLikelihood t δ z (β + s • v)) =
      fun s : ℝ ↦ inner ℝ (coxScore t δ z (β + s • v)) v :=
    funext fun s ↦ (hasDerivAt_coxPartialLogLikelihood_line t δ z β v s).deriv
  exact StrictAnti.strictConcaveOn_univ_of_deriv hcont
    (hderiv ▸ strictAnti_inner_coxScore_line hspan β hv)

/-- Under `IsRiskSetSpanning`, `coxPartialLogLikelihood` is strictly concave on $E$. -/
theorem strictConcaveOn_coxPartialLogLikelihood {t : ι → ℝ} {δ : ι → Bool} {z : ι → E}
    (hspan : IsRiskSetSpanning t δ z) :
    StrictConcaveOn ℝ Set.univ (coxPartialLogLikelihood t δ z) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hv : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  simpa [line_combo_eq x y hab] using (strictConcaveOn_coxPartialLogLikelihood_line hspan x hv).2
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab

/-- Strict segment concavity inequality under `IsRiskSetSpanning` for $\beta_0 \ne \beta_1$ and
$\lambda \in (0, 1)$:
$(1 - \lambda)\ell(\beta_0) + \lambda \ell(\beta_1) <
\ell((1 - \lambda)\beta_0 + \lambda \beta_1)$. -/
theorem coxPartialLogLikelihood_combo_gt {t : ι → ℝ} {δ : ι → Bool} {z : ι → E}
    (hspan : IsRiskSetSpanning t δ z) {β₀ β₁ : E} (hne : β₀ ≠ β₁) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - lam) * coxPartialLogLikelihood t δ z β₀ + lam * coxPartialLogLikelihood t δ z β₁ <
      coxPartialLogLikelihood t δ z ((1 - lam) • β₀ + lam • β₁) := by
  simpa [smul_eq_mul] using (strictConcaveOn_coxPartialLogLikelihood hspan).2
    (mem_univ β₀) (mem_univ β₁) hne (sub_pos.mpr hlam.2) hlam.1 (sub_add_cancel 1 lam)

/-- Under `IsRiskSetSpanning`, any root $\beta_0$ of $U(\beta_0) = 0$ is the strict global
maximizer: $\ell(\beta) < \ell(\beta_0)$ for all $\beta \ne \beta_0$. -/
theorem coxPartialLogLikelihood_lt_of_coxScore_eq_zero {t : ι → ℝ} {δ : ι → Bool} {z : ι → E}
    (hspan : IsRiskSetSpanning t δ z) {β₀ β : E} (hscore : coxScore t δ z β₀ = 0)
    (hne : β ≠ β₀) :
    coxPartialLogLikelihood t δ z β < coxPartialLogLikelihood t δ z β₀ := by
  let v := β - β₀
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let ψ : ℝ → ℝ := fun s ↦ coxPartialLogLikelihood t δ z (β₀ + s • v)
  let ψ' : ℝ → ℝ := fun s ↦ inner ℝ (coxScore t δ z (β₀ + s • v)) v
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    (Differentiable.continuous fun s ↦
      (hasDerivAt_coxPartialLogLikelihood_line t δ z β₀ v s).differentiableAt).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hcont
    fun s _ ↦ hasDerivAt_coxPartialLogLikelihood_line t δ z β₀ v s
  have hstrict : ψ' ξ < ψ' 0 := strictAnti_inner_coxScore_line hspan β₀ hv hξ.1
  have hψ1 : ψ 1 = coxPartialLogLikelihood t δ z β := by simp [ψ, v]
  have hψ0 : ψ 0 = coxPartialLogLikelihood t δ z β₀ := by simp [ψ]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', hscore]
  rw [sub_zero, div_one, hψ1, hψ0] at hslope
  rw [hslope, hψ'0] at hstrict
  linarith

/-- Uniqueness of the maximum partial likelihood estimator under `IsRiskSetSpanning`: the score
equation $U(\beta) = 0$ admits at most one root in $E$. -/
theorem eq_of_coxScore_eq_zero {t : ι → ℝ} {δ : ι → Bool} {z : ι → E}
    (hspan : IsRiskSetSpanning t δ z) {β₁ β₂ : E}
    (h₁ : coxScore t δ z β₁ = 0) (h₂ : coxScore t δ z β₂ = 0) :
    β₁ = β₂ := by
  by_contra hne
  have hlt := coxPartialLogLikelihood_lt_of_coxScore_eq_zero hspan h₁ (Ne.symm hne)
  have hle := (coxScore_eq_zero_iff_forall_le t δ z β₂).mp h₂ β₁
  linarith

/-- Under `IsRiskSetSpanning`, `coxPartialLogLikelihood` admits at most one global maximizer on
$E$. -/
theorem eq_of_isMaxOn_coxPartialLogLikelihood {t : ι → ℝ} {δ : ι → Bool} {z : ι → E}
    (hspan : IsRiskSetSpanning t δ z) {β₁ β₂ : E}
    (h₁ : IsMaxOn (coxPartialLogLikelihood t δ z) Set.univ β₁)
    (h₂ : IsMaxOn (coxPartialLogLikelihood t δ z) Set.univ β₂) :
    β₁ = β₂ :=
  eq_of_coxScore_eq_zero hspan
    ((coxScore_eq_zero_iff_isMaxOn t δ z β₁).mpr h₁)
    ((coxScore_eq_zero_iff_isMaxOn t δ z β₂).mpr h₂)
end RiskSetSpanningAndStrictConcavity

/-! ### Explicit positive, negative, and monotone-separation witnesses -/

section EuclideanWitnesses
/-- Three-subject observed times $t = (1, 2, 3)$ on `Fin 3` for the Euclidean witnesses. -/
def coxWitnessTimes : Fin 3 → ℝ := ![1, 2, 3]

/-- Definitional expansion of `coxWitnessTimes`. -/
theorem coxWitnessTimes_def : coxWitnessTimes = ![1, 2, 3] := by rfl

/-- Uncensored indicator tuple $\delta^+ = (\mathrm{true}, \mathrm{true}, \mathrm{false})$. -/
def coxPosWitnessDelta : Fin 3 → Bool := ![true, true, false]

/-- Definitional expansion of `coxPosWitnessDelta`. -/
theorem coxPosWitnessDelta_def : coxPosWitnessDelta = ![true, true, false] := by rfl

/-- Covariate family $z^+ = ((0, 0), (1, 0), (0, 1))$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coxPosWitnessCovariates : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- Definitional expansion of `coxPosWitnessCovariates`. -/
theorem coxPosWitnessCovariates_def :
    coxPosWitnessCovariates = ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by rfl

/-- Positive Euclidean witness: $(t, \delta^+, z^+)$ satisfies `IsRiskSetSpanning` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isRiskSetSpanning_coxPosWitness :
    IsRiskSetSpanning coxWitnessTimes coxPosWitnessDelta coxPosWitnessCovariates := by
  rw [isRiskSetSpanning_iff]
  intro v hv
  by_cases hv0 : v.ofLp 0 ≠ 0
  · refine ⟨0, rfl, 1, ?_, ?_⟩
    · rw [mem_coxRiskSet_iff, coxWitnessTimes_def]; norm_num
    · rw [coxPosWitnessCovariates_def]
      simpa [EuclideanSpace.inner_single_right] using hv0
  · push Not at hv0
    have hv1 : v.ofLp 1 ≠ 0 := fun hv1 ↦ hv (by ext k; fin_cases k <;> assumption)
    refine ⟨0, rfl, 2, ?_, ?_⟩
    · rw [mem_coxRiskSet_iff, coxWitnessTimes_def]; norm_num
    · rw [coxPosWitnessCovariates_def]
      simpa [EuclideanSpace.inner_single_right] using hv1

/-- Positive Euclidean witness: $\mathcal{I}_{z^+}(\beta)[v] > 0$ for all $\beta$ and $v \ne 0$. -/
theorem coxInfoQuadForm_coxPosWitness_pos (β : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < coxInfoQuadForm coxWitnessTimes coxPosWitnessDelta coxPosWitnessCovariates β v :=
  (forall_coxInfoQuadForm_pos_iff_isRiskSetSpanning
    coxWitnessTimes coxPosWitnessDelta coxPosWitnessCovariates β).mpr
    isRiskSetSpanning_coxPosWitness v hv

/-- Positive Euclidean witness: `coxPartialLogLikelihood` for $(t, \delta^+, z^+)$ is strictly
concave on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strictConcaveOn_coxPartialLogLikelihood_coxPosWitness :
    StrictConcaveOn ℝ Set.univ
      (coxPartialLogLikelihood coxWitnessTimes coxPosWitnessDelta coxPosWitnessCovariates) :=
  strictConcaveOn_coxPartialLogLikelihood isRiskSetSpanning_coxPosWitness

/-- Event indicator tuple $\delta^- = (\mathrm{false}, \mathrm{true}, \mathrm{false})$ with early
censoring at $t_0 = 1$. -/
def coxNegWitnessDelta : Fin 3 → Bool := ![false, true, false]

/-- Definitional expansion of `coxNegWitnessDelta`. -/
theorem coxNegWitnessDelta_def : coxNegWitnessDelta = ![false, true, false] := by rfl

/-- Covariate family $z^- = ((0, 1), (0, 0), (1, 0))$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coxNegWitnessCovariates : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 1 1, 0, EuclideanSpace.single 0 1]

/-- Definitional expansion of `coxNegWitnessCovariates`. -/
theorem coxNegWitnessCovariates_def :
    coxNegWitnessCovariates = ![EuclideanSpace.single 1 1, 0, EuclideanSpace.single 0 1] := by rfl

/-- Full-sample covariate differences $\{z^-_0 - z^-_1, z^-_2 - z^-_1\}$ span
`EuclideanSpace ℝ (Fin 2)`. -/
theorem span_coxNegWitnessCovariates_eq_top :
    Submodule.span ℝ ({coxNegWitnessCovariates 0 - coxNegWitnessCovariates 1,
      coxNegWitnessCovariates 2 - coxNegWitnessCovariates 1} :
        Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hd0 : coxNegWitnessCovariates 0 - coxNegWitnessCovariates 1 =
      EuclideanSpace.single 1 (1 : ℝ) := by simp [coxNegWitnessCovariates_def]
  have hd2 : coxNegWitnessCovariates 2 - coxNegWitnessCovariates 1 =
      EuclideanSpace.single 0 (1 : ℝ) := by simp [coxNegWitnessCovariates_def]
  have hw : w = w.ofLp 1 • (coxNegWitnessCovariates 0 - coxNegWitnessCovariates 1) +
      w.ofLp 0 • (coxNegWitnessCovariates 2 - coxNegWitnessCovariates 1) := by
    rw [hd0, hd2]; ext k; fin_cases k <;> simp
  rw [hw]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Negative Euclidean witness: $\mathcal{I}_{z^-}(\beta)[(0, 1)] = 0$ for all $\beta \in
\mathbb{R}^2$. -/
theorem coxInfoQuadForm_coxNegWitness_single_one (β : EuclideanSpace ℝ (Fin 2)) :
    coxInfoQuadForm coxWitnessTimes coxNegWitnessDelta coxNegWitnessCovariates β
      (EuclideanSpace.single 1 1) = 0 := by
  rw [coxInfoQuadForm_eq_zero_iff]
  intro i hi j hj
  have hi_eq : i = 1 := by
    fin_cases i
    · simp [coxNegWitnessDelta_def] at hi
    · rfl
    · simp [coxNegWitnessDelta_def] at hi
  subst hi_eq
  rw [mem_coxRiskSet_iff] at hj
  fin_cases j
  · simp [coxWitnessTimes_def] at hj
  · simp
  · rw [coxNegWitnessCovariates_def]; simp [EuclideanSpace.inner_single_left]

/-- Negative Euclidean witness: despite full-sample differences spanning $\mathbb{R}^2$, early
censoring of subject `0` causes $(t, \delta^-, z^-)$ to fail `IsRiskSetSpanning`. -/
theorem not_isRiskSetSpanning_coxNegWitness :
    ¬ IsRiskSetSpanning coxWitnessTimes coxNegWitnessDelta coxNegWitnessCovariates := fun hspan ↦ by
  have hv : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h0
    simp at hcoord
  have hpos := (forall_coxInfoQuadForm_pos_iff_isRiskSetSpanning
    coxWitnessTimes coxNegWitnessDelta coxNegWitnessCovariates 0).mpr hspan _ hv
  rw [coxInfoQuadForm_coxNegWitness_single_one 0] at hpos
  exact lt_irrefl 0 hpos

/-- Monotone covariate separation witness on `ℝ` with `ι = Fin 2`, $t = (1, 2)$,
$\delta = (\mathrm{true}, \mathrm{false})$, and $z = (0, 1)$: `IsRiskSetSpanning` holds. -/
theorem isRiskSetSpanning_monotoneSeparation :
    IsRiskSetSpanning (![1, 2] : Fin 2 → ℝ) ![true, false] ![(0 : ℝ), 1] := by
  rw [isRiskSetSpanning_iff]
  refine fun v hv ↦ ⟨0, rfl, 1, ?_, by simpa using hv⟩
  rw [mem_coxRiskSet_iff]; norm_num

/-- Under monotone covariate separation ($t = (1, 2)$, $\delta = (\mathrm{true}, \mathrm{false})$,
$z = (0, 1)$ on `ℝ`), the Cox score $U(\beta) = -e^\beta / (1 + e^\beta)$ has no finite root in
`ℝ`. -/
theorem forall_coxScore_monotoneSeparation_ne_zero (β : ℝ) :
    coxScore (![1, 2] : Fin 2 → ℝ) ![true, false] ![(0 : ℝ), 1] β ≠ 0 := by
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![true, false] : Fin 2 → Bool) i = true) =
      {0} := by decide
  have hrisk : coxRiskSet (![1, 2] : Fin 2 → ℝ) 0 = Finset.univ := by
    ext j; fin_cases j <;> simp [mem_coxRiskSet_iff]
  rw [coxScore_def, hfilt, Finset.sum_singleton, coxRiskMean_def, hrisk, Fin.sum_univ_two]
  have hw1 : 0 < coxRiskWeight (![1, 2] : Fin 2 → ℝ) ![(0 : ℝ), 1] β 0 1 :=
    coxRiskWeight_pos_of_mem ![(0 : ℝ), 1] β (hrisk ▸ Finset.mem_univ 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
    mul_zero, mul_one, zero_add, zero_sub, neg_ne_zero]
  exact hw1.ne'
end EuclideanWitnesses
end ProbabilityTheory
