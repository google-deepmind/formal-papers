module

public import PaperLib.Probability.BranchingProcess.Semigroup

import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Galton–Watson Extinction Fixed Point, Criticality Dichotomy, and Skeletal Decomposition

This module formalizes the extinction fixed-point, criticality dichotomy, skeletal
generating-function, and binary Riccati semigroup theory
 of the reusable
`PaperLib.Probability.BranchingProcess` development directly on canonical probability measures
`MeasureTheory.Measure ℕ` and generating functions `TauCeti.Probability.pgf`:

1. **Discrete branching mechanism, extinction/survival probabilities, and Kleene fixed point**:
   `ProbabilityTheory.gwBranchingMechanism`, `ProbabilityTheory.gwExtinctionProb`, and
   `ProbabilityTheory.gwSurvivalProb`, identifying
   $G_\mu^{\circ n}(0) = \nu_n(\mu)_{\mathbb{R}}(\{0\})$ and
   $1 - G_\mu^{\circ n}(0) = \nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1})$, monotone convergence
   $G_\mu^{\circ n}(0) \uparrow q_{\mathrm{ext}}(\mu) \in [0, 1]$, `IsLeast` on $[0, 1]$,
   pre-fixed point domination, and `IsGreatest` of $p_{\mathrm{surv}}(\mu)$ for $\Psi_\mu$.
2. **Criticality phase dichotomy**:
   under `ProbabilityTheory.HasFiniteOffspringMean`: subcritical ($m(\mu) < 1$) and critical
   ($m(\mu) = 1$, $\mu_{\mathbb{R}}(\{1\}) < 1$) laws satisfy $q_{\mathrm{ext}}(\mu) = 1$ and
   $p_{\mathrm{surv}}(\mu) = 0$ (whereas $q_{\mathrm{ext}}(\delta_1) = 0$), while supercritical laws
   ($m(\mu) > 1$) satisfy $q_{\mathrm{ext}}(\mu) < 1$ and $p_{\mathrm{surv}}(\mu) > 0$.
3. **At-most-binary closed forms and Harris–Sevastyanov skeletal generating function**:
   exact formulas $q_{\mathrm{ext}}(\pi_{p_0, p_1, p_2}) = \min(1, p_0 / p_2)$ and
   $p_{\mathrm{surv}}(\pi_{p_0, p_1, p_2}) = \max(0, 1 - p_0 / p_2)$ for $p_2 > 0$, together with
   `ProbabilityTheory.skeletalPGF` ($f_{\mathrm{skel}, \mu}(0) = 0$, self-mapping and monotonicity
   on $[0, 1]$, $f_{\mathrm{skel}, \mu}(1) = 1$ when $p_{\mathrm{surv}}(\mu) > 0$, and the skeletal
   mechanism scaling identity).
4. **Continuous-time binary Riccati semigroup and embedded jump-chain bridge**:
   integrated drift factor `ProbabilityTheory.binaryGWDriftFactor`, closed-form single-ancestor
   generating function `ProbabilityTheory.binaryGWRiccatiPGF`, extinction probability
   `ProbabilityTheory.binaryGWExtinctionProb`, backward Riccati ODE derivative `HasDerivAt`,
   analytical branching semigroup composition $U_{\lambda, \beta}(t + h, s) =
   U_{\lambda, \beta}(t, U_{\lambda, \beta}(h, s))$, and asymptotic limit $\lim_{t \to \infty}
   q_{\lambda, \beta}(t) = \min(1, \lambda / \beta) =
   q_{\mathrm{ext}}(\pi_{\lambda/(\lambda+\beta), 0, \beta/(\lambda+\beta)})$.

## Main declarations

- `ProbabilityTheory.gwBranchingMechanism`, `ProbabilityTheory.gwExtinctionProb`,
  `ProbabilityTheory.gwSurvivalProb`, `ProbabilityTheory.skeletalPGF`: discrete branching mechanism,
  extinction/survival probabilities, and Harris–Sevastyanov skeletal generating function.
- `ProbabilityTheory.binaryGWDriftFactor`, `ProbabilityTheory.binaryGWRiccatiPGF`,
  `ProbabilityTheory.binaryGWExtinctionProb`: continuous-time binary linear birth-death integrated
  drift factor, Riccati generating function, and extinction probability.
- `ProbabilityTheory.isLeast_gwExtinctionProb`, `ProbabilityTheory.isGreatest_gwSurvivalProb`:
  extremal fixed-point and root characterizations on $[0, 1]$.
- `ProbabilityTheory.gwExtinctionProb_eq_one_of_isSubcriticalOffspring`,
  `ProbabilityTheory.gwExtinctionProb_eq_one_of_isCriticalOffspring`,
  `ProbabilityTheory.gwExtinctionProb_dirac_one`,
  `ProbabilityTheory.gwExtinctionProb_lt_one_of_isSupercriticalOffspring`: criticality phase
  dichotomy.
- `ProbabilityTheory.gwExtinctionProb_binaryOffspringMeasure`,
  `ProbabilityTheory.gwSurvivalProb_binaryOffspringMeasure`,
  `ProbabilityTheory.skeletalPGF_zero`, `ProbabilityTheory.mapsTo_skeletalPGF_Icc`,
  `ProbabilityTheory.monotoneOn_skeletalPGF_Icc`, `ProbabilityTheory.skeletalPGF_one`,
  `ProbabilityTheory.one_sub_skeletalPGF_one_sub`: binary closed forms and skeletal identities.
- `ProbabilityTheory.hasDerivAt_binaryGWRiccatiPGF`, `ProbabilityTheory.binaryGWRiccatiPGF_add`,
  `ProbabilityTheory.tendsto_binaryGWExtinctionProb_atTop`,
  `ProbabilityTheory.min_one_div_eq_gwExtinctionProb_embedded`: Riccati ODE, semigroup composition,
  and embedded jump-chain extinction limit.

## References

* Ivan Kryven, Rik Versendaal, *Giant component in the configuration model under geometric
  constraints*, arXiv:2108.04112 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Definitions: branching mechanism, extinction/survival, skeletal PGF, and Riccati flow -/

section Definitions

/-- The discrete-time Galton–Watson branching mechanism $\Psi_\mu(u) = 1 - u - G_\mu(1 - u)$
associated with a measure $\mu$ on $\mathbb{N}$. -/
def gwBranchingMechanism (μ : Measure ℕ) (u : ℝ) : ℝ :=
  1 - u - TauCeti.Probability.pgf id μ (1 - u)

/-- Definitional unfolding of `ProbabilityTheory.gwBranchingMechanism`. -/
theorem gwBranchingMechanism_def (μ : Measure ℕ) :
    gwBranchingMechanism μ = fun u ↦ 1 - u - TauCeti.Probability.pgf id μ (1 - u) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gwBranchingMechanism`. -/
@[grind =]
theorem gwBranchingMechanism_apply (μ : Measure ℕ) (u : ℝ) :
    gwBranchingMechanism μ u = 1 - u - TauCeti.Probability.pgf id μ (1 - u) := rfl

/-- Evaluation of `ProbabilityTheory.gwBranchingMechanism` at $u = 0$ for a probability measure
$\mu$ on $\mathbb{N}$. -/
@[simp, grind =]
theorem gwBranchingMechanism_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    gwBranchingMechanism μ 0 = 0 := by
  simp [gwBranchingMechanism_apply]

/-- The asymptotic extinction probability $q_{\mathrm{ext}}(\mu) = \sup_{n \in \mathbb{N}}
G_\mu^{\circ n}(0)$ of a Galton–Watson branching process with offspring measure $\mu$. -/
def gwExtinctionProb (μ : Measure ℕ) : ℝ :=
  ⨆ n : ℕ, (TauCeti.Probability.pgf id μ)^[n] 0

/-- Definitional unfolding of `ProbabilityTheory.gwExtinctionProb`. -/
theorem gwExtinctionProb_def (μ : Measure ℕ) :
    gwExtinctionProb μ = ⨆ n : ℕ, (TauCeti.Probability.pgf id μ)^[n] 0 := rfl

/-- The asymptotic survival probability $p_{\mathrm{surv}}(\mu) = 1 - q_{\mathrm{ext}}(\mu)$ of a
Galton–Watson branching process with offspring measure $\mu$. -/
def gwSurvivalProb (μ : Measure ℕ) : ℝ :=
  1 - gwExtinctionProb μ

/-- Definitional unfolding of `ProbabilityTheory.gwSurvivalProb`. -/
theorem gwSurvivalProb_def (μ : Measure ℕ) :
    gwSurvivalProb μ = 1 - gwExtinctionProb μ := rfl

/-- The Harris–Sevastyanov skeletal probability generating function
$f_{\mathrm{skel}, \mu}(s) = p_{\mathrm{surv}}(\mu)^{-1}(G_\mu(1 - p_{\mathrm{surv}}(\mu)(1 - s)) -
q_{\mathrm{ext}}(\mu))$ of surviving lines of descent. -/
def skeletalPGF (μ : Measure ℕ) (s : ℝ) : ℝ :=
  (gwSurvivalProb μ)⁻¹ *
    (TauCeti.Probability.pgf id μ (1 - gwSurvivalProb μ * (1 - s)) - gwExtinctionProb μ)

/-- Definitional unfolding of `ProbabilityTheory.skeletalPGF`. -/
theorem skeletalPGF_def (μ : Measure ℕ) :
    skeletalPGF μ = fun s ↦
      (gwSurvivalProb μ)⁻¹ *
        (TauCeti.Probability.pgf id μ (1 - gwSurvivalProb μ * (1 - s)) - gwExtinctionProb μ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.skeletalPGF`. -/
@[grind =]
theorem skeletalPGF_apply (μ : Measure ℕ) (s : ℝ) :
    skeletalPGF μ s =
      (gwSurvivalProb μ)⁻¹ *
        (TauCeti.Probability.pgf id μ (1 - gwSurvivalProb μ * (1 - s)) - gwExtinctionProb μ) := rfl

/-- Integrated drift factor $\Phi_{\lambda, \beta}(t)$ for a continuous-time binary Galton–Watson
process with death rate $\lambda \in \mathbb{R}$ and binary fission rate $\beta \in \mathbb{R}$,
equal to $t$ when $\beta = \lambda$ and $(e^{(\beta - \lambda) t} - 1)/(\beta - \lambda)$ when
$\beta \ne \lambda$. -/
def binaryGWDriftFactor (lam beta t : ℝ) : ℝ :=
  if beta = lam then t else (Real.exp ((beta - lam) * t) - 1) / (beta - lam)

/-- Definitional unfolding of `ProbabilityTheory.binaryGWDriftFactor`. -/
theorem binaryGWDriftFactor_def (lam beta t : ℝ) :
    binaryGWDriftFactor lam beta t =
      if beta = lam then t else (Real.exp ((beta - lam) * t) - 1) / (beta - lam) := rfl

/-- At time $t = 0$, `ProbabilityTheory.binaryGWDriftFactor` vanishes. -/
@[simp, grind =]
theorem binaryGWDriftFactor_zero (lam beta : ℝ) :
    binaryGWDriftFactor lam beta 0 = 0 := by
  simp [binaryGWDriftFactor_def]

/-- Closed-form single-ancestor Riccati generating function
$U_{\lambda, \beta}(t, s) = 1 - \frac{e^{(\beta - \lambda) t}(1 - s)}{1 + \beta\,\Phi_{\lambda,
\beta}(t)(1 - s)}$ for a continuous-time binary Galton–Watson process. -/
def binaryGWRiccatiPGF (lam beta t s : ℝ) : ℝ :=
  1 - Real.exp ((beta - lam) * t) * (1 - s) / (1 + beta * binaryGWDriftFactor lam beta t * (1 - s))

/-- Definitional unfolding of `ProbabilityTheory.binaryGWRiccatiPGF`. -/
theorem binaryGWRiccatiPGF_def (lam beta t s : ℝ) :
    binaryGWRiccatiPGF lam beta t s =
      1 - Real.exp ((beta - lam) * t) * (1 - s) /
        (1 + beta * binaryGWDriftFactor lam beta t * (1 - s)) := rfl

/-- At time $t = 0$, `ProbabilityTheory.binaryGWRiccatiPGF` evaluates to $s$. -/
@[simp, grind =]
theorem binaryGWRiccatiPGF_zero (lam beta s : ℝ) :
    binaryGWRiccatiPGF lam beta 0 s = s := by
  simp [binaryGWRiccatiPGF_def]

/-- At $s = 1$, `ProbabilityTheory.binaryGWRiccatiPGF` evaluates to $1$. -/
@[simp, grind =]
theorem binaryGWRiccatiPGF_one (lam beta t : ℝ) :
    binaryGWRiccatiPGF lam beta t 1 = 1 := by
  simp [binaryGWRiccatiPGF_def]

/-- Continuous-time single-ancestor extinction probability
$q_{\lambda, \beta}(t) = \frac{\lambda\,\Phi_{\lambda, \beta}(t)}{1 + \beta\,\Phi_{\lambda,
\beta}(t)}$ at time $t \in \mathbb{R}$. -/
def binaryGWExtinctionProb (lam beta t : ℝ) : ℝ :=
  lam * binaryGWDriftFactor lam beta t / (1 + beta * binaryGWDriftFactor lam beta t)

/-- Definitional unfolding of `ProbabilityTheory.binaryGWExtinctionProb`. -/
theorem binaryGWExtinctionProb_def (lam beta t : ℝ) :
    binaryGWExtinctionProb lam beta t =
      lam * binaryGWDriftFactor lam beta t / (1 + beta * binaryGWDriftFactor lam beta t) := rfl

/-- At time $t = 0$, `ProbabilityTheory.binaryGWExtinctionProb` vanishes. -/
@[simp, grind =]
theorem binaryGWExtinctionProb_zero (lam beta : ℝ) :
    binaryGWExtinctionProb lam beta 0 = 0 := by
  simp [binaryGWExtinctionProb_def]

end Definitions

/-! ### 2. Monotone convergence and extremal fixed-point characterization -/

section MonotoneFixedPoint

private lemma monotoneOn_pgf_Icc (μ : Measure ℕ) [IsFiniteMeasure μ] :
    MonotoneOn (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have habs₁ : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
  have habs₂ : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs₁)
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs₂)
    fun k ↦ pow_le_pow_left₀ hs₁.1 hle k

private lemma continuousOn_pgf_Icc (μ : Measure ℕ) [IsFiniteMeasure μ] :
    ContinuousOn (TauCeti.Probability.pgf id μ) (Icc (-1 : ℝ) 1) := by
  have hsum : Summable (fun k : ℕ ↦ μ.real {k}) := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := μ) (1 : ℝ))
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (t : ℝ) ↦ ∑ k ∈ s, μ.real {k} * t ^ k)
      (fun t : ℝ ↦ ∑' k : ℕ, μ.real {k} * t ^ k) atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum hsum fun k t ht ↦ by
      have htabs : |t| ≤ 1 := abs_le.mpr ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg t) htabs)
  have hcont : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, μ.real {k} * t ^ k) (Icc (-1 : ℝ) 1) :=
    hunif.continuousOn ((Eventually.of_forall fun s : Finset ℕ ↦
      continuousOn_finsetSum s fun k _ ↦ continuousOn_const.mul (continuousOn_pow k)).frequently)
  exact hcont.congr fun t ht ↦ TauCeti.Probability.pgf_eq_tsum μ (abs_le.mpr ht)

/-- For every generation $n \in \mathbb{N}$, the $n$-fold iterate $G_\mu^{\circ n}(0)$ equals the
real singleton mass $\nu_n(\mu)_{\mathbb{R}}(\{0\})$ of the single-ancestor descendant law. -/
theorem iterate_pgf_zero_eq_gwDescendantMeasure_real_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) :
    (TauCeti.Probability.pgf id μ)^[n] 0 = (gwDescendantMeasure μ n).real {0} := by
  rw [← pgf_gwDescendantMeasure μ n ⟨by norm_num, by norm_num⟩, TauCeti.Probability.pgf_zero]

/-- For every generation $n \in \mathbb{N}$, the iterate $G_\mu^{\circ n}(0)$ lies in $[0, 1]$. -/
theorem iterate_pgf_zero_mem_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (TauCeti.Probability.pgf id μ)^[n] 0 ∈ Icc (0 : ℝ) 1 := by
  rw [iterate_pgf_zero_eq_gwDescendantMeasure_real_zero]
  exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

/-- For every generation $n \in \mathbb{N}$, the survival iterate $1 - G_\mu^{\circ n}(0)$ equals
the positive-population mass $\nu_n(\mu)_{\mathbb{R}}(\mathbb{N}_{\ge 1})$. -/
theorem one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (n : ℕ) :
    1 - (TauCeti.Probability.pgf id μ)^[n] 0 = (gwDescendantMeasure μ n).real (Ici 1) := by
  have hcompl : ({0} : Set ℕ)ᶜ = Ici 1 := by
    ext k; simp only [mem_compl_iff, mem_singleton_iff, mem_Ici]; omega
  rw [iterate_pgf_zero_eq_gwDescendantMeasure_real_zero, ← hcompl,
    probReal_compl_eq_one_sub (measurableSet_singleton 0)]

/-- The finite-horizon extinction sequence $n \mapsto G_\mu^{\circ n}(0)$ is monotone
nondecreasing. -/
theorem monotone_iterate_pgf_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Monotone (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] 0) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem₁ : (TauCeti.Probability.pgf id μ)^[n] 0 ∈ Icc (0 : ℝ) 1 :=
      iterate_pgf_zero_mem_Icc μ n
    have hmem₂ : (TauCeti.Probability.pgf id μ)^[n + 1] 0 ∈ Icc (0 : ℝ) 1 :=
      iterate_pgf_zero_mem_Icc μ (n + 1)
    rw [Function.iterate_succ_apply' (n := n + 1)]
    rw [Function.iterate_succ_apply' (n := n)] at hmem₂ ih ⊢
    exact monotoneOn_pgf_Icc μ hmem₁ hmem₂ ih

private lemma bddAbove_range_iterate_pgf_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    BddAbove (range fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] 0) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (iterate_pgf_zero_mem_Icc μ n).2⟩

/-- The finite-horizon extinction probabilities $G_\mu^{\circ n}(0)$ converge as $n \to \infty$ to
`ProbabilityTheory.gwExtinctionProb`. -/
theorem tendsto_iterate_pgf_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] 0) atTop (𝓝 (gwExtinctionProb μ)) := by
  rw [gwExtinctionProb_def]
  exact tendsto_atTop_ciSup (monotone_iterate_pgf_zero μ) (bddAbove_range_iterate_pgf_zero μ)

/-- For any probability measure $\mu$ on $\mathbb{N}$, `ProbabilityTheory.gwExtinctionProb` lies in
$[0, 1]$. -/
theorem gwExtinctionProb_mem_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    gwExtinctionProb μ ∈ Icc (0 : ℝ) 1 := by
  rw [gwExtinctionProb_def]
  refine ⟨?_, ciSup_le fun n ↦ (iterate_pgf_zero_mem_Icc μ n).2⟩
  simpa using le_ciSup (bddAbove_range_iterate_pgf_zero μ) 0

/-- For any probability measure $\mu$ on $\mathbb{N}$, `ProbabilityTheory.gwSurvivalProb` lies in
$[0, 1]$. -/
theorem gwSurvivalProb_mem_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    gwSurvivalProb μ ∈ Icc (0 : ℝ) 1 := by
  have hq := gwExtinctionProb_mem_Icc μ
  rw [gwSurvivalProb_def]
  exact ⟨sub_nonneg.mpr hq.2, sub_le_self 1 hq.1⟩

/-- The extinction probability $q_{\mathrm{ext}}(\mu)$ is a fixed point of $G_\mu$:
$G_\mu(q_{\mathrm{ext}}(\mu)) = q_{\mathrm{ext}}(\mu)$. -/
@[simp, grind =]
theorem pgf_gwExtinctionProb (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    TauCeti.Probability.pgf id μ (gwExtinctionProb μ) = gwExtinctionProb μ := by
  have hmem : gwExtinctionProb μ ∈ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) le_rfl (gwExtinctionProb_mem_Icc μ)
  have hcont : Tendsto
      (fun n : ℕ ↦ TauCeti.Probability.pgf id μ ((TauCeti.Probability.pgf id μ)^[n] 0)) atTop
      (𝓝 (TauCeti.Probability.pgf id μ (gwExtinctionProb μ))) :=
    ((continuousOn_pgf_Icc μ) (gwExtinctionProb μ) hmem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_iterate_pgf_zero μ)
        (Eventually.of_forall fun n ↦
          Icc_subset_Icc (by norm_num) le_rfl (iterate_pgf_zero_mem_Icc μ n)))
  have hshift : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n + 1] 0) atTop
      (𝓝 (gwExtinctionProb μ)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_iterate_pgf_zero μ)
  simp only [Function.iterate_succ_apply'] at hshift
  exact tendsto_nhds_unique hcont hshift

/-- The survival probability $p_{\mathrm{surv}}(\mu)$ is a root of the discrete branching mechanism
$\Psi_\mu$. -/
@[simp, grind =]
theorem gwBranchingMechanism_gwSurvivalProb (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    gwBranchingMechanism μ (gwSurvivalProb μ) = 0 := by
  rw [gwBranchingMechanism_apply, gwSurvivalProb_def, sub_sub_cancel, pgf_gwExtinctionProb,
    sub_self]

/-- Pre-fixed point domination: whenever $q \in [0, 1]$ satisfies $G_\mu(q) \le q$, one has
$q_{\mathrm{ext}}(\mu) \le q$. -/
theorem gwExtinctionProb_le_of_pgf_le (μ : Measure ℕ) [IsProbabilityMeasure μ] {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hsub : TauCeti.Probability.pgf id μ q ≤ q) :
    gwExtinctionProb μ ≤ q := by
  rw [gwExtinctionProb_def]
  refine ciSup_le fun n ↦ ?_
  induction n with
  | zero => exact hq.1
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (monotoneOn_pgf_Icc μ (iterate_pgf_zero_mem_Icc μ n) hq ih).trans hsub

/-- Least fixed-point characterization: $q_{\mathrm{ext}}(\mu)$ is the least element of
$\{q \in [0, 1] \mid G_\mu(q) = q\}$. -/
theorem isLeast_gwExtinctionProb (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsLeast {q ∈ Icc (0 : ℝ) 1 | TauCeti.Probability.pgf id μ q = q} (gwExtinctionProb μ) :=
  ⟨⟨gwExtinctionProb_mem_Icc μ, pgf_gwExtinctionProb μ⟩,
    fun _ hq ↦ gwExtinctionProb_le_of_pgf_le μ hq.1 hq.2.le⟩

/-- Greatest root characterization: $p_{\mathrm{surv}}(\mu)$ is the greatest element of
$\{u \in [0, 1] \mid \Psi_\mu(u) = 0\}$. -/
theorem isGreatest_gwSurvivalProb (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsGreatest {u ∈ Icc (0 : ℝ) 1 | gwBranchingMechanism μ u = 0} (gwSurvivalProb μ) :=
  ⟨⟨gwSurvivalProb_mem_Icc μ, gwBranchingMechanism_gwSurvivalProb μ⟩, fun u hu ↦ by
    have hle := gwExtinctionProb_le_of_pgf_le μ
      ⟨sub_nonneg.mpr hu.1.2, sub_le_self 1 hu.1.1⟩
      (by have h := hu.2; rw [gwBranchingMechanism_apply] at h; linarith)
    rw [gwSurvivalProb_def]
    linarith⟩

end MonotoneFixedPoint

/-! ### 3. Criticality phase dichotomy -/

section CriticalityDichotomy

private lemma one_le_offspringMean_of_pgf_eq_self (μ : Measure ℕ) [hμ : HasFiniteOffspringMean μ]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hfix : TauCeti.Probability.pgf id μ q = q) :
    1 ≤ offspringMean μ ∧ (offspringMean μ = 1 → μ.real {1} = 1) := by
  have hint := hμ.integrable_natCast
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1.le⟩
  have hp1 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μ := integrable_const 1
  have hpq : Integrable (fun k : ℕ ↦ q ^ (id k)) μ :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hq_abs
  have hdiff : ∫ k : ℕ, (1 - q ^ (id k)) ∂μ = 1 - q := by
    rw [integral_sub hp1 hpq, integral_const, probReal_univ, one_smul,
      ← TauCeti.Probability.pgf_def id μ q, hfix]
  let g : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, q ^ j
  have hg_le : ∀ k : ℕ, g k ≤ (k : ℝ) := fun k ↦ by
    simpa using Finset.sum_le_sum (s := Finset.range k) fun j _ ↦ pow_le_one₀ hq0 hq1.le
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg hq0 j
  have hg_int : Integrable g μ := hint.mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (hg_nn k)]; exact hg_le k)
  have hmul : ∫ k : ℕ, g k ∂μ = 1 := by
    have hcongr : (fun k : ℕ ↦ 1 - q ^ (id k)) = fun k ↦ (1 - q) * g k :=
      funext fun k ↦ (mul_neg_geom_sum q k).symm
    rw [hcongr, integral_const_mul] at hdiff
    exact mul_left_cancel₀ (sub_ne_zero.mpr hq1.ne') (hdiff.trans (mul_one (1 - q)).symm)
  have hle : 1 ≤ offspringMean μ := by
    rw [offspringMean_def, ← hmul]
    exact integral_mono hg_int hint hg_le
  refine ⟨hle, fun hm1 ↦ ?_⟩
  have hsub_zero : ∫ k : ℕ, ((k : ℝ) - g k) ∂μ = 0 := by
    rw [integral_sub hint hg_int, ← offspringMean_def, hm1, hmul, sub_self]
  have hae : ∀ᵐ k : ℕ ∂μ, (k : ℝ) - g k = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hg_le k))
      (hint.sub hg_int)).mp hsub_zero
  have hge2 : ∀ k : ℕ, 2 ≤ k → μ {k} = 0 := fun k hk ↦ by
    by_contra hne
    have hmem : (k : ℝ) - g k = 0 := MeasureTheory.ae_iff_of_countable.mp hae k hne
    have hlt : g k < (k : ℝ) := by
      simpa using Finset.sum_lt_sum (s := Finset.range k) (f := fun j ↦ q ^ j)
        (g := fun _ ↦ (1 : ℝ)) (fun j _ ↦ pow_le_one₀ hq0 hq1.le)
        ⟨1, Finset.mem_range.mpr (by omega), by simpa⟩
    linarith
  have hmean_eq : offspringMean μ = μ.real {1} := by
    rw [offspringMean_def, integral_countable hint, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [Measure.real, hge2 k hk]
  linarith

/-- Subcritical extinction certainty: if $\mu$ is a subcritical finite-mean offspring law
($m(\mu) < 1$), then $q_{\mathrm{ext}}(\mu) = 1$. -/
theorem gwExtinctionProb_eq_one_of_isSubcriticalOffspring (μ : Measure ℕ)
    [hμ : IsSubcriticalOffspring μ] :
    gwExtinctionProb μ = 1 := by
  rcases eq_or_lt_of_le (gwExtinctionProb_mem_Icc μ).2 with heq | hlt
  · exact heq
  · have h1 := (one_le_offspringMean_of_pgf_eq_self μ (gwExtinctionProb_mem_Icc μ).1 hlt
      (pgf_gwExtinctionProb μ)).1
    linarith [hμ.offspringMean_lt_one]

/-- Subcritical zero survival probability: if $\mu$ is a subcritical finite-mean offspring law,
then $p_{\mathrm{surv}}(\mu) = 0$. -/
theorem gwSurvivalProb_eq_zero_of_isSubcriticalOffspring (μ : Measure ℕ)
    [IsSubcriticalOffspring μ] :
    gwSurvivalProb μ = 0 := by
  rw [gwSurvivalProb_def, gwExtinctionProb_eq_one_of_isSubcriticalOffspring, sub_self]

/-- Non-unit critical extinction certainty: if $\mu$ is a critical finite-mean offspring law
($m(\mu) = 1$) with $\mu_{\mathbb{R}}(\{1\}) < 1$, then $q_{\mathrm{ext}}(\mu) = 1$. -/
theorem gwExtinctionProb_eq_one_of_isCriticalOffspring (μ : Measure ℕ) [hμ : IsCriticalOffspring μ]
    (h1 : μ.real {1} < 1) :
    gwExtinctionProb μ = 1 := by
  rcases eq_or_lt_of_le (gwExtinctionProb_mem_Icc μ).2 with heq | hlt
  · exact heq
  · have hunit := (one_le_offspringMean_of_pgf_eq_self μ (gwExtinctionProb_mem_Icc μ).1 hlt
      (pgf_gwExtinctionProb μ)).2 hμ.offspringMean_eq_one
    linarith

/-- Non-unit critical zero survival probability: if $\mu$ is a critical finite-mean offspring law
with $\mu_{\mathbb{R}}(\{1\}) < 1$, then $p_{\mathrm{surv}}(\mu) = 0$. -/
theorem gwSurvivalProb_eq_zero_of_isCriticalOffspring (μ : Measure ℕ) [IsCriticalOffspring μ]
    (h1 : μ.real {1} < 1) :
    gwSurvivalProb μ = 0 := by
  rw [gwSurvivalProb_def, gwExtinctionProb_eq_one_of_isCriticalOffspring μ h1, sub_self]

/-- Deterministic persistence benchmark: for the unit Dirac mass $\delta_1$,
$q_{\mathrm{ext}}(\delta_1) = 0$. -/
@[simp, grind =]
theorem gwExtinctionProb_dirac_one : gwExtinctionProb (Measure.dirac 1) = 0 := by
  have hpgf : TauCeti.Probability.pgf id (Measure.dirac 1) = id := by
    funext s; simp [TauCeti.Probability.pgf_def]
  rw [gwExtinctionProb_def, hpgf]
  simp

/-- Deterministic survival benchmark: for the unit Dirac mass $\delta_1$,
$p_{\mathrm{surv}}(\delta_1) = 1$. -/
@[simp, grind =]
theorem gwSurvivalProb_dirac_one : gwSurvivalProb (Measure.dirac 1) = 1 := by
  rw [gwSurvivalProb_def, gwExtinctionProb_dirac_one, sub_zero]

/-- Supercritical strict sub-unity of extinction probability: if $\mu$ is a supercritical
finite-mean offspring law ($1 < m(\mu)$), then $q_{\mathrm{ext}}(\mu) < 1$. -/
theorem gwExtinctionProb_lt_one_of_isSupercriticalOffspring (μ : Measure ℕ)
    [hμ : IsSupercriticalOffspring μ] :
    gwExtinctionProb μ < 1 := by
  have hdesc : Integrable (fun k : ℕ ↦ (k.descFactorial 1 : ℝ)) μ := by
    simpa [Nat.descFactorial_one] using hμ.toHasFiniteOffspringMean.integrable_natCast
  have hlim : Tendsto (fun z ↦ deriv (TauCeti.Probability.pgf id μ) z) (𝓝[<] 1)
      (𝓝 (offspringMean μ)) := by
    simpa [iteratedDeriv_one, Nat.descFactorial_one, offspringMean_def] using
      TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one hdesc
  have hev : ∀ᶠ z in 𝓝[<] 1, 1 < deriv (TauCeti.Probability.pgf id μ) z :=
    hlim.eventually (lt_mem_nhds hμ.one_lt_offspringMean)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let s : ℝ := max (1 / 2) (1 - ε / 2)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
  have hcont : ContinuousOn (TauCeti.Probability.pgf id μ) (Icc s 1) :=
    (continuousOn_pgf_Icc μ).mono (Icc_subset_Icc (by linarith) le_rfl)
  have hdiff : DifferentiableOn ℝ (TauCeti.Probability.pgf id μ) (Ioo s 1) :=
    ((TauCeti.Probability.analyticOnNhd_pgf μ).differentiableOn).mono
      (Ioo_subset_Ioo (by linarith) le_rfl)
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (TauCeti.Probability.pgf id μ) hs1 hcont hdiff
  have hc_dist : dist c 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hc.2])]
    have hs_ge : 1 - ε / 2 ≤ s := le_max_right _ _
    linarith [hc.1]
  have hc_gt : 1 < deriv (TauCeti.Probability.pgf id μ) c := hball hc_dist hc.2
  rw [hderiv, TauCeti.Probability.pgf_one, probReal_univ, lt_div_iff₀ (sub_pos.mpr hs1),
    one_mul] at hc_gt
  have hpgf_lt : TauCeti.Probability.pgf id μ s < s := by linarith
  exact (gwExtinctionProb_le_of_pgf_le μ ⟨hs0.le, hs1.le⟩ hpgf_lt.le).trans_lt hs1

/-- Supercritical positive survival probability: if $\mu$ is a supercritical finite-mean offspring
law, then $0 < p_{\mathrm{surv}}(\mu)$. -/
theorem gwSurvivalProb_pos_of_isSupercriticalOffspring (μ : Measure ℕ)
    [IsSupercriticalOffspring μ] :
    0 < gwSurvivalProb μ := by
  rw [gwSurvivalProb_def]
  exact sub_pos.mpr (gwExtinctionProb_lt_one_of_isSupercriticalOffspring μ)

end CriticalityDichotomy

/-! ### 4. Binary closed forms and Harris–Sevastyanov skeletal generating function -/

section BinaryAndSkeletal

private lemma gwBranchingMechanism_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) (u : ℝ) :
    gwBranchingMechanism (binaryOffspringMeasure p₀ p₁ p₂) u = u * (p₂ * (1 - u) - p₀) := by
  rw [gwBranchingMechanism_apply, pgf_binaryOffspringMeasure hp₀ hp₁ hp₂]
  linear_combination -(1 - u) * hsum

/-- Closed-form survival probability of an at-most-binary offspring law $\pi_{p_0, p_1, p_2}$ with
$p_0, p_1 \ge 0$, $p_2 > 0$, and $p_0 + p_1 + p_2 = 1$:
$p_{\mathrm{surv}}(\pi_{p_0, p_1, p_2}) = \max(0, 1 - p_0 / p_2)$. -/
theorem gwSurvivalProb_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 < p₂) (hsum : p₀ + p₁ + p₂ = 1) :
    gwSurvivalProb (binaryOffspringMeasure p₀ p₁ p₂) = max 0 (1 - p₀ / p₂) := by
  let μ := binaryOffspringMeasure p₀ p₁ p₂
  have : IsProbabilityMeasure μ := isProbabilityMeasure_binaryOffspringMeasure hp₀ hp₁ hp₂.le hsum
  have hgreat := isGreatest_gwSurvivalProb μ
  have hmem : gwSurvivalProb μ ∈ Icc (0 : ℝ) 1 := hgreat.1.1
  have hroot : gwSurvivalProb μ * (p₂ * (1 - gwSurvivalProb μ) - p₀) = 0 := by
    rw [← gwBranchingMechanism_binaryOffspringMeasure hp₀ hp₁ hp₂.le hsum]
    exact hgreat.1.2
  rcases mul_eq_zero.mp hroot with h0 | h1
  · refine le_antisymm (by rw [h0]; exact le_max_left 0 _) (max_le (h0 ▸ le_rfl) ?_)
    by_cases hle : p₀ ≤ p₂
    · have hcand_mem : 1 - p₀ / p₂ ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr ((div_le_one hp₂).mpr hle), sub_le_self 1 (div_nonneg hp₀ hp₂.le)⟩
      have hcand_root : gwBranchingMechanism μ (1 - p₀ / p₂) = 0 := by
        rw [gwBranchingMechanism_binaryOffspringMeasure hp₀ hp₁ hp₂.le hsum]
        have hp₂_ne : p₂ ≠ 0 := hp₂.ne'
        field_simp
        ring
      exact hgreat.2 ⟨hcand_mem, hcand_root⟩
    · push Not at hle
      have hgt : 1 < p₀ / p₂ := (one_lt_div hp₂).mpr hle
      linarith [h0]
  · have hdiv : p₀ / p₂ = 1 - gwSurvivalProb μ := by
      rw [div_eq_iff hp₂.ne']
      linarith
    have hu : gwSurvivalProb μ = 1 - p₀ / p₂ := by linarith
    rw [hu, max_eq_right (hu ▸ hmem.1)]

/-- Closed-form extinction probability of an at-most-binary offspring law $\pi_{p_0, p_1, p_2}$
with $p_0, p_1 \ge 0$, $p_2 > 0$, and $p_0 + p_1 + p_2 = 1$:
$q_{\mathrm{ext}}(\pi_{p_0, p_1, p_2}) = \min(1, p_0 / p_2)$. -/
theorem gwExtinctionProb_binaryOffspringMeasure {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 < p₂) (hsum : p₀ + p₁ + p₂ = 1) :
    gwExtinctionProb (binaryOffspringMeasure p₀ p₁ p₂) = min 1 (p₀ / p₂) := by
  have hsurv := gwSurvivalProb_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  rw [gwSurvivalProb_def] at hsurv
  rcases le_total p₀ p₂ with hle | hge
  · have hdiv : p₀ / p₂ ≤ 1 := (div_le_one hp₂).mpr hle
    rw [max_eq_right (sub_nonneg.mpr hdiv)] at hsurv
    rw [min_eq_right hdiv]
    linarith
  · have hdiv : 1 ≤ p₀ / p₂ := (one_le_div hp₂).mpr hge
    rw [max_eq_left (sub_nonpos.mpr hdiv)] at hsurv
    rw [min_eq_left hdiv]
    linarith

/-- For any probability measure $\mu$ on $\mathbb{N}$, the skeletal generating function vanishes at
$s = 0$: $f_{\mathrm{skel}, \mu}(0) = 0$. -/
@[simp, grind =]
theorem skeletalPGF_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    skeletalPGF μ 0 = 0 := by
  rw [skeletalPGF_apply]
  have harg : 1 - gwSurvivalProb μ * (1 - 0) = gwExtinctionProb μ := by
    rw [gwSurvivalProb_def]; ring
  rw [harg, pgf_gwExtinctionProb, sub_self, mul_zero]

/-- For any probability measure $\mu$ on $\mathbb{N}$, `ProbabilityTheory.skeletalPGF` maps $[0, 1]$
into $[0, 1]$. -/
theorem mapsTo_skeletalPGF_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    MapsTo (skeletalPGF μ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro s hs
  rcases eq_or_lt_of_le (gwSurvivalProb_mem_Icc μ).1 with hzero | hpos
  · rw [skeletalPGF_apply, ← hzero, inv_zero, zero_mul]
    exact ⟨le_rfl, zero_le_one⟩
  · have hq := gwExtinctionProb_mem_Icc μ
    have hp := gwSurvivalProb_mem_Icc μ
    have harg_ge : gwExtinctionProb μ ≤ 1 - gwSurvivalProb μ * (1 - s) := by
      have hprod : 0 ≤ gwSurvivalProb μ * s := mul_nonneg hp.1 hs.1
      rw [gwSurvivalProb_def] at hprod ⊢
      linarith
    have harg_le : 1 - gwSurvivalProb μ * (1 - s) ≤ 1 := by nlinarith [hs.2, hp.1]
    have hpgf_ge : gwExtinctionProb μ ≤
        TauCeti.Probability.pgf id μ (1 - gwSurvivalProb μ * (1 - s)) := by
      rw [← pgf_gwExtinctionProb μ]
      exact monotoneOn_pgf_Icc μ hq ⟨hq.1.trans harg_ge, harg_le⟩ harg_ge
    have hpgf_le : TauCeti.Probability.pgf id μ (1 - gwSurvivalProb μ * (1 - s)) ≤ 1 :=
      (le_abs_self _).trans (abs_pgf_le_one μ (abs_le.mpr ⟨by linarith [hq.1], harg_le⟩))
    rw [skeletalPGF_apply]
    refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr hpgf_ge), ?_⟩
    rw [inv_mul_le_iff₀ hpos, mul_one]
    have hdiff : 1 - gwExtinctionProb μ = gwSurvivalProb μ := (gwSurvivalProb_def μ).symm
    linarith

/-- For any probability measure $\mu$ on $\mathbb{N}$, `ProbabilityTheory.skeletalPGF` is monotone
on $[0, 1]$. -/
theorem monotoneOn_skeletalPGF_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    MonotoneOn (skeletalPGF μ) (Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [skeletalPGF_apply, skeletalPGF_apply]
  have hp := gwSurvivalProb_mem_Icc μ
  have hm₁ : gwSurvivalProb μ * (1 - s₁) ≤ 1 * 1 :=
    mul_le_mul hp.2 (by linarith [hs₁.1]) (by linarith [hs₁.2]) zero_le_one
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (inv_nonneg.mpr hp.1)
  exact monotoneOn_pgf_Icc μ ⟨by linarith, by nlinarith [hs₁.2, hp.1]⟩
    ⟨by nlinarith [hs₂.1, hp.1, hp.2], by nlinarith [hs₂.2, hp.1]⟩ (by nlinarith [hp.1])

/-- Whenever $0 < p_{\mathrm{surv}}(\mu)$, the skeletal generating function satisfies
$f_{\mathrm{skel}, \mu}(1) = 1$. -/
theorem skeletalPGF_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (hpos : 0 < gwSurvivalProb μ) :
    skeletalPGF μ 1 = 1 := by
  rw [skeletalPGF_apply, sub_self, mul_zero, sub_zero, TauCeti.Probability.pgf_one, probReal_univ,
    ← gwSurvivalProb_def, inv_mul_cancel₀ hpos.ne']

/-- Skeletal branching mechanism scaling identity: whenever $0 < p_{\mathrm{surv}}(\mu)$,
$1 - u - f_{\mathrm{skel}, \mu}(1 - u) = p_{\mathrm{surv}}(\mu)^{-1}\,
\Psi_\mu(p_{\mathrm{surv}}(\mu)\,u)$ for every $u \in \mathbb{R}$. -/
theorem one_sub_skeletalPGF_one_sub (μ : Measure ℕ) (hpos : 0 < gwSurvivalProb μ) (u : ℝ) :
    1 - u - skeletalPGF μ (1 - u) =
      (gwSurvivalProb μ)⁻¹ * gwBranchingMechanism μ (gwSurvivalProb μ * u) := by
  have harg : 1 - gwSurvivalProb μ * (1 - (1 - u)) = 1 - gwSurvivalProb μ * u := by ring
  have hne : gwSurvivalProb μ ≠ 0 := hpos.ne'
  have hq : gwExtinctionProb μ = 1 - gwSurvivalProb μ := by rw [gwSurvivalProb_def]; ring
  rw [skeletalPGF_apply, gwBranchingMechanism_apply, harg, hq]
  field_simp [hne]
  ring

end BinaryAndSkeletal

/-! ### 5. Continuous-time binary Riccati semigroup and embedded jump-chain bridge -/

section RiccatiSemigroup

private lemma binaryGWDriftFactor_pos {lam beta t : ℝ} (ht : 0 < t) :
    0 < binaryGWDriftFactor lam beta t := by
  rw [binaryGWDriftFactor_def]
  by_cases h : beta = lam
  · simp [h, ht]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with hlt | hgt
    · exact div_pos_of_neg_of_neg
        (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlt ht))) hlt
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hgt ht))) hgt

private lemma hasDerivAt_binaryGWDriftFactor (lam beta t : ℝ) :
    HasDerivAt (binaryGWDriftFactor lam beta) (Real.exp ((beta - lam) * t)) t := by
  by_cases h : beta = lam
  · have heq : binaryGWDriftFactor lam beta = id := by
      funext r; simp [binaryGWDriftFactor_def, h]
    rw [heq, h, sub_self, zero_mul, Real.exp_zero]
    exact hasDerivAt_id' t
  · have hne : beta - lam ≠ 0 := sub_ne_zero.mpr h
    have heq : binaryGWDriftFactor lam beta =
        fun r ↦ (Real.exp ((beta - lam) * r) - 1) / (beta - lam) := by
      funext r; simp [binaryGWDriftFactor_def, h]
    rw [heq]
    convert ((((hasDerivAt_id' t).const_mul (beta - lam)).exp).sub_const 1).div_const
      (beta - lam) using 1
    field_simp

/-- Additive cocycle law $\Phi_{\lambda, \beta}(t + h) = \Phi_{\lambda, \beta}(h) +
e^{(\beta - \lambda) h} \Phi_{\lambda, \beta}(t)$ for `ProbabilityTheory.binaryGWDriftFactor`. -/
theorem binaryGWDriftFactor_add (lam beta t h : ℝ) :
    binaryGWDriftFactor lam beta (t + h) =
      binaryGWDriftFactor lam beta h +
        Real.exp ((beta - lam) * h) * binaryGWDriftFactor lam beta t := by
  simp only [binaryGWDriftFactor_def]
  by_cases hbl : beta = lam
  · simp [hbl, add_comm]
  · have hne : beta - lam ≠ 0 := sub_ne_zero.mpr hbl
    simp only [hbl, ↓reduceIte]
    rw [mul_add, Real.exp_add]
    field_simp
    ring

/-- Backward Riccati differential equation for `ProbabilityTheory.binaryGWRiccatiPGF`: wherever
$1 + \beta\,\Phi_{\lambda, \beta}(t)(1 - s) \ne 0$, the map $r \mapsto U_{\lambda, \beta}(r, s)$ has
derivative $\beta\,U_{\lambda, \beta}(t, s)^2 - (\beta + \lambda) U_{\lambda, \beta}(t, s) +
\lambda$ at $t$. -/
theorem hasDerivAt_binaryGWRiccatiPGF {lam beta t s : ℝ}
    (hD : 1 + beta * binaryGWDriftFactor lam beta t * (1 - s) ≠ 0) :
    HasDerivAt (fun r ↦ binaryGWRiccatiPGF lam beta r s)
      (beta * (binaryGWRiccatiPGF lam beta t s) ^ 2 -
        (beta + lam) * binaryGWRiccatiPGF lam beta t s + lam) t := by
  have hdN : HasDerivAt (fun r ↦ Real.exp ((beta - lam) * r) * (1 - s))
      (((beta - lam) * Real.exp ((beta - lam) * t)) * (1 - s)) t := by
    convert (((hasDerivAt_id' t).const_mul (beta - lam)).exp).mul_const (1 - s) using 1
    ring
  have hdD : HasDerivAt (fun r ↦ 1 + beta * binaryGWDriftFactor lam beta r * (1 - s))
      (beta * Real.exp ((beta - lam) * t) * (1 - s)) t :=
    (((hasDerivAt_binaryGWDriftFactor lam beta t).const_mul beta).mul_const (1 - s)).const_add 1
  have hfn : (fun r ↦ binaryGWRiccatiPGF lam beta r s) =
      fun r ↦ 1 - Real.exp ((beta - lam) * r) * (1 - s) /
        (1 + beta * binaryGWDriftFactor lam beta r * (1 - s)) :=
    funext fun r ↦ binaryGWRiccatiPGF_def lam beta r s
  rw [hfn]
  refine ((hasDerivAt_const t (1 : ℝ)).sub (hdN.div hdD hD)).congr_deriv ?_
  rw [binaryGWRiccatiPGF_def]
  generalize 1 + beta * binaryGWDriftFactor lam beta t * (1 - s) = D at hD ⊢
  field_simp
  ring

/-- Analytical branching semigroup composition for `ProbabilityTheory.binaryGWRiccatiPGF`: wherever
$1 + \beta\,\Phi_{\lambda, \beta}(h)(1 - s) \ne 0$ and
$1 + \beta\,\Phi_{\lambda, \beta}(t + h)(1 - s) \ne 0$, one has
$U_{\lambda, \beta}(t + h, s) = U_{\lambda, \beta}(t, U_{\lambda, \beta}(h, s))$. -/
theorem binaryGWRiccatiPGF_add {lam beta t h s : ℝ}
    (hDh : 1 + beta * binaryGWDriftFactor lam beta h * (1 - s) ≠ 0)
    (hDth : 1 + beta * binaryGWDriftFactor lam beta (t + h) * (1 - s) ≠ 0) :
    binaryGWRiccatiPGF lam beta (t + h) s =
      binaryGWRiccatiPGF lam beta t (binaryGWRiccatiPGF lam beta h s) := by
  simp only [binaryGWRiccatiPGF_def]
  rw [mul_add, Real.exp_add]
  set Eh := Real.exp ((beta - lam) * h)
  set Et := Real.exp ((beta - lam) * t)
  set Dh := 1 + beta * binaryGWDriftFactor lam beta h * (1 - s)
  set Dth := 1 + beta * binaryGWDriftFactor lam beta (t + h) * (1 - s)
  have h1s : 1 - (1 - Eh * (1 - s) / Dh) = Eh * (1 - s) / Dh := by ring
  rw [h1s]
  set Drhs := 1 + beta * binaryGWDriftFactor lam beta t * (Eh * (1 - s) / Dh)
  have hmul : Dh * Drhs = Dth := by
    have hexp : Dh * Drhs = Dh + beta * binaryGWDriftFactor lam beta t *
        ((Eh * (1 - s) / Dh) * Dh) := by dsimp [Drhs]; ring
    rw [hexp, div_mul_cancel₀ _ hDh]
    dsimp [Dh, Dth]
    rw [binaryGWDriftFactor_add]
    ring
  have hDrhs : Drhs ≠ 0 := right_ne_zero_of_mul (by rwa [hmul])
  refine congrArg (1 - ·) ((div_eq_div_iff hDth hDrhs).mpr ?_)
  calc
    Et * Eh * (1 - s) * Drhs
      = Et * (Eh * (1 - s)) * Drhs := by ring
    _ = Et * ((Eh * (1 - s) / Dh) * Dh) * Drhs := by rw [div_mul_cancel₀ _ hDh]
    _ = Et * (Eh * (1 - s) / Dh) * (Dh * Drhs) := by ring
    _ = Et * (Eh * (1 - s) / Dh) * Dth := by rw [hmul]

private lemma tendsto_binaryGWExtinctionProb_atTop_of_lt {lam beta : ℝ} (hlam : 0 < lam)
    (hlt : beta < lam) :
    Tendsto (binaryGWExtinctionProb lam beta) atTop (𝓝 1) := by
  have hneg : beta - lam < 0 := sub_neg.mpr hlt
  have hpos : 0 < lam - beta := sub_pos.mpr hlt
  have hexp : Tendsto (fun t ↦ Real.exp ((beta - lam) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  have hphi : Tendsto (binaryGWDriftFactor lam beta) atTop (𝓝 ((0 - 1) / (beta - lam))) := by
    have heq : binaryGWDriftFactor lam beta =
        fun t ↦ (Real.exp ((beta - lam) * t) - 1) / (beta - lam) := by
      funext t; simp [binaryGWDriftFactor_def, hlt.ne]
    rw [heq]
    exact (hexp.sub tendsto_const_nhds).div_const (beta - lam)
  have hden_eq : 1 + beta * ((0 - 1) / (beta - lam)) = lam * ((0 - 1) / (beta - lam)) := by
    field_simp [hneg.ne]; ring
  have hden_ne : 1 + beta * ((0 - 1) / (beta - lam)) ≠ 0 := by
    have h1 : 1 + beta * ((0 - 1) / (beta - lam)) = lam / (lam - beta) := by
      field_simp [hneg.ne, hpos.ne']; ring
    rw [h1]; exact (div_pos hlam hpos).ne'
  have hlim : (lam * ((0 - 1) / (beta - lam))) / (1 + beta * ((0 - 1) / (beta - lam))) = 1 := by
    rw [← hden_eq, div_self hden_ne]
  rw [← hlim]
  exact (hphi.const_mul lam).div ((hphi.const_mul beta).const_add 1) hden_ne

private lemma tendsto_binaryGWExtinctionProb_atTop_of_gt {lam beta : ℝ} (hbeta : 0 < beta)
    (hgt : lam < beta) :
    Tendsto (binaryGWExtinctionProb lam beta) atTop (𝓝 (lam / beta)) := by
  have hpos : 0 < beta - lam := sub_pos.mpr hgt
  have hexp : Tendsto (fun t ↦ Real.exp ((beta - lam) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)
  have hphi : Tendsto (binaryGWDriftFactor lam beta) atTop atTop := by
    have heq : binaryGWDriftFactor lam beta =
        fun t ↦ (Real.exp ((beta - lam) * t) - 1) / (beta - lam) := by
      funext t; simp [binaryGWDriftFactor_def, hgt.ne']
    rw [heq]
    exact (hexp.atTop_add tendsto_const_nhds).atTop_div_const hpos
  have hlim : Tendsto (fun t ↦ lam / ((binaryGWDriftFactor lam beta t)⁻¹ + beta)) atTop
      (𝓝 (lam / (0 + beta))) :=
    tendsto_const_nhds.div ((tendsto_inv_atTop_zero.comp hphi).add tendsto_const_nhds)
      (by simp [hbeta.ne'])
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hp : binaryGWDriftFactor lam beta t ≠ 0 := (binaryGWDriftFactor_pos ht).ne'
  have hd : 1 + beta * binaryGWDriftFactor lam beta t ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hbeta.le (binaryGWDriftFactor_pos ht).le)).ne'
  rw [binaryGWExtinctionProb_def]
  field_simp [hp, hd]

/-- Long-time extinction limit: for $\lambda > 0$ and $\beta > 0$,
$\lim_{t \to \infty} q_{\lambda, \beta}(t) = \min(1, \lambda / \beta)$. -/
theorem tendsto_binaryGWExtinctionProb_atTop {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) :
    Tendsto (binaryGWExtinctionProb lam beta) atTop (𝓝 (min 1 (lam / beta))) := by
  rcases lt_trichotomy beta lam with hlt | heq | hgt
  · rw [min_eq_left ((one_le_div hbeta).mpr hlt.le)]
    exact tendsto_binaryGWExtinctionProb_atTop_of_lt hlam hlt
  · rw [heq, div_self hlam.ne', min_self]
    have hinv : Tendsto (fun t : ℝ ↦ 1 - (1 + lam * t)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hlam)))
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hd : 1 + lam * t ≠ 0 := (add_pos zero_lt_one (mul_pos hlam ht)).ne'
    simp only [binaryGWExtinctionProb_def, binaryGWDriftFactor_def, ↓reduceIte]
    field_simp [hd]
    ring
  · rw [min_eq_right ((div_le_one hbeta).mpr hgt.le)]
    exact tendsto_binaryGWExtinctionProb_atTop_of_gt hbeta hgt

/-- Embedded jump-chain extinction identity: for $\lambda > 0$ and $\beta > 0$,
$\min(1, \lambda / \beta) =
q_{\mathrm{ext}}(\pi_{\lambda / (\lambda + \beta),\,0,\,\beta / (\lambda + \beta)})$. -/
theorem min_one_div_eq_gwExtinctionProb_embedded {lam beta : ℝ} (hlam : 0 < lam)
    (hbeta : 0 < beta) :
    min 1 (lam / beta) =
      gwExtinctionProb
        (binaryOffspringMeasure (lam / (lam + beta)) 0 (beta / (lam + beta))) := by
  have hsum : 0 < lam + beta := add_pos hlam hbeta
  have hne : lam + beta ≠ 0 := hsum.ne'
  rw [gwExtinctionProb_binaryOffspringMeasure (div_nonneg hlam.le hsum.le) le_rfl
    (div_pos hbeta hsum) (by field_simp [hne]; ring)]
  congr 1
  field_simp [hne, hbeta.ne']

end RiccatiSemigroup

end ProbabilityTheory
