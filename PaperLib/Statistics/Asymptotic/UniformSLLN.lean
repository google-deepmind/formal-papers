module

public import PaperLib.Statistics.Asymptotic.MEstimator

import Mathlib.Probability.StrongLaw

/-!
# Uniform Strong Law of Large Numbers and Strong Consistency of $M$-Estimators

This module develops the almost-sure asymptotic consistency theory for $M$-estimators on compact
pseudometric and metric parameter spaces:

1. Elementary Kullback–Leibler and logarithmic Lipschitz inequalities on $(0, \infty)$ and
   $[m, \infty)$.
2. Lipschitz criterion families, finite-sample criterion and envelope averages, and deterministic
   finite-net uniform convergence on compact subsets of pseudometric spaces.
3. Andrews's (1992) Theorem 3(b) almost-sure uniform strong law of large numbers (U-SLLN), together
   with its pairwise-independent identically-distributed specialization via Etemadi's strong law.
4. Regenerative ratio rescaling for cumulative criteria decomposed into completed cycles plus an
   asymptotically negligible partial-cycle remainder, in both deterministic and almost-sure forms.
5. Strong consistency of exact and $o(1)$-approximate $M$-estimators on compact metric parameter
   sets, bridging strict identifiability to `ProbabilityTheory.IsWellSeparatedMaximizer` from
   `PaperLib.Statistics.Asymptotic.MEstimator`.

## Main declarations

* `Real.log_sub_div_le_log_sub_one`, `Real.log_sub_div_lt_log_sub_one`,
  `Real.log_sub_div_eq_log_sub_one_iff`, `Real.abs_log_sub_log_le_div`,
  `Real.abs_log_sub_log_le_abs_sub`: elementary Kullback–Leibler and logarithmic Lipschitz bounds.
* `ProbabilityTheory.IsLipschitzCriterionFamily`, `ProbabilityTheory.sampleAvgCriterion`,
  `ProbabilityTheory.sampleAvgEnvelope`,
  `ProbabilityTheory.isLipschitzCriterionFamily_sampleAvgCriterion`,
  `ProbabilityTheory.uniform_tendsto_of_lipschitz_of_dense_of_isCompact`,
  `ProbabilityTheory.uniform_tendsto_sampleAvgCriterion_of_isCompact`: Lipschitz criterion families
  and deterministic finite-net uniform convergence on compact sets.
* `ProbabilityTheory.ae_uniform_tendsto_sampleAvgCriterion`,
  `ProbabilityTheory.ae_uniform_tendsto_sampleAvgCriterion_of_iid`: Andrews's almost-sure U-SLLN
  and its pairwise-independent identically-distributed specialization.
* `ProbabilityTheory.tendsto_uniform_ratio_rescaling_with_remainder`,
  `ProbabilityTheory.tendsto_uniform_ratio_rescaling`,
  `ProbabilityTheory.ae_uniform_tendsto_ratio_rescaling_with_remainder`: regenerative ratio
  rescaling with partial-cycle remainder.
* `ProbabilityTheory.IsEmpiricalMaximizerOn`, `ProbabilityTheory.IsKLIdentifiableOn`,
  `ProbabilityTheory.isKLIdentifiableOn_const_mul_iff`,
  `ProbabilityTheory.isKLIdentifiableOn_add_const_iff`,
  `ProbabilityTheory.isWellSeparatedMaximizer_subtype_of_isKLIdentifiableOn`,
  `ProbabilityTheory.exists_gap_of_isKLIdentifiableOn`,
  `ProbabilityTheory.tendsto_of_uniform_tendsto_of_approx_maximizer`,
  `ProbabilityTheory.tendsto_of_uniform_tendsto_of_isEmpiricalMaximizerOn`,
  `ProbabilityTheory.ae_tendsto_of_ae_uniform_tendsto_of_approx_maximizer`,
  `ProbabilityTheory.ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn`: strong consistency
  of exact and approximate $M$-estimators.
* `ProbabilityTheory.exists_isLipschitzCriterionFamily_witnesses`,
  `ProbabilityTheory.exists_isEmpiricalMaximizerOn_and_isKLIdentifiableOn_witnesses`,
  `ProbabilityTheory.exists_mEstimator_strong_consistency_witness`: `[Nontrivial]` separation and
  active strong-consistency witnesses.

## References

* Shreehari Anand Bodas, Jan-Pieter Dorsman, Michel Mandjes, Liron Ravner, *Dynamic Core
  Allocation for Malleable Jobs with Unknown Speed-up Parameters*, arXiv:2606.19789 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Elementary Kullback–Leibler and Logarithm Inequalities -/

namespace Real

/-- Elementary Kullback–Leibler inequality: for `0 < x` and `0 < y`,
`log y - y / x ≤ log x - 1`. -/
theorem log_sub_div_le_log_sub_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - y / x ≤ Real.log x - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  linarith

/-- Strict Kullback–Leibler inequality: for `0 < x`, `0 < y`, and `x ≠ y`,
`log y - y / x < log x - 1`. -/
theorem log_sub_div_lt_log_sub_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Real.log y - y / x < Real.log x - 1 := by
  have hne : y / x ≠ 1 := fun h ↦ hxy ((div_eq_one_iff_eq hx.ne').mp h).symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx) hne
  rw [Real.log_div hy.ne' hx.ne'] at h
  linarith

/-- Equality case of the elementary Kullback–Leibler inequality: for `0 < x` and `0 < y`,
`log y - y / x = log x - 1` if and only if `y = x`. -/
theorem log_sub_div_eq_log_sub_one_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - y / x = Real.log x - 1 ↔ y = x where
  mp h := by
    by_contra hne
    exact (log_sub_div_lt_log_sub_one hx hy (Ne.symm hne)).ne h
  mpr h := by
    subst h
    rw [div_self hx.ne']

/-- One-sided logarithmic Lipschitz bound on `[m, ∞)` for `0 < m`: if `m ≤ y ≤ x`, then
`log x - log y ≤ (x - y) / m`. -/
private lemma log_sub_log_le_div_of_le {m x y : ℝ} (hm : 0 < m) (hy : m ≤ y) (hxy : y ≤ x) :
    Real.log x - Real.log y ≤ (x - y) / m := by
  have hy_pos : 0 < y := hm.trans_le hy
  have hx_pos : 0 < x := hy_pos.trans_le hxy
  have h1 : Real.log x - Real.log y ≤ x / y - 1 := by
    rw [← Real.log_div hx_pos.ne' hy_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
  have h2 : x / y - 1 = (x - y) / y := by
    field_simp [hy_pos.ne']
  have h3 : (x - y) / y ≤ (x - y) / m :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hm hy
  linarith

/-- Logarithmic Lipschitz bound on `[m, ∞)` for `0 < m`: for `m ≤ x` and `m ≤ y`,
`|log x - log y| ≤ |x - y| / m`. -/
theorem abs_log_sub_log_le_div {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  rcases le_total y x with hle | hle
  · have hnonneg : 0 ≤ Real.log x - Real.log y :=
      sub_nonneg.mpr (Real.log_le_log (hm.trans_le hy) hle)
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact log_sub_log_le_div_of_le hm hy hle
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x]
    have hnonneg : 0 ≤ Real.log y - Real.log x :=
      sub_nonneg.mpr (Real.log_le_log (hm.trans_le hx) hle)
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact log_sub_log_le_div_of_le hm hx hle

/-- Unit-threshold logarithmic Lipschitz bound: for `1 ≤ x` and `1 ≤ y`,
`|log x - log y| ≤ |x - y|`. -/
theorem abs_log_sub_log_le_abs_sub {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| := by
  simpa only [div_one] using abs_log_sub_log_le_div zero_lt_one hx hy

end Real

namespace ProbabilityTheory

/-! ### 2. Lipschitz Criterion Families and Deterministic Finite-Net Uniform Convergence -/

section LipschitzDefinitions

variable {Ω P : Type*}

/-- A random criterion `q : Ω → P → ℝ` is a **Lipschitz criterion family** on `Θ : Set P` with
envelope `B : Ω → ℝ` if `0 ≤ B ω` and `|q ω p₁ - q ω p₂| ≤ B ω * dist p₁ p₂` for all `ω : Ω` and
`p₁, p₂ ∈ Θ`. -/
def IsLipschitzCriterionFamily [PseudoMetricSpace P] (Θ : Set P) (q : Ω → P → ℝ)
    (B : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ B ω) ∧ ∀ ω, ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ, |q ω p₁ - q ω p₂| ≤ B ω * dist p₁ p₂

/-- Unfolding lemma for `IsLipschitzCriterionFamily`. -/
theorem isLipschitzCriterionFamily_def [PseudoMetricSpace P] (Θ : Set P) (q : Ω → P → ℝ)
    (B : Ω → ℝ) :
    IsLipschitzCriterionFamily Θ q B =
      ((∀ ω, 0 ≤ B ω) ∧ ∀ ω, ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ, |q ω p₁ - q ω p₂| ≤ B ω * dist p₁ p₂) :=
  rfl

/-- Characterization of `IsLipschitzCriterionFamily`. -/
@[simp, grind =]
theorem isLipschitzCriterionFamily_iff [PseudoMetricSpace P] {Θ : Set P} {q : Ω → P → ℝ}
    {B : Ω → ℝ} :
    IsLipschitzCriterionFamily Θ q B ↔
      (∀ ω, 0 ≤ B ω) ∧ ∀ ω, ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ, |q ω p₁ - q ω p₂| ≤ B ω * dist p₁ p₂ :=
  Iff.rfl

/-- Empirical sample average `(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, q k ω p` of a sequence of random
criteria `q : ℕ → Ω → P → ℝ`. -/
noncomputable def sampleAvgCriterion (q : ℕ → Ω → P → ℝ) (n : ℕ) (ω : Ω) (p : P) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, q k ω p

/-- Unfolding lemma for `sampleAvgCriterion`. -/
theorem sampleAvgCriterion_def (q : ℕ → Ω → P → ℝ) (n : ℕ) (ω : Ω) (p : P) :
    sampleAvgCriterion q n ω p = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, q k ω p :=
  rfl

@[simp]
theorem sampleAvgCriterion_zero (q : ℕ → Ω → P → ℝ) (ω : Ω) (p : P) :
    sampleAvgCriterion q 0 ω p = 0 := by
  simp only [sampleAvgCriterion_def, Nat.cast_zero, inv_zero, zero_mul]

@[simp]
theorem sampleAvgCriterion_succ (q : ℕ → Ω → P → ℝ) (n : ℕ) (ω : Ω) (p : P) :
    sampleAvgCriterion q (n + 1) ω p =
      ((n : ℝ) + 1)⁻¹ * ((∑ k ∈ Finset.range n, q k ω p) + q n ω p) := by
  simp only [sampleAvgCriterion_def, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]

/-- Empirical sample average `(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B k ω` of a sequence of real-valued
Lipschitz envelopes `B : ℕ → Ω → ℝ`. -/
noncomputable def sampleAvgEnvelope (B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B k ω

/-- Unfolding lemma for `sampleAvgEnvelope`. -/
theorem sampleAvgEnvelope_def (B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleAvgEnvelope B n ω = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B k ω :=
  rfl

@[simp]
theorem sampleAvgEnvelope_zero (B : ℕ → Ω → ℝ) (ω : Ω) :
    sampleAvgEnvelope B 0 ω = 0 := by
  simp only [sampleAvgEnvelope_def, Nat.cast_zero, inv_zero, zero_mul]

@[simp]
theorem sampleAvgEnvelope_succ (B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleAvgEnvelope B (n + 1) ω =
      ((n : ℝ) + 1)⁻¹ * ((∑ k ∈ Finset.range n, B k ω) + B n ω) := by
  simp only [sampleAvgEnvelope_def, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]

/-- Sample averaging preserves the Lipschitz criterion property with the sample-averaged
envelope. -/
theorem isLipschitzCriterionFamily_sampleAvgCriterion [PseudoMetricSpace P] {Θ : Set P}
    {q : ℕ → Ω → P → ℝ} {B : ℕ → Ω → ℝ}
    (hLip : ∀ k, IsLipschitzCriterionFamily Θ (q k) (B k)) (n : ℕ) :
    IsLipschitzCriterionFamily Θ (sampleAvgCriterion q n) (sampleAvgEnvelope B n) := by
  rw [isLipschitzCriterionFamily_iff]
  refine ⟨fun ω ↦ ?_, fun ω p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  · rw [sampleAvgEnvelope_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun k _ ↦ (hLip k).1 ω)
  · rw [sampleAvgCriterion_def, sampleAvgCriterion_def, sampleAvgEnvelope_def,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    calc
      |∑ k ∈ Finset.range n, (q k ω p₁ - q k ω p₂)|
        ≤ ∑ k ∈ Finset.range n, |q k ω p₁ - q k ω p₂| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, B k ω * dist p₁ p₂ :=
          Finset.sum_le_sum fun k _ ↦ (hLip k).2 ω p₁ hp₁ p₂ hp₂
      _ = (∑ k ∈ Finset.range n, B k ω) * dist p₁ p₂ := (Finset.sum_mul _ _ _).symm

end LipschitzDefinitions

section DeterministicUniformConvergence

/-- **Deterministic finite-net uniform convergence on compact sets (dense subset form)**:
on a compact subset `Θ` of a pseudometric space `P`, if `M n` is `L n`-Lipschitz on `Θ` with `L n`
eventually bounded above, `Q` is continuous on `Θ`, and `M n p → Q p` at every point `p` of a dense
subset `D ⊆ Θ` (`Θ ⊆ closure D`), then `M n → Q` uniformly on `Θ`. -/
theorem uniform_tendsto_of_lipschitz_of_dense_of_isCompact {P : Type*} [PseudoMetricSpace P]
    {Θ D : Set P} {M : ℕ → P → ℝ} {L : ℕ → ℝ} {Q : P → ℝ}
    (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ) (hD_sub : D ⊆ Θ) (hD_dense : Θ ⊆ closure D)
    (hLip : ∀ n, ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ, |M n p₁ - M n p₂| ≤ L n * dist p₁ p₂)
    (hL_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, L n ≤ C)
    (hpt : ∀ p ∈ D, Tendsto (fun n ↦ M n p) atTop (𝓝 (Q p))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ Θ, |M n p - Q p| < ε := by
  intro ε hε
  obtain ⟨C, hLC⟩ := hL_bdd
  let C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hQ_uc : UniformContinuousOn Q Θ := hΘ.uniformContinuousOn_of_continuous hQ
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hQ_uc (ε / 3) (by positivity)
  let δ : ℝ := min δ₁ (ε / (3 * C₀))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hcov : Θ ⊆ ⋃ c ∈ D, Metric.ball c δ := by
    intro p hp
    obtain ⟨c, hcD, hpc⟩ := Metric.mem_closure_iff.mp (hD_dense hp) δ hδ_pos
    exact Set.mem_biUnion hcD (by simpa only [Metric.mem_ball, dist_comm] using hpc)
  obtain ⟨F, hFD, hF_fin, hF_cov⟩ :=
    hΘ.elim_finite_subcover_image (fun c _ ↦ Metric.isOpen_ball) hcov
  have hF_ev : ∀ᶠ n in atTop, ∀ c ∈ F, |M n c - Q c| < ε / 3 := by
    rw [hF_fin.eventually_all]
    intro c hc
    have hlim := Metric.tendsto_atTop.mp (hpt c (hFD hc)) (ε / 3) (by positivity)
    filter_upwards [Filter.eventually_atTop.mpr hlim] with n hn
    simpa only [Real.dist_eq] using hn
  filter_upwards [hLC, hF_ev] with n hnC hnF p hp
  obtain ⟨c, hcF, hpc⟩ := Set.mem_iUnion₂.mp (hF_cov hp)
  have hcΘ : c ∈ Θ := hD_sub (hFD hcF)
  have hdist_lt : dist p c < δ := Metric.mem_ball.mp hpc
  have hdist_δ₁ : dist p c < δ₁ := lt_of_lt_of_le hdist_lt (min_le_left _ _)
  have hdist_C₀ : dist p c < ε / (3 * C₀) := lt_of_lt_of_le hdist_lt (min_le_right _ _)
  have hM_diff : |M n p - M n c| < ε / 3 := by
    calc
      |M n p - M n c| ≤ L n * dist p c := hLip n p hp c hcΘ
      _ ≤ C₀ * dist p c :=
          mul_le_mul_of_nonneg_right (hnC.trans (le_max_left C 1)) dist_nonneg
      _ < C₀ * (ε / (3 * C₀)) := mul_lt_mul_of_pos_left hdist_C₀ hC₀_pos
      _ = ε / 3 := by field_simp [hC₀_pos.ne']
  have hQ_diff : |Q c - Q p| < ε / 3 := by
    rw [abs_sub_comm]
    simpa only [Real.dist_eq] using hδ₁ p hp c hcΘ hdist_δ₁
  have hc_diff : |M n c - Q c| < ε / 3 := hnF c hcF
  calc
    |M n p - Q p|
      = |(M n p - M n c) + (M n c - Q c) + (Q c - Q p)| := by ring_nf
    _ ≤ |M n p - M n c| + |M n c - Q c| + |Q c - Q p| := by
        linarith [abs_add_le (M n p - M n c + (M n c - Q c)) (Q c - Q p),
          abs_add_le (M n p - M n c) (M n c - Q c)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Deterministic Lipschitz uniform convergence for sample averages on a compact set**:
if `q k` is a Lipschitz criterion family on compact `Θ` with envelope `B k`, `Q` is continuous on
`Θ`, `sampleAvgEnvelope B n ω` is eventually bounded above, and `sampleAvgCriterion q n ω p → Q p`
for every `p ∈ Θ`, then `sampleAvgCriterion q n ω → Q` uniformly on `Θ`. -/
theorem uniform_tendsto_sampleAvgCriterion_of_isCompact {Ω P : Type*} [PseudoMetricSpace P]
    {Θ : Set P} {q : ℕ → Ω → P → ℝ} {B : ℕ → Ω → ℝ} {Q : P → ℝ} {ω : Ω}
    (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ)
    (hLip : ∀ k, IsLipschitzCriterionFamily Θ (q k) (B k))
    (hB_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, sampleAvgEnvelope B n ω ≤ C)
    (hpt : ∀ p ∈ Θ, Tendsto (fun n ↦ sampleAvgCriterion q n ω p) atTop (𝓝 (Q p))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ Θ, |sampleAvgCriterion q n ω p - Q p| < ε :=
  uniform_tendsto_of_lipschitz_of_dense_of_isCompact hΘ hQ Subset.rfl subset_closure
    (fun n p₁ hp₁ p₂ hp₂ ↦ (isLipschitzCriterionFamily_sampleAvgCriterion hLip n).2 ω p₁ hp₁ p₂ hp₂)
    hB_bdd hpt

end DeterministicUniformConvergence

/-! ### 3. Andrews's (1992) Almost-Sure Uniform Strong Law of Large Numbers -/

section UniformSLLN

/-- Every compact subset `Θ` of a pseudometric space admits a countable dense subset `D ⊆ Θ`. -/
private lemma exists_countable_subset_dense_of_isCompact {P : Type*} [PseudoMetricSpace P]
    {Θ : Set P} (hΘ : IsCompact Θ) :
    ∃ D : Set P, D.Countable ∧ D ⊆ Θ ∧ Θ ⊆ closure D := by
  have hnet : ∀ k : ℕ, ∃ F : Set P, F.Finite ∧ F ⊆ Θ ∧
      Θ ⊆ ⋃ c ∈ F, Metric.ball c ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
      Metric.finite_approx_of_totallyBounded hΘ.totallyBounded ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨F, hFfin, hFsub, hFcov⟩
  choose F hF_fin hF_sub hF_cov using hnet
  refine ⟨⋃ k : ℕ, F k, Set.countable_iUnion fun k ↦ (hF_fin k).countable,
    Set.iUnion_subset hF_sub, fun p hp ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hcF, hpc⟩ := Set.mem_iUnion₂.mp (hF_cov k hp)
  refine ⟨c, Set.mem_iUnion.mpr ⟨k, hcF⟩, ?_⟩
  have hlt : dist p c < ((k : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hpc
  rw [one_div] at hk
  exact hlt.trans hk

/-- **Andrews (1992) Theorem 3(b) — Almost-Sure Uniform SLLN**:
on a compact subset `Θ` of a pseudometric space `P`, if `q k` is a Lipschitz criterion family with
envelope `B k`, `Q` is continuous on `Θ`, `sampleAvgCriterion q n ω p → Q p` almost surely for each
`p ∈ Θ`, and `sampleAvgEnvelope B n ω` is almost surely eventually bounded above, then
`sampleAvgCriterion q n ω → Q` uniformly on `Θ` almost surely. -/
theorem ae_uniform_tendsto_sampleAvgCriterion {Ω P : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [PseudoMetricSpace P] {Θ : Set P} {q : ℕ → Ω → P → ℝ} {B : ℕ → Ω → ℝ} {Q : P → ℝ}
    (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ)
    (hLip : ∀ k, IsLipschitzCriterionFamily Θ (q k) (B k))
    (hpt : ∀ p ∈ Θ, ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sampleAvgCriterion q n ω p) atTop (𝓝 (Q p)))
    (hB_bdd : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ᶠ n in atTop, sampleAvgEnvelope B n ω ≤ C) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ Θ, |sampleAvgCriterion q n ω p - Q p| < ε := by
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := exists_countable_subset_dense_of_isCompact hΘ
  have hD_ae : ∀ᵐ ω ∂μ, ∀ p ∈ D, Tendsto (fun n ↦ sampleAvgCriterion q n ω p) atTop (𝓝 (Q p)) :=
    (ae_ball_iff hD_count).mpr fun p hpD ↦ hpt p (hD_sub hpD)
  filter_upwards [hD_ae, hB_bdd] with ω hωD hωB
  exact uniform_tendsto_of_lipschitz_of_dense_of_isCompact hΘ hQ hD_sub hD_dense
    (fun n p₁ hp₁ p₂ hp₂ ↦ (isLipschitzCriterionFamily_sampleAvgCriterion hLip n).2 ω p₁ hp₁ p₂ hp₂)
    hωB hωD

/-- **Pairwise-independent identically-distributed Uniform SLLN**:
if `Z : ℕ → Ω → E` are pairwise independent and identically distributed, `f : E → P → ℝ` is
Lipschitz on compact `Θ ⊆ P` with nonnegative envelope `env : E → ℝ`, `e ↦ f e p` and `env` are
measurable, and `ω ↦ f (Z 0 ω) p` (`p ∈ Θ`) and `ω ↦ env (Z 0 ω)` are `μ`-integrable, then the
sample average criterion converges almost surely uniformly on `Θ` to `p ↦ ∫ ω, f (Z 0 ω) p ∂μ`. -/
theorem ae_uniform_tendsto_sampleAvgCriterion_of_iid {Ω E P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [PseudoMetricSpace P] {Θ : Set P}
    {Z : ℕ → Ω → E} {f : E → P → ℝ} {env : E → ℝ}
    (hΘ : IsCompact Θ)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (henv_nonneg : ∀ e, 0 ≤ env e)
    (hf_lip : ∀ e, ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ, |f e p₁ - f e p₂| ≤ env e * dist p₁ p₂)
    (hf_meas : ∀ p ∈ Θ, Measurable (fun e ↦ f e p))
    (henv_meas : Measurable env)
    (hf_int : ∀ p ∈ Θ, Integrable (fun ω ↦ f (Z 0 ω) p) μ)
    (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ Θ,
      |sampleAvgCriterion (fun k ω p ↦ f (Z k ω) p) n ω p - ∫ ω', f (Z 0 ω') p ∂μ| < ε := by
  let Q : P → ℝ := fun p ↦ ∫ ω', f (Z 0 ω') p ∂μ
  let C_env : ℝ := ∫ ω', env (Z 0 ω') ∂μ
  have hQ_lip : ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ, |Q p₁ - Q p₂| ≤ C_env * dist p₁ p₂ := by
    intro p₁ hp₁ p₂ hp₂
    calc
      |Q p₁ - Q p₂|
        = |∫ ω', (f (Z 0 ω') p₁ - f (Z 0 ω') p₂) ∂μ| := by
            rw [← integral_sub (hf_int p₁ hp₁) (hf_int p₂ hp₂)]
      _ ≤ ∫ ω', |f (Z 0 ω') p₁ - f (Z 0 ω') p₂| ∂μ :=
            MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ ω', env (Z 0 ω') * dist p₁ p₂ ∂μ := by
            refine integral_mono ((hf_int p₁ hp₁).sub (hf_int p₂ hp₂)).abs
              (henv_int.mul_const (dist p₁ p₂)) fun ω' ↦ hf_lip (Z 0 ω') p₁ hp₁ p₂ hp₂
      _ = C_env * dist p₁ p₂ := integral_mul_const _ _
  have hQ_cont : ContinuousOn Q Θ := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    let L₀ : ℝ := max C_env 1
    have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_right C_env 1)
    refine ⟨ε / L₀, div_pos hε hL₀_pos, fun p' hp' hdist ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |Q p' - Q p| ≤ C_env * dist p' p := hQ_lip p' hp' p hp
      _ ≤ L₀ * dist p' p := mul_le_mul_of_nonneg_right (le_max_left C_env 1) dist_nonneg
      _ < L₀ * (ε / L₀) := mul_lt_mul_of_pos_left hdist hL₀_pos
      _ = ε := mul_div_cancel₀ ε hL₀_pos.ne'
  have hLip : ∀ k, IsLipschitzCriterionFamily Θ (fun ω p ↦ f (Z k ω) p) (fun ω ↦ env (Z k ω)) :=
    fun k ↦ ⟨fun ω ↦ henv_nonneg (Z k ω), fun ω p₁ hp₁ p₂ hp₂ ↦ hf_lip (Z k ω) p₁ hp₁ p₂ hp₂⟩
  have hpt : ∀ p ∈ Θ, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ sampleAvgCriterion (fun k ω p ↦ f (Z k ω) p) n ω p) atTop (𝓝 (Q p)) := by
    intro p hp
    have hslln := ProbabilityTheory.strong_law_ae_real (μ := μ)
      (fun k ω ↦ f (Z k ω) p) (hf_int p hp)
      (fun i j hij ↦ (hindep hij).comp (hf_meas p hp) (hf_meas p hp))
      (fun k ↦ (hident k).comp (hf_meas p hp))
    filter_upwards [hslln] with ω hω
    simpa only [sampleAvgCriterion_def, div_eq_inv_mul] using hω
  have hB_slln : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ sampleAvgEnvelope (fun k ω ↦ env (Z k ω)) n ω) atTop (𝓝 C_env) := by
    have hslln := ProbabilityTheory.strong_law_ae_real (μ := μ)
      (fun k ω ↦ env (Z k ω)) henv_int
      (fun i j hij ↦ (hindep hij).comp henv_meas henv_meas)
      (fun k ↦ (hident k).comp henv_meas)
    filter_upwards [hslln] with ω hω
    simpa only [sampleAvgEnvelope_def, div_eq_inv_mul] using hω
  have hB_bdd : ∀ᵐ ω ∂μ, ∃ C : ℝ,
      ∀ᶠ n in atTop, sampleAvgEnvelope (fun k ω ↦ env (Z k ω)) n ω ≤ C := by
    filter_upwards [hB_slln] with ω hω
    refine ⟨C_env + 1, ?_⟩
    filter_upwards [hω.eventually (gt_mem_nhds (lt_add_one C_env))] with n hn
    exact hn.le
  exact ae_uniform_tendsto_sampleAvgCriterion hΘ hQ_cont hLip hpt hB_bdd

end UniformSLLN

/-! ### 4. Regenerative Ratio Rescaling with Partial-Cycle Remainder -/

section RegenerativeRatioRescaling

/-- If `(N n : ℝ) / (n : ℝ) → c_rate > 0`, then `N n → ∞`. -/
private lemma tendsto_nat_atTop_of_div_tendsto_pos {N : ℕ → ℕ} {c_rate : ℝ} (hc : 0 < c_rate)
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) / (n : ℝ)) atTop (𝓝 c_rate)) :
    Tendsto N atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hhalf : ∀ᶠ n : ℕ in atTop, c_rate / 2 < (N n : ℝ) / (n : ℝ) :=
    hN.eventually (lt_mem_nhds (half_lt_self hc))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hhalf
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((M : ℝ) / (c_rate / 2))
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right _ _) hn))
  have hdiv : c_rate / 2 < (N n : ℝ) / (n : ℝ) := hN₁ n hn1
  have hM_lt : (M : ℝ) < (c_rate / 2) * (n : ℝ) := by
    have h1 : (M : ℝ) / (c_rate / 2) < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hn2)
    have h2 := (div_lt_iff₀ (half_pos hc)).mp h1
    linarith
  have hN_gt : (c_rate / 2) * (n : ℝ) < (N n : ℝ) := (lt_div_iff₀ hn_pos).mp hdiv
  exact Nat.cast_le.mp (hM_lt.trans hN_gt).le

/-- **Regenerative ratio rescaling with partial-cycle remainder**:
suppose `L n p = (∑ k ∈ Finset.range (N n), q k p) + R n p` on `Θ`, where `(N n : ℝ) / (n : ℝ)`
converges to a positive renewal rate `c_rate > 0`, the complete-cycle averages
`(m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, q k p` converge uniformly on `Θ` to a bounded function `Q`, and
the normalized remainder `|R n p| / (n : ℝ)` vanishes uniformly on `Θ`. Then `(n : ℝ)⁻¹ * L n p`
converges uniformly on `Θ` to `c_rate * Q p`. -/
theorem tendsto_uniform_ratio_rescaling_with_remainder {P : Type*} {Θ : Set P}
    {L : ℕ → P → ℝ} {q : ℕ → P → ℝ} {R : ℕ → P → ℝ} {N : ℕ → ℕ} {Q : P → ℝ} {c_rate : ℝ}
    (hc : 0 < c_rate)
    (hdecomp : ∀ n, ∀ p ∈ Θ, L n p = (∑ k ∈ Finset.range (N n), q k p) + R n p)
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) / (n : ℝ)) atTop (𝓝 c_rate))
    (havg : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ p ∈ Θ,
      |(m : ℝ)⁻¹ * (∑ k ∈ Finset.range m, q k p) - Q p| < ε)
    (hQ_bdd : ∃ M : ℝ, ∀ p ∈ Θ, |Q p| ≤ M)
    (hR : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |R n p| / (n : ℝ) < ε) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |(n : ℝ)⁻¹ * L n p - c_rate * Q p| < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := hQ_bdd
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hN_top : Tendsto N atTop atTop := tendsto_nat_atTop_of_div_tendsto_pos hc hN
  have havg_N : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ,
      |(N n : ℝ)⁻¹ * (∑ k ∈ Finset.range (N n), q k p) - Q p| < ε / (3 * (c_rate + 1)) :=
    hN_top.eventually (havg (ε / (3 * (c_rate + 1))) (by positivity))
  have hN_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ N n := hN_top.eventually (Filter.eventually_ge_atTop 1)
  have hn_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hN_le : ∀ᶠ n : ℕ in atTop, (N n : ℝ) / (n : ℝ) ≤ c_rate + 1 := by
    filter_upwards [hN.eventually (gt_mem_nhds (lt_add_one c_rate))] with n hn
    exact hn.le
  have hN_close : ∀ᶠ n : ℕ in atTop, |(N n : ℝ) / (n : ℝ) - c_rate| < ε / (3 * M₀) := by
    have hlim := Metric.tendsto_atTop.mp hN (ε / (3 * M₀)) (by positivity)
    filter_upwards [Filter.eventually_atTop.mpr hlim] with n hn
    simpa only [Real.dist_eq] using hn
  have hR_small : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |R n p| / (n : ℝ) < ε / 3 :=
    hR (ε / 3) (by positivity)
  filter_upwards [havg_N, hN_pos, hn_pos, hN_le, hN_close, hR_small] with
    n havg_n hNn_pos hn_one hN_ub hN_cl hRn p hp
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn_one)
  have hN_real_pos : (0 : ℝ) < (N n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hNn_pos)
  set S : ℝ := (N n : ℝ)⁻¹ * (∑ k ∈ Finset.range (N n), q k p)
  have hsum_eq : ∑ k ∈ Finset.range (N n), q k p = (N n : ℝ) * S := by
    simp only [S, mul_inv_cancel_left₀ hN_real_pos.ne']
  have hident : (n : ℝ)⁻¹ * L n p - c_rate * Q p =
      ((N n : ℝ) / (n : ℝ)) * (S - Q p) +
        ((N n : ℝ) / (n : ℝ) - c_rate) * Q p + (n : ℝ)⁻¹ * R n p := by
    rw [hdecomp n p hp, hsum_eq]
    field_simp [hn_real_pos.ne']
    ring
  have hterm1 : |((N n : ℝ) / (n : ℝ)) * (S - Q p)| < ε / 3 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    calc
      ((N n : ℝ) / (n : ℝ)) * |S - Q p|
        ≤ (c_rate + 1) * |S - Q p| := mul_le_mul_of_nonneg_right hN_ub (abs_nonneg _)
      _ < (c_rate + 1) * (ε / (3 * (c_rate + 1))) :=
          mul_lt_mul_of_pos_left (havg_n p hp) (by positivity)
      _ = ε / 3 := by field_simp [(by positivity : (0 : ℝ) < c_rate + 1).ne']
  have hterm2 : |((N n : ℝ) / (n : ℝ) - c_rate) * Q p| < ε / 3 := by
    rw [abs_mul]
    calc
      |(N n : ℝ) / (n : ℝ) - c_rate| * |Q p|
        ≤ |(N n : ℝ) / (n : ℝ) - c_rate| * M₀ :=
          mul_le_mul_of_nonneg_left ((hM p hp).trans (le_max_left M 1)) (abs_nonneg _)
      _ < (ε / (3 * M₀)) * M₀ := mul_lt_mul_of_pos_right hN_cl hM₀_pos
      _ = ε / 3 := by field_simp [hM₀_pos.ne']
  have hterm3 : |(n : ℝ)⁻¹ * R n p| < ε / 3 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_real_pos.le), ← div_eq_inv_mul]
    exact hRn p hp
  rw [hident]
  calc
    |((N n : ℝ) / (n : ℝ)) * (S - Q p) + ((N n : ℝ) / (n : ℝ) - c_rate) * Q p +
        (n : ℝ)⁻¹ * R n p|
      ≤ |((N n : ℝ) / (n : ℝ)) * (S - Q p)| + |((N n : ℝ) / (n : ℝ) - c_rate) * Q p| +
          |(n : ℝ)⁻¹ * R n p| := by
        linarith [abs_add_le (((N n : ℝ) / (n : ℝ)) * (S - Q p) +
            ((N n : ℝ) / (n : ℝ) - c_rate) * Q p) ((n : ℝ)⁻¹ * R n p),
          abs_add_le (((N n : ℝ) / (n : ℝ)) * (S - Q p)) (((N n : ℝ) / (n : ℝ) - c_rate) * Q p)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Exact complete-cycle regenerative ratio rescaling**: specialization of
`tendsto_uniform_ratio_rescaling_with_remainder` when the partial-cycle remainder vanishes
identically (`R = 0`). -/
theorem tendsto_uniform_ratio_rescaling {P : Type*} {Θ : Set P}
    {q : ℕ → P → ℝ} {N : ℕ → ℕ} {Q : P → ℝ} {c_rate : ℝ}
    (hc : 0 < c_rate)
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) / (n : ℝ)) atTop (𝓝 c_rate))
    (havg : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ p ∈ Θ,
      |(m : ℝ)⁻¹ * (∑ k ∈ Finset.range m, q k p) - Q p| < ε)
    (hQ_bdd : ∃ M : ℝ, ∀ p ∈ Θ, |Q p| ≤ M) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ,
      |(n : ℝ)⁻¹ * (∑ k ∈ Finset.range (N n), q k p) - c_rate * Q p| < ε :=
  tendsto_uniform_ratio_rescaling_with_remainder (R := fun _ _ ↦ 0) hc
    (fun _ _ _ ↦ (add_zero _).symm) hN havg hQ_bdd
    (fun ε hε ↦ Filter.Eventually.of_forall fun _ _ _ ↦ by
      simpa only [abs_zero, zero_div] using hε)

/-- **Almost-sure regenerative ratio rescaling with partial-cycle remainder**:
pathwise application of `tendsto_uniform_ratio_rescaling_with_remainder` to random criteria
`L n ω p = (∑ k ∈ Finset.range (N n ω), q k ω p) + R n ω p` with almost-sure renewal rate
`c_rate > 0`, almost-sure uniform SLLN for `sampleAvgCriterion q`, and almost-sure uniform
vanishing of `|R n ω p| / (n : ℝ)`. -/
theorem ae_uniform_tendsto_ratio_rescaling_with_remainder {Ω P : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Θ : Set P} {L : ℕ → Ω → P → ℝ} {q : ℕ → Ω → P → ℝ}
    {R : ℕ → Ω → P → ℝ} {N : ℕ → Ω → ℕ} {Q : P → ℝ} {c_rate : ℝ}
    (hc : 0 < c_rate)
    (hdecomp : ∀ᵐ ω ∂μ, ∀ n, ∀ p ∈ Θ,
      L n ω p = (∑ k ∈ Finset.range (N n ω), q k ω p) + R n ω p)
    (hN : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (N n ω : ℝ) / (n : ℝ)) atTop (𝓝 c_rate))
    (havg : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ p ∈ Θ,
      |sampleAvgCriterion q m ω p - Q p| < ε)
    (hQ_bdd : ∃ M : ℝ, ∀ p ∈ Θ, |Q p| ≤ M)
    (hR : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |R n ω p| / (n : ℝ) < ε) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |(n : ℝ)⁻¹ * L n ω p - c_rate * Q p| < ε := by
  filter_upwards [hdecomp, hN, havg, hR] with ω hω_dec hω_N hω_avg hω_R
  exact tendsto_uniform_ratio_rescaling_with_remainder hc hω_dec hω_N
    (fun ε hε ↦ by simpa only [sampleAvgCriterion_def] using hω_avg ε hε) hQ_bdd hω_R

end RegenerativeRatioRescaling

/-! ### 5. Strong Consistency of Exact and Approximate $M$-Estimators on Compact Metric Spaces -/

section StrongConsistency

section MaximizerDefinitions

variable {P : Type*}

/-- `pHat` is an **empirical maximizer** of `M : P → ℝ` on `Θ : Set P` if `pHat ∈ Θ` and
`M p ≤ M pHat` for all `p ∈ Θ`. -/
def IsEmpiricalMaximizerOn (Θ : Set P) (M : P → ℝ) (pHat : P) : Prop :=
  pHat ∈ Θ ∧ ∀ p ∈ Θ, M p ≤ M pHat

/-- Unfolding lemma for `IsEmpiricalMaximizerOn`. -/
theorem isEmpiricalMaximizerOn_def (Θ : Set P) (M : P → ℝ) (pHat : P) :
    IsEmpiricalMaximizerOn Θ M pHat = (pHat ∈ Θ ∧ ∀ p ∈ Θ, M p ≤ M pHat) :=
  rfl

/-- Characterization of `IsEmpiricalMaximizerOn`. -/
@[simp, grind =]
theorem isEmpiricalMaximizerOn_iff {Θ : Set P} {M : P → ℝ} {pHat : P} :
    IsEmpiricalMaximizerOn Θ M pHat ↔ pHat ∈ Θ ∧ ∀ p ∈ Θ, M p ≤ M pHat :=
  Iff.rfl

/-- `Q : P → ℝ` is **strictly (Kullback–Leibler) identifiable** on `Θ : Set P` at `pStar` if
`pStar ∈ Θ` and `Q p < Q pStar` for every `p ∈ Θ` with `p ≠ pStar`. -/
def IsKLIdentifiableOn (Θ : Set P) (Q : P → ℝ) (pStar : P) : Prop :=
  pStar ∈ Θ ∧ ∀ p ∈ Θ, p ≠ pStar → Q p < Q pStar

/-- Unfolding lemma for `IsKLIdentifiableOn`. -/
theorem isKLIdentifiableOn_def (Θ : Set P) (Q : P → ℝ) (pStar : P) :
    IsKLIdentifiableOn Θ Q pStar = (pStar ∈ Θ ∧ ∀ p ∈ Θ, p ≠ pStar → Q p < Q pStar) :=
  rfl

/-- Characterization of `IsKLIdentifiableOn`. -/
@[simp, grind =]
theorem isKLIdentifiableOn_iff {Θ : Set P} {Q : P → ℝ} {pStar : P} :
    IsKLIdentifiableOn Θ Q pStar ↔ pStar ∈ Θ ∧ ∀ p ∈ Θ, p ≠ pStar → Q p < Q pStar :=
  Iff.rfl

/-- Positive scalar multiplication preserves strict identifiability on `Θ`. -/
theorem isKLIdentifiableOn_const_mul_iff {Θ : Set P} {Q : P → ℝ} {pStar : P} {c : ℝ}
    (hc : 0 < c) :
    IsKLIdentifiableOn Θ (fun p ↦ c * Q p) pStar ↔ IsKLIdentifiableOn Θ Q pStar := by
  simp only [isKLIdentifiableOn_iff, mul_lt_mul_iff_right₀ hc]

/-- Adding a constant preserves strict identifiability on `Θ`. -/
theorem isKLIdentifiableOn_add_const_iff {Θ : Set P} {Q : P → ℝ} {pStar : P} (c : ℝ) :
    IsKLIdentifiableOn Θ (fun p ↦ Q p + c) pStar ↔ IsKLIdentifiableOn Θ Q pStar := by
  simp only [isKLIdentifiableOn_iff, add_lt_add_iff_right]

end MaximizerDefinitions

/-- **Bridge to `MEstimator.IsWellSeparatedMaximizer`**: on a compact subset `Θ` of a metric
space `P`, a continuous strictly identifiable criterion `Q` restricts to a well-separated maximizer
on the compact subtype `Θ`. -/
theorem isWellSeparatedMaximizer_subtype_of_isKLIdentifiableOn {P : Type*} [MetricSpace P]
    {Θ : Set P} {Q : P → ℝ} {pStar : P}
    (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ) (hident : IsKLIdentifiableOn Θ Q pStar) :
    IsWellSeparatedMaximizer (fun x : Θ ↦ Q x.val) ⟨pStar, hident.1⟩ := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ
  exact isWellSeparatedMaximizer_of_compact hQ.domRestrict.upperSemicontinuous fun x hx ↦
    hident.2 x.val x.property (fun heq ↦ hx (Subtype.ext heq))

/-- **Compactness separation gap**: if `Q` is continuous and strictly identifiable at `pStar` on a
compact metric subset `Θ`, then every exterior shell `{p ∈ Θ | ε ≤ dist p pStar}` (`ε > 0`) admits
a strictly positive criterion gap `δ > 0`. -/
theorem exists_gap_of_isKLIdentifiableOn {P : Type*} [MetricSpace P] {Θ : Set P} {Q : P → ℝ}
    {pStar : P} (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ)
    (hident : IsKLIdentifiableOn Θ Q pStar) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ Θ, ε ≤ dist p pStar → Q p ≤ Q pStar - δ := by
  obtain ⟨δ, hδ, hsep⟩ :=
    (isWellSeparatedMaximizer_iff.mp
      (isWellSeparatedMaximizer_subtype_of_isKLIdentifiableOn hΘ hQ hident)) ε hε
  exact ⟨δ, hδ, fun p hp hdist ↦ hsep ⟨p, hp⟩ hdist⟩

/-- **Deterministic consistency of $o(1)$-approximate $M$-estimators**:
if `M n → Q` uniformly on compact `Θ`, `Q` is continuous and strictly identifiable at `pStar`, and
`pHat n ∈ Θ` eventually satisfies `M n pStar - η n ≤ M n (pHat n)` with `η n → 0`, then
`pHat n → pStar`. -/
theorem tendsto_of_uniform_tendsto_of_approx_maximizer {P : Type*} [MetricSpace P]
    {Θ : Set P} {M : ℕ → P → ℝ} {Q : P → ℝ} {pStar : P} {pHat : ℕ → P} {η : ℕ → ℝ}
    (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ) (hident : IsKLIdentifiableOn Θ Q pStar)
    (hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |M n p - Q p| < ε)
    (hmem : ∀ᶠ n : ℕ in atTop, pHat n ∈ Θ)
    (hη : Tendsto η atTop (𝓝 0))
    (happrox : ∀ᶠ n : ℕ in atTop, M n pStar - η n ≤ M n (pHat n)) :
    Tendsto pHat atTop (𝓝 pStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hgap⟩ := exists_gap_of_isKLIdentifiableOn hΘ hQ hident hε
  have hη_small : ∀ᶠ n : ℕ in atTop, |η n| < δ / 3 := by
    have hlim := Metric.tendsto_atTop.mp hη (δ / 3) (by positivity)
    filter_upwards [Filter.eventually_atTop.mpr hlim] with n hn
    simpa only [Real.dist_eq, sub_zero] using hn
  have hev : ∀ᶠ n : ℕ in atTop, dist (pHat n) pStar < ε := by
    filter_upwards [hunif (δ / 3) (by positivity), hmem, hη_small, happrox] with
      n hunif_n hmem_n hη_n happrox_n
    by_contra hnot
    push Not at hnot
    have h1 : Q (pHat n) ≤ Q pStar - δ := hgap (pHat n) hmem_n hnot
    have h2 : |M n (pHat n) - Q (pHat n)| < δ / 3 := hunif_n (pHat n) hmem_n
    have h3 : |M n pStar - Q pStar| < δ / 3 := hunif_n pStar hident.1
    have h4 : η n < δ / 3 := (le_abs_self (η n)).trans_lt hη_n
    linarith [(abs_lt.mp h2).2, (abs_lt.mp h3).1]
  exact Filter.eventually_atTop.mp hev

/-- **Deterministic consistency of exact $M$-estimators**:
if `M n → Q` uniformly on compact `Θ`, `Q` is continuous and strictly identifiable at `pStar`, and
`pHat n` is eventually an empirical maximizer of `M n` on `Θ`, then `pHat n → pStar`. -/
theorem tendsto_of_uniform_tendsto_of_isEmpiricalMaximizerOn {P : Type*} [MetricSpace P]
    {Θ : Set P} {M : ℕ → P → ℝ} {Q : P → ℝ} {pStar : P} {pHat : ℕ → P}
    (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ) (hident : IsKLIdentifiableOn Θ Q pStar)
    (hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |M n p - Q p| < ε)
    (hmax : ∀ᶠ n : ℕ in atTop, IsEmpiricalMaximizerOn Θ (M n) (pHat n)) :
    Tendsto pHat atTop (𝓝 pStar) :=
  tendsto_of_uniform_tendsto_of_approx_maximizer (η := fun _ ↦ 0) hΘ hQ hident hunif
    (hmax.mono fun _ h ↦ h.1) tendsto_const_nhds
    (hmax.mono fun _ h ↦ by simpa only [sub_zero] using h.2 pStar hident.1)

/-- **Almost-sure strong consistency of $o(1)$-approximate $M$-estimators**:
pathwise application of `tendsto_of_uniform_tendsto_of_approx_maximizer` under almost-sure uniform
convergence of random criteria `M n ω` to `Q` on compact `Θ`. -/
theorem ae_tendsto_of_ae_uniform_tendsto_of_approx_maximizer {Ω P : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MetricSpace P] {Θ : Set P} {M : ℕ → Ω → P → ℝ} {Q : P → ℝ} {pStar : P}
    {pHat : ℕ → Ω → P} {η : ℕ → Ω → ℝ}
    (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ) (hident : IsKLIdentifiableOn Θ Q pStar)
    (hunif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |M n ω p - Q p| < ε)
    (hmem : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, pHat n ω ∈ Θ)
    (hη : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ η n ω) atTop (𝓝 0))
    (happrox : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, M n ω pStar - η n ω ≤ M n ω (pHat n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ pHat n ω) atTop (𝓝 pStar) := by
  filter_upwards [hunif, hmem, hη, happrox] with ω hω_unif hω_mem hω_η hω_approx
  exact tendsto_of_uniform_tendsto_of_approx_maximizer hΘ hQ hident hω_unif hω_mem hω_η hω_approx

/-- **Almost-sure strong consistency of exact $M$-estimators**:
pathwise application of `tendsto_of_uniform_tendsto_of_isEmpiricalMaximizerOn` under almost-sure
uniform convergence of random criteria `M n ω` to `Q` on compact `Θ`. -/
theorem ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn {Ω P : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [MetricSpace P] {Θ : Set P} {M : ℕ → Ω → P → ℝ}
    {Q : P → ℝ} {pStar : P} {pHat : ℕ → Ω → P}
    (hΘ : IsCompact Θ) (hQ : ContinuousOn Q Θ) (hident : IsKLIdentifiableOn Θ Q pStar)
    (hunif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |M n ω p - Q p| < ε)
    (hmax : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, IsEmpiricalMaximizerOn Θ (M n ω) (pHat n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ pHat n ω) atTop (𝓝 pStar) := by
  filter_upwards [hunif, hmax] with ω hω_unif hω_max
  exact tendsto_of_uniform_tendsto_of_isEmpiricalMaximizerOn hΘ hQ hident hω_unif hω_max

end StrongConsistency

/-! ### 6. Non-Vacuity and Active Strong-Consistency Witnesses -/

section Witnesses

/-- Positive and negative non-vacuity witnesses for `IsLipschitzCriterionFamily` on the nontrivial
compact interval `[0, 2] ⊆ ℝ`. -/
theorem exists_isLipschitzCriterionFamily_witnesses :
    (∃ (q : ℝ → ℝ → ℝ) (B : ℝ → ℝ), IsLipschitzCriterionFamily (Set.Icc (0 : ℝ) 2) q B) ∧
      (∃ (q : ℝ → ℝ → ℝ) (B : ℝ → ℝ), ¬ IsLipschitzCriterionFamily (Set.Icc (0 : ℝ) 2) q B) := by
  refine ⟨⟨fun ω p ↦ |ω| * p, fun ω ↦ |ω|, fun ω ↦ abs_nonneg ω, fun ω p₁ _ p₂ _ ↦ ?_⟩,
    ⟨fun _ p ↦ p, fun _ ↦ 0, fun h ↦ ?_⟩⟩
  · rw [← mul_sub, abs_mul, abs_abs, Real.dist_eq]
  · have hbound := h.2 0 1 (by norm_num) 0 (by norm_num)
    simp only [sub_zero, abs_one, zero_mul] at hbound
    linarith

/-- Positive and negative non-vacuity witnesses for `IsEmpiricalMaximizerOn` and
`IsKLIdentifiableOn` on the nontrivial compact interval `[0, 2] ⊆ ℝ`. -/
theorem exists_isEmpiricalMaximizerOn_and_isKLIdentifiableOn_witnesses :
    (∃ (M : ℝ → ℝ) (p : ℝ), IsEmpiricalMaximizerOn (Set.Icc (0 : ℝ) 2) M p) ∧
      (∃ (M : ℝ → ℝ) (p : ℝ), ¬ IsEmpiricalMaximizerOn (Set.Icc (0 : ℝ) 2) M p) ∧
      (∃ (Q : ℝ → ℝ) (p : ℝ), IsKLIdentifiableOn (Set.Icc (0 : ℝ) 2) Q p) ∧
      (∃ (Q : ℝ → ℝ) (p : ℝ), ¬ IsKLIdentifiableOn (Set.Icc (0 : ℝ) 2) Q p) := by
  refine ⟨⟨fun p ↦ -(p - 1) ^ 2, 1, by norm_num, fun p _ ↦ by nlinarith [sq_nonneg (p - 1)]⟩,
    ⟨fun p ↦ -(p - 1) ^ 2, 0, fun h ↦ ?_⟩,
    ⟨fun p ↦ -(p - 1) ^ 2, 1, by norm_num, fun p _ hne ↦ ?_⟩,
    ⟨fun _ ↦ 0, 1, fun h ↦ ?_⟩⟩
  · have hle := h.2 1 (by norm_num)
    norm_num at hle
  · have hpos : 0 < (p - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith
  · have hlt := h.2 0 (by norm_num) (by norm_num)
    exact lt_irrefl 0 hlt

/-- Active nontrivial strong-consistency witness on `[0, 2] ⊆ ℝ`: the shifted quadratic criteria
`M n p = -(p - (1 + (n + 1)⁻¹)) ^ 2` converge uniformly on `[0, 2]` to `Q p = -(p - 1) ^ 2`, each
has a unique empirical maximizer `pHat n = 1 + (n + 1)⁻¹ ∈ [0, 2]` strictly distinct from `1`, and
`tendsto_of_uniform_tendsto_of_isEmpiricalMaximizerOn` yields `pHat n → 1`. -/
theorem exists_mEstimator_strong_consistency_witness :
    ∃ (Θ : Set ℝ) (M : ℕ → ℝ → ℝ) (Q : ℝ → ℝ) (pStar : ℝ) (pHat : ℕ → ℝ),
      IsCompact Θ ∧ ContinuousOn Q Θ ∧ IsKLIdentifiableOn Θ Q pStar ∧
        (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |M n p - Q p| < ε) ∧
        (∀ n, IsEmpiricalMaximizerOn Θ (M n) (pHat n)) ∧
        (∀ n, pHat n ≠ pStar) ∧
        Tendsto pHat atTop (𝓝 pStar) := by
  let Θ : Set ℝ := Set.Icc (0 : ℝ) 2
  let Q : ℝ → ℝ := fun p ↦ -(p - 1) ^ 2
  let pHat : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
  let M : ℕ → ℝ → ℝ := fun n p ↦ -(p - pHat n) ^ 2
  have hΘ : IsCompact Θ := isCompact_Icc
  have hQ : ContinuousOn Q Θ := ((continuous_id.sub continuous_const).pow 2).neg.continuousOn
  have hident : IsKLIdentifiableOn Θ Q 1 := by
    refine ⟨by norm_num [Θ], fun p _ hne ↦ ?_⟩
    have hpos : 0 < (p - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    change -(p - 1) ^ 2 < -((1 : ℝ) - 1) ^ 2
    linarith
  have hmax : ∀ n, IsEmpiricalMaximizerOn Θ (M n) (pHat n) := fun n ↦ by
    have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨⟨by linarith, by linarith⟩, fun p _ ↦ ?_⟩
    change -(p - pHat n) ^ 2 ≤ -(pHat n - pHat n) ^ 2
    nlinarith [sq_nonneg (p - pHat n)]
  have hunif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ Θ, |M n p - Q p| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
    have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hdiff : M n p - Q p = ((n : ℝ) + 1)⁻¹ * (2 * (p - 1) - ((n : ℝ) + 1)⁻¹) := by
      simp only [M, Q, pHat]
      ring
    have hfac : |2 * (p - 1) - ((n : ℝ) + 1)⁻¹| ≤ 3 := by
      have hp0 : 0 ≤ p := hp.1
      have hp2 : p ≤ 2 := hp.2
      rw [abs_le]
      constructor <;> linarith
    have hlt : ((n : ℝ) + 1)⁻¹ * 3 < ε := by
      have hgt : 3 / ε < (n : ℝ) + 1 := by
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hmul : 3 < ((n : ℝ) + 1) * ε := by
        have h := (div_lt_iff₀ hε).mp hgt
        linarith
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc
        ((n : ℝ) + 1)⁻¹ * 3 = 3 / ((n : ℝ) + 1) := by rw [div_eq_inv_mul]
        _ < ε := (div_lt_iff₀ hpos).mpr (by linarith)
    rw [hdiff, abs_mul, abs_of_pos hinv_pos]
    exact (mul_le_mul_of_nonneg_left hfac hinv_pos.le).trans_lt hlt
  have hne : ∀ n, pHat n ≠ 1 := fun n ↦ by
    have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    simp only [pHat]
    linarith
  exact ⟨Θ, M, Q, 1, pHat, hΘ, hQ, hident, hunif, hmax, hne,
    tendsto_of_uniform_tendsto_of_isEmpiricalMaximizerOn hΘ hQ hident hunif
      (Filter.Eventually.of_forall hmax)⟩

end Witnesses

end ProbabilityTheory
