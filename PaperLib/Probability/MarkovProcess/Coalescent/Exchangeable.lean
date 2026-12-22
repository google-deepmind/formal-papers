module

public import PaperLib.Probability.MarkovProcess.Coalescent.JumpPathLaw
public import TauCeti.Probability.Distributions.Beta.Uniform

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Exchangeable Coalescents: Continuous-Time $\Lambda$-Coalescents and Discrete $\Xi$-Coalescents

This module establishes the Pitman–Sagitov continuous-time $\Lambda$-coalescent family on
`SkorokhodSpace (FinPartition n)` (Pitman 1999; Sagitov 1999) together with canonical discrete-time
exchangeable coalescent families on `ℕ → FinPartition n` (Möhle–Sagitov 2001; Möhle 2010):

* **Continuous-time $\Lambda$-coalescents**: `ProbabilityTheory.lambdaMergerRate`,
  `ProbabilityTheory.lambdaOffDiagRate`, `ProbabilityTheory.lambdaCoalescentGenerator`,
  `ProbabilityTheory.isMarkovGenerator_lambdaCoalescentGenerator`,
  `ProbabilityTheory.lambdaCoalescentLaw`, with canonical specializations
  `ProbabilityTheory.kingmanCoalescentLaw` ($\Lambda = \delta_0$),
  `ProbabilityTheory.betaCoalescentLaw` ($\Lambda = \mathrm{Beta}(2 - \alpha, \alpha)$),
  `ProbabilityTheory.bolthausenSznitmanCoalescentLaw` ($\Lambda = \mathrm{Unif}[0, 1]$), and
  `ProbabilityTheory.starShapedContinuousCoalescentLaw` ($\Lambda = \delta_1$).
* **Discrete-time exchangeable coalescent families**:
  `ProbabilityTheory.starShapedPhi`, `ProbabilityTheory.isCoalescentProbFamily_starShapedPhi`,
  `ProbabilityTheory.starShapedDiscreteCoalescentLaw`,
  `ProbabilityTheory.poissonDirichletZeroPhi`,
  `ProbabilityTheory.isCoalescentProbFamily_poissonDirichletZeroPhi`, and
  `ProbabilityTheory.poissonDirichletZeroDiscreteCoalescentLaw` ($\mathrm{PD}(\alpha, 0)$).

## Main declarations

* `ProbabilityTheory.lambdaMergerRate`, `ProbabilityTheory.lambdaOffDiagRate`,
  `ProbabilityTheory.lambdaCoalescentGenerator`,
  `ProbabilityTheory.isMarkovGenerator_lambdaCoalescentGenerator`,
  `ProbabilityTheory.lambdaCoalescentLaw`: Pitman–Sagitov $\Lambda$-coalescent generator and
  path law on `SkorokhodSpace (FinPartition n)`.
* `ProbabilityTheory.kingmanCoalescentLaw`, `ProbabilityTheory.betaCoalescentLaw`,
  `ProbabilityTheory.bolthausenSznitmanCoalescentLaw`,
  `ProbabilityTheory.starShapedContinuousCoalescentLaw`: Kingman, $\mathrm{Beta}(2-\alpha,\alpha)$,
  Bolthausen–Sznitman, and continuous-time star-shaped coalescent laws.
* `ProbabilityTheory.starShapedPhi`, `ProbabilityTheory.starShapedDiscreteCoalescentLaw`,
  `ProbabilityTheory.poissonDirichletZeroPhi`,
  `ProbabilityTheory.poissonDirichletZeroDiscreteCoalescentLaw`: discrete-time star-shaped and
  two-parameter Poisson–Dirichlet $\mathrm{PD}(\alpha, 0)$ coalescents.

## Formalization notes

None.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Continuous-time $\Lambda$-coalescents (Pitman 1999; Sagitov 1999) -/

section LambdaCoalescent

/-- Pitman–Sagitov $\Lambda$-coalescent block-merger rate $\lambda_{b, k}$ for a finite measure
`Λ` on `ℝ` (supported on `[0, 1]`): when `2 ≤ k ≤ b`, any `k`-tuple among `b` active blocks merges
at rate `∫ x ∈ [0, 1], x ^ (k - 2) * (1 - x) ^ (b - k) ∂Λ`; otherwise the rate is `0`. -/
noncomputable def lambdaMergerRate (Λ : Measure ℝ) (b k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k ≤ b then
    ∫ x in Icc (0 : ℝ) 1, x ^ (k - 2) * (1 - x) ^ (b - k) ∂Λ
  else 0

/-- Definitional formula for `ProbabilityTheory.lambdaMergerRate`. -/
lemma lambdaMergerRate_def (Λ : Measure ℝ) (b k : ℕ) :
    lambdaMergerRate Λ b k =
      if 2 ≤ k ∧ k ≤ b then
        ∫ x in Icc (0 : ℝ) 1, x ^ (k - 2) * (1 - x) ^ (b - k) ∂Λ
      else 0 := rfl

/-- Nonnegativity of `lambdaMergerRate Λ b k` for every measure `Λ`. -/
theorem lambdaMergerRate_nonneg (Λ : Measure ℝ) (b k : ℕ) :
    0 ≤ lambdaMergerRate Λ b k := by
  rw [lambdaMergerRate_def]
  split_ifs
  · refine setIntegral_nonneg measurableSet_Icc fun x hx ↦ ?_
    exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  · exact le_rfl

/-- Transition rate `q_{π, π'}` between distinct partitions `π, π' : FinPartition n` in the
continuous-time $\Lambda$-coalescent: if `π ≤ π'` consists of a single merger of `k ≥ 2` blocks of
`π` (so `π'.numBlocks + k = π.numBlocks + 1`), the rate is `lambdaMergerRate Λ π.numBlocks k`;
otherwise `0`. -/
noncomputable def lambdaOffDiagRate (Λ : Measure ℝ) {n : ℕ} (π π' : FinPartition n) : ℝ := by
  classical
  exact if π < π' ∧ π.numBlocks + 1 - π'.numBlocks ≥ 2 ∧
      ∃ i₀ : Fin π'.numBlocks, FinPartition.mergerSizes π π' i₀ =
        π.numBlocks + 1 - π'.numBlocks ∧
        ∀ i : Fin π'.numBlocks, i ≠ i₀ → FinPartition.mergerSizes π π' i = 1 then
    lambdaMergerRate Λ π.numBlocks (π.numBlocks + 1 - π'.numBlocks)
  else 0

/-- Generator matrix `Q : Matrix (FinPartition n) (FinPartition n) ℝ` of the continuous-time
$n$-$\Lambda$-coalescent. -/
noncomputable def lambdaCoalescentGenerator (Λ : Measure ℝ) (n : ℕ) :
    Matrix (FinPartition n) (FinPartition n) ℝ :=
  jumpRateMatrix (lambdaOffDiagRate Λ (n := n))

/-- Every $\Lambda$-coalescent generator is a conservative Markov generator
(`IsMarkovGenerator`). -/
theorem isMarkovGenerator_lambdaCoalescentGenerator (Λ : Measure ℝ) (n : ℕ) :
    (lambdaCoalescentGenerator Λ n).IsMarkovGenerator := by
  rw [lambdaCoalescentGenerator, Matrix.isMarkovGenerator_jumpRateMatrix_iff,
    hasNonnegOffDiag_iff]
  intro π π' _
  dsimp only [lambdaOffDiagRate]
  split_ifs
  · exact lambdaMergerRate_nonneg Λ _ _
  · exact le_rfl

/-- Off-diagonal entry of `lambdaCoalescentGenerator` when `π ≠ π'`. -/
theorem lambdaCoalescentGenerator_of_ne (Λ : Measure ℝ) {n : ℕ}
    {π π' : FinPartition n} (h : π ≠ π') :
    lambdaCoalescentGenerator Λ n π π' = lambdaOffDiagRate Λ π π' :=
  jumpRateMatrix_of_ne _ h

/-- Path law of the continuous-time $n$-$\Lambda$-coalescent on `SkorokhodSpace (FinPartition n)`,
started from the singleton partition `⊥ : FinPartition n`. -/
noncomputable def lambdaCoalescentLaw (Λ : Measure ℝ) (n : ℕ) :
    Measure (SkorokhodSpace (FinPartition n)) :=
  ctmcPathLaw (lambdaCoalescentGenerator Λ n)
    (isMarkovGenerator_lambdaCoalescentGenerator Λ n) ⊥

/-- `lambdaCoalescentLaw Λ n` is a probability measure on `SkorokhodSpace (FinPartition n)`. -/
instance instIsProbabilityMeasureLambdaCoalescentLaw (Λ : Measure ℝ) (n : ℕ) :
    IsProbabilityMeasure (lambdaCoalescentLaw Λ n) := by
  dsimp only [lambdaCoalescentLaw]
  infer_instance

/-- At `t = 0`, `lambdaCoalescentLaw Λ n` starts at `⊥`. -/
@[simp]
theorem lambdaCoalescentLaw_map_eval_zero (Λ : Measure ℝ) (n : ℕ) :
    (lambdaCoalescentLaw Λ n).map (fun x ↦ x 0) = Measure.dirac ⊥ :=
  ctmcPathLaw_map_eval_zero _ _ _

/-- **Kingman's $n$-coalescent** ($\Lambda = \delta_0$) on `SkorokhodSpace (FinPartition n)`. -/
noncomputable def kingmanCoalescentLaw (n : ℕ) :
    Measure (SkorokhodSpace (FinPartition n)) :=
  lambdaCoalescentLaw (Measure.dirac 0) n

/-- `kingmanCoalescentLaw n` is a probability measure on `SkorokhodSpace (FinPartition n)`. -/
instance instIsProbabilityMeasureKingmanCoalescentLaw (n : ℕ) :
    IsProbabilityMeasure (kingmanCoalescentLaw n) := by
  dsimp only [kingmanCoalescentLaw]; infer_instance

/-- Exact merger rates of Kingman's coalescent: $\lambda_{b, 2} = 1$ for $b \ge 2$ and
$\lambda_{b, k} = 0$ for $k \ge 3$. -/
theorem lambdaMergerRate_dirac_zero (b k : ℕ) (hb : 2 ≤ b) :
    lambdaMergerRate (Measure.dirac 0) b k = if k = 2 then 1 else 0 := by
  rw [lambdaMergerRate_def]
  have hrest : (Measure.dirac (0 : ℝ)).restrict (Icc 0 1) = Measure.dirac 0 := by
    classical
    rw [restrict_dirac' measurableSet_Icc]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨le_rfl, zero_le_one⟩)
  split_ifs with h1 h2
  · subst h2
    rw [hrest, integral_dirac]
    norm_num
  · have hk3 : k - 2 ≠ 0 := by omega
    rw [hrest, integral_dirac, zero_pow hk3, zero_mul]
  · omega
  · rfl

/-- **Beta$(2 - \alpha, \alpha)$ $n$-coalescent** ($\alpha \in (0, 2)$) on
`SkorokhodSpace (FinPartition n)`. -/
noncomputable def betaCoalescentLaw (α : ℝ) (n : ℕ) :
    Measure (SkorokhodSpace (FinPartition n)) :=
  lambdaCoalescentLaw (betaMeasure (2 - α) α) n

/-- `betaCoalescentLaw α n` is a probability measure on `SkorokhodSpace (FinPartition n)`. -/
instance instIsProbabilityMeasureBetaCoalescentLaw (α : ℝ) (n : ℕ) :
    IsProbabilityMeasure (betaCoalescentLaw α n) := by
  dsimp only [betaCoalescentLaw]; infer_instance

/-- Exact merger rates of the $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent for
$\alpha \in (0, 2)$ and $2 \le k \le b$:
$\lambda_{b, k} = \mathrm{B}(k - \alpha, b - k + \alpha) / \mathrm{B}(2 - \alpha, \alpha)$. -/
theorem lambdaMergerRate_betaMeasure {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {b k : ℕ} (hk : 2 ≤ k) (hkb : k ≤ b) :
    lambdaMergerRate (betaMeasure (2 - α) α) b k =
      beta ((k : ℝ) - α) ((b : ℝ) - (k : ℝ) + α) / beta (2 - α) α := by
  rw [lambdaMergerRate_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, hkb⟩)]
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have hrest : (betaMeasure (2 - α) α).restrict (Icc 0 1) = betaMeasure (2 - α) α :=
    Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_mem_Icc_betaMeasure (2 - α) α)
  rw [hrest]
  have hfun : ∀ᵐ x ∂betaMeasure (2 - α) α,
      x ^ (k - 2) * (1 - x) ^ (b - k) =
        x ^ ((k - 2 : ℕ) : ℝ) * (1 - x) ^ ((b - k : ℕ) : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure (2 - α) α] with x _
    rw [Real.rpow_natCast, Real.rpow_natCast]
  rw [integral_congr_ae hfun]
  have hq : 0 < (2 - α) + ((k - 2 : ℕ) : ℝ) := by positivity
  have hs : 0 < α + ((b - k : ℕ) : ℝ) := by positivity
  rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure h2α hα0 hq hs]
  have hk_cast : (2 - α) + ((k - 2 : ℕ) : ℝ) = (k : ℝ) - α := by
    rw [Nat.cast_sub hk]; push_cast; ring
  have hb_cast : α + ((b - k : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) + α := by
    rw [Nat.cast_sub hkb]; ring
  rw [hk_cast, hb_cast]

/-- **Bolthausen–Sznitman $n$-coalescent** ($\Lambda = \mathrm{Unif}[0, 1] = \mathrm{Beta}(1, 1)$)
on `SkorokhodSpace (FinPartition n)`. -/
noncomputable def bolthausenSznitmanCoalescentLaw (n : ℕ) :
    Measure (SkorokhodSpace (FinPartition n)) :=
  lambdaCoalescentLaw (TauCeti.Probability.uniformMeasure 0 1) n

/-- `bolthausenSznitmanCoalescentLaw n` is a probability measure on
`SkorokhodSpace (FinPartition n)`. -/
instance instIsProbabilityMeasureBolthausenSznitmanCoalescentLaw (n : ℕ) :
    IsProbabilityMeasure (bolthausenSznitmanCoalescentLaw n) := by
  dsimp only [bolthausenSznitmanCoalescentLaw]; infer_instance

/-- The $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent at $\alpha = 1$ coincides identically with
the Bolthausen–Sznitman coalescent. -/
theorem betaCoalescentLaw_one_eq_bolthausenSznitman (n : ℕ) :
    betaCoalescentLaw 1 n = bolthausenSznitmanCoalescentLaw n := by
  simp [betaCoalescentLaw, bolthausenSznitmanCoalescentLaw,
    show (2 : ℝ) - 1 = 1 by norm_num, TauCeti.Probability.betaMeasure_one_one]

/-- Exact merger rates of the Bolthausen–Sznitman coalescent for $2 \le k \le b$:
$\lambda_{b, k} = \frac{(k - 2)!\,(b - k)!}{(b - 1)!}$. -/
theorem lambdaMergerRate_bolthausenSznitman {b k : ℕ} (hk : 2 ≤ k) (hkb : k ≤ b) :
    lambdaMergerRate (TauCeti.Probability.uniformMeasure 0 1) b k =
      ((k - 2).factorial * (b - k).factorial : ℝ) / ((b - 1).factorial : ℝ) := by
  rw [← TauCeti.Probability.betaMeasure_one_one,
    show (betaMeasure 1 1) = betaMeasure (2 - 1) 1 by norm_num,
    lambdaMergerRate_betaMeasure zero_lt_one (by norm_num) hk hkb]
  have hb1 : 1 ≤ b := by omega
  have h1 : (k : ℝ) - 1 = ((k - 2 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hk]; push_cast; ring
  have h2 : (b : ℝ) - (k : ℝ) + 1 = ((b - k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hkb]
  have hsum : ((k - 2 : ℕ) : ℝ) + 1 + (((b - k : ℕ) : ℝ) + 1) = ((b - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hk, Nat.cast_sub hkb, Nat.cast_sub hb1]; push_cast; ring
  have hbeta11 : beta (2 - 1) 1 = 1 := by
    norm_num [beta, Real.Gamma_one, Real.Gamma_two]
  rw [hbeta11, div_one, beta, h1, h2, hsum, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- **Continuous-time star-shaped $n$-coalescent** ($\Lambda = \delta_1$) on
`SkorokhodSpace (FinPartition n)`. -/
noncomputable def starShapedContinuousCoalescentLaw (n : ℕ) :
    Measure (SkorokhodSpace (FinPartition n)) :=
  lambdaCoalescentLaw (Measure.dirac 1) n

/-- `starShapedContinuousCoalescentLaw n` is a probability measure on
`SkorokhodSpace (FinPartition n)`. -/
instance instIsProbabilityMeasureStarShapedContinuousCoalescentLaw (n : ℕ) :
    IsProbabilityMeasure (starShapedContinuousCoalescentLaw n) := by
  dsimp only [starShapedContinuousCoalescentLaw]; infer_instance

end LambdaCoalescent

/-! ### 2. Discrete-time star-shaped and Poisson–Dirichlet $\mathrm{PD}(\alpha, 0)$ coalescents -/

section DiscreteExchangeableCoalescents

/-- Collision probability family of the **discrete-time star-shaped coalescent**: every active
lineage merges into a single ancestral block in one generation (`Φ 1 k = 1` for `k 0 ≥ 1`,
`Φ 0 k = 1` by empty-sample normalization, and `0` for `j ≥ 2`). -/
def starShapedPhi (j : ℕ) (k : Fin j → ℕ) : ℝ :=
  if j = 0 then 1
  else if h : j = 1 then
    if 1 ≤ k ⟨0, by omega⟩ then 1 else 0
  else 0

/-- Definitional formula for `ProbabilityTheory.starShapedPhi`. -/
lemma starShapedPhi_def (j : ℕ) (k : Fin j → ℕ) :
    starShapedPhi j k =
      if j = 0 then 1
      else if h : j = 1 then
        if 1 ≤ k ⟨0, by omega⟩ then 1 else 0
      else 0 := rfl

/-- Evaluation of `starShapedPhi` at `j = 1` when `1 ≤ k 0`. -/
@[simp]
lemma starShapedPhi_one {k : Fin 1 → ℕ} (hk : 1 ≤ k 0) :
    starShapedPhi 1 k = 1 := by
  simp [starShapedPhi, hk]

/-- Evaluation of `starShapedPhi` for `j ≥ 2`: simultaneous multiple mergers have probability
`0`. -/
@[simp]
lemma starShapedPhi_of_two_le {j : ℕ} (hj : 2 ≤ j) (k : Fin j → ℕ) :
    starShapedPhi j k = 0 := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  simp [starShapedPhi, h0, h1]

/-- `starShapedPhi` is a consistent coalescent probability family. -/
theorem isCoalescentProbFamily_starShapedPhi : IsCoalescentProbFamily starShapedPhi where
  nonneg j k _ := by
    dsimp only [starShapedPhi]
    split_ifs <;> norm_num
  unit := by simp [starShapedPhi]
  perm j σ k := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [starShapedPhi]
    · by_cases hj1 : j = 1
      · subst hj1
        have hcomp : k ∘ σ = k := funext fun i ↦ congrArg k (Subsingleton.elim (σ i) i)
        rw [hcomp]
      · simp [starShapedPhi, hj0, hj1]
  consistent j k hk := by
    rcases eq_or_ne j 0 with rfl | hj0
    · have hsnoc : Fin.snoc (α := fun _ ↦ ℕ) k 1 0 = 1 := rfl
      change starShapedPhi 0 k = starShapedPhi 1 (Fin.snoc k 1) +
        ∑ i : Fin 0, starShapedPhi 0 (Function.update k i (k i + 1))
      rw [starShapedPhi_one hsnoc.ge]
      simp [starShapedPhi]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [Fin.sum_univ_one, starShapedPhi_of_two_le le_rfl, zero_add,
          starShapedPhi_one (hk 0), starShapedPhi_one (by simp)]
      · have hj2 : 2 ≤ j := by omega
        rw [starShapedPhi_of_two_le hj2, starShapedPhi_of_two_le (by omega),
          Finset.sum_eq_zero (fun i _ ↦ starShapedPhi_of_two_le hj2 _), add_zero]

/-- Path law of the **discrete-time star-shaped $n$-coalescent** on `ℕ → FinPartition n`
($n \ge 1$). -/
noncomputable def starShapedDiscreteCoalescentLaw (n : ℕ) (hn : 1 ≤ n) :
    Measure (ℕ → FinPartition n) :=
  discreteCoalescentLaw starShapedPhi isCoalescentProbFamily_starShapedPhi n hn

/-- `starShapedDiscreteCoalescentLaw n hn` is a probability measure on `ℕ → FinPartition n`. -/
instance instIsProbabilityMeasureStarShapedDiscreteCoalescentLaw (n : ℕ) (hn : 1 ≤ n) :
    IsProbabilityMeasure (starShapedDiscreteCoalescentLaw n hn) := by
  dsimp only [starShapedDiscreteCoalescentLaw]; infer_instance

/-- Collision probability family of the **discrete-time Poisson–Dirichlet $\mathrm{PD}(\alpha, 0)$
coalescent** (Pitman's $(\alpha, 0)$ exchangeable partition probability function,
$\alpha \in (0, 1)$): for $j \ge 1$ and $k_1, \dots, k_j \ge 1$ with $n = k_1 + \dots + k_j$,
$$\Phi_j(k_1, \dots, k_j) = \alpha^{j - 1} \frac{\Gamma(j)}{\Gamma(n)}
  \prod_{i=1}^j \frac{\Gamma(k_i - \alpha)}{\Gamma(1 - \alpha)}.$$ -/
noncomputable def poissonDirichletZeroPhi (α : ℝ) (j : ℕ) (k : Fin j → ℕ) : ℝ :=
  if j = 0 then 1
  else if ∀ i : Fin j, 1 ≤ k i then
    α ^ (j - 1) * (Real.Gamma (j : ℝ) / Real.Gamma (∑ i : Fin j, (k i : ℝ))) *
      ∏ i : Fin j, (Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α))
  else 0

/-- Definitional formula for `ProbabilityTheory.poissonDirichletZeroPhi`. -/
lemma poissonDirichletZeroPhi_def (α : ℝ) (j : ℕ) (k : Fin j → ℕ) :
    poissonDirichletZeroPhi α j k =
      if j = 0 then 1
      else if ∀ i : Fin j, 1 ≤ k i then
        α ^ (j - 1) * (Real.Gamma (j : ℝ) / Real.Gamma (∑ i : Fin j, (k i : ℝ))) *
          ∏ i : Fin j, (Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α))
      else 0 := rfl

private lemma poissonDirichletZeroPhi_of_pos (α : ℝ) {j : ℕ} (hj0 : j ≠ 0)
    {k : Fin j → ℕ} (hk : ∀ i : Fin j, 1 ≤ k i) :
    poissonDirichletZeroPhi α j k =
      α ^ (j - 1) * (Real.Gamma (j : ℝ) / Real.Gamma (∑ i : Fin j, (k i : ℝ))) *
        ∏ i : Fin j, (Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α)) := by
  simp [poissonDirichletZeroPhi, hj0, hk]

/-- Explicit factorial-and-Gamma formula for `poissonDirichletZeroPhi` when `1 ≤ j` and
`∀ i, 1 ≤ k i`:
`Φ_j(k_1, ..., k_j) = α^(j - 1) * (j - 1)! / ((n - 1)! * Γ(1 - α)^j) * ∏ Γ(k_i - α)`. -/
theorem poissonDirichletZeroPhi_eq_factorial (α : ℝ) {j : ℕ} (hj : 1 ≤ j)
    {k : Fin j → ℕ} (hk : ∀ i : Fin j, 1 ≤ k i) :
    poissonDirichletZeroPhi α j k =
      α ^ (j - 1) * ((j - 1).factorial : ℝ) /
        (((∑ i : Fin j, k i) - 1).factorial * Real.Gamma (1 - α) ^ j) *
        ∏ i : Fin j, Real.Gamma ((k i : ℝ) - α) := by
  have hj0 : j ≠ 0 := by omega
  have hsum_ge : 1 ≤ ∑ i : Fin j, k i := by
    calc 1 ≤ k ⟨0, by omega⟩ := hk _
      _ ≤ ∑ i : Fin j, k i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hj]; push_cast; ring
  have hsum_cast : (∑ i : Fin j, (k i : ℝ)) = (((∑ i : Fin j, k i) - 1 : ℕ) : ℝ) + 1 := by
    rw [← Nat.cast_sum, Nat.cast_sub hsum_ge]; push_cast; ring
  rw [poissonDirichletZeroPhi_of_pos α hj0 hk, hj_cast, hsum_cast,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Pair coalescence probability of the $\mathrm{PD}(\alpha, 0)$-coalescent:
`poissonDirichletZeroPhi α 1 ![2] = 1 - α` for $\alpha < 1$. -/
theorem poissonDirichletZeroPhi_pair {α : ℝ} (hα1 : α < 1) :
    poissonDirichletZeroPhi α 1 ![2] = 1 - α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hne : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
  have hk : ∀ i : Fin 1, 1 ≤ (![2] : Fin 1 → ℕ) i := by intro i; fin_cases i; norm_num
  rw [poissonDirichletZeroPhi_of_pos α one_ne_zero hk]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, Real.Gamma_one, Fin.sum_univ_one,
    Matrix.cons_val_zero, Nat.cast_ofNat, Real.Gamma_two, div_one, Fin.prod_univ_one]
  rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne',
    mul_div_cancel_right₀ _ hne]

/-- For every $\alpha \in (0, 1)$, `poissonDirichletZeroPhi α` is a consistent coalescent
probability family (Pitman's $(\alpha, 0)$ sampling consistency recursion). -/
theorem isCoalescentProbFamily_poissonDirichletZeroPhi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsCoalescentProbFamily (poissonDirichletZeroPhi α) where
  nonneg j k hk := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [poissonDirichletZeroPhi]
    · rw [poissonDirichletZeroPhi_of_pos α hj0 hk]
      have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hsum_pos : 0 < ∑ i : Fin j, (k i : ℝ) := by
        calc (0 : ℝ) < 1 := zero_lt_one
          _ ≤ (k ⟨0, Nat.pos_of_ne_zero hj0⟩ : ℝ) := by exact_mod_cast hk _
          _ ≤ ∑ i : Fin j, (k i : ℝ) :=
            Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ _)
      refine mul_nonneg (mul_nonneg (pow_nonneg hα0.le _)
        (div_nonneg (Real.Gamma_pos_of_pos hj_pos).le (Real.Gamma_pos_of_pos hsum_pos).le)) ?_
      refine Finset.prod_nonneg fun i _ ↦ ?_
      have hki : 0 < (k i : ℝ) - α := by
        have : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk i
        linarith
      exact div_nonneg (Real.Gamma_pos_of_pos hki).le
        (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
  unit := by
    have hk : ∀ i : Fin 1, 1 ≤ (![1] : Fin 1 → ℕ) i := by intro i; fin_cases i; norm_num
    have hne : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    rw [poissonDirichletZeroPhi_of_pos α one_ne_zero hk]
    simp [div_self hne]
  perm j σ k := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [poissonDirichletZeroPhi]
    · have hiff : (∀ i : Fin j, 1 ≤ (k ∘ σ) i) ↔ ∀ i : Fin j, 1 ≤ k i :=
        ⟨fun h i ↦ by simpa [Function.comp_apply] using h (σ.symm i), fun h i ↦ h (σ i)⟩
      by_cases hk : ∀ i : Fin j, 1 ≤ k i
      · have hkσ : ∀ i : Fin j, 1 ≤ (k ∘ σ) i := hiff.mpr hk
        rw [poissonDirichletZeroPhi_of_pos α hj0 hkσ, poissonDirichletZeroPhi_of_pos α hj0 hk]
        have hsum : (∑ i : Fin j, ((k ∘ σ) i : ℝ)) = ∑ i : Fin j, (k i : ℝ) :=
          Equiv.sum_comp σ fun i ↦ (k i : ℝ)
        have hprod : (∏ i : Fin j, (Real.Gamma (((k ∘ σ) i : ℝ) - α) / Real.Gamma (1 - α))) =
            ∏ i : Fin j, (Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α)) :=
          Equiv.prod_comp σ fun i ↦ Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α)
        rw [hsum, hprod]
      · have hkσ : ¬ ∀ i : Fin j, 1 ≤ k (σ i) := fun h ↦ hk (hiff.mp h)
        simp [poissonDirichletZeroPhi, hj0, hk, hkσ]
  consistent j k hk := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hG1α : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
    rcases eq_or_ne j 0 with rfl | hj0
    · have hsnoc0 : Fin.snoc (α := fun _ ↦ ℕ) k 1 0 = 1 := rfl
      have hk1 : ∀ i : Fin (0 + 1), 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) k 1 i :=
        Fin.lastCases hsnoc0.ge (fun i ↦ Fin.elim0 i)
      have h0 : poissonDirichletZeroPhi α 0 k = 1 := by simp [poissonDirichletZeroPhi]
      rw [h0, poissonDirichletZeroPhi_of_pos α (Nat.succ_ne_zero 0) hk1]
      simp [hsnoc0, div_self hG1α]
    · have hj_ge : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj_ge
      let K : ℝ := ∑ i : Fin j, (k i : ℝ)
      have hK_pos : 0 < K := by
        calc (0 : ℝ) < 1 := zero_lt_one
          _ ≤ (k ⟨0, hj_ge⟩ : ℝ) := by exact_mod_cast hk _
          _ ≤ K := Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ _)
      have hGK : Real.Gamma K ≠ 0 := (Real.Gamma_pos_of_pos hK_pos).ne'
      have hsnoc_pos : ∀ i : Fin (j + 1), 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) k 1 i := by
        refine Fin.lastCases (by simp) (fun i ↦ ?_)
        simpa using hk i
      have hupd_pos : ∀ i₀ i : Fin j, 1 ≤ Function.update k i₀ (k i₀ + 1) i := by
        intro i₀ i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h, hk i]
      have hbase : poissonDirichletZeroPhi α j k =
          α ^ (j - 1) * (Real.Gamma (j : ℝ) / Real.Gamma K) *
            ∏ i : Fin j, (Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α)) :=
        poissonDirichletZeroPhi_of_pos α hj0 hk
      have hterm_new : poissonDirichletZeroPhi α (j + 1) (Fin.snoc (α := fun _ ↦ ℕ) k 1) =
          (α * (j : ℝ) / K) * poissonDirichletZeroPhi α j k := by
        rw [poissonDirichletZeroPhi_of_pos α (Nat.succ_ne_zero j) hsnoc_pos, hbase]
        have hpow : α ^ (j + 1 - 1) = α * α ^ (j - 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ']
          congr 1; omega
        have hGj : Real.Gamma ((j + 1 : ℕ) : ℝ) = (j : ℝ) * Real.Gamma (j : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hj_pos.ne']
        have hsum_snoc :
            (∑ i : Fin (j + 1), ((Fin.snoc (α := fun _ ↦ ℕ) k 1 i : ℕ) : ℝ)) = K + 1 := by
          rw [Fin.sum_univ_castSucc]
          simp [K]
        have hprod_snoc : (∏ i : Fin (j + 1),
            (Real.Gamma (((Fin.snoc (α := fun _ ↦ ℕ) k 1 i : ℕ) : ℝ) - α) /
              Real.Gamma (1 - α))) =
            ∏ i : Fin j, (Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α)) := by
          rw [Fin.prod_univ_castSucc]
          simp [div_self hG1α]
        rw [hpow, hGj, hsum_snoc, Real.Gamma_add_one hK_pos.ne', hprod_snoc]
        field_simp [hK_pos.ne', hGK]
      have hterm_upd : ∀ i₀ : Fin j,
          poissonDirichletZeroPhi α j (Function.update k i₀ (k i₀ + 1)) =
            (((k i₀ : ℝ) - α) / K) * poissonDirichletZeroPhi α j k := by
        intro i₀
        rw [poissonDirichletZeroPhi_of_pos α hj0 (hupd_pos i₀), hbase]
        have hsum_upd : (∑ i : Fin j, ((Function.update k i₀ (k i₀ + 1) i : ℕ) : ℝ)) = K + 1 := by
          have := Finset.sum_update_of_mem (Finset.mem_univ i₀) (fun i ↦ (k i : ℝ))
            ((k i₀ + 1 : ℕ) : ℝ)
          have hcongr : (∑ i : Fin j, ((Function.update k i₀ (k i₀ + 1) i : ℕ) : ℝ)) =
              ∑ i : Fin j, Function.update (fun i ↦ (k i : ℝ)) i₀ ((k i₀ + 1 : ℕ) : ℝ) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i = i₀ <;> simp [hi]
          rw [hcongr, this, Finset.sdiff_singleton_eq_erase]
          have herase := Finset.add_sum_erase (Finset.univ : Finset (Fin j))
            (fun i ↦ (k i : ℝ)) (Finset.mem_univ i₀)
          dsimp only [K] at herase ⊢
          push_cast
          linarith
        have hki_pos : 0 < (k i₀ : ℝ) - α := by
          have : (1 : ℝ) ≤ (k i₀ : ℝ) := by exact_mod_cast hk i₀
          linarith
        have hprod_upd : (∏ i : Fin j,
            (Real.Gamma (((Function.update k i₀ (k i₀ + 1) i : ℕ) : ℝ) - α) /
              Real.Gamma (1 - α))) =
            ((k i₀ : ℝ) - α) *
              ∏ i : Fin j, (Real.Gamma ((k i : ℝ) - α) / Real.Gamma (1 - α)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          symm
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hrest : (∏ x ∈ Finset.univ.erase i₀,
              Real.Gamma (((Function.update k i₀ (k i₀ + 1) x : ℕ) : ℝ) - α) /
                Real.Gamma (1 - α)) =
              ∏ x ∈ Finset.univ.erase i₀,
                Real.Gamma ((k x : ℝ) - α) / Real.Gamma (1 - α) := by
            refine Finset.prod_congr rfl fun x hx ↦ ?_
            simp [Finset.ne_of_mem_erase hx]
          rw [hrest]
          simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
          rw [show (k i₀ : ℝ) + 1 - α = ((k i₀ : ℝ) - α) + 1 by ring,
            Real.Gamma_add_one hki_pos.ne']
          ring
        rw [hsum_upd, Real.Gamma_add_one hK_pos.ne', hprod_upd]
        field_simp [hK_pos.ne', hGK]
      rw [hterm_new, Finset.sum_congr rfl fun i _ ↦ hterm_upd i, ← Finset.sum_mul, ← add_mul]
      have hcoeff : α * (j : ℝ) / K + ∑ x : Fin j, ((k x : ℝ) - α) / K = 1 := by
        rw [← Finset.sum_div, ← add_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (α * (j : ℝ) + (K - (j : ℝ) * α)) / K = 1
        rw [show α * (j : ℝ) + (K - (j : ℝ) * α) = K by ring, div_self hK_pos.ne']
      rw [hcoeff, one_mul]

/-- Path law of the **discrete-time $\mathrm{PD}(\alpha, 0)$ $n$-coalescent** ($\alpha \in (0, 1)$,
$n \ge 1$) on `ℕ → FinPartition n`. -/
noncomputable def poissonDirichletZeroDiscreteCoalescentLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (n : ℕ) (hn : 1 ≤ n) : Measure (ℕ → FinPartition n) :=
  discreteCoalescentLaw (poissonDirichletZeroPhi α)
    (isCoalescentProbFamily_poissonDirichletZeroPhi hα0 hα1) n hn

/-- `poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1 n hn` is a probability measure on
`ℕ → FinPartition n`. -/
instance instIsProbabilityMeasurePoissonDirichletZeroDiscreteCoalescentLaw {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (n : ℕ) (hn : 1 ≤ n) :
    IsProbabilityMeasure (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1 n hn) := by
  dsimp only [poissonDirichletZeroDiscreteCoalescentLaw]; infer_instance

end DiscreteExchangeableCoalescents

end ProbabilityTheory
