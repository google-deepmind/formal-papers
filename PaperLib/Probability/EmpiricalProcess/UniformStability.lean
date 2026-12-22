module

public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch
public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.CondExp

/-!
# Uniform Algorithmic Stability, Generalization in Expectation, and Centered Reduction

This module develops the uniform algorithmic stability framework of Bousquet and Elisseeff (2002),
uniform algorithmic stability in expectation for randomized learning algorithms following Hardt,
Recht, and Singer (2016), and the centered leave-one-out stability decomposition of Bousquet,
Klochkov, and Zhivotovskiy (2020) on general measurable sample spaces under standard Lean axioms.

Given a loss function $\ell : H \to Z \to \mathbb{R}$, a sampling law $P$ on $Z$, and a
deterministic or randomized learning rule $A$, we formalize empirical risk, generalization error,
single-coordinate sample adjacency, uniform replacement stability at scale $\gamma$, uniform
stability in expectation (including Lipschitz-loss stability and expected generalization bounds),
bounded-differences concentration sensitivity, and the coordinatewise centered stability observables
$g_i(s)$ whose sum approximates $|\iota|\,\mathrm{gen}(s)$ within $2|\iota|\gamma$ deterministically
while enjoying exact complement conditional centering, off-diagonal sensitivity $2\gamma$, and
uniform boundedness under $[0, L]$-valued losses.

## Main definitions

- `PaperLib.ProbabilityTheory.empiricalRisk`, `PaperLib.ProbabilityTheory.generalizationError`:
  empirical risk of a hypothesis on a finite sample and generalization gap of a learning rule.
- `PaperLib.ProbabilityTheory.DifferInAtMostOne`: sample adjacency predicate for pairs
  `s, s' : ι → Z` differing in at most one coordinate.
- `PaperLib.ProbabilityTheory.IsUniformlyStable`: Bousquet--Elisseeff deterministic pointwise
  uniform replacement stability at scale $\gamma$.
- `PaperLib.ProbabilityTheory.IsUniformlyStableInExpectation`: Hardt--Recht--Singer uniform
  stability in expectation for randomized learning algorithms.
- `PaperLib.ProbabilityTheory.bkzStabilityFunction`: Bousquet--Klochkov--Zhivotovskiy centered
  leave-one-out stability functions $g_i(s)$.

## Main results

- `differInAtMostOne_refl`, `differInAtMostOne_symm`, `differInAtMostOne_update`,
  `differInAtMostOne_iff_exists_eq`, `differInAtMostOne_iff_card_le_one`,
  `isUniformlyStable_iff_differInAtMostOne`: basic API for sample adjacency and equivalence with
  deterministic uniform stability.
- `isUniformlyStable_iff_update`, `IsUniformlyStable.nonneg`, `IsUniformlyStable.mono`,
  `isUniformlyStable_const`: deterministic uniform stability API.
- `IsUniformlyStableInExpectation.mono`, `isUniformlyStableInExpectation_of_abs_integral_le`,
  `IsUniformlyStableInExpectation.abs_integral_sub_le`,
  `isUniformlyStableInExpectation_of_isUniformlyStable`,
  `isUniformlyStableInExpectation_of_lipschitz`,
  `abs_integral_generalizationError_le_of_isUniformlyStableInExpectation`: uniform stability in
  expectation, Lipschitz-loss specialization, and finite-sample expected generalization bound
  $|\mathbb{E}_{S \sim P^{\otimes \iota}, \omega \sim \mu_A}[R_P(A(S, \omega)) -
  \widehat{R}_S(A(S, \omega))]| \le \varepsilon$.
- `measurable_populationRisk_comp`, `measurable_empiricalRisk_comp`,
  `measurable_generalizationError`: Borel measurability of risk functionals under joint
  measurability of $(s, z) \mapsto \ell(A(s), z)$.
- `abs_generalizationError_sub_le`, `abs_integral_generalizationError_pi_le`: Bousquet--Elisseeff
  single-coordinate sensitivity $2\gamma + L / |\iota|$ and expected generalization bound $\gamma$.
- `measurable_bkzStabilityFunction`,
  `abs_card_mul_generalizationError_sub_sum_bkzStabilityFunction_le`,
  `abs_card_mul_generalizationError_sub_sum_bkzStabilityFunction_le_of_bdd`,
  `abs_generalizationError_sub_empiricalExpectation_bkzStabilityFunction_le`,
  `abs_bkzStabilityFunction_le`, `ae_abs_condExp_bkzStabilityFunction_le`,
  `integral_bkzStabilityFunction_update`, `condExp_bkzStabilityFunction_blockSigma_compl`,
  `condExp_bkzStabilityFunction_blockSigma_compl_of_bdd`,
  `condExp_bkzStabilityFunction_blockSigma_compl_pi`,
  `condExp_bkzStabilityFunction_blockSigma_compl_pi_of_bdd`, `abs_bkzStabilityFunction_sub_le`,
  `abs_bkzStabilityFunction_sub_le_of_bdd`, `abs_bkzStabilityFunction_update_sub_le`: centered
  stability decomposition, uniform boundedness, complement conditional centering, and off-diagonal
  sensitivity.
- `exists_nontrivial_isUniformlyStable_rademacher`, `exists_not_isUniformlyStable_zero`: concrete
  non-vacuity and sharpness witnesses on $\mathbb{R}$ equipped with the Rademacher law.

## References

- O. Bousquet and A. Elisseeff, *Stability and generalization*, Journal of Machine Learning Research
  2 (2002), 499–526.
- M. Hardt, B. Recht, and Y. Singer, *Train faster, generalize better: Stability of stochastic
  gradient descent*, Proc. 33rd International Conference on Machine Learning (ICML), PMLR 48
  (2016), 1225–1234, `doi:10.48550/arxiv.1509.01240`.
- O. Bousquet, Y. Klochkov, and N. Zhivotovskiy, *Sharper bounds for uniformly stable algorithms*,
  Proc. 33rd Conference on Learning Theory (COLT), PMLR 125 (2020), 610–626.
* Thanh Nguyen-Cung, Binh T. Nguyen, *Logarithmic-Free Moment and Generalization Bounds for
  Uniformly Stable Algorithms*, arXiv:2608.09870 (2026) (source licensed under CC BY 4.0).

## Tags

uniform stability, algorithmic stability, generalization error, empirical risk, bounded differences,
centered stability reduction
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Adjacent Finite Samples -/

section AdjacentSamples

/-- Two samples `s, s' : ι → Z` differ in at most one coordinate. -/
def DifferInAtMostOne {ι Z : Type*} (s s' : ι → Z) : Prop :=
  Set.Subsingleton {i : ι | s i ≠ s' i}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.DifferInAtMostOne`. -/
theorem differInAtMostOne_def {ι Z : Type*} (s s' : ι → Z) :
    DifferInAtMostOne s s' = Set.Subsingleton {i : ι | s i ≠ s' i} := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.DifferInAtMostOne` via pairwise equality of
differing coordinates. -/
theorem differInAtMostOne_iff {ι Z : Type*} (s s' : ι → Z) :
    DifferInAtMostOne s s' ↔ ∀ ⦃i j : ι⦄, s i ≠ s' i → s j ≠ s' j → i = j := by
  rw [differInAtMostOne_def]
  exact ⟨fun h _ _ hi hj ↦ h hi hj, fun h _ hi _ hj ↦ h hi hj⟩

/-- Finite-index cardinality characterization of `PaperLib.ProbabilityTheory.DifferInAtMostOne`. -/
theorem differInAtMostOne_iff_card_le_one {ι Z : Type*} [Fintype ι] [DecidableEq Z]
    (s s' : ι → Z) :
    DifferInAtMostOne s s' ↔ (Finset.univ.filter fun i : ι ↦ s i ≠ s' i).card ≤ 1 := by
  rw [differInAtMostOne_iff, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h a ha b hb ↦ h ha hb, fun h i j hi hj ↦ h i hi j hj⟩

/-- Every sample differs in at most one coordinate from itself. -/
@[simp]
theorem differInAtMostOne_refl {ι Z : Type*} (s : ι → Z) : DifferInAtMostOne s s :=
  fun _ hi ↦ (hi rfl).elim

/-- Adjacency of samples is symmetric. -/
theorem differInAtMostOne_symm {ι Z : Type*} {s s' : ι → Z} (h : DifferInAtMostOne s s') :
    DifferInAtMostOne s' s :=
  fun _ hi _ hj ↦ h hi.symm hj.symm

/-- Updating a single coordinate produces an adjacent sample. -/
@[simp]
theorem differInAtMostOne_update {ι Z : Type*} [DecidableEq ι] (s : ι → Z) (i : ι) (z : Z) :
    DifferInAtMostOne s (Function.update s i z) := by
  intro j hj k hk
  have hj' : j = i := by
    by_contra hji
    exact hj (by simp [Function.update_of_ne hji])
  have hk' : k = i := by
    by_contra hki
    exact hk (by simp [Function.update_of_ne hki])
  exact hj'.trans hk'.symm

/-- On a nonempty index type, two samples differ in at most one coordinate if and only if they
agree outside a single index. -/
theorem differInAtMostOne_iff_exists_eq {ι Z : Type*} [Nonempty ι] (s s' : ι → Z) :
    DifferInAtMostOne s s' ↔ ∃ i : ι, ∀ j : ι, j ≠ i → s j = s' j := by
  constructor
  · intro h
    by_cases hne : ∃ i : ι, s i ≠ s' i
    · obtain ⟨i, hi⟩ := hne
      refine ⟨i, fun j hji ↦ ?_⟩
      by_contra hneq
      exact hji (h hneq hi)
    · exact ⟨Classical.arbitrary ι, fun j _ ↦ not_not.mp (not_exists.mp hne j)⟩
  · rintro ⟨i, hi⟩ j hj k hk
    have hj' : j = i := by
      by_contra hji
      exact hj (hi j hji)
    have hk' : k = i := by
      by_contra hki
      exact hk (hi k hki)
    exact hj'.trans hk'.symm

end AdjacentSamples

/-! ### Empirical Risk and Generalization Error -/

section Risk

/-- Empirical risk $\hat{\mathcal{R}}_s(h) = |\iota|^{-1} \sum_{i \in \iota} \ell(h, s_i)$ of a
hypothesis $h \in H$ on a finite sample $s : \iota \to Z$ under loss $\ell : H \to Z \to \mathbb{R}$
(evaluating to $0$ when $\iota$ is empty). -/
noncomputable def empiricalRisk {ι H Z : Type*} [Fintype ι] (ℓ : H → Z → ℝ) (h : H)
    (s : ι → Z) : ℝ :=
  empiricalExpectation s (ℓ h)

/-- Definitional equality for `PaperLib.ProbabilityTheory.empiricalRisk`. -/
theorem empiricalRisk_def {ι H Z : Type*} [Fintype ι] (ℓ : H → Z → ℝ) (h : H) :
    empiricalRisk ℓ h = fun (s : ι → Z) ↦ empiricalExpectation s (ℓ h) := by
  rfl

/-- Pointwise expansion of `PaperLib.ProbabilityTheory.empiricalRisk` as a normalized sample
sum. -/
@[grind =]
theorem empiricalRisk_apply {ι H Z : Type*} [Fintype ι] (ℓ : H → Z → ℝ) (h : H) (s : ι → Z) :
    empiricalRisk ℓ h s = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, ℓ h (s i) := by
  exact empiricalExpectation_def s (ℓ h)

/-- Agreement of `PaperLib.ProbabilityTheory.empiricalRisk` with
`ProbabilityTheory.empiricalExpectation`. -/
theorem empiricalRisk_eq_empiricalExpectation {ι H Z : Type*} [Fintype ι] (ℓ : H → Z → ℝ) (h : H)
    (s : ι → Z) : empiricalRisk ℓ h s = empiricalExpectation s (ℓ h) := by
  rfl

/-- Rescaling `empiricalRisk` by $|\iota|$ recovers the unnormalized sample loss sum (including when
$\iota$ is empty). -/
theorem card_mul_empiricalRisk {ι H Z : Type*} [Fintype ι] (ℓ : H → Z → ℝ) (h : H) (s : ι → Z) :
    ((Fintype.card ι : ℕ) : ℝ) * empiricalRisk ℓ h s = ∑ i, ℓ h (s i) := by
  rw [empiricalRisk_apply]
  by_cases h0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp
  · exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr h0) _

/-- Nonnegativity of `empiricalRisk` for a nonnegative loss on the sampled points. -/
theorem empiricalRisk_nonneg {ι H Z : Type*} [Fintype ι] {ℓ : H → Z → ℝ} {h : H} {s : ι → Z}
    (h0 : ∀ i, 0 ≤ ℓ h (s i)) : 0 ≤ empiricalRisk ℓ h s := by
  rw [empiricalRisk_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ h0 i)

/-- Upper bound on `empiricalRisk` over a nonempty sample when the loss is bounded above by $L$. -/
theorem empiricalRisk_le {ι H Z : Type*} [Fintype ι] [Nonempty ι] {ℓ : H → Z → ℝ} {h : H}
    {s : ι → Z} {L : ℝ} (hL : ∀ i, ℓ h (s i) ≤ L) : empiricalRisk ℓ h s ≤ L := by
  rw [empiricalRisk_eq_empiricalExpectation, ← empiricalExpectation_const s L]
  exact empiricalExpectation_mono hL

/-- Generalization error $\mathcal{R}_P(A(s)) - \hat{\mathcal{R}}_s(A(s))$ of a learning algorithm
$A : (\iota \to Z) \to H$ on sample $s : \iota \to Z$ with respect to law $P$. -/
noncomputable def generalizationError {ι H Z : Type*} [Fintype ι] [MeasurableSpace Z]
    (P : Measure Z) (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (s : ι → Z) : ℝ :=
  populationRisk P ℓ (A s) - empiricalRisk ℓ (A s) s

/-- Definitional equality for `PaperLib.ProbabilityTheory.generalizationError`. -/
theorem generalizationError_def {ι H Z : Type*} [Fintype ι] [MeasurableSpace Z] (P : Measure Z)
    (ℓ : H → Z → ℝ) (A : (ι → Z) → H) :
    generalizationError P ℓ A = fun s ↦ populationRisk P ℓ (A s) - empiricalRisk ℓ (A s) s := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.generalizationError`. -/
@[grind =]
theorem generalizationError_apply {ι H Z : Type*} [Fintype ι] [MeasurableSpace Z] (P : Measure Z)
    (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (s : ι → Z) :
    generalizationError P ℓ A s = populationRisk P ℓ (A s) - empiricalRisk ℓ (A s) s := by
  rfl

/-- Rescaling `generalizationError` by $|\iota|$ expresses it as the sum of per-coordinate
discrepancies $\mathcal{R}_P(A(s)) - \ell(A(s), s_i)$ (including when $\iota$ is empty). -/
theorem card_mul_generalizationError {ι H Z : Type*} [Fintype ι] [MeasurableSpace Z]
    (P : Measure Z) (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (s : ι → Z) :
    ((Fintype.card ι : ℕ) : ℝ) * generalizationError P ℓ A s =
      ∑ i : ι, (populationRisk P ℓ (A s) - ℓ (A s) (s i)) := by
  rw [generalizationError_apply, mul_sub, card_mul_empiricalRisk, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Risk

/-! ### Bousquet--Elisseeff Uniform Stability -/

section UniformStability

/-- A learning algorithm $A : (\iota \to Z) \to H$ is *$\gamma$-uniformly stable* with respect to
loss $\ell : H \to Z \to \mathbb{R}$ if replacing any single sample coordinate alters the pointwise
loss $z \mapsto \ell(A(s), z)$ by at most $\gamma$ everywhere on $Z$. -/
def IsUniformlyStable {ι H Z : Type*} (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (γ : ℝ) : Prop :=
  ∀ (i : ι) (s s' : ι → Z), (∀ j, j ≠ i → s j = s' j) → ∀ z : Z, |ℓ (A s) z - ℓ (A s') z| ≤ γ

/-- Definitional equality for `PaperLib.ProbabilityTheory.IsUniformlyStable`. -/
theorem isUniformlyStable_def {ι H Z : Type*} (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (γ : ℝ) :
    IsUniformlyStable ℓ A γ =
      (∀ (i : ι) (s s' : ι → Z),
        (∀ j, j ≠ i → s j = s' j) → ∀ z : Z, |ℓ (A s) z - ℓ (A s') z| ≤ γ) := by
  rfl

/-- Equivalence characterization of `PaperLib.ProbabilityTheory.IsUniformlyStable`. -/
@[grind =]
theorem isUniformlyStable_iff {ι H Z : Type*} {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ : ℝ} :
    IsUniformlyStable ℓ A γ ↔
      ∀ (i : ι) (s s' : ι → Z),
        (∀ j, j ≠ i → s j = s' j) → ∀ z : Z, |ℓ (A s) z - ℓ (A s') z| ≤ γ := by
  rw [isUniformlyStable_def]

/-- Characterization of `PaperLib.ProbabilityTheory.IsUniformlyStable` via single-coordinate
updates `Function.update s i z'`. -/
theorem isUniformlyStable_iff_update {ι H Z : Type*} [DecidableEq ι] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ : ℝ} :
    IsUniformlyStable ℓ A γ ↔
      ∀ (i : ι) (s : ι → Z) (z' z : Z), |ℓ (A s) z - ℓ (A (Function.update s i z')) z| ≤ γ := by
  rw [isUniformlyStable_iff]
  constructor
  · intro h i s z' z
    exact h i s (Function.update s i z') (fun j hj ↦ (Function.update_of_ne hj z' s).symm) z
  · intro h i s s' hs z
    have hup : Function.update s i (s' i) = s' := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, hs k hk]
    rw [← hup]
    exact h i s (s' i) z

/-- Single-coordinate update bound from `PaperLib.ProbabilityTheory.IsUniformlyStable`. -/
theorem IsUniformlyStable.abs_sub_update_le {ι H Z : Type*} [DecidableEq ι] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ : ℝ} (h : IsUniformlyStable ℓ A γ) (i : ι) (s : ι → Z) (z' z : Z) :
    |ℓ (A s) z - ℓ (A (Function.update s i z')) z| ≤ γ :=
  isUniformlyStable_iff_update.mp h i s z' z

/-- On a nonempty index type, `PaperLib.ProbabilityTheory.IsUniformlyStable` is equivalent to
bounding pointwise loss differences across all sample pairs differing in at most one coordinate. -/
theorem isUniformlyStable_iff_differInAtMostOne {ι H Z : Type*} [Nonempty ι]
    {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ : ℝ} :
    IsUniformlyStable ℓ A γ ↔
      ∀ s s' : ι → Z, DifferInAtMostOne s s' → ∀ z : Z, |ℓ (A s) z - ℓ (A s') z| ≤ γ := by
  rw [isUniformlyStable_iff]
  constructor
  · intro h s s' hs z
    obtain ⟨i, hi⟩ := (differInAtMostOne_iff_exists_eq s s').mp hs
    exact h i s s' hi z
  · intro h i s s' hs z
    exact h s s' ((differInAtMostOne_iff_exists_eq s s').mpr ⟨i, hs⟩) z

/-- On nonempty index and observation spaces, any uniform stability parameter $\gamma$ is
nonnegative. -/
theorem IsUniformlyStable.nonneg {ι H Z : Type*} [Nonempty ι] [Nonempty Z] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ : ℝ} (h : IsUniformlyStable ℓ A γ) : 0 ≤ γ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have h0 := h i (fun _ ↦ z₀) (fun _ ↦ z₀) (fun _ _ ↦ rfl) z₀
  simpa using h0

/-- Monotonicity of `PaperLib.ProbabilityTheory.IsUniformlyStable` in the stability scale
$\gamma$. -/
theorem IsUniformlyStable.mono {ι H Z : Type*} {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ₁ γ₂ : ℝ}
    (h : IsUniformlyStable ℓ A γ₁) (hle : γ₁ ≤ γ₂) : IsUniformlyStable ℓ A γ₂ :=
  fun i s s' hs z ↦ (h i s s' hs z).trans hle

/-- A constant learning rule ignoring the sample is $0$-uniformly stable. -/
theorem isUniformlyStable_const {ι H Z : Type*} (ℓ : H → Z → ℝ) (h₀ : H) :
    IsUniformlyStable ℓ (fun _ : ι → Z ↦ h₀) 0 := by
  intro _ _ _ _ z
  simp

end UniformStability

/-! ### Uniform Algorithmic Stability in Expectation (Randomized Algorithms) -/

section UniformStabilityInExpectation

/-- A randomized learning algorithm $A : (\iota \to Z) \times \Omega \to H$ is
*$\varepsilon$-uniformly stable in expectation* with respect to $\mu_A$ and loss $\ell$ if for all
adjacent samples $s, s'$ differing in at most one coordinate and all $z \in Z$,
$\int_\Omega (\ell(A(s, \omega), z) - \ell(A(s', \omega), z))\,d\mu_A(\omega) \le \varepsilon$. -/
def IsUniformlyStableInExpectation {ι H Z Ω : Type*} [MeasurableSpace Ω]
    (μA : Measure Ω) (ℓ : H → Z → ℝ) (A : (ι → Z) → Ω → H) (ε : ℝ) : Prop :=
  ∀ s s' : ι → Z, DifferInAtMostOne s s' → ∀ z : Z,
    ∫ ω, (ℓ (A s ω) z - ℓ (A s' ω) z) ∂μA ≤ ε

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsUniformlyStableInExpectation`. -/
theorem isUniformlyStableInExpectation_def {ι H Z Ω : Type*} [MeasurableSpace Ω]
    (μA : Measure Ω) (ℓ : H → Z → ℝ) (A : (ι → Z) → Ω → H) (ε : ℝ) :
    IsUniformlyStableInExpectation μA ℓ A ε =
      (∀ s s' : ι → Z, DifferInAtMostOne s s' → ∀ z : Z,
        ∫ ω, (ℓ (A s ω) z - ℓ (A s' ω) z) ∂μA ≤ ε) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsUniformlyStableInExpectation`. -/
@[grind =]
theorem isUniformlyStableInExpectation_iff {ι H Z Ω : Type*} [MeasurableSpace Ω]
    {μA : Measure Ω} {ℓ : H → Z → ℝ} {A : (ι → Z) → Ω → H} {ε : ℝ} :
    IsUniformlyStableInExpectation μA ℓ A ε ↔
      ∀ s s' : ι → Z, DifferInAtMostOne s s' → ∀ z : Z,
        ∫ ω, (ℓ (A s ω) z - ℓ (A s' ω) z) ∂μA ≤ ε := by
  rw [isUniformlyStableInExpectation_def]

/-- Monotonicity of uniform stability in expectation in the stability threshold $\varepsilon$. -/
theorem IsUniformlyStableInExpectation.mono {ι H Z Ω : Type*} [MeasurableSpace Ω]
    {μA : Measure Ω} {ℓ : H → Z → ℝ} {A : (ι → Z) → Ω → H} {ε₁ ε₂ : ℝ}
    (h : IsUniformlyStableInExpectation μA ℓ A ε₁) (hε : ε₁ ≤ ε₂) :
    IsUniformlyStableInExpectation μA ℓ A ε₂ :=
  fun s s' hs z ↦ (h s s' hs z).trans hε

/-- Uniform stability in expectation follows from a two-sided absolute expected loss difference
bound. -/
theorem isUniformlyStableInExpectation_of_abs_integral_le {ι H Z Ω : Type*} [MeasurableSpace Ω]
    {μA : Measure Ω} {ℓ : H → Z → ℝ} {A : (ι → Z) → Ω → H} {ε : ℝ}
    (h : ∀ s s' : ι → Z, DifferInAtMostOne s s' → ∀ z : Z,
      |∫ ω, (ℓ (A s ω) z - ℓ (A s' ω) z) ∂μA| ≤ ε) :
    IsUniformlyStableInExpectation μA ℓ A ε :=
  fun s s' hs z ↦ le_trans (le_abs_self _) (h s s' hs z)

/-- By symmetry of sample adjacency, $\varepsilon$-uniform stability in expectation implies the
two-sided absolute expected loss difference bound. -/
theorem IsUniformlyStableInExpectation.abs_integral_sub_le {ι H Z Ω : Type*} [MeasurableSpace Ω]
    {μA : Measure Ω} {ℓ : H → Z → ℝ} {A : (ι → Z) → Ω → H} {ε : ℝ}
    (h : IsUniformlyStableInExpectation μA ℓ A ε) {s s' : ι → Z} (hs : DifferInAtMostOne s s')
    (z : Z) :
    |∫ ω, (ℓ (A s ω) z - ℓ (A s' ω) z) ∂μA| ≤ ε := by
  rw [abs_le]
  refine ⟨?_, h s s' hs z⟩
  have hsymm := h s' s (differInAtMostOne_symm hs) z
  have hneg : -(∫ ω, (ℓ (A s ω) z - ℓ (A s' ω) z) ∂μA) =
      ∫ ω, (ℓ (A s' ω) z - ℓ (A s ω) z) ∂μA := by
    rw [← integral_neg]
    congr 1 with ω
    ring
  linarith

/-- Any deterministic $\gamma$-uniformly stable algorithm on a nonempty index type induces a
$\gamma$-uniformly stable algorithm in expectation with respect to any probability measure
$\mu_A$. -/
theorem isUniformlyStableInExpectation_of_isUniformlyStable {ι H Z Ω : Type*} [Nonempty ι]
    [MeasurableSpace Ω] (μA : Measure Ω) [IsProbabilityMeasure μA] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ : ℝ} (h : IsUniformlyStable ℓ A γ) :
    IsUniformlyStableInExpectation μA ℓ (fun s _ ↦ A s) γ := by
  intro s s' hs z
  have hle : |ℓ (A s) z - ℓ (A s') z| ≤ γ :=
    isUniformlyStable_iff_differInAtMostOne.mp h s s' hs z
  simpa using (le_abs_self _).trans hle

/-- If $\theta \mapsto \ell(\theta, z)$ is $L$-Lipschitz for every $z \in Z$ and
$\mathbb{E}_{\omega \sim \mu_A}[\mathrm{dist}(A(s, \omega), A(s', \omega))] \le \delta$ for all
adjacent samples $s, s'$, then $A$ is $(L \delta)$-uniformly stable in expectation. -/
theorem isUniformlyStableInExpectation_of_lipschitz {ι H Z Ω : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μA : Measure Ω} {ℓ : H → Z → ℝ} {A : (ι → Z) → Ω → H}
    {L : ℝ≥0} {δ : ℝ}
    (hℓ : ∀ z : Z, LipschitzWith L (fun θ ↦ ℓ θ z))
    (hmeas : ∀ s : ι → Z, ∀ z : Z, AEStronglyMeasurable (fun ω ↦ ℓ (A s ω) z) μA)
    (hint_dist : ∀ s s' : ι → Z, DifferInAtMostOne s s' →
      Integrable (fun ω ↦ dist (A s ω) (A s' ω)) μA)
    (hA : ∀ s s' : ι → Z, DifferInAtMostOne s s' →
      ∫ ω, dist (A s ω) (A s' ω) ∂μA ≤ δ) :
    IsUniformlyStableInExpectation μA ℓ A ((L : ℝ) * δ) := by
  intro s s' hs z
  have hpt : ∀ ω, ℓ (A s ω) z - ℓ (A s' ω) z ≤ (L : ℝ) * dist (A s ω) (A s' ω) := by
    intro ω
    calc
      ℓ (A s ω) z - ℓ (A s' ω) z ≤ |ℓ (A s ω) z - ℓ (A s' ω) z| := le_abs_self _
      _ = dist (ℓ (A s ω) z) (ℓ (A s' ω) z) := (Real.dist_eq _ _).symm
      _ ≤ (L : ℝ) * dist (A s ω) (A s' ω) := (hℓ z).dist_le_mul (A s ω) (A s' ω)
  have hint_rhs : Integrable (fun ω ↦ (L : ℝ) * dist (A s ω) (A s' ω)) μA :=
    (hint_dist s s' hs).const_mul (L : ℝ)
  have hint_lhs : Integrable (fun ω ↦ ℓ (A s ω) z - ℓ (A s' ω) z) μA := by
    refine hint_rhs.mono' ((hmeas s z).sub (hmeas s' z)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hℓ z).dist_le_mul (A s ω) (A s' ω)
  calc
    ∫ ω, (ℓ (A s ω) z - ℓ (A s' ω) z) ∂μA
      ≤ ∫ ω, (L : ℝ) * dist (A s ω) (A s' ω) ∂μA := integral_mono hint_lhs hint_rhs hpt
    _ = (L : ℝ) * ∫ ω, dist (A s ω) (A s' ω) ∂μA := integral_const_mul _ _
    _ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_left (hA s s' hs) L.coe_nonneg

private def swapCoord {ι Z : Type*} [DecidableEq ι] (i : ι) (p : (ι → Z) × Z) :
    (ι → Z) × Z :=
  (Function.update p.1 i p.2, p.1 i)

private lemma measurable_swapCoord {ι Z : Type*} [DecidableEq ι] [MeasurableSpace Z] (i : ι) :
    Measurable (swapCoord i (Z := Z)) := by
  refine Measurable.prodMk ?_ ((measurable_pi_apply i).comp measurable_fst)
  rw [measurable_pi_iff]
  intro j
  by_cases hji : j = i
  · subst hji; simpa [swapCoord] using measurable_snd
  · have hmeas_j : Measurable (fun p : (ι → Z) × Z ↦ p.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    simpa [swapCoord, Function.update_of_ne hji] using hmeas_j

private def swapCoordEquiv {ι Z : Type*} [DecidableEq ι] [MeasurableSpace Z] (i : ι) :
    ((ι → Z) × Z) ≃ᵐ ((ι → Z) × Z) where
  toFun := swapCoord i
  invFun := swapCoord i
  left_inv := fun ⟨s, z⟩ ↦ by simp [swapCoord, Function.update_idem]
  right_inv := fun ⟨s, z⟩ ↦ by simp [swapCoord, Function.update_idem]
  measurable_toFun := measurable_swapCoord i
  measurable_invFun := measurable_swapCoord i

private lemma measurePreserving_swapCoord {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (i : ι) :
    MeasurePreserving (swapCoord i)
      ((Measure.pi fun _ : ι ↦ P).prod P) ((Measure.pi fun _ : ι ↦ P).prod P) := by
  let Pι : Measure (ι → Z) := Measure.pi fun _ : ι ↦ P
  let Pne : Measure ({x : ι // x ≠ i} → Z) := Measure.pi fun _ ↦ P
  let i0 : {x : ι // ¬ x ≠ i} := ⟨i, not_not.mpr rfl⟩
  let e1 : (ι → Z) ≃ᵐ (({x : ι // x ≠ i} → Z) × ({x : ι // ¬ x ≠ i} → Z)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Z) (· ≠ i)
  let e2 : ({x : ι // ¬ x ≠ i} → Z) ≃ᵐ Z :=
    { toFun := fun f ↦ f i0
      invFun := fun z _ ↦ z
      left_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦ by cases not_ne_iff.mp hx; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_apply i0
      measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_id }
  let e0 : (ι → Z) ≃ᵐ (({x : ι // x ≠ i} → Z) × Z) :=
    e1.trans ((MeasurableEquiv.refl _).prodCongr e2)
  let e : ((ι → Z) × Z) ≃ᵐ ((({x : ι // x ≠ i} → Z) × Z) × Z) :=
    e0.prodCongr (MeasurableEquiv.refl Z)
  have he2 : MeasurePreserving e2 (Measure.pi fun _ : {x : ι // ¬ x ≠ i} ↦ P) P :=
    measurePreserving_eval (μ := fun _ : {x : ι // ¬ x ≠ i} ↦ P) i0
  have he0 : MeasurePreserving e0 Pι (Pne.prod P) :=
    ((MeasurePreserving.id Pne).prod he2).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ P) (· ≠ i))
  have he : MeasurePreserving e (Pι.prod P) ((Pne.prod P).prod P) :=
    he0.prod (MeasurePreserving.id P)
  let swapLast : ((({x : ι // x ≠ i} → Z) × Z) × Z) ≃ᵐ ((({x : ι // x ≠ i} → Z) × Z) × Z) :=
    (MeasurableEquiv.prodAssoc).trans
      (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hswapLast : MeasurePreserving swapLast ((Pne.prod P).prod P) ((Pne.prod P).prod P) :=
    (measurePreserving_prodAssoc Pne P P).symm.comp
      (((MeasurePreserving.id Pne).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc Pne P P))
  have hmp : MeasurePreserving (e.symm ∘ swapLast ∘ e) (Pι.prod P) (Pι.prod P) :=
    (he.symm.comp hswapLast).comp he
  have heq : (e.symm ∘ swapLast ∘ e) = swapCoord i := by
    funext ⟨s, z⟩
    ext1
    · funext j
      change (Equiv.piEquivPiSubtypeProd (· ≠ i) (fun _ ↦ Z)).symm
        (fun x ↦ s x.val, fun _ ↦ z) j = Function.update s i z j
      rw [Equiv.piEquivPiSubtypeProd_symm_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    · rfl
  rwa [heq] at hmp

/-- **Uniform stability in expectation implies generalization in expectation**
(Hardt--Recht--Singer Theorem 2.2; Bousquet--Elisseeff Theorem 11): if a randomized learning rule
$A : (\iota \to Z) \times \Omega \to H$ is $\varepsilon$-uniformly stable in expectation with
respect to $\mu_A$ and loss $\ell$, then on i.i.d. samples $S \sim P^{\otimes \iota}$ over a
nonempty finite index set $\iota$, the expected generalization error satisfies
$\bigl|\mathbb{E}_{S \sim P^{\otimes \iota}, \omega \sim \mu_A}[\mathcal{R}_P(A(S, \omega)) -
\hat{\mathcal{R}}_S(A(S, \omega))]\bigr| \le \varepsilon$. -/
theorem abs_integral_generalizationError_le_of_isUniformlyStableInExpectation
    {ι H Z Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Z) [IsProbabilityMeasure P] {μA : Measure Ω} [IsProbabilityMeasure μA]
    {ℓ : H → Z → ℝ} {A : (ι → Z) → Ω → H} {ε : ℝ}
    (hstab : IsUniformlyStableInExpectation μA ℓ A ε)
    (hint_test : Integrable (fun p : (ι → Z) × Z × Ω ↦ ℓ (A p.1 p.2.2) p.2.1)
      ((Measure.pi fun _ : ι ↦ P).prod (P.prod μA)))
    (hint_emp : ∀ i : ι, Integrable (fun p : (ι → Z) × Ω ↦ ℓ (A p.1 p.2) (p.1 i))
      ((Measure.pi fun _ : ι ↦ P).prod μA)) :
    |∫ s, ∫ ω, generalizationError P ℓ (fun s' ↦ A s' ω) s ∂μA
      ∂(Measure.pi fun _ : ι ↦ P)| ≤ ε := by
  classical
  let Pι : Measure (ι → Z) := Measure.pi fun _ : ι ↦ P
  let Pprod : Measure ((ι → Z) × Z) := Pι.prod P
  have hassoc_test : Integrable (fun p : ((ι → Z) × Z) × Ω ↦ ℓ (A p.1.1 p.2) p.1.2)
      (Pprod.prod μA) :=
    ((measurePreserving_prodAssoc Pι P μA).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hint_test
  have hpop_int_prod : Integrable (fun q : (ι → Z) × Z ↦ ∫ ω, ℓ (A q.1 ω) q.2 ∂μA) Pprod :=
    hassoc_test.integral_prod_left
  have hpop_eq : (∫ s, ∫ ω, populationRisk P ℓ (A s ω) ∂μA ∂Pι) =
      ∫ q : (ι → Z) × Z, (∫ ω, ℓ (A q.1 ω) q.2 ∂μA) ∂Pprod := by
    have hae : ∀ᵐ s ∂Pι,
        (∫ ω, populationRisk P ℓ (A s ω) ∂μA) = ∫ z', ∫ ω, ℓ (A s ω) z' ∂μA ∂P := by
      filter_upwards [hint_test.prod_right_ae] with s hs
      simpa [populationRisk_apply] using
        (integral_integral_swap (f := fun z' ω ↦ ℓ (A s ω) z') hs).symm
    rw [integral_congr_ae hae, ← integral_prod _ hpop_int_prod]
  have hpop_int_Pι : Integrable (fun s ↦ ∫ ω, populationRisk P ℓ (A s ω) ∂μA) Pι := by
    refine (hpop_int_prod.integral_prod_left).congr ?_
    filter_upwards [hint_test.prod_right_ae] with s hs
    simpa [populationRisk_apply] using
      (integral_integral_swap (f := fun z' ω ↦ ℓ (A s ω) z') hs)
  have hemp_int_Pι : ∀ i : ι, Integrable (fun s ↦ ∫ ω, ℓ (A s ω) (s i) ∂μA) Pι :=
    fun i ↦ (hint_emp i).integral_prod_left
  have hsplit_inner : (∫ s, ∫ ω, generalizationError P ℓ (fun s' ↦ A s' ω) s ∂μA ∂Pι) =
      (∫ s, ∫ ω, populationRisk P ℓ (A s ω) ∂μA ∂Pι) -
        ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, ∫ s, ∫ ω, ℓ (A s ω) (s i) ∂μA ∂Pι := by
    let e_swap_inner : ((ι → Z) × Ω × Z) ≃ᵐ ((ι → Z) × Z × Ω) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ι → Z)) MeasurableEquiv.prodComm
    have hmp_inner : MeasurePreserving e_swap_inner (Pι.prod (μA.prod P)) (Pι.prod (P.prod μA)) :=
      (MeasurePreserving.id Pι).prod Measure.measurePreserving_swap
    have hint_swap_Pμ : Integrable (fun p : (ι → Z) × Ω × Z ↦ ℓ (A p.1 p.2.1) p.2.2)
        (Pι.prod (μA.prod P)) :=
      (hmp_inner.integrable_comp_emb e_swap_inner.measurableEmbedding).mpr hint_test
    have hae_emp : ∀ᵐ s ∂Pι, ∀ i : ι, Integrable (fun ω ↦ ℓ (A s ω) (s i)) μA :=
      ae_all_iff.mpr fun i ↦ (hint_emp i).prod_right_ae
    have hae_split : ∀ᵐ s ∂Pι,
        (∫ ω, generalizationError P ℓ (fun s' ↦ A s' ω) s ∂μA) =
          (∫ ω, populationRisk P ℓ (A s ω) ∂μA) -
            ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, ∫ ω, ℓ (A s ω) (s i) ∂μA := by
      filter_upwards [hint_swap_Pμ.prod_right_ae, hae_emp] with s hs_pop hs_emp
      have hpop_μ : Integrable (fun ω ↦ populationRisk P ℓ (A s ω)) μA := by
        simpa only [populationRisk_apply] using hs_pop.integral_prod_left
      have hemp_μ : Integrable
          (fun ω ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, ℓ (A s ω) (s i)) μA :=
        (integrable_finsetSum Finset.univ fun i _ ↦ hs_emp i).const_mul _
      simp only [generalizationError_apply, empiricalRisk_apply]
      rw [integral_sub hpop_μ hemp_μ, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ hs_emp i]
    rw [integral_congr_ae hae_split,
      integral_sub hpop_int_Pι
        ((integrable_finsetSum Finset.univ fun i _ ↦ hemp_int_Pι i).const_mul _),
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hemp_int_Pι i]
  have hterm : ∀ i : ι, |(∫ s, ∫ ω, populationRisk P ℓ (A s ω) ∂μA ∂Pι) -
      (∫ s, ∫ ω, ℓ (A s ω) (s i) ∂μA ∂Pι)| ≤ ε := by
    intro i
    have hmp : MeasurePreserving (swapCoordEquiv i) Pprod Pprod := measurePreserving_swapCoord P i
    have hswap_eq : (∫ q : (ι → Z) × Z, (∫ ω, ℓ (A q.1 ω) q.2 ∂μA) ∂Pprod) =
        ∫ q : (ι → Z) × Z, (∫ ω, ℓ (A (Function.update q.1 i q.2) ω) (q.1 i) ∂μA) ∂Pprod := by
      simpa [swapCoordEquiv, swapCoord] using
        (hmp.integral_comp' (fun q : (ι → Z) × Z ↦ ∫ ω, ℓ (A q.1 ω) q.2 ∂μA)).symm
    have hemp_lift : (∫ s, ∫ ω, ℓ (A s ω) (s i) ∂μA ∂Pι) =
        ∫ q : (ι → Z) × Z, (∫ ω, ℓ (A q.1 ω) (q.1 i) ∂μA) ∂Pprod := by
      simpa using (integral_prod_mul (μ := Pι) (ν := P)
        (fun s ↦ ∫ ω, ℓ (A s ω) (s i) ∂μA) (fun _ : Z ↦ (1 : ℝ))).symm
    have hfst_int : Integrable (fun q : (ι → Z) × Z ↦ ∫ ω, ℓ (A q.1 ω) (q.1 i) ∂μA) Pprod :=
      (measurePreserving_fst (μ := Pι) (ν := P)).integrable_comp_of_integrable (hemp_int_Pι i)
    have hupd_int : Integrable (fun q : (ι → Z) × Z ↦
        ∫ ω, ℓ (A (Function.update q.1 i q.2) ω) (q.1 i) ∂μA) Pprod :=
      (hmp.integrable_comp_emb (swapCoordEquiv i).measurableEmbedding).mpr hpop_int_prod
    have hae_q1 : ∀ᵐ q ∂Pprod, Integrable (fun ω ↦ ℓ (A q.1 ω) (q.1 i)) μA :=
      (((measurePreserving_fst (μ := Pι) (ν := P)).prod
        (MeasurePreserving.id μA)).integrable_comp_of_integrable (hint_emp i)).prod_right_ae
    have hae_q2 : ∀ᵐ q ∂Pprod,
        Integrable (fun ω ↦ ℓ (A (Function.update q.1 i q.2) ω) (q.1 i)) μA := by
      let eswap2 : ((ι → Z) × Z) × Ω ≃ᵐ ((ι → Z) × Z) × Ω :=
        MeasurableEquiv.prodCongr (swapCoordEquiv i) (MeasurableEquiv.refl Ω)
      exact ((hmp.prod (MeasurePreserving.id μA)).integrable_comp_emb
        eswap2.measurableEmbedding).mpr hassoc_test |>.prod_right_ae
    have hdiff_eq : (∫ s, ∫ ω, populationRisk P ℓ (A s ω) ∂μA ∂Pι) -
          (∫ s, ∫ ω, ℓ (A s ω) (s i) ∂μA ∂Pι) =
        ∫ q : (ι → Z) × Z,
          (∫ ω, (ℓ (A (Function.update q.1 i q.2) ω) (q.1 i) - ℓ (A q.1 ω) (q.1 i)) ∂μA)
          ∂Pprod := by
      rw [hpop_eq, hswap_eq, hemp_lift, ← integral_sub hupd_int hfst_int]
      refine integral_congr_ae ?_
      filter_upwards [hae_q1, hae_q2] with q hq1 hq2
      rw [← integral_sub hq2 hq1]
    have hnorm_int : Integrable (fun q : (ι → Z) × Z ↦
        ‖∫ ω, (ℓ (A (Function.update q.1 i q.2) ω) (q.1 i) - ℓ (A q.1 ω) (q.1 i)) ∂μA‖)
        Pprod := by
      refine (hupd_int.sub hfst_int).norm.congr ?_
      filter_upwards [hae_q1, hae_q2] with q hq1 hq2
      dsimp [Pi.sub_apply]
      rw [← integral_sub hq2 hq1]
    rw [hdiff_eq, ← Real.norm_eq_abs]
    calc
      ‖∫ q : (ι → Z) × Z,
          (∫ ω, (ℓ (A (Function.update q.1 i q.2) ω) (q.1 i) - ℓ (A q.1 ω) (q.1 i)) ∂μA)
          ∂Pprod‖
        ≤ ∫ q : (ι → Z) × Z,
            ‖∫ ω, (ℓ (A (Function.update q.1 i q.2) ω) (q.1 i) - ℓ (A q.1 ω) (q.1 i)) ∂μA‖
            ∂Pprod := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : (ι → Z) × Z, ε ∂Pprod := by
          refine integral_mono hnorm_int (integrable_const ε) fun q ↦ ?_
          rw [Real.norm_eq_abs]
          exact hstab.abs_integral_sub_le
            (differInAtMostOne_symm (differInAtMostOne_update q.1 i q.2)) (q.1 i)
      _ = ε := by simp
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have havg : (∫ s, ∫ ω, generalizationError P ℓ (fun s' ↦ A s' ω) s ∂μA ∂Pι) =
      ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι,
        ((∫ s, ∫ ω, populationRisk P ℓ (A s ω) ∂μA ∂Pι) -
          (∫ s, ∫ ω, ℓ (A s ω) (s i) ∂μA ∂Pι)) := by
    rw [hsplit_inner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hcard_pos.ne']
  rw [havg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
  calc
    ((Fintype.card ι : ℕ) : ℝ)⁻¹ * |∑ i : ι,
        ((∫ s, ∫ ω, populationRisk P ℓ (A s ω) ∂μA ∂Pι) -
          (∫ s, ∫ ω, ℓ (A s ω) (s i) ∂μA ∂Pι))|
      ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι,
          |(∫ s, ∫ ω, populationRisk P ℓ (A s ω) ∂μA ∂Pι) -
            (∫ s, ∫ ω, ℓ (A s ω) (s i) ∂μA ∂Pι)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
    _ ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ _ : ι, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (inv_nonneg.mpr hcard_pos.le)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

end UniformStabilityInExpectation

/-! ### Measurability, Sensitivity, and Expected Generalization Error -/

section MeasurabilityAndSensitivity

private lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} {C : ℝ} (hf : ∀ a, |f a| ≤ C) :
    |∫ a, f a ∂ν| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := C)
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hf a)
  simpa [Real.norm_eq_abs] using h

/-- Borel measurability of the composed population risk $s \mapsto \mathcal{R}_P(A(s))$ on an
s-finite measure space when $(s, z) \mapsto \ell(A(s), z)$ is jointly measurable. -/
theorem measurable_populationRisk_comp {ι H Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [SFinite P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z)) :
    Measurable (fun s : ι → Z ↦ populationRisk P ℓ (A s)) := by
  simp only [populationRisk_apply]
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of the composed empirical risk $s \mapsto \hat{\mathcal{R}}_s(A(s))$ over a
finite index set when $(s, z) \mapsto \ell(A(s), z)$ is jointly measurable. -/
theorem measurable_empiricalRisk_comp {ι H Z : Type*} [Fintype ι] [MeasurableSpace Z]
    {ℓ : H → Z → ℝ} {A : (ι → Z) → H}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z)) :
    Measurable (fun s : ι → Z ↦ empiricalRisk ℓ (A s) s) := by
  have hterm : ∀ i : ι, Measurable (fun s : ι → Z ↦ ℓ (A s) (s i)) := fun i ↦
    hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))
  simpa [empiricalRisk_apply] using (Finset.measurable_sum Finset.univ fun i _ ↦ hterm i).const_mul
    (((Fintype.card ι : ℕ) : ℝ)⁻¹)

/-- Borel measurability of `PaperLib.ProbabilityTheory.generalizationError` when
$(s, z) \mapsto \ell(A(s), z)$ is jointly measurable. -/
theorem measurable_generalizationError {ι H Z : Type*} [Fintype ι] [MeasurableSpace Z]
    (P : Measure Z) [SFinite P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z)) :
    Measurable (generalizationError P ℓ A) := by
  rw [generalizationError_def]
  exact (measurable_populationRisk_comp P hmeas).sub (measurable_empiricalRisk_comp hmeas)

private lemma integrable_loss_slice_of_bdd {ι H Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsFiniteMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {L : ℝ}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (hbdd : ∀ s z, |ℓ (A s) z| ≤ L) (s : ι → Z) :
    Integrable (fun z ↦ ℓ (A s) z) P := by
  have hsm : StronglyMeasurable (fun z ↦ ℓ (A s) z) :=
    (hmeas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  exact Integrable.of_bound hsm.aestronglyMeasurable L
    (Filter.Eventually.of_forall fun z ↦ hbdd s z)

private lemma abs_loss_le_of_nonneg_le {H Z : Type*} {ℓ : H → Z → ℝ} {L : ℝ}
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) (h : H) (z : Z) : |ℓ h z| ≤ L :=
  abs_le.mpr ⟨by linarith [h0 h z, hL h z], hL h z⟩

/-- Single-coordinate sensitivity of `generalizationError` under $\gamma$-uniform stability and
$[0, L]$-valued loss: modifying coordinate $i \in \iota$ alters $\mathrm{gen}(s)$ by at most
$2\gamma + L / |\iota|$. -/
theorem abs_generalizationError_sub_le {ι H Z : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) (i : ι) {s s' : ι → Z}
    (hs : ∀ j, j ≠ i → s j = s' j) :
    |generalizationError P ℓ A s - generalizationError P ℓ A s'| ≤
      2 * γ + L / (Fintype.card ι : ℝ) := by
  classical
  have hbdd : ∀ s₀ z, |ℓ (A s₀) z| ≤ L := fun s₀ z ↦ abs_loss_le_of_nonneg_le h0 hL (A s₀) z
  have hpop : |populationRisk P ℓ (A s) - populationRisk P ℓ (A s')| ≤ γ := by
    rw [populationRisk_apply, populationRisk_apply,
      ← integral_sub (integrable_loss_slice_of_bdd P hmeas hbdd s)
        (integrable_loss_slice_of_bdd P hmeas hbdd s')]
    exact abs_integral_le_of_abs_le P (fun z ↦ hstab i s s' hs z)
  have hemp : |empiricalRisk ℓ (A s) s - empiricalRisk ℓ (A s') s'| ≤
      γ + L / (Fintype.card ι : ℝ) := by
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [empiricalRisk_apply, empiricalRisk_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hcard_pos.le), ← Finset.sum_sub_distrib]
    have hsum : |∑ j : ι, (ℓ (A s) (s j) - ℓ (A s') (s' j))| ≤
        (Fintype.card ι : ℝ) * γ + L := by
      calc |∑ j : ι, (ℓ (A s) (s j) - ℓ (A s') (s' j))|
          ≤ ∑ j : ι, |ℓ (A s) (s j) - ℓ (A s') (s' j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, (γ + if j = i then L else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hji : j = i
            · subst hji
              have hneZ : Nonempty Z := ⟨s j⟩
              have hγ : 0 ≤ γ := hstab.nonneg
              have hdiff : |ℓ (A s) (s j) - ℓ (A s') (s' j)| ≤ L :=
                abs_le.mpr ⟨by linarith [h0 (A s) (s j), hL (A s') (s' j)],
                  by linarith [hL (A s) (s j), h0 (A s') (s' j)]⟩
              simp only [↓reduceIte]; linarith
            · simp only [hji, ↓reduceIte, add_zero, ← hs j hji]
              exact hstab i s s' hs (s j)
        _ = (Fintype.card ι : ℝ) * γ + L := by
            simp [Finset.sum_add_distrib, nsmul_eq_mul]
    calc ((Fintype.card ι : ℕ) : ℝ)⁻¹ * |∑ j : ι, (ℓ (A s) (s j) - ℓ (A s') (s' j))|
        ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * γ + L) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
      _ = γ + L / (Fintype.card ι : ℝ) := by
          rw [mul_add, inv_mul_cancel_left₀ hcard_pos.ne', div_eq_inv_mul]
  have hdecomp : generalizationError P ℓ A s - generalizationError P ℓ A s' =
      (populationRisk P ℓ (A s) - populationRisk P ℓ (A s')) -
        (empiricalRisk ℓ (A s) s - empiricalRisk ℓ (A s') s') := by
    simp only [generalizationError_apply]; ring
  rw [hdecomp]
  calc |(populationRisk P ℓ (A s) - populationRisk P ℓ (A s')) -
          (empiricalRisk ℓ (A s) s - empiricalRisk ℓ (A s') s')|
      ≤ |populationRisk P ℓ (A s) - populationRisk P ℓ (A s')| +
          |empiricalRisk ℓ (A s) s - empiricalRisk ℓ (A s') s'| := abs_sub _ _
    _ ≤ γ + (γ + L / (Fintype.card ι : ℝ)) := add_le_add hpop hemp
    _ = 2 * γ + L / (Fintype.card ι : ℝ) := by ring

/-- Under $\gamma$-uniform stability and bounded loss $|\ell(h, z)| \le L$, the expected
generalization error over an i.i.d. product sample $s \sim P^{\otimes \iota}$ on a nonempty finite
index set satisfies $|\mathbb{E}[\mathrm{gen}(s)]| \le \gamma$. -/
theorem abs_integral_generalizationError_pi_le {ι H Z : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (hbdd : ∀ h z, |ℓ h z| ≤ L) :
    |∫ s, generalizationError P ℓ A s ∂Measure.pi (fun _ : ι ↦ P)| ≤ γ := by
  classical
  let π : Measure (ι → Z) := Measure.pi fun _ : ι ↦ P
  have hpop_int : Integrable (fun s : ι → Z ↦ populationRisk P ℓ (A s)) π := by
    refine Integrable.of_bound (measurable_populationRisk_comp P hmeas).aestronglyMeasurable L
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, populationRisk_apply]
    exact abs_integral_le_of_abs_le P (fun z ↦ hbdd (A s) z)
  have hcoord_int : ∀ i : ι, Integrable (fun s : ι → Z ↦ ℓ (A s) (s i)) π := fun i ↦
    Integrable.of_bound
      (hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))).aestronglyMeasurable L
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hbdd (A s) (s i))
  have hemp_int : Integrable (fun s : ι → Z ↦ empiricalRisk ℓ (A s) s) π := by
    simp only [empiricalRisk_apply]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i).const_mul _
  have hcoord_bound : ∀ i : ι,
      |(∫ s, populationRisk P ℓ (A s) ∂π) - ∫ s, ℓ (A s) (s i) ∂π| ≤ γ := by
    intro i
    have hswap : ∫ s, ℓ (A s) (s i) ∂π =
        ∫ s, (∫ z, ℓ (A (Function.update s i z)) z ∂P) ∂π := by
      have hpi := (TauCeti.integral_integral_update_pi (μ := fun _ : ι ↦ P) i (hcoord_int i)).symm
      simpa using hpi
    have hupd_int : Integrable (fun s : ι → Z ↦ ∫ z, ℓ (A (Function.update s i z)) z ∂P) π := by
      have hm : Measurable (fun p : (ι → Z) × Z ↦ ℓ (A (Function.update p.1 i p.2)) p.2) :=
        hmeas.comp (measurable_update'.prodMk measurable_snd)
      refine Integrable.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable L
        (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_integral_le_of_abs_le P (fun z ↦ hbdd (A (Function.update s i z)) z)
    rw [hswap, ← integral_sub hpop_int hupd_int]
    have hpt : ∀ s : ι → Z,
        |populationRisk P ℓ (A s) - ∫ z, ℓ (A (Function.update s i z)) z ∂P| ≤ γ := by
      intro s
      have hz1 : Integrable (fun z ↦ ℓ (A s) z) P :=
        integrable_loss_slice_of_bdd P hmeas (fun s₀ z ↦ hbdd (A s₀) z) s
      have hz2 : Integrable (fun z ↦ ℓ (A (Function.update s i z)) z) P := by
        have hm : Measurable (fun z ↦ ℓ (A (Function.update s i z)) z) :=
          hmeas.comp ((measurable_update s).prodMk measurable_id)
        exact Integrable.of_bound hm.aestronglyMeasurable L
          (Filter.Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs]; exact hbdd (A (Function.update s i z)) z)
      rw [populationRisk_apply, ← integral_sub hz1 hz2]
      exact abs_integral_le_of_abs_le P (fun z ↦ hstab.abs_sub_update_le i s z z)
    exact abs_integral_le_of_abs_le π hpt
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrew : ∫ s, generalizationError P ℓ A s ∂π =
      ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
        ∑ i : ι, ((∫ s, populationRisk P ℓ (A s) ∂π) - ∫ s, ℓ (A s) (s i) ∂π) := by
    simp only [generalizationError_def]
    rw [integral_sub hpop_int hemp_int]
    simp only [empiricalRisk_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hcard_pos.ne']
  rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
  calc ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
          |∑ i : ι, ((∫ s, populationRisk P ℓ (A s) ∂π) - ∫ s, ℓ (A s) (s i) ∂π)|
      ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
          ∑ i : ι, |(∫ s, populationRisk P ℓ (A s) ∂π) - ∫ s, ℓ (A s) (s i) ∂π| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
    _ ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ _i : ι, γ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord_bound i)
          (inv_nonneg.mpr hcard_pos.le)
    _ = γ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hcard_pos.ne']

end MeasurabilityAndSensitivity

/-! ### Bousquet--Klochkov--Zhivotovskiy Centered Stability Functions -/

section BKZReduction

/-- The $i$-th centered stability function of Bousquet, Klochkov, and Zhivotovskiy:
$$g_i(s) = \int_Z \left(\int_Z \ell(A(s^{i \leftarrow z'}), z)\,dP(z')\right) dP(z) -
  \int_Z \ell(A(s^{i \leftarrow z'}), s_i)\,dP(z'),$$
obtained by averaging coordinate $i$ of $A(s)$ over an independent draw $z' \sim P$ and centering
its evaluation at $s_i$ against $z \sim P$. -/
noncomputable def bkzStabilityFunction {ι H Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (i : ι) (s : ι → Z) : ℝ := by
  classical
  exact (∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P) -
    ∫ z', ℓ (A (Function.update s i z')) (s i) ∂P

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.bkzStabilityFunction`. -/
@[grind =]
theorem bkzStabilityFunction_apply {ι H Z : Type*} [de : DecidableEq ι] [MeasurableSpace Z]
    (P : Measure Z) (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (i : ι) (s : ι → Z) :
    bkzStabilityFunction P ℓ A i s =
      (∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P) -
        ∫ z', ℓ (A (Function.update s i z')) (s i) ∂P := by
  unfold bkzStabilityFunction
  rw [Subsingleton.elim de (Classical.decEq ι)]

/-- Definitional equality for `PaperLib.ProbabilityTheory.bkzStabilityFunction`. -/
theorem bkzStabilityFunction_def {ι H Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    (P : Measure Z) (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (i : ι) :
    bkzStabilityFunction P ℓ A i = fun s ↦
      (∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P) -
        ∫ z', ℓ (A (Function.update s i z')) (s i) ∂P := by
  ext s
  exact bkzStabilityFunction_apply P ℓ A i s

private lemma measurable_bkz_inner {ι H Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    (P : Measure Z) [SFinite P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z)) (i : ι) :
    Measurable (fun p : (ι → Z) × Z ↦ ∫ z', ℓ (A (Function.update p.1 i z')) p.2 ∂P) := by
  have hm : Measurable (fun q : ((ι → Z) × Z) × Z ↦
      ℓ (A (Function.update q.1.1 i q.2)) q.1.2) :=
    hmeas.comp ((measurable_update'.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      measurable_fst.snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of `PaperLib.ProbabilityTheory.bkzStabilityFunction` on $Z^\iota$
when $P$ is s-finite and $(s, z) \mapsto \ell(A(s), z)$ is jointly measurable. -/
theorem measurable_bkzStabilityFunction {ι H Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [SFinite P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z)) (i : ι) :
    Measurable (bkzStabilityFunction P ℓ A i) := by
  classical
  have h1 : Measurable (fun s : ι → Z ↦
      ∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P) :=
    (measurable_bkz_inner P hmeas i).stronglyMeasurable.integral_prod_right'.measurable
  have h2_joint : Measurable (fun p : (ι → Z) × Z ↦
      ℓ (A (Function.update p.1 i p.2)) (p.1 i)) :=
    hmeas.comp (measurable_update'.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have h2 : Measurable (fun s : ι → Z ↦
      ∫ z', ℓ (A (Function.update s i z')) (s i) ∂P) :=
    h2_joint.stronglyMeasurable.integral_prod_right'.measurable
  rw [bkzStabilityFunction_def]
  exact h1.sub h2

private lemma abs_le_abs_add_of_abs_sub_le {a b c : ℝ} (h : |a - b| ≤ c) : |b| ≤ |a| + c := by
  rw [abs_le] at h ⊢
  exact ⟨by linarith [neg_le_abs a], by linarith [le_abs_self a]⟩

private lemma integrable_update_arg_of_stable {ι H Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    (P : Measure Z) [IsFiniteMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ : ℝ}
    (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (i : ι) (s : ι → Z) (z : Z) :
    Integrable (fun z' ↦ ℓ (A (Function.update s i z')) z) P := by
  have hm : Measurable (fun z' ↦ ℓ (A (Function.update s i z')) z) :=
    hmeas.comp ((measurable_update s).prodMk measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable (|ℓ (A s) z| + γ)
    (Filter.Eventually.of_forall fun z' ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_abs_add_of_abs_sub_le (hstab.abs_sub_update_le i s z' z)

private lemma abs_sub_integral_update_le {ι H Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ : ℝ}
    (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (i : ι) (s : ι → Z) (z : Z) :
    |ℓ (A s) z - ∫ z', ℓ (A (Function.update s i z')) z ∂P| ≤ γ := by
  have hc : ℓ (A s) z = ∫ _z', ℓ (A s) z ∂P := by simp
  have hsub : ℓ (A s) z - ∫ z', ℓ (A (Function.update s i z')) z ∂P =
      ∫ z', (ℓ (A s) z - ℓ (A (Function.update s i z')) z) ∂P := by
    rw [integral_sub (integrable_const _) (integrable_update_arg_of_stable P hstab hmeas i s z),
      ← hc]
  rw [hsub]
  exact abs_integral_le_of_abs_le P (fun z' ↦ hstab.abs_sub_update_le i s z' z)

private lemma integrable_bkz_inner_of_stable {ι H Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ : ℝ}
    (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    {s : ι → Z} (hint : Integrable (fun z ↦ ℓ (A s) z) P) (i : ι) :
    Integrable (fun z ↦ ∫ z', ℓ (A (Function.update s i z')) z ∂P) P := by
  have hm : Measurable (fun z ↦ ∫ z', ℓ (A (Function.update s i z')) z ∂P) :=
    (measurable_bkz_inner P hmeas i).comp (measurable_const.prodMk measurable_id)
  refine (hint.norm.add (integrable_const γ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  exact abs_le_abs_add_of_abs_sub_le (abs_sub_integral_update_le P hstab hmeas i s z)

/-- Deterministic Bousquet--Klochkov--Zhivotovskiy comparison bound: for every $\gamma$-uniformly
stable algorithm $A$ and sample $s : \iota \to Z$ whose loss $z \mapsto \ell(A(s), z)$ is
$P$-integrable, the sum $\sum_{i \in \iota} g_i(s)$ approximates $|\iota|\,\mathrm{gen}(s)$ within
$2|\iota|\gamma$. -/
theorem abs_card_mul_generalizationError_sub_sum_bkzStabilityFunction_le {ι H Z : Type*}
    [Fintype ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    {s : ι → Z} (hint : Integrable (fun z ↦ ℓ (A s) z) P) :
    |((Fintype.card ι : ℕ) : ℝ) * generalizationError P ℓ A s -
        ∑ i : ι, bkzStabilityFunction P ℓ A i s| ≤
      2 * (Fintype.card ι : ℝ) * γ := by
  classical
  rw [card_mul_generalizationError, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : ι,
      |(populationRisk P ℓ (A s) - ℓ (A s) (s i)) - bkzStabilityFunction P ℓ A i s| ≤ 2 * γ := by
    intro i
    have hpop : |populationRisk P ℓ (A s) -
        ∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P| ≤ γ := by
      rw [populationRisk_apply,
        ← integral_sub hint (integrable_bkz_inner_of_stable P hstab hmeas hint i)]
      exact abs_integral_le_of_abs_le P (fun z ↦ abs_sub_integral_update_le P hstab hmeas i s z)
    have hemp : |ℓ (A s) (s i) - ∫ z', ℓ (A (Function.update s i z')) (s i) ∂P| ≤ γ :=
      abs_sub_integral_update_le P hstab hmeas i s (s i)
    have hrew : (populationRisk P ℓ (A s) - ℓ (A s) (s i)) - bkzStabilityFunction P ℓ A i s =
        (populationRisk P ℓ (A s) - ∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P) -
          (ℓ (A s) (s i) - ∫ z', ℓ (A (Function.update s i z')) (s i) ∂P) := by
      rw [bkzStabilityFunction_apply]; ring
    rw [hrew]
    linarith [abs_sub (populationRisk P ℓ (A s) -
        ∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P)
      (ℓ (A s) (s i) - ∫ z', ℓ (A (Function.update s i z')) (s i) ∂P)]
  calc |∑ i : ι, ((populationRisk P ℓ (A s) - ℓ (A s) (s i)) - bkzStabilityFunction P ℓ A i s)|
      ≤ ∑ i : ι, |(populationRisk P ℓ (A s) - ℓ (A s) (s i)) - bkzStabilityFunction P ℓ A i s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (2 * γ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * (Fintype.card ι : ℝ) * γ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Deterministic Bousquet--Klochkov--Zhivotovskiy comparison bound under bounded loss
$|\ell(h, z)| \le L$. -/
theorem abs_card_mul_generalizationError_sub_sum_bkzStabilityFunction_le_of_bdd {ι H Z : Type*}
    [Fintype ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (hbdd : ∀ h z, |ℓ h z| ≤ L) (s : ι → Z) :
    |((Fintype.card ι : ℕ) : ℝ) * generalizationError P ℓ A s -
        ∑ i : ι, bkzStabilityFunction P ℓ A i s| ≤
      2 * (Fintype.card ι : ℝ) * γ :=
  abs_card_mul_generalizationError_sub_sum_bkzStabilityFunction_le P hstab hmeas
    (integrable_loss_slice_of_bdd P hmeas (fun s₀ z ↦ hbdd (A s₀) z) s)

/-- Normalized Bousquet--Klochkov--Zhivotovskiy comparison bound on a nonempty finite index set:
$|\mathrm{gen}(s) - |\iota|^{-1} \sum_{i \in \iota} g_i(s)| \le 2\gamma$. -/
theorem abs_generalizationError_sub_empiricalExpectation_bkzStabilityFunction_le {ι H Z : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    {s : ι → Z} (hint : Integrable (fun z ↦ ℓ (A s) z) P) :
    |generalizationError P ℓ A s -
        ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, bkzStabilityFunction P ℓ A i s| ≤ 2 * γ := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmul := abs_card_mul_generalizationError_sub_sum_bkzStabilityFunction_le P hstab hmeas hint
  have hrew : generalizationError P ℓ A s -
      ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, bkzStabilityFunction P ℓ A i s =
        ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
          (((Fintype.card ι : ℕ) : ℝ) * generalizationError P ℓ A s -
            ∑ i : ι, bkzStabilityFunction P ℓ A i s) := by
    rw [mul_sub, inv_mul_cancel_left₀ hcard_pos.ne']
  rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
  calc ((Fintype.card ι : ℕ) : ℝ)⁻¹ *
          |((Fintype.card ι : ℕ) : ℝ) * generalizationError P ℓ A s -
            ∑ i : ι, bkzStabilityFunction P ℓ A i s|
      ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * (2 * (Fintype.card ι : ℝ) * γ) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hcard_pos.le)
    _ = 2 * γ := by field_simp [hcard_pos.ne']

private lemma integral_bounds_of_bounds {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : α → ℝ) {L : ℝ} (hm : Measurable f)
    (h0 : ∀ a, 0 ≤ f a) (hL : ∀ a, f a ≤ L) : 0 ≤ ∫ a, f a ∂ν ∧ ∫ a, f a ∂ν ≤ L := by
  have hint : Integrable f ν := Integrable.of_bound hm.aestronglyMeasurable L
    (Filter.Eventually.of_forall fun a ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [h0 a, hL a], hL a⟩)
  refine ⟨integral_nonneg h0, ?_⟩
  simpa using integral_mono_ae hint (integrable_const L) (Filter.Eventually.of_forall hL)

/-- Pointwise uniform bound $|g_i(s)| \le L$ on `bkzStabilityFunction` whenever the loss takes
values in $[0, L]$. -/
theorem abs_bkzStabilityFunction_le {ι H Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {L : ℝ}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) (i : ι) (s : ι → Z) :
    |bkzStabilityFunction P ℓ A i s| ≤ L := by
  classical
  have hinner (z : Z) := integral_bounds_of_bounds P (fun z' ↦ ℓ (A (Function.update s i z')) z)
    (hmeas.comp ((measurable_update s).prodMk measurable_const))
    (fun z' ↦ h0 _ _) (fun z' ↦ hL _ _)
  have houter := integral_bounds_of_bounds P
    (fun z ↦ ∫ z', ℓ (A (Function.update s i z')) z ∂P)
    ((measurable_bkz_inner P hmeas i).comp (measurable_const.prodMk measurable_id))
    (fun z ↦ (hinner z).1) (fun z ↦ (hinner z).2)
  rw [bkzStabilityFunction_apply]
  exact abs_le.mpr ⟨by linarith [houter.1, (hinner (s i)).2],
    by linarith [houter.2, (hinner (s i)).1]⟩

/-- Almost-everywhere bound $|\mu[g_i(S) \mid m]| \le L$ on the conditional expectation of
`bkzStabilityFunction` with respect to any $\sigma$-algebra $m$ (such as $\sigma(S_i)$) when the
loss takes values in $[0, L]$. -/
theorem ae_abs_condExp_bkzStabilityFunction_le {Ω ι H Z : Type*} {_mΩ : MeasurableSpace Ω}
    [MeasurableSpace Z] (μ : Measure Ω) (m : MeasurableSpace Ω) (P : Measure Z)
    [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {L : ℝ}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) (S : ι → Ω → Z) (i : ι) :
    ∀ᵐ ω ∂μ, |μ[fun ω ↦ bkzStabilityFunction P ℓ A i (fun k ↦ S k ω) | m] ω| ≤ L :=
  ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall fun ω ↦
    abs_bkzStabilityFunction_le P hmeas h0 hL i (fun k ↦ S k ω))

/-- Exact fiber centering of `bkzStabilityFunction`: integrating $z \mapsto g_i(s^{i \leftarrow z})$
against $P$ yields $0$ for every sample configuration $s : \iota \to Z$. -/
theorem integral_bkzStabilityFunction_update {ι H Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (ℓ : H → Z → ℝ) (A : (ι → Z) → H) (i : ι)
    (s : ι → Z) :
    ∫ z, bkzStabilityFunction P ℓ A i (Function.update s i z) ∂P = 0 := by
  let f : Z → ℝ := fun z ↦ ∫ z', ℓ (A (Function.update s i z')) z ∂P
  have hpt : ∀ z : Z,
      bkzStabilityFunction P ℓ A i (Function.update s i z) = (∫ w, f w ∂P) - f z := by
    intro z
    rw [bkzStabilityFunction_apply]
    simp [f]
  simp only [hpt]
  by_cases hf : Integrable f P
  · rw [integral_sub (integrable_const _) hf]
    simp
  · have hC : ∫ w, f w ∂P = 0 := integral_undef hf
    simp [hC, integral_neg]

private lemma blockSigma_singleton {Ω ι Z : Type*} [MeasurableSpace Z]
    (S : ι → Ω → Z) (i : ι) :
    TauCeti.Probability.blockSigma S ({i} : Set ι) = MeasurableSpace.comap (S i) inferInstance := by
  simp [TauCeti.Probability.blockSigma_def]

/-- Complement conditional centering of `bkzStabilityFunction` for an independent random sample
$S = (S_k)_{k \in \iota}$ whose $i$-th coordinate has marginal law $P$:
$$\mu\bigl[g_i(S) \;\big|\; \sigma(S_k : k \ne i)\bigr] = 0 \quad \mu\text{-a.e.}$$ -/
theorem condExp_bkzStabilityFunction_blockSigma_compl {Ω ι H Z : Type*} [mΩ : MeasurableSpace Ω]
    [mZ : MeasurableSpace Z] (μ : Measure Ω) [IsFiniteMeasure μ] (P : Measure Z)
    [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    {S : ι → Ω → Z} (hindep : iIndepFun S μ) (hS : ∀ k, Measurable (S k)) (i : ι)
    (hlaw : HasLaw (S i) P μ)
    (hint : Integrable (fun ω ↦ bkzStabilityFunction P ℓ A i (fun k ↦ S k ω)) μ) :
    μ[fun ω ↦ bkzStabilityFunction P ℓ A i (fun k ↦ S k ω) |
        TauCeti.Probability.blockSigma S ({i}ᶜ : Set ι)] =ᵐ[μ] 0 := by
  classical
  let X : Ω → (({i}ᶜ : Set ι) → Z) := fun ω j ↦ S j.val ω
  let recon : (({i}ᶜ : Set ι) → Z) × Z → (ι → Z) :=
    fun p k ↦ if hk : k = i then p.2 else p.1 ⟨k, hk⟩
  have hrecon_meas : Measurable recon := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hk : k = i
    · simp only [recon, hk, ↓reduceDIte]
      exact measurable_snd
    · simp only [recon, hk, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k, hk⟩ : ({i}ᶜ : Set ι))).comp measurable_fst
  have hm : TauCeti.Probability.blockSigma S ({i}ᶜ : Set ι) ≤ mΩ :=
    TauCeti.Probability.blockSigma_le ({i}ᶜ : Set ι) (fun k _ ↦ hS k)
  have hX : Measurable[TauCeti.Probability.blockSigma S ({i}ᶜ : Set ι)] X := by
    rw [TauCeti.Probability.blockSigma_eq_comap_restrict S ({i}ᶜ : Set ι)]
    exact comap_measurable X
  have hind : Indep (mZ.comap (S i)) (TauCeti.Probability.blockSigma S ({i}ᶜ : Set ι)) μ := by
    rw [← blockSigma_singleton S i]
    exact TauCeti.Probability.indep_blockSigma_of_disjoint hindep hS disjoint_compl_right
  have hcomp_eq : ∀ ω : Ω, ∀ y : Z,
      recon (X ω, y) = Function.update (fun k ↦ S k ω) i y := by
    intro ω y; ext k
    by_cases hk : k = i
    · subst hk; simp [recon]
    · simp [recon, X, hk]
  have hself : ∀ ω : Ω, recon (X ω, S i ω) = (fun k ↦ S k ω) := fun ω ↦ by
    rw [hcomp_eq]; simp
  let f : (({i}ᶜ : Set ι) → Z) × Z → ℝ := fun p ↦ bkzStabilityFunction P ℓ A i (recon p)
  have hf : StronglyMeasurable f :=
    ((measurable_bkzStabilityFunction P hmeas i).comp hrecon_meas).stronglyMeasurable
  have hint' : Integrable (fun ω ↦ f (X ω, S i ω)) μ := by
    simpa only [f, hself] using hint
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hX (hS i) hind
    hf hint'
  have hce' : μ[fun ω ↦ bkzStabilityFunction P ℓ A i (fun k ↦ S k ω) |
        TauCeti.Probability.blockSigma S ({i}ᶜ : Set ι)] =ᵐ[μ]
      fun ω ↦ ∫ y, f (X ω, y) ∂P := by
    simpa only [f, hself, hlaw.map_eq] using hce
  refine hce'.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.zero_apply, f, hcomp_eq]
  exact integral_bkzStabilityFunction_update P ℓ A i (fun k ↦ S k ω)

/-- Complement conditional centering of `bkzStabilityFunction` under $[0, L]$-valued loss,
discharging integrability automatically on any finite measure space. -/
theorem condExp_bkzStabilityFunction_blockSigma_compl_of_bdd {Ω ι H Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {L : ℝ}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L)
    {S : ι → Ω → Z} (hindep : iIndepFun S μ) (hS : ∀ k, Measurable (S k)) (i : ι)
    (hlaw : HasLaw (S i) P μ) :
    μ[fun ω ↦ bkzStabilityFunction P ℓ A i (fun k ↦ S k ω) |
        TauCeti.Probability.blockSigma S ({i}ᶜ : Set ι)] =ᵐ[μ] 0 := by
  have hmS : Measurable (fun ω k ↦ S k ω) := Measurable.of_eval hS
  have hint : Integrable (fun ω ↦ bkzStabilityFunction P ℓ A i (fun k ↦ S k ω)) μ :=
    Integrable.of_bound
      ((measurable_bkzStabilityFunction P hmeas i).comp hmS).aestronglyMeasurable L
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_bkzStabilityFunction_le P hmeas h0 hL i (fun k ↦ S k ω))
  exact condExp_bkzStabilityFunction_blockSigma_compl μ P hmeas hindep hS i hlaw hint

/-- Canonical product-space complement conditional centering of `bkzStabilityFunction` on
$(Z^\iota, P^{\otimes \iota})$ for a finite index set $\iota$. -/
theorem condExp_bkzStabilityFunction_blockSigma_compl_pi {ι H Z : Type*} [Fintype ι]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (i : ι) (hint : Integrable (bkzStabilityFunction P ℓ A i) (Measure.pi fun _ : ι ↦ P)) :
    (Measure.pi fun _ : ι ↦ P)[bkzStabilityFunction P ℓ A i |
        TauCeti.Probability.blockSigma (fun k (s : ι → Z) ↦ s k) ({i}ᶜ : Set ι)] =ᵐ[
      Measure.pi fun _ : ι ↦ P] 0 := by
  have hindep : iIndepFun (fun k (s : ι → Z) ↦ s k) (Measure.pi fun _ : ι ↦ P) :=
    iIndepFun_pi (μ := fun _ : ι ↦ P) (fun _ ↦ aemeasurable_id)
  have hlaw : HasLaw (fun s : ι → Z ↦ s i) P (Measure.pi fun _ : ι ↦ P) :=
    (measurePreserving_eval (μ := fun _ : ι ↦ P) i).hasLaw
  exact condExp_bkzStabilityFunction_blockSigma_compl (Measure.pi fun _ : ι ↦ P) P hmeas hindep
    (fun k ↦ measurable_pi_apply k) i hlaw hint

/-- Canonical product-space complement conditional centering of `bkzStabilityFunction` on
$(Z^\iota, P^{\otimes \iota})$ under $[0, L]$-valued loss. -/
theorem condExp_bkzStabilityFunction_blockSigma_compl_pi_of_bdd {ι H Z : Type*} [Fintype ι]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {L : ℝ}
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) (i : ι) :
    (Measure.pi fun _ : ι ↦ P)[bkzStabilityFunction P ℓ A i |
        TauCeti.Probability.blockSigma (fun k (s : ι → Z) ↦ s k) ({i}ᶜ : Set ι)] =ᵐ[
      Measure.pi fun _ : ι ↦ P] 0 :=
  condExp_bkzStabilityFunction_blockSigma_compl_pi P hmeas i
    (Integrable.of_bound (measurable_bkzStabilityFunction P hmeas i).aestronglyMeasurable L
      (Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact abs_bkzStabilityFunction_le P hmeas h0 hL i s))

/-- Off-diagonal coordinate sensitivity of `bkzStabilityFunction`: under $\gamma$-uniform stability,
modifying sample coordinate $j \ne i$ changes $g_i(s)$ by at most $2\gamma$. -/
theorem abs_bkzStabilityFunction_sub_le {ι H Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ : ℝ}
    (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    {i j : ι} (hij : j ≠ i) {s s' : ι → Z} (hs : ∀ k, k ≠ j → s k = s' k)
    (hint : Integrable (fun z ↦ ℓ (A s) z) P) :
    |bkzStabilityFunction P ℓ A i s - bkzStabilityFunction P ℓ A i s'| ≤ 2 * γ := by
  classical
  have hsi : s i = s' i := hs i hij.symm
  have hupd_agree : ∀ (z' : Z) (k : ι), k ≠ j →
      Function.update s i z' k = Function.update s' i z' k := by
    intro z' k hkj
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, hs k hkj]
  have hinner_diff : ∀ z : Z,
      |(∫ z', ℓ (A (Function.update s i z')) z ∂P) -
          ∫ z', ℓ (A (Function.update s' i z')) z ∂P| ≤ γ := by
    intro z
    rw [← integral_sub (integrable_update_arg_of_stable P hstab hmeas i s z)
      (integrable_update_arg_of_stable P hstab hmeas i s' z)]
    exact abs_integral_le_of_abs_le P (fun z' ↦
      hstab j (Function.update s i z') (Function.update s' i z') (hupd_agree z') z)
  have hint' : Integrable (fun z ↦ ℓ (A s') z) P := by
    have hm : Measurable (fun z ↦ ℓ (A s') z) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    refine (hint.norm.add (integrable_const γ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    exact abs_le_abs_add_of_abs_sub_le (hstab j s s' hs z)
  have h1 : |(∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P) -
      ∫ z, (∫ z', ℓ (A (Function.update s' i z')) z ∂P) ∂P| ≤ γ := by
    rw [← integral_sub (integrable_bkz_inner_of_stable P hstab hmeas hint i)
      (integrable_bkz_inner_of_stable P hstab hmeas hint' i)]
    exact abs_integral_le_of_abs_le P hinner_diff
  have h2 : |(∫ z', ℓ (A (Function.update s i z')) (s i) ∂P) -
      ∫ z', ℓ (A (Function.update s' i z')) (s' i) ∂P| ≤ γ := by
    rw [← hsi]
    exact hinner_diff (s i)
  have hrew : bkzStabilityFunction P ℓ A i s - bkzStabilityFunction P ℓ A i s' =
      ((∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P) -
          ∫ z, (∫ z', ℓ (A (Function.update s' i z')) z ∂P) ∂P) -
        ((∫ z', ℓ (A (Function.update s i z')) (s i) ∂P) -
          ∫ z', ℓ (A (Function.update s' i z')) (s' i) ∂P) := by
    rw [bkzStabilityFunction_apply, bkzStabilityFunction_apply]; ring
  rw [hrew]
  linarith [abs_sub ((∫ z, (∫ z', ℓ (A (Function.update s i z')) z ∂P) ∂P) -
      ∫ z, (∫ z', ℓ (A (Function.update s' i z')) z ∂P) ∂P)
    ((∫ z', ℓ (A (Function.update s i z')) (s i) ∂P) -
      ∫ z', ℓ (A (Function.update s' i z')) (s' i) ∂P)]

/-- Off-diagonal coordinate sensitivity of `bkzStabilityFunction` under bounded loss
$|\ell(h, z)| \le L$. -/
theorem abs_bkzStabilityFunction_sub_le_of_bdd {ι H Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ L : ℝ}
    (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (hbdd : ∀ h z, |ℓ h z| ≤ L) {i j : ι} (hij : j ≠ i) {s s' : ι → Z}
    (hs : ∀ k, k ≠ j → s k = s' k) :
    |bkzStabilityFunction P ℓ A i s - bkzStabilityFunction P ℓ A i s'| ≤ 2 * γ :=
  abs_bkzStabilityFunction_sub_le P hstab hmeas hij hs
    (integrable_loss_slice_of_bdd P hmeas (fun s₀ z ↦ hbdd (A s₀) z) s)

/-- Off-diagonal `Function.update` sensitivity of `bkzStabilityFunction`: replacing coordinate
$j \ne i$ of $s$ by $z''$ changes $g_i(s)$ by at most $2\gamma$. -/
theorem abs_bkzStabilityFunction_update_sub_le {ι H Z : Type*} [DecidableEq ι] [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ : ℝ}
    (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    {i j : ι} (hij : j ≠ i) (s : ι → Z) (z'' : Z) (hint : Integrable (fun z ↦ ℓ (A s) z) P) :
    |bkzStabilityFunction P ℓ A i s - bkzStabilityFunction P ℓ A i (Function.update s j z'')| ≤
      2 * γ :=
  abs_bkzStabilityFunction_sub_le P hstab hmeas hij
    (fun _ hkj ↦ (Function.update_of_ne hkj z'' s).symm) hint

end BKZReduction

/-! ### Non-Vacuity and Tight Sharpness Witnesses -/

section Witnesses

private def unitClip (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma unitClip_bounds (x : ℝ) : -1 ≤ unitClip x ∧ unitClip x ≤ 1 := by
  simp only [unitClip, le_max_iff, max_le_iff, min_le_iff]
  exact ⟨Or.inl le_rfl, ⟨by norm_num, Or.inl le_rfl⟩⟩

private lemma abs_min_left_sub_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    exact ⟨by linarith [neg_le_abs (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · simp [min_eq_right hx, min_eq_right hy]

private lemma abs_max_left_sub_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [max_eq_left hx, max_eq_right hy, abs_le]
    exact ⟨by linarith [neg_le_abs (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · simp [max_eq_left hx, max_eq_left hy]

private lemma abs_unitClip_sub_le (x y : ℝ) : |unitClip x - unitClip y| ≤ |x - y| :=
  (abs_max_left_sub_le (-1) (min 1 x) (min 1 y)).trans (abs_min_left_sub_le 1 x y)

private noncomputable def witnessLoss (h z : ℝ) : ℝ :=
  |unitClip h - unitClip z| / 2

private noncomputable def witnessPredictor (s : Fin 2 → ℝ) : ℝ :=
  (unitClip (s 0) + unitClip (s 1)) / 2

private lemma witnessLoss_bounds (h z : ℝ) : 0 ≤ witnessLoss h z ∧ witnessLoss h z ≤ 1 := by
  have hh := unitClip_bounds h
  have hz := unitClip_bounds z
  refine ⟨div_nonneg (abs_nonneg _) (by norm_num), ?_⟩
  rw [witnessLoss, div_le_one (by norm_num : (0 : ℝ) < 2)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_unitClip_sub_le_two (x y : ℝ) : |unitClip x - unitClip y| ≤ 2 :=
  abs_le.mpr ⟨by linarith [(unitClip_bounds x).1, (unitClip_bounds y).2],
    by linarith [(unitClip_bounds x).2, (unitClip_bounds y).1]⟩

private lemma abs_witnessPredictor_sub_le {s s' : Fin 2 → ℝ} (i : Fin 2)
    (hs : ∀ j, j ≠ i → s j = s' j) : |witnessPredictor s - witnessPredictor s'| ≤ 1 := by
  fin_cases i
  · have hd : witnessPredictor s - witnessPredictor s' = (unitClip (s 0) - unitClip (s' 0)) / 2 :=
      by simp only [witnessPredictor, hs 1 (by decide)]; ring
    rw [hd, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_unitClip_sub_le_two (s 0) (s' 0)]
  · have hd : witnessPredictor s - witnessPredictor s' = (unitClip (s 1) - unitClip (s' 1)) / 2 :=
      by simp only [witnessPredictor, hs 0 (by decide)]; ring
    rw [hd, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_unitClip_sub_le_two (s 1) (s' 1)]

private lemma isUniformlyStable_witnessPredictor :
    IsUniformlyStable witnessLoss witnessPredictor (1 / 2) := by
  rw [isUniformlyStable_iff]
  intro i s s' hs z
  have hpred := abs_witnessPredictor_sub_le i hs
  have h1 : |(|unitClip (witnessPredictor s) - unitClip z| -
      |unitClip (witnessPredictor s') - unitClip z|)| ≤
        |witnessPredictor s - witnessPredictor s'| := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show (unitClip (witnessPredictor s) - unitClip z) -
        (unitClip (witnessPredictor s') - unitClip z) =
          unitClip (witnessPredictor s) - unitClip (witnessPredictor s') by ring]
    exact abs_unitClip_sub_le _ _
  simp only [witnessLoss, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private lemma not_isUniformlyStable_witnessPredictor_of_lt {γ : ℝ} (hγ : γ < 1 / 2) :
    ¬ IsUniformlyStable witnessLoss witnessPredictor γ := by
  intro hstab
  let s : Fin 2 → ℝ := fun _ ↦ 1
  have hle := hstab 0 s (Function.update s 0 (-1))
    (fun j hj ↦ (Function.update_of_ne hj (-1) s).symm) 1
  have hval : |witnessLoss (witnessPredictor s) 1 -
      witnessLoss (witnessPredictor (Function.update s 0 (-1))) 1| = 1 / 2 := by
    simp [witnessLoss, witnessPredictor, s, unitClip]
  linarith

/-- Non-vacuity and tight stability witness on $\mathbb{R}$ equipped with the Rademacher
probability measure: there exist a $[0, 1]$-valued jointly measurable loss $\ell$ and a
non-constant two-sample predictor $A : (\mathrm{Fin}\,2 \to \mathbb{R}) \to \mathbb{R}$ that is
$(1/2)$-uniformly stable and fails $\gamma$-uniform stability for every $\gamma < 1/2$. -/
theorem exists_nontrivial_isUniformlyStable_rademacher :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      ∃ (ℓ : ℝ → ℝ → ℝ) (A : (Fin 2 → ℝ) → ℝ),
        Measurable (Function.uncurry fun (s : Fin 2 → ℝ) (z : ℝ) ↦ ℓ (A s) z) ∧
        (∀ h z, 0 ≤ ℓ h z ∧ ℓ h z ≤ 1) ∧
        (¬ ∀ s s', A s = A s') ∧
        IsUniformlyStable ℓ A (1 / 2) ∧
        ∀ γ < 1 / 2, ¬ IsUniformlyStable ℓ A γ := by
  refine ⟨inferInstance, inferInstance, witnessLoss, witnessPredictor, ?_, witnessLoss_bounds,
    ?_, isUniformlyStable_witnessPredictor, fun _ hγ ↦
      not_isUniformlyStable_witnessPredictor_of_lt hγ⟩
  · have hcont : Continuous (Function.uncurry fun (s : Fin 2 → ℝ) (z : ℝ) ↦
        witnessLoss (witnessPredictor s) z) := by
      simp only [witnessLoss, witnessPredictor, unitClip]
      fun_prop
    exact hcont.measurable
  · push Not
    refine ⟨fun _ ↦ 1, fun _ ↦ -1, ?_⟩
    simp [witnessPredictor, unitClip]
    norm_num

/-- Explicit sharpness witness: there exist a $[0, 1]$-valued loss and a predictor on
$\mathrm{Fin}\,2 \to \mathbb{R}$ that is $(1/2)$-uniformly stable yet not $0$-uniformly stable. -/
theorem exists_not_isUniformlyStable_zero :
    ∃ (ℓ : ℝ → ℝ → ℝ) (A : (Fin 2 → ℝ) → ℝ),
      (∀ h z, 0 ≤ ℓ h z ∧ ℓ h z ≤ 1) ∧
        IsUniformlyStable ℓ A (1 / 2) ∧ ¬ IsUniformlyStable ℓ A 0 :=
  ⟨witnessLoss, witnessPredictor, witnessLoss_bounds, isUniformlyStable_witnessPredictor,
    not_isUniformlyStable_witnessPredictor_of_lt (by norm_num)⟩

example : ∃ (A : (Fin 2 → ℝ) → ℝ → ℝ),
    A (fun _ ↦ 1) 1 ≠ A (fun _ ↦ -1) 1 ∧ A (fun _ ↦ 0) 1 ≠ A (fun _ ↦ 0) (-1) ∧
    IsUniformlyStableInExpectation TauCeti.Probability.rademacherMeasure witnessLoss A (1 / 4) ∧
    |∫ s, ∫ ω, generalizationError TauCeti.Probability.rademacherMeasure witnessLoss
        (fun s' ↦ A s' ω) s ∂TauCeti.Probability.rademacherMeasure
        ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)| ≤ 1 / 4 := by
  let P := TauCeti.Probability.rademacherMeasure
  let A : (Fin 2 → ℝ) → ℝ → ℝ := fun s ω ↦ (witnessPredictor s + unitClip ω) / 2
  have hcont : Continuous (fun q : ((Fin 2 → ℝ) × ℝ) × ℝ ↦ witnessLoss (A q.1.1 q.2) q.1.2) := by
    simp only [witnessLoss, A, witnessPredictor, unitClip]; fun_prop
  have hlip : ∀ z : ℝ, LipschitzWith (1 / 2 : ℝ≥0) (fun h ↦ witnessLoss h z) := fun z ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [Real.dist_eq, witnessLoss, ← sub_div, abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc |(|unitClip x - unitClip z| - |unitClip y - unitClip z|)| / 2
          ≤ |unitClip x - unitClip y| / 2 := div_le_div_of_nonneg_right
            ((abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [sub_sub_sub_cancel_right]))
            (by norm_num)
        _ ≤ ↑(1 / 2 : ℝ≥0) * |x - y| := by push_cast; linarith [abs_unitClip_sub_le x y]
  have hdist : ∀ s s' : Fin 2 → ℝ, DifferInAtMostOne s s' → ∀ ω, dist (A s ω) (A s' ω) ≤ 1 / 2 := by
    intro s s' hs ω
    obtain ⟨i, hi⟩ := (differInAtMostOne_iff_exists_eq s s').mp hs
    rw [Real.dist_eq, show A s ω - A s' ω = (witnessPredictor s - witnessPredictor s') / 2 by
      simp only [A]; ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_witnessPredictor_sub_le i hi]
  have hstab : IsUniformlyStableInExpectation P witnessLoss A (1 / 4) := by
    have hm : ∀ s z, AEStronglyMeasurable (fun ω ↦ witnessLoss (A s ω) z) P := fun s z ↦
      (hcont.comp ((continuous_const.prodMk continuous_const).prodMk
        continuous_id)).measurable.aestronglyMeasurable
    have hd : ∀ s s', DifferInAtMostOne s s' → Integrable (fun ω ↦ dist (A s ω) (A s' ω)) P :=
      fun s s' hs ↦ Integrable.of_bound (by simp only [A, witnessPredictor, unitClip]; fun_prop)
        (1 / 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg dist_nonneg]; exact hdist s s' hs ω)
    have h := isUniformlyStableInExpectation_of_lipschitz hlip hm hd fun s s' hs ↦ by
      simpa using integral_mono (hd s s' hs) (integrable_const _) (hdist s s' hs)
    convert h; norm_num
  have hbdd : ∀ h z, ‖witnessLoss h z‖ ≤ 1 := fun h z ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(witnessLoss_bounds h z).1], (witnessLoss_bounds h z).2⟩
  refine ⟨A, by simp [A, witnessPredictor, unitClip],
    by simp [A, witnessPredictor, unitClip]; norm_num, hstab,
    abs_integral_generalizationError_le_of_isUniformlyStableInExpectation P hstab ?_ fun i ↦ ?_⟩
  · exact Integrable.of_bound (hcont.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
      continuous_snd.snd)).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ hbdd _ _)
  · exact Integrable.of_bound (by
      have hc : Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ witnessLoss (A p.1 p.2) (p.1 i)) := by
        simp only [witnessLoss, A, witnessPredictor, unitClip]; fun_prop
      exact hc.measurable.aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun _ ↦ hbdd _ _)

end Witnesses

end PaperLib.ProbabilityTheory
