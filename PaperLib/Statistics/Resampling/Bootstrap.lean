module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.PopulationSampling.Finite

import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Nonparametric Bootstrap Laws, Multinomial Multiplicity Weights, and Conditional Concentration

This module formalizes Efron's nonparametric bootstrap sample and statistic laws over arbitrary
finite resample and population index types, fiberwise resampling multiplicities and empirical
bootstrap weights, their exact multinomial law, covariance structure, and inclusion lower bounds
under uniform selection, conditional bootstrap moments of sample means and their unconditional
$P^{\otimes \kappa}$ expectation, conditional McDiarmid sub-Gaussian concentration, and nontrivial
separation witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$.

## Main declarations

- `ProbabilityTheory.bootstrapSampleLaw`: nonparametric bootstrap sample law
  $\widehat{P}_x^{\otimes \iota}$ on $\iota \to \alpha$.
- `ProbabilityTheory.bootstrapLaw`: pushforward law of a statistic $T : (\iota \to \alpha) \to
  \beta$ under `ProbabilityTheory.bootstrapSampleLaw`.
- `ProbabilityTheory.resampleCount`, `ProbabilityTheory.bootstrapWeight`: resampling multiplicity
  counts and normalized empirical bootstrap weights of $k : \iota \to \kappa$.
- `ProbabilityTheory.uniformStdSimplex`: uniform probability point on
  `Convexity.StdSimplex ℝ≥0 κ`.
- `ProbabilityTheory.map_resampleCount_uniformOn`: exact multinomial law of resampling multiplicity
  counts under uniform index selection.
- `ProbabilityTheory.integral_sampleMean_bootstrapSampleLaw`,
  `ProbabilityTheory.variance_sampleMean_bootstrapSampleLaw`,
  `ProbabilityTheory.integral_variance_sampleMean_bootstrapSampleLaw_pi`: conditional bootstrap
  moments of empirical sample means and their unconditional $P^{\otimes \kappa}$ expectation.
- `ProbabilityTheory.hasSubgaussianMGF_bootstrapSampleLaw_of_bounded_differences`,
  `ProbabilityTheory.measureReal_bootstrapSampleLaw_sub_integral_ge_le`: conditional McDiarmid
  sub-Gaussian concentration under `ProbabilityTheory.bootstrapSampleLaw`.

## References

* Leonardo Cella, Ryan Martin, *Direct and approximately valid probabilistic inference on a
  class of statistical functionals*, arXiv:2112.10232 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section BootstrapLaws

/-- The nonparametric bootstrap sample law $P_{\iota, x}^* = \widehat{P}_x^{\otimes \iota}$ of
resample index $\iota$ given an observed nonempty finite sample $x : \kappa \to \alpha$, defined as
the $\iota$-fold product probability measure of the empirical measure of $x$. -/
noncomputable def bootstrapSampleLaw (ι : Type*) [Fintype ι] {κ α : Type*} [Fintype κ]
    [Nonempty κ] [MeasurableSpace α] (x : κ → α) : Measure (ι → α) :=
  (ProbabilityMeasure.pi fun _ : ι ↦ TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure

/-- Defining formula for `ProbabilityTheory.bootstrapSampleLaw`. -/
lemma bootstrapSampleLaw_def (ι : Type*) [Fintype ι] {κ α : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] (x : κ → α) :
    bootstrapSampleLaw ι x =
      (ProbabilityMeasure.pi fun _ : ι ↦
        TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure :=
  rfl

/-- The bootstrap statistic law $P_{\iota, T, x}^* = P_{\iota, x}^* \circ T^{-1}$ of a statistic
$T : (\iota \to \alpha) \to \beta$ given an observed nonempty finite sample $x : \kappa \to \alpha$,
defined as the pushforward of `ProbabilityTheory.bootstrapSampleLaw` along $T$. -/
noncomputable def bootstrapLaw (ι : Type*) [Fintype ι] {κ α β : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSpace β] (T : (ι → α) → β) (x : κ → α) : Measure β :=
  (bootstrapSampleLaw ι x).map T

/-- Defining formula for `ProbabilityTheory.bootstrapLaw`. -/
lemma bootstrapLaw_def (ι : Type*) [Fintype ι] {κ α β : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSpace β] (T : (ι → α) → β) (x : κ → α) :
    bootstrapLaw ι T x = (bootstrapSampleLaw ι x).map T :=
  rfl

/-- The nonparametric bootstrap sample law is a probability measure on $\iota \to \alpha$. -/
instance isProbabilityMeasure_bootstrapSampleLaw (ι : Type*) [Fintype ι] {κ α : Type*}
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] (x : κ → α) :
    IsProbabilityMeasure (bootstrapSampleLaw ι x) := by
  rw [bootstrapSampleLaw_def]
  infer_instance

/-- Whenever $T : (\iota \to \alpha) \to \beta$ is almost everywhere measurable with respect to
`ProbabilityTheory.bootstrapSampleLaw`, its bootstrap statistic law is a probability measure. -/
theorem isProbabilityMeasure_bootstrapLaw {ι : Type*} [Fintype ι] {κ α β : Type*} [Fintype κ]
    [Nonempty κ] [MeasurableSpace α] [MeasurableSpace β] {T : (ι → α) → β} {x : κ → α}
    (hT : AEMeasurable T (bootstrapSampleLaw ι x)) :
    IsProbabilityMeasure (bootstrapLaw ι T x) := by
  rw [bootstrapLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hT).mpr inferInstance

/-- Whenever $T : (\iota \to \alpha) \to \beta$ is measurable, its bootstrap statistic law is a
probability measure. -/
theorem isProbabilityMeasure_bootstrapLaw_of_measurable {ι : Type*} [Fintype ι] {κ α β : Type*}
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] [MeasurableSpace β] {T : (ι → α) → β}
    (hT : Measurable T) (x : κ → α) :
    IsProbabilityMeasure (bootstrapLaw ι T x) :=
  isProbabilityMeasure_bootstrapLaw hT.aemeasurable

/-- Evaluation of `ProbabilityTheory.bootstrapLaw` on a measurable set as the bootstrap probability
of its preimage under a measurable statistic $T$. -/
theorem bootstrapLaw_apply {ι : Type*} [Fintype ι] {κ α β : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSpace β] {T : (ι → α) → β} (hT : Measurable T) (x : κ → α)
    {s : Set β} (hs : MeasurableSet s) :
    bootstrapLaw ι T x s = bootstrapSampleLaw ι x (T ⁻¹' s) := by
  rw [bootstrapLaw_def, Measure.map_apply hT hs]

/-- The bootstrap statistic law of the identity map is `ProbabilityTheory.bootstrapSampleLaw`. -/
@[simp, grind =]
theorem bootstrapLaw_id (ι : Type*) [Fintype ι] {κ α : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] (x : κ → α) :
    bootstrapLaw ι (id : (ι → α) → ι → α) x = bootstrapSampleLaw ι x := by
  rw [bootstrapLaw_def, Measure.map_id]

/-- `ProbabilityTheory.bootstrapSampleLaw` coincides with the $\iota$-fold product measure of the
underlying empirical measure of $x$. -/
theorem bootstrapSampleLaw_eq_pi (ι : Type*) [Fintype ι] {κ α : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] (x : κ → α) :
    bootstrapSampleLaw ι x =
      Measure.pi fun _ : ι ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [bootstrapSampleLaw_def, ProbabilityMeasure.toMeasure_pi]

/-- Reindexing the observed sample $x$ by an equivalence $e : \kappa' \simeq \kappa$ leaves
`ProbabilityTheory.bootstrapSampleLaw` unchanged. -/
@[simp, grind =]
theorem bootstrapSampleLaw_comp_equiv (ι : Type*) [Fintype ι] {κ κ' α : Type*}
    [Fintype κ] [Nonempty κ] [Fintype κ'] [Nonempty κ'] [MeasurableSpace α]
    (e : κ' ≃ κ) (x : κ → α) :
    bootstrapSampleLaw ι (x ∘ e) = bootstrapSampleLaw ι x := by
  rw [bootstrapSampleLaw_def, bootstrapSampleLaw_def]
  simp_rw [TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv e x]

/-- Reindexing the observed sample $x$ by an equivalence $e : \kappa' \simeq \kappa$ leaves
`ProbabilityTheory.bootstrapLaw` unchanged. -/
@[simp, grind =]
theorem bootstrapLaw_comp_equiv (ι : Type*) [Fintype ι] {κ κ' α β : Type*}
    [Fintype κ] [Nonempty κ] [Fintype κ'] [Nonempty κ'] [MeasurableSpace α] [MeasurableSpace β]
    (T : (ι → α) → β) (e : κ' ≃ κ) (x : κ → α) :
    bootstrapLaw ι T (x ∘ e) = bootstrapLaw ι T x := by
  rw [bootstrapLaw_def, bootstrapLaw_def, bootstrapSampleLaw_comp_equiv]

/-- When $\kappa$ has measurable singletons, `ProbabilityTheory.bootstrapSampleLaw` is the
pushforward of the uniform law on all selection maps $k : \iota \to \kappa$ along $k \mapsto
(i \mapsto x(k(i)))$. -/
theorem bootstrapSampleLaw_eq_map_uniformOn (ι : Type*) [Fintype ι] {κ α : Type*}
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α]
    (x : κ → α) :
    bootstrapSampleLaw ι x =
      (uniformOn (Set.univ : Set (ι → κ))).map (fun k i ↦ x (k i)) := by
  rw [bootstrapSampleLaw_def, TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn]

/-- When $\kappa$ has measurable singletons, `ProbabilityTheory.bootstrapSampleLaw` equals
with-replacement population sampling from the deterministic Dirac population $\delta_x$. -/
theorem bootstrapSampleLaw_eq_sampleWithReplacement_dirac (ι : Type*) [Fintype ι] {κ α : Type*}
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α]
    (x : κ → α) :
    bootstrapSampleLaw ι x =
      TauCeti.Probability.sampleWithReplacement (ι := ι) (Measure.dirac x) := by
  rw [bootstrapSampleLaw_eq_map_uniformOn, TauCeti.Probability.sampleWithReplacement_dirac]

/-- Unconditional with-replacement sampling of index $\iota$ from a $\sigma$-finite population law
$\rho$ on $\kappa \to \alpha$ equals the $\rho$-mixture of the conditional bootstrap sample laws. -/
theorem sampleWithReplacement_eq_bind_bootstrapSampleLaw (ι : Type*) [Fintype ι] {κ α : Type*}
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α]
    (ρ : Measure (κ → α)) [SFinite ρ] :
    TauCeti.Probability.sampleWithReplacement (ι := ι) ρ =
      ρ.bind (fun z ↦ bootstrapSampleLaw ι z) := by
  rw [TauCeti.Probability.sampleWithReplacement_eq_bind_pi_empiricalMeasureOfFintype]
  simp_rw [← bootstrapSampleLaw_def]

private lemma integral_bootstrapSampleLaw_aux (ι : Type*) [Fintype ι] [DecidableEq ι]
    {κ α E : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : (ι → α) → E} (hF : StronglyMeasurable F) (x : κ → α) :
    ∫ y, F y ∂bootstrapSampleLaw ι x =
      ((Fintype.card κ : ℝ) ^ Fintype.card ι)⁻¹ • ∑ k : ι → κ, F (fun i ↦ x (k i)) := by
  have hsel : Measurable (fun k : ι → κ ↦ fun i : ι ↦ x (k i)) := measurable_of_finite _
  rw [bootstrapSampleLaw_eq_map_uniformOn (ι := ι) x,
    integral_map hsel.aemeasurable hF.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fun, Nat.cast_pow]

/-- Bochner integration of a strongly measurable Banach-space-valued functional $F : (\iota \to
\alpha) \to E$ against `ProbabilityTheory.bootstrapSampleLaw` equals the uniform average of
$F(i \mapsto x(k(i)))$ over all $|\kappa|^{|\iota|}$ selection maps $k : \iota \to \kappa$. -/
theorem integral_bootstrapSampleLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {κ α E : Type*}
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : (ι → α) → E} (hF : StronglyMeasurable F) (x : κ → α) :
    ∫ y, F y ∂bootstrapSampleLaw ι x =
      ((Fintype.card κ : ℝ) ^ Fintype.card ι)⁻¹ • ∑ k : ι → κ, F (fun i ↦ x (k i)) := by
  let mκ : MeasurableSpace κ := ⊤
  have hsing : @MeasurableSingletonClass κ mκ := ⟨fun _ ↦ trivial⟩
  exact @integral_bootstrapSampleLaw_aux ι _ _ κ α E _ _ mκ hsing _ _ _ _ F hF x

/-- Bochner integration of a strongly measurable map $F : \beta \to E$ against
`ProbabilityTheory.bootstrapLaw` along a measurable statistic $T : (\iota \to \alpha) \to \beta$
equals the uniform average of $F(T(i \mapsto x(k(i))))$ over all selection maps $k : \iota \to
\kappa$. -/
theorem integral_bootstrapLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {κ α β E : Type*}
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : (ι → α) → β} (hT : Measurable T) {F : β → E}
    (hF : StronglyMeasurable F) (x : κ → α) :
    ∫ z, F z ∂bootstrapLaw ι T x =
      ((Fintype.card κ : ℝ) ^ Fintype.card ι)⁻¹ • ∑ k : ι → κ, F (T (fun i ↦ x (k i))) := by
  rw [bootstrapLaw_def, integral_map hT.aemeasurable hF.aestronglyMeasurable]
  exact integral_bootstrapSampleLaw (hF.comp_measurable hT) x

end BootstrapLaws

section ResampleCountWeights

/-- The resampling multiplicity $N_j(k) = |\{i \in \iota : k(i) = j\}|$ counting how many times
population index $j \in \kappa$ is selected by $k : \iota \to \kappa$. -/
def resampleCount {ι κ : Type*} [Fintype ι] [DecidableEq κ] (k : ι → κ) (j : κ) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ k i = j).card

/-- Defining formula for `ProbabilityTheory.resampleCount`. -/
lemma resampleCount_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (k : ι → κ) (j : κ) :
    resampleCount k j = (Finset.univ.filter fun i : ι ↦ k i = j).card :=
  rfl

/-- For an empty resample index type, every resampling multiplicity is zero. -/
@[simp, grind =]
lemma resampleCount_of_isEmpty {ι κ : Type*} [Fintype ι] [IsEmpty ι] [DecidableEq κ]
    (k : ι → κ) (j : κ) :
    resampleCount k j = 0 := by
  simp [resampleCount_def]

/-- Every resampling multiplicity is at most the resample size $|\iota|$. -/
theorem resampleCount_le_card {ι κ : Type*} [Fintype ι] [DecidableEq κ] (k : ι → κ) (j : κ) :
    resampleCount k j ≤ Fintype.card ι := by
  rw [resampleCount_def, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

/-- The empirical bootstrap weight $W_j(k) = |\iota|^{-1} N_j(k)$ assigned to population index
$j \in \kappa$ by a selection map $k : \iota \to \kappa$, with value $0$ when $\iota$ is empty. -/
noncomputable def bootstrapWeight {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (k : ι → κ) (j : κ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ)⁻¹ * (resampleCount k j : ℝ)

/-- Defining formula for `ProbabilityTheory.bootstrapWeight`. -/
lemma bootstrapWeight_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (k : ι → κ) (j : κ) :
    bootstrapWeight k j = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * (resampleCount k j : ℝ) :=
  rfl

/-- For an empty resample index type, every empirical bootstrap weight is zero. -/
@[simp, grind =]
lemma bootstrapWeight_of_isEmpty {ι κ : Type*} [Fintype ι] [IsEmpty ι] [DecidableEq κ]
    (k : ι → κ) (j : κ) :
    bootstrapWeight k j = 0 := by
  simp [bootstrapWeight_def]

/-- Every empirical bootstrap weight is nonnegative. -/
theorem bootstrapWeight_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq κ] (k : ι → κ) (j : κ) :
    0 ≤ bootstrapWeight k j := by
  rw [bootstrapWeight_def]
  positivity

/-- Every empirical bootstrap weight is at most $1$. -/
theorem bootstrapWeight_le_one {ι κ : Type*} [Fintype ι] [DecidableEq κ] (k : ι → κ) (j : κ) :
    bootstrapWeight k j ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [bootstrapWeight_def]
    have hle : (resampleCount k j : ℝ) ≤ Fintype.card ι :=
      Nat.cast_le.mpr (resampleCount_le_card k j)
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    calc ((Fintype.card ι : ℕ) : ℝ)⁻¹ * (resampleCount k j : ℝ)
        ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * Fintype.card ι := by gcongr
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- The resampling multiplicities sum over $\kappa$ to the resample size $|\iota|$. -/
@[simp, grind =]
theorem sum_resampleCount {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (k : ι → κ) :
    ∑ j : κ, resampleCount k j = Fintype.card ι := by
  simp only [resampleCount_def, ← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := k) (s := Finset.univ) (t := Finset.univ)
    (fun i _ ↦ Finset.mem_univ (k i))).symm

/-- For a nonempty resample index type $\iota$, the empirical bootstrap weights sum over $\kappa$
to $1$. -/
@[simp, grind =]
theorem sum_bootstrapWeight {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (k : ι → κ) :
    ∑ j : κ, bootstrapWeight k j = 1 := by
  simp only [bootstrapWeight_def, ← Finset.mul_sum]
  rw [← Nat.cast_sum, sum_resampleCount,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Grouping a finite sum along $k : \iota \to \kappa$ rewrites $\sum_{i \in \iota} g(k(i))$ as the
multiplicity-weighted sum $\sum_{j \in \kappa} N_j(k) \cdot g(j)$ in any additive commutative
monoid. -/
theorem sum_comp_eq_sum_resampleCount_smul {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommMonoid M] (k : ι → κ) (g : κ → M) :
    ∑ i : ι, g (k i) = ∑ j : κ, resampleCount k j • g j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) (fun i _ ↦ Finset.mem_univ (k i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ i ∈ Finset.univ.filter (fun i : ι ↦ k i = j), g (k i)
      = ∑ _ ∈ Finset.univ.filter (fun i : ι ↦ k i = j), g j :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = resampleCount k j • g j := by rw [Finset.sum_const, resampleCount_def]

/-- Scaling the resampled sum $|\iota|^{-1} \sum_{i \in \iota} v(k(i))$ in a real vector space
rewrites it as the empirical bootstrap-weighted sum $\sum_{j \in \kappa} W_j(k)\, v(j)$. -/
theorem inv_card_smul_sum_comp_eq_sum_bootstrapWeight_smul {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [AddCommMonoid V] [Module ℝ V] (k : ι → κ) (v : κ → V) :
    ((Fintype.card ι : ℕ) : ℝ)⁻¹ • ∑ i : ι, v (k i) = ∑ j : κ, bootstrapWeight k j • v j := by
  rw [sum_comp_eq_sum_resampleCount_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bootstrapWeight_def, mul_smul, Nat.cast_smul_eq_nsmul]

end ResampleCountWeights

section MultinomialBootstrapCounts

/-- The uniform probability point $u_\kappa = (|\kappa|^{-1})_{j \in \kappa}$ on the standard
simplex over a nonempty finite index type $\kappa$. -/
noncomputable def uniformStdSimplex (κ : Type*) [Fintype κ] [Nonempty κ] :
    Convexity.StdSimplex ℝ≥0 κ where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card κ : ℝ≥0)⁻¹
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Defining weight function of `ProbabilityTheory.uniformStdSimplex`. -/
lemma uniformStdSimplex_def (κ : Type*) [Fintype κ] [Nonempty κ] :
    (uniformStdSimplex κ).weights =
      Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card κ : ℝ≥0)⁻¹ :=
  rfl

/-- Every coordinate weight of `ProbabilityTheory.uniformStdSimplex` equals $|\kappa|^{-1}$. -/
@[simp, grind =]
theorem uniformStdSimplex_weights (κ : Type*) [Fintype κ] [Nonempty κ] (j : κ) :
    (uniformStdSimplex κ).weights j = (Fintype.card κ : ℝ≥0)⁻¹ := by
  simp [uniformStdSimplex_def]

/-- On a nonempty finite type with measurable singletons, the categorical distribution with uniform
simplex weights coincides with `ProbabilityTheory.uniformOn` on `Set.univ`. -/
@[simp]
theorem categoricalMeasure_uniformStdSimplex (κ : Type*) [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    TauCeti.Probability.categoricalMeasure (uniformStdSimplex κ) =
      uniformOn (Set.univ : Set κ) := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  have hne : (Fintype.card κ : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [TauCeti.Probability.categoricalMeasure_singleton, uniformStdSimplex_weights,
    ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp [ENNReal.coe_inv hne]

/-- Under uniform index selection $k \sim \mathrm{Unif}(\kappa^\iota)$, the resampling multiplicity
vector `ProbabilityTheory.resampleCount` has exact law
$\mathrm{Multinomial}(|\iota|, u_\kappa)$. -/
theorem map_resampleCount_uniformOn {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    (uniformOn (Set.univ : Set (ι → κ))).map resampleCount =
      TauCeti.Probability.multinomialMeasure (Fintype.card ι) (uniformStdSimplex κ) := by
  have hunif : uniformOn (Set.univ : Set (ι → κ)) =
      Measure.pi fun _ : ι ↦ TauCeti.Probability.categoricalMeasure (uniformStdSimplex κ) := by
    simp_rw [categoricalMeasure_uniformStdSimplex, ← uniformOn_pi, Set.pi_univ]
  have hfun : (resampleCount : (ι → κ) → κ → ℕ) =
      fun k j ↦ (Finset.univ.filter fun i : ι ↦ k i = j).card :=
    funext fun k ↦ funext fun j ↦ resampleCount_def k j
  rw [hunif, hfun, TauCeti.Probability.map_card_filter_pi_categoricalMeasure]

/-- Under uniform selection $k \sim \mathrm{Unif}(\kappa^\iota)$, each resampling multiplicity
$N_j(k)$ has expectation $|\iota| / |\kappa|$. -/
theorem integral_resampleCount_uniformOn {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (j : κ) :
    ∫ k : ι → κ, (resampleCount k j : ℝ) ∂uniformOn (Set.univ : Set (ι → κ)) =
      (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) := by
  have hrc : Measurable (resampleCount : (ι → κ) → κ → ℕ) := measurable_of_finite _
  have hproj : Measurable (fun m : κ → ℕ ↦ (m j : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply j)
  have hint := integral_map hrc.aemeasurable hproj.aestronglyMeasurable
    (μ := uniformOn (Set.univ : Set (ι → κ)))
  rw [map_resampleCount_uniformOn,
    TauCeti.Probability.integral_cast_apply_multinomialMeasure] at hint
  rw [← hint, uniformStdSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv]

/-- Under uniform selection $k \sim \mathrm{Unif}(\kappa^\iota)$, the covariance between resampling
multiplicities $N_j$ and $N_l$ equals $|\iota|\,(\delta_{j,l}|\kappa|^{-1} - |\kappa|^{-2})$. -/
theorem covariance_resampleCount_uniformOn {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (j l : κ) :
    cov[fun k : ι → κ ↦ (resampleCount k j : ℝ),
        fun k : ι → κ ↦ (resampleCount k l : ℝ);
        uniformOn (Set.univ : Set (ι → κ))] =
      (Fintype.card ι : ℝ) *
        ((if j = l then (Fintype.card κ : ℝ)⁻¹ else 0) - ((Fintype.card κ : ℝ) ^ 2)⁻¹) := by
  have hrc : Measurable (resampleCount : (ι → κ) → κ → ℕ) := measurable_of_finite _
  have hproj : ∀ m : κ, AEStronglyMeasurable (fun c : κ → ℕ ↦ (c m : ℝ))
      ((uniformOn (Set.univ : Set (ι → κ))).map resampleCount) := fun m ↦
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply m)).aestronglyMeasurable
  have hcov := TauCeti.Probability.covariance_cast_apply_multinomialMeasure
    (Fintype.card ι) (uniformStdSimplex κ) j l
  rw [← map_resampleCount_uniformOn,
    covariance_map (hproj j) (hproj l) hrc.aemeasurable] at hcov
  simpa only [Function.comp_def, uniformStdSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast,
    sq, mul_inv_rev, ite_congr (Eq.refl (j = l)) (fun _ ↦ rfl) (fun _ ↦ rfl)] using hcov

/-- Under uniform selection $k \sim \mathrm{Unif}(\kappa^\iota)$, the variance of each resampling
multiplicity $N_j$ equals $|\iota|\,(|\kappa| - 1) / |\kappa|^2$. -/
theorem variance_resampleCount_uniformOn {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (j : κ) :
    Var[fun k : ι → κ ↦ (resampleCount k j : ℝ); uniformOn (Set.univ : Set (ι → κ))] =
      (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) - 1) / (Fintype.card κ : ℝ) ^ 2 := by
  have hmeas : AEMeasurable (fun k : ι → κ ↦ (resampleCount k j : ℝ))
      (uniformOn (Set.univ : Set (ι → κ))) :=
    (measurable_of_finite _).aemeasurable
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← covariance_self hmeas, covariance_resampleCount_uniformOn]
  simp only [↓reduceIte]
  field_simp [hκ]

/-- Under uniform selection $k \sim \mathrm{Unif}(\kappa^\iota)$, the probability that population
index $j \in \kappa$ is omitted ($N_j(k) = 0$) equals $(1 - |\kappa|^{-1})^{|\iota|}$. -/
theorem measureReal_resampleCount_eq_zero_uniformOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (j : κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {k : ι → κ | resampleCount k j = 0} =
      (1 - (Fintype.card κ : ℝ)⁻¹) ^ Fintype.card ι := by
  classical
  let S : Finset (ι → κ) := Fintype.piFinset fun _ : ι ↦ Finset.univ.erase j
  have hset : {k : ι → κ | resampleCount k j = 0} = (S : Set (ι → κ)) := by
    ext k
    simp [S, resampleCount_def, Finset.filter_eq_empty_iff]
  have hcardS : S.card = (Fintype.card κ - 1) ^ Fintype.card ι := by
    simp [S]
  have hκpos : 1 ≤ Fintype.card κ := Fintype.card_pos
  have hκne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hset, Finset.uniformOn_univ_real_finset, hcardS, Fintype.card_fun, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_sub hκpos, Nat.cast_one, ← div_pow]
  congr 1
  field_simp [hκne]

/-- Under uniform selection $k \sim \mathrm{Unif}(\kappa^\iota)$, the probability that population
index $j \in \kappa$ is selected at least once ($1 \le N_j(k)$) equals
$1 - (1 - |\kappa|^{-1})^{|\iota|}$. -/
theorem measureReal_one_le_resampleCount_uniformOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (j : κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {k : ι → κ | 1 ≤ resampleCount k j} =
      1 - (1 - (Fintype.card κ : ℝ)⁻¹) ^ Fintype.card ι := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → κ))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hcompl : {k : ι → κ | 1 ≤ resampleCount k j} = {k : ι → κ | resampleCount k j = 0}ᶜ := by
    ext k
    simp [Nat.one_le_iff_ne_zero]
  have hmeas : MeasurableSet {k : ι → κ | resampleCount k j = 0} :=
    (Set.toFinite _).measurableSet
  rw [hcompl, probReal_compl_eq_one_sub hmeas, measureReal_resampleCount_eq_zero_uniformOn]

/-- Under uniform selection $k \sim \mathrm{Unif}(\kappa^\iota)$, each population index $j \in
\kappa$ is included in the resample with probability at least $1 - \exp(-|\iota| / |\kappa|)$. -/
theorem one_sub_exp_neg_div_le_measureReal_one_le_resampleCount {ι κ : Type*} [Fintype ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (j : κ) :
    1 - Real.exp (-(Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) ≤
      (uniformOn (Set.univ : Set (ι → κ))).real {k : ι → κ | 1 ≤ resampleCount k j} := by
  rw [measureReal_one_le_resampleCount_uniformOn]
  have h1le : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.mpr Fintype.card_pos
  have hnonneg : 0 ≤ 1 - (Fintype.card κ : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ h1le)
  have hstep : 1 - (Fintype.card κ : ℝ)⁻¹ ≤ Real.exp (-(Fintype.card κ : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp (-(Fintype.card κ : ℝ)⁻¹)]
  have hpow : (1 - (Fintype.card κ : ℝ)⁻¹) ^ Fintype.card ι ≤
      Real.exp (-(Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) := by
    calc (1 - (Fintype.card κ : ℝ)⁻¹) ^ Fintype.card ι
        ≤ Real.exp (-(Fintype.card κ : ℝ)⁻¹) ^ Fintype.card ι :=
          pow_le_pow_left₀ hnonneg hstep (Fintype.card ι)
      _ = Real.exp ((Fintype.card ι : ℝ) * (-(Fintype.card κ : ℝ)⁻¹)) :=
          (Real.exp_natCast_mul (Fintype.card ι) (-(Fintype.card κ : ℝ)⁻¹)).symm
      _ = Real.exp (-(Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) := by
          congr 1
          ring
  linarith

/-- For equal-size bootstrap resampling ($|\iota| = |\kappa|$), each sample point is included in a
resample with probability at least $1 - e^{-1}$. -/
theorem one_sub_exp_neg_one_le_measureReal_one_le_resampleCount {ι κ : Type*} [Fintype ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hcard : Fintype.card ι = Fintype.card κ) (j : κ) :
    1 - Real.exp (-1) ≤
      (uniformOn (Set.univ : Set (ι → κ))).real {k : ι → κ | 1 ≤ resampleCount k j} := by
  have hκne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : -(Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = -1 := by
    rw [hcard, neg_div, div_self hκne]
  simpa only [hexp] using one_sub_exp_neg_div_le_measureReal_one_le_resampleCount (ι := ι) j

end MultinomialBootstrapCounts

section BootstrapMeanVarianceConcentration

private lemma integrable_empiricalMeasureOfFintype_of_stronglyMeasurable {κ α E : Type*}
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] [NormedAddCommGroup E] {x : κ → α} {f : α → E}
    (hf : StronglyMeasurable f) :
    Integrable f (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, integrable_finsetSum_measure]
  intro k _
  exact (integrable_dirac' hf (by simp)).smul_measure (by simp)

private lemma memLp_two_empiricalMeasureOfFintype_of_measurable {κ α : Type*} [Fintype κ]
    [Nonempty κ] [MeasurableSpace α] {x : κ → α} {g : α → ℝ} (hg : Measurable g) :
    MemLp g 2 (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  exact integrable_empiricalMeasureOfFintype_of_stronglyMeasurable
    (hg.stronglyMeasurable.norm.pow 2)

private lemma integral_eval_pi {ι α E : Type*} [Fintype ι] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → E} (hf : StronglyMeasurable f) (i : ι) :
    ∫ y : ι → α, f (y i) ∂Measure.pi (fun _ : ι ↦ μ) = ∫ a : α, f a ∂μ := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ μ) i
  calc ∫ y : ι → α, f (y i) ∂Measure.pi (fun _ : ι ↦ μ)
      = ∫ a : α, f a ∂(Measure.pi (fun _ : ι ↦ μ)).map (Function.eval i) :=
        (integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ a : α, f a ∂μ := by rw [hmp.map_eq]

/-- Under `ProbabilityTheory.bootstrapSampleLaw`, the conditional expectation of the resample
empirical mean $|\iota|^{-1} \sum_{i \in \iota} g(y_i)$ equals the observed sample mean
$|\kappa|^{-1} \sum_{k \in \kappa} g(x_k)$. -/
theorem integral_sampleMean_bootstrapSampleLaw {ι κ α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) (x : κ → α) :
    ∫ y : ι → α, (((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, g (y i)) ∂bootstrapSampleLaw ι x =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k : κ, g (x k) := by
  let μx : Measure α := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)
  have hmem : ∀ i : ι, MemLp (fun y : ι → α ↦ g (y i)) 2 (Measure.pi fun _ : ι ↦ μx) := fun i ↦
    (memLp_two_empiricalMeasureOfFintype_of_measurable hg).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ μx) i)
  have hint_coord : ∀ i : ι, Integrable (fun y : ι → α ↦ g (y i)) (Measure.pi fun _ : ι ↦ μx) :=
    fun i ↦ (hmem i).integrable one_le_two
  have hmean_coord : ∀ i : ι,
      ∫ y : ι → α, g (y i) ∂Measure.pi (fun _ : ι ↦ μx) =
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k : κ, g (x k) := by
    intro i
    rw [integral_eval_pi μx hg.stronglyMeasurable i,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hg.stronglyMeasurable, smul_eq_mul]
  have hιne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bootstrapSampleLaw_eq_pi, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ hint_coord i)]
  simp_rw [hmean_coord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hιne]

/-- Under `ProbabilityTheory.bootstrapSampleLaw`, the conditional variance of the resample empirical
mean $|\iota|^{-1} \sum_{i \in \iota} g(y_i)$ equals $(|\iota|\,|\kappa|)^{-1} \sum_{k \in \kappa}
(g(x_k) - \overline{g}_\kappa(x))^2$. -/
theorem variance_sampleMean_bootstrapSampleLaw {ι κ α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) (x : κ → α) :
    Var[fun y : ι → α ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, g (y i);
        bootstrapSampleLaw ι x] =
      ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))⁻¹ *
        ∑ k : κ, (g (x k) - ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, g (x l)) ^ 2 := by
  let μx : Measure α := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)
  let πx : Measure (ι → α) := Measure.pi fun _ : ι ↦ μx
  let mx : ℝ := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, g (x l)
  have hmeas_S : Measurable (fun y : ι → α ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, g (y i)) :=
    measurable_const.mul (Finset.measurable_fun_sum Finset.univ
      fun i _ ↦ hg.comp (measurable_pi_apply i))
  rw [variance_eq_integral hmeas_S.aemeasurable, integral_sampleMean_bootstrapSampleLaw hg x,
    bootstrapSampleLaw_eq_pi]
  have hmem : ∀ i : ι, MemLp (fun y : ι → α ↦ g (y i)) 2 πx := fun i ↦
    (memLp_two_empiricalMeasureOfFintype_of_measurable hg).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ μx) i)
  have hmean : ∀ i : ι, πx[fun y : ι → α ↦ g (y i)] = mx := by
    intro i
    change ∫ y : ι → α, g (y i) ∂Measure.pi (fun _ : ι ↦ μx) = mx
    rw [integral_eval_pi μx hg.stronglyMeasurable i,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hg.stronglyMeasurable, smul_eq_mul]
  have hind : Pairwise fun i j : ι ↦ (fun y : ι → α ↦ g (y i)) ⟂ᵢ[πx] (fun y ↦ g (y j)) := by
    have hiid := iIndepFun_pi (μ := fun _ : ι ↦ μx) (X := fun _ (a : α) ↦ g a)
      (fun _ ↦ hg.aemeasurable)
    exact fun i j hij ↦ hiid.indepFun hij
  have hfinMean : (fun y : ι → α ↦ (((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, g (y i) - mx) ^ 2) =
      fun y : ι → α ↦ (TauCeti.finiteMean ℝ (fun i ↦ g (y i)) - mx) ^ 2 := by
    funext y
    rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
  have hsq_coord : ∀ i : ι, ∫ y : ι → α, (g (y i) - mx) ^ 2 ∂πx =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k : κ, (g (x k) - mx) ^ 2 := by
    intro i
    have hsm : StronglyMeasurable (fun a : α ↦ (g a - mx) ^ 2) :=
      ((hg.sub_const _).pow_const 2).stronglyMeasurable
    change ∫ y : ι → α, (fun a : α ↦ (g a - mx) ^ 2) (y i) ∂Measure.pi (fun _ : ι ↦ μx) = _
    rw [integral_eval_pi μx hsm i,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, smul_eq_mul]
  have hιne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hfinMean, TauCeti.integral_finiteMean_sub_sq hmem hmean hind]
  simp_rw [hsq_coord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [mx]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  field_simp [hιne, hκne]

private lemma sum_sub_mean_sq_eq {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℝ) :
    ∑ k : κ, (z k - ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, z l) ^ 2 =
      (∑ k : κ, (z k) ^ 2) -
        (Fintype.card κ : ℝ) * (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, z l) ^ 2 := by
  set m : ℝ := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, z l
  have hκne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ k : κ, z k = (Fintype.card κ : ℝ) * m := by
    dsimp only [m]
    field_simp [hκne]
  have hexp : ∀ k : κ, (z k - m) ^ 2 = (z k) ^ 2 - 2 * m * z k + m ^ 2 := fun k ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- Integrating the conditional bootstrap sample-mean variance over an independent and identically
distributed sample $x \sim P^{\otimes \kappa}$ of a square-integrable measurable function $g \in
L^2(P)$ yields $\frac{|\kappa| - 1}{|\iota|\,|\kappa|} \mathrm{Var}_P(g)$. -/
theorem integral_variance_sampleMean_bootstrapSampleLaw_pi {ι κ α : Type*} [Fintype ι]
    [Nonempty ι] [Fintype κ] [Nonempty κ] [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {g : α → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 P) :
    ∫ x : κ → α,
        Var[fun y : ι → α ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, g (y i);
          bootstrapSampleLaw ι x]
        ∂Measure.pi (fun _ : κ ↦ P) =
      (((Fintype.card κ : ℝ) - 1) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) *
        Var[g; P] := by
  let πP : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  let m : ℝ := ∫ a, g a ∂P
  let Z : κ → (κ → α) → ℝ := fun k x ↦ g (x k) - m
  have hκne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hιne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hZ_shift : ∀ (x : κ → α) (k : κ),
      g (x k) - ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, g (x l) =
        Z k x - ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, Z l x := by
    intro x k
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hκne]
    ring
  have hZ_mem : ∀ k : κ, MemLp (Z k) 2 πP := fun k ↦
    (hg2.sub (memLp_const m)).comp_measurePreserving (measurePreserving_eval (fun _ : κ ↦ P) k)
  have hZ_mean : ∀ k : κ, πP[Z k] = 0 := by
    intro k
    change ∫ x : κ → α, (fun a : α ↦ g a - m) (x k) ∂Measure.pi (fun _ : κ ↦ P) = 0
    rw [integral_eval_pi P (hg.sub_const _).stronglyMeasurable k,
      integral_sub (hg2.integrable one_le_two) (integrable_const m), integral_const, probReal_univ,
      one_smul, sub_self]
  have hZ_indep : Pairwise fun k l : κ ↦ Z k ⟂ᵢ[πP] Z l := by
    have hiid := iIndepFun_pi (μ := fun _ : κ ↦ P) (X := fun _ (a : α) ↦ g a - m)
      (fun _ ↦ (hg.sub_const _).aemeasurable)
    exact fun k l hkl ↦ hiid.indepFun hkl
  have hZ_sq_int : ∀ k : κ, Integrable (fun x : κ → α ↦ (Z k x) ^ 2) πP := fun k ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (hZ_mem k).aestronglyMeasurable).mp (hZ_mem k)
  have hZ_sq_val : ∀ k : κ, ∫ x : κ → α, (Z k x) ^ 2 ∂πP = Var[g; P] := by
    intro k
    have hsm : StronglyMeasurable (fun a : α ↦ (g a - m) ^ 2) :=
      ((hg.sub_const _).pow_const 2).stronglyMeasurable
    change ∫ x : κ → α, (fun a : α ↦ (g a - m) ^ 2) (x k) ∂Measure.pi (fun _ : κ ↦ P) = Var[g; P]
    rw [integral_eval_pi P hsm k, variance_eq_integral hg.aemeasurable]
  have hZbar_mem : MemLp (fun x : κ → α ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, Z l x) 2 πP :=
    (memLp_finsetSum Finset.univ fun l _ ↦ hZ_mem l).const_mul _
  have hZbar_sq_int :
      Integrable (fun x : κ → α ↦ (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, Z l x) ^ 2) πP := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hZbar_mem.aestronglyMeasurable).mp hZbar_mem
  have hZbar_sq_val :
      ∫ x : κ → α, (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, Z l x) ^ 2 ∂πP =
        ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ k : κ, Var[g; P] := by
    have hfm : (fun x : κ → α ↦ (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, Z l x) ^ 2) =
        fun x : κ → α ↦ (TauCeti.finiteMean ℝ (fun l ↦ Z l x) - 0) ^ 2 := by
      funext x
      rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, sub_zero]
    rw [hfm, TauCeti.integral_finiteMean_sub_sq hZ_mem hZ_mean hZ_indep]
    simp_rw [sub_zero, hZ_sq_val]
  simp_rw [variance_sampleMean_bootstrapSampleLaw hg, hZ_shift,
    fun x : κ → α ↦ sum_sub_mean_sq_eq (fun k ↦ Z k x)]
  rw [integral_const_mul,
    integral_sub (integrable_finsetSum Finset.univ fun k _ ↦ hZ_sq_int k)
      (hZbar_sq_int.const_mul _),
    integral_finsetSum Finset.univ (fun k _ ↦ hZ_sq_int k), integral_const_mul, hZbar_sq_val]
  simp_rw [hZ_sq_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hιne, hκne]

private lemma coe_sum_toNNReal_sq_div_four_eq_quarter_sum_max_sq {ι : Type*} [Fintype ι]
    (c : ι → ℝ) :
    (((∑ i : ι, (c i).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
      (1 / 4 : ℝ) * ∑ i : ι, (max (c i) 0) ^ 2 := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.coe_toNNReal']
  ring

/-- Conditional McDiarmid sub-Gaussian moment-generating-function bound under
`ProbabilityTheory.bootstrapSampleLaw`: if a measurable statistic $T : (\iota \to \alpha) \to
\mathbb{R}$ has coordinatewise oscillation bounded by $c_i$ at each $i \in \iota$, then the
centered bootstrap statistic $y \mapsto T(y) - \int T\,\mathrm{d}P_{\iota, x}^*$ has sub-Gaussian
moment-generating function with variance proxy $\sum_{i \in \iota} \max(c_i, 0)^2 / 4$. -/
theorem hasSubgaussianMGF_bootstrapSampleLaw_of_bounded_differences {ι κ α : Type*} [Fintype ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] (x : κ → α) {T : (ι → α) → ℝ}
    (hT : Measurable T) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (y y' : ι → α), (∀ l, l ≠ i → y l = y' l) → |T y - T y'| ≤ c i) :
    HasSubgaussianMGF (fun y ↦ T y - ∫ z, T z ∂bootstrapSampleLaw ι x)
      (∑ i : ι, (c i).toNNReal ^ 2 / 4) (bootstrapSampleLaw ι x) := by
  rw [bootstrapSampleLaw_eq_pi]
  exact TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
    (fun _ : ι ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)) T hT c hbd

/-- Explicit conditional exponential-moment inequality for a measurable bounded-differences
statistic $T : (\iota \to \alpha) \to \mathbb{R}$ under `ProbabilityTheory.bootstrapSampleLaw`. -/
theorem integral_exp_mul_sub_bootstrapSampleLaw_le {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace α] (x : κ → α) {T : (ι → α) → ℝ} (hT : Measurable T)
    (c : ι → ℝ)
    (hbd : ∀ (i : ι) (y y' : ι → α), (∀ l, l ≠ i → y l = y' l) → |T y - T y'| ≤ c i)
    (t : ℝ) :
    ∫ y, Real.exp (t * (T y - ∫ z, T z ∂bootstrapSampleLaw ι x)) ∂bootstrapSampleLaw ι x ≤
      Real.exp (((1 / 4 : ℝ) * ∑ i : ι, (max (c i) 0) ^ 2) * t ^ 2 / 2) := by
  have hsubG := hasSubgaussianMGF_bootstrapSampleLaw_of_bounded_differences x hT c hbd
  have hmgf := hsubG.mgf_le t
  rwa [mgf, coe_sum_toNNReal_sq_div_four_eq_quarter_sum_max_sq] at hmgf

/-- Explicit guarded conditional McDiarmid right-tail inequality under
`ProbabilityTheory.bootstrapSampleLaw`: when $\sum_{i \in \iota} \max(c_i, 0)^2 > 0$ and
$\varepsilon \ge 0$, the upper bootstrap deviation probability is at most
$\exp(-\varepsilon^2 / (2 \sigma_*^2))$ with $\sigma_*^2 = \frac{1}{4} \sum_{i \in \iota}
\max(c_i, 0)^2$. -/
theorem measureReal_bootstrapSampleLaw_sub_integral_ge_le {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace α] (x : κ → α) {T : (ι → α) → ℝ} (hT : Measurable T)
    (c : ι → ℝ)
    (hbd : ∀ (i : ι) (y y' : ι → α), (∀ l, l ≠ i → y l = y' l) → |T y - T y'| ≤ c i)
    (hc : 0 < ∑ i : ι, (max (c i) 0) ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    (bootstrapSampleLaw ι x).real {y : ι → α | ε ≤ T y - ∫ z, T z ∂bootstrapSampleLaw ι x} ≤
      Real.exp (-ε ^ 2 / (2 * ((1 / 4 : ℝ) * ∑ i : ι, (max (c i) 0) ^ 2))) := by
  have hsubG := hasSubgaussianMGF_bootstrapSampleLaw_of_bounded_differences x hT c hbd
  set σ2 : ℝ := (1 / 4 : ℝ) * ∑ i : ι, (max (c i) 0) ^ 2
  have hσ2 : 0 < σ2 := by positivity
  let t : ℝ := ε / σ2
  have ht : 0 ≤ t := div_nonneg hε hσ2.le
  calc (bootstrapSampleLaw ι x).real {y : ι → α | ε ≤ T y - ∫ z, T z ∂bootstrapSampleLaw ι x}
      ≤ Real.exp (-t * ε) *
          mgf (fun y ↦ T y - ∫ z, T z ∂bootstrapSampleLaw ι x) (bootstrapSampleLaw ι x) t :=
        measure_ge_le_exp_mul_mgf ε ht (hsubG.integrable_exp_mul t)
    _ ≤ Real.exp (-t * ε) * Real.exp (σ2 * t ^ 2 / 2) := by
        gcongr
        simpa only [coe_sum_toNNReal_sq_div_four_eq_quarter_sum_max_sq] using hsubG.mgf_le t
    _ = Real.exp (-ε ^ 2 / (2 * σ2)) := by
        rw [← Real.exp_add]
        congr 1
        have hne : σ2 ≠ 0 := hσ2.ne'
        dsimp only [t]
        field_simp [hne]
        ring

end BootstrapMeanVarianceConcentration

section Witnesses

/-- For a constant sample $x_k = a$, the conditional bootstrap variance of any measurable empirical
average $|\iota|^{-1} \sum_{i \in \iota} g(y_i)$ vanishes identically. -/
theorem variance_sampleMean_bootstrapSampleLaw_const {ι κ α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) (a : α) :
    Var[fun y : ι → α ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, g (y i);
        bootstrapSampleLaw ι (fun _ : κ ↦ a)] = 0 := by
  have hκne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [variance_sampleMean_bootstrapSampleLaw hg]
  have hmean : ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _ : κ, g a = g a := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hκne]
  simp_rw [hmean, sub_self]
  simp

/-- On the two-point sample $![0, 2] : \mathrm{Fin}\,2 \to \mathbb{R}$, the conditional bootstrap
variance of the two-draw sample mean equals $1 / 2$. -/
theorem variance_sampleMean_bootstrapSampleLaw_fin_two_zero_two :
    Var[fun y : Fin 2 → ℝ ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, y i;
        bootstrapSampleLaw (Fin 2) (![0, 2] : Fin 2 → ℝ)] = 1 / 2 := by
  have h := variance_sampleMean_bootstrapSampleLaw (ι := Fin 2) measurable_id (![0, 2] : Fin 2 → ℝ)
  simpa only [id_eq, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    h.trans (by norm_num)

/-- The two-point sample $![0, 2] : \mathrm{Fin}\,2 \to \mathbb{R}$ has strictly positive
conditional bootstrap sample-mean variance. -/
theorem variance_sampleMean_bootstrapSampleLaw_fin_two_zero_two_pos :
    0 < Var[fun y : Fin 2 → ℝ ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, y i;
        bootstrapSampleLaw (Fin 2) (![0, 2] : Fin 2 → ℝ)] := by
  rw [variance_sampleMean_bootstrapSampleLaw_fin_two_zero_two]
  norm_num

/-- Non-vacuity witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ exhibiting a sample with strictly
positive conditional bootstrap sample-mean variance. -/
theorem exists_variance_sampleMean_bootstrapSampleLaw_pos_fin_two :
    ∃ x : Fin 2 → ℝ,
      0 < Var[fun y : Fin 2 → ℝ ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, y i;
        bootstrapSampleLaw (Fin 2) x] :=
  ⟨![0, 2], variance_sampleMean_bootstrapSampleLaw_fin_two_zero_two_pos⟩

/-- Non-tautology witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ exhibiting a constant sample with
zero conditional bootstrap sample-mean variance. -/
theorem exists_variance_sampleMean_bootstrapSampleLaw_eq_zero_fin_two :
    ∃ x : Fin 2 → ℝ,
      Var[fun y : Fin 2 → ℝ ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, y i;
        bootstrapSampleLaw (Fin 2) x] = 0 :=
  ⟨fun _ ↦ 0, variance_sampleMean_bootstrapSampleLaw_const (ι := Fin 2) measurable_id 0⟩

/-- Active non-vacuity witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ satisfying all hypotheses of
`ProbabilityTheory.measureReal_bootstrapSampleLaw_sub_integral_ge_le` with strictly positive
bounded-difference proxy. -/
theorem exists_bounded_differences_bootstrapSampleLaw_tail_fin_two :
    ∃ (x : Fin 2 → ℝ) (T : (Fin 2 → ℝ) → ℝ) (c : Fin 2 → ℝ),
      Measurable T ∧
      (∀ (i : Fin 2) (y y' : Fin 2 → ℝ), (∀ l, l ≠ i → y l = y' l) → |T y - T y'| ≤ c i) ∧
      0 < ∑ i : Fin 2, (max (c i) 0) ^ 2 ∧
      ∀ ε : ℝ, 0 ≤ ε →
        (bootstrapSampleLaw (Fin 2) x).real
            {y : Fin 2 → ℝ | ε ≤ T y - ∫ z, T z ∂bootstrapSampleLaw (Fin 2) x} ≤
          Real.exp (-ε ^ 2 / (2 * ((1 / 4 : ℝ) * ∑ i : Fin 2, (max (c i) 0) ^ 2))) := by
  let clamp : ℝ → ℝ := fun u ↦ max (min u 1) 0
  let T : (Fin 2 → ℝ) → ℝ := fun y ↦ ∑ i : Fin 2, clamp (y i)
  let c : Fin 2 → ℝ := fun _ ↦ 1
  have hclamp_meas : Measurable clamp :=
    (measurable_id.min measurable_const).max measurable_const
  have hT_meas : Measurable T :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦ hclamp_meas.comp (measurable_pi_apply i)
  have hclamp_mem : ∀ u : ℝ, 0 ≤ clamp u ∧ clamp u ≤ 1 := fun u ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have hclamp_diff : ∀ u v : ℝ, |clamp u - clamp v| ≤ 1 := fun u v ↦
    abs_sub_le_iff.mpr ⟨by linarith [hclamp_mem u, hclamp_mem v],
      by linarith [hclamp_mem u, hclamp_mem v]⟩
  have hbd : ∀ (i : Fin 2) (y y' : Fin 2 → ℝ),
      (∀ l, l ≠ i → y l = y' l) → |T y - T y'| ≤ c i := by
    intro i y y' hy
    fin_cases i
    · have h1 : y 1 = y' 1 := hy 1 (by decide)
      simpa [T, c, Fin.sum_univ_two, h1] using hclamp_diff (y 0) (y' 0)
    · have h0 : y 0 = y' 0 := hy 0 (by decide)
      simpa [T, c, Fin.sum_univ_two, h0] using hclamp_diff (y 1) (y' 1)
  have hc_pos : 0 < ∑ i : Fin 2, (max (c i) 0) ^ 2 := by
    simp [c]
  refine ⟨![0, 2], T, c, hT_meas, hbd, hc_pos, fun ε hε ↦ ?_⟩
  exact measureReal_bootstrapSampleLaw_sub_integral_ge_le (![0, 2]) hT_meas c hbd hc_pos hε

end Witnesses

end ProbabilityTheory
