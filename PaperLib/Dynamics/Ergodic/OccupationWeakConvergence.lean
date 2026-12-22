module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Almost-Sure Weak Convergence of Empirical Occupation Measures

This module develops finite-time empirical occupation measures for arbitrary discrete-time
trajectories and proves almost-sure weak convergence of occupation measures along orbits (and
asymptotically shadowed trajectories) of measure-preserving probability dynamical systems into
compact subsets of metric spaces:

1. **Finite-time empirical occupation measures**: `MeasureTheory.occupationMeasure`, its bundled
   probability-measure form `MeasureTheory.occupationProbMeasure`, and the multi-agent averaged
   empirical occupation measure `MeasureTheory.avgOccupationMeasure` together with
   `MeasureTheory.avgOccupationProbMeasure`, total-mass, Bochner-integral, and Birkhoff-average
   identification APIs.
2. **Perturbation stability under compact shadowing**:
   `MeasureTheory.tendsto_integral_occupationMeasure_sub_of_tendsto_dist_zero` and
   `MeasureTheory.tendsto_occupationProbMeasure_of_tendsto_dist_zero` show that any two
   trajectories eventually remaining in a compact set whose pairwise distances tend to $0$ have
   asymptotically indistinguishable finite-time occupation measures in the weak topology.
3. **Almost-sure weak convergence**:
   - `MeasureTheory.ae_exists_weakLimit_occupationMeasure` and
     `MeasureTheory.ae_exists_weakLimit_perturbed_occupationMeasure`: for any measure-preserving
     probability system $(X, \mu, F)$ and measurable map $\varphi : X \to Y$ into a metric space
     with $\varphi(x) \in K$ $\mu$-a.e. for a compact set $K \subseteq Y$, for $\mu$-almost every
     $x \in X$ there exists a Borel probability measure $\nu$ supported on $K$ to which the
     empirical occupation measures of both the exact orbit $t \mapsto \varphi(F^t x)$ and every
     eventually compactly contained asymptotically shadowing trajectory converge weakly.
   - `MeasureTheory.ae_tendsto_occupationMeasure_map_of_ergodic` and
     `MeasureTheory.ae_tendsto_perturbed_occupationMeasure_map_of_ergodic`: when $F$ is ergodic,
     the limiting probability measure is $\mu$-almost everywhere the unique deterministic
     pushforward $\varphi_*\mu$.
4. **Sharpness and non-vacuity witnesses**: an ergodic two-state witness on `Bool` under negation
   and a non-ergodic identity witness on `Bool` showing that ergodicity is sharp for uniqueness
   and identification of the weak limit with $\varphi_*\mu$.

## Main declarations

* `MeasureTheory.occupationMeasure`, `MeasureTheory.occupationProbMeasure`,
  `MeasureTheory.avgOccupationMeasure`, `MeasureTheory.avgOccupationProbMeasure`,
  `MeasureTheory.avgProbMeasure`: single-trajectory and multi-agent finite-time empirical
  occupation measures and uniform probability mixtures.
* `MeasureTheory.integral_occupationMeasure`, `MeasureTheory.integral_avgOccupationMeasure`,
  `MeasureTheory.tendsto_avgOccupationProbMeasure_mix`,
  `MeasureTheory.tendsto_avgOccupationProbMeasure`: integration formulas and multi-agent weak
  convergence.
* `MeasureTheory.tendsto_integral_occupationMeasure_sub_of_tendsto_dist_zero`,
  `MeasureTheory.tendsto_occupationProbMeasure_of_tendsto_dist_zero`: compact asymptotic
  perturbation stability of occupation measures.
* `MeasureTheory.ae_exists_weakLimit_occupationMeasure`,
  `MeasureTheory.ae_exists_weakLimit_perturbed_occupationMeasure`: almost-sure existence of a
  compactly supported weak limit for exact and shadowed orbits of measure-preserving systems.
* `MeasureTheory.ae_tendsto_occupationMeasure_map_of_ergodic`,
  `MeasureTheory.ae_tendsto_perturbed_occupationMeasure_map_of_ergodic`,
  `MeasureTheory.ProbabilityMeasure.eq_of_forall_integral_eq`: ergodic weak convergence to
  $\varphi_*\mu$ and uniqueness of weak limits on metric spaces.
* `MeasureTheory.exists_nontrivial_ergodic_occupation_limit`,
  `MeasureTheory.exists_nontrivial_nonergodic_distinct_occupation_limits`: `[Nontrivial]`
  positive and sharpness witnesses.

## References

* Erhan Bayraktar, Ali D. Kara, *Infinite Horizon Average Cost Optimality Criteria for
  Mean-Field Control*, arXiv:2309.11744 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Finite-time empirical occupation measures -/

section OccupationMeasure

variable {Y : Type*} [MeasurableSpace Y]

/-- The finite-time empirical occupation measure
$\mu_{y, T} = \frac{1}{T} \sum_{t=0}^{T-1} \delta_{y_t}$ of a discrete-time trajectory
$y : \mathbb{N} \to Y$ over horizon $T \in \mathbb{N}$ (equal to $0$ when $T = 0$). -/
noncomputable def occupationMeasure (y : ℕ → Y) (T : ℕ) : Measure Y :=
  (T : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range T, Measure.dirac (y t)

/-- Definitional equality for `MeasureTheory.occupationMeasure`. -/
lemma occupationMeasure_def (y : ℕ → Y) (T : ℕ) :
    occupationMeasure y T = (T : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range T, Measure.dirac (y t) := rfl

/-- At horizon $T = 0$, the empirical occupation measure is the zero measure. -/
@[simp, grind =]
lemma occupationMeasure_zero (y : ℕ → Y) : occupationMeasure y 0 = 0 := by
  simp [occupationMeasure]

/-- At horizon $T = 1$, the empirical occupation measure is the Dirac mass at $y(0)$. -/
@[simp, grind =]
lemma occupationMeasure_one (y : ℕ → Y) : occupationMeasure y 1 = Measure.dirac (y 0) := by
  simp [occupationMeasure]

/-- Evaluation of `occupationMeasure y T` on a measurable set $s \subseteq Y$. -/
lemma occupationMeasure_apply (y : ℕ → Y) (T : ℕ) {s : Set Y} (hs : MeasurableSet s) :
    occupationMeasure y T s = (T : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range T, s.indicator 1 (y t) := by
  simp [occupationMeasure, Measure.dirac_apply' _ hs]

/-- For every nonzero horizon $T \neq 0$, `occupationMeasure y T` has total mass $1$. -/
lemma occupationMeasure_univ (y : ℕ → Y) {T : ℕ} (hT : T ≠ 0) :
    occupationMeasure y T Set.univ = 1 := by
  rw [occupationMeasure_apply y T MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hT) (ENNReal.natCast_ne_top T)

/-- For every nonzero horizon $T \neq 0$, `occupationMeasure y T` is a probability measure. -/
lemma isProbabilityMeasure_occupationMeasure (y : ℕ → Y) {T : ℕ} (hT : T ≠ 0) :
    IsProbabilityMeasure (occupationMeasure y T) :=
  ⟨occupationMeasure_univ y hT⟩

/-- Typeclass instance witnessing that `occupationMeasure y T` is a probability measure whenever
`[NeZero T]`. -/
instance instIsProbabilityMeasureOccupationMeasure (y : ℕ → Y) (T : ℕ) [NeZero T] :
    IsProbabilityMeasure (occupationMeasure y T) :=
  isProbabilityMeasure_occupationMeasure y (NeZero.ne T)

/-- If a trajectory $y$ lies in a measurable set $K \subseteq Y$, then `occupationMeasure y T`
assigns measure $0$ to $K^c$. -/
lemma occupationMeasure_compl_eq_zero {y : ℕ → Y} {K : Set Y} (hK : MeasurableSet K)
    (hyK : ∀ t, y t ∈ K) (T : ℕ) : occupationMeasure y T Kᶜ = 0 := by
  rw [occupationMeasure_apply y T hK.compl]
  have hsum : ∑ t ∈ Finset.range T, Kᶜ.indicator (1 : Y → ℝ≥0∞) (y t) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hyK t)) _
  rw [hsum, mul_zero]

/-- Bochner integral of a strongly measurable Banach-space-valued function against
`occupationMeasure y T` equals its time average over $\{0, \dots, T - 1\}$. -/
lemma integral_occupationMeasure_of_stronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (y : ℕ → Y) (T : ℕ) {f : Y → E}
    (hf : StronglyMeasurable f) :
    ∫ z, f z ∂(occupationMeasure y T) = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, f (y t) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · rw [occupationMeasure, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      integral_finsetSum_measure (fun t _ ↦ integrable_dirac' hf eNorm_lt_top)]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ integral_dirac' f (y t) hf

/-- Bochner integral of any Banach-space-valued function against `occupationMeasure y T` on a
space with measurable singletons equals its time average over $\{0, \dots, T - 1\}$. -/
lemma integral_occupationMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSingletonClass Y] (y : ℕ → Y) (T : ℕ) (f : Y → E) :
    ∫ z, f z ∂(occupationMeasure y T) = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, f (y t) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · rw [occupationMeasure, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      integral_finsetSum_measure (fun t _ ↦ integrable_dirac (by simp))]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ integral_dirac f (y t)

/-- For a real-valued strongly measurable function $f : Y \to \mathbb{R}$, integrating against
`occupationMeasure y T` yields $\frac{1}{T} \sum_{t=0}^{T-1} f(y_t)$. -/
lemma integral_occupationMeasure_real_of_stronglyMeasurable (y : ℕ → Y) (T : ℕ) {f : Y → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ z, f z ∂(occupationMeasure y T) = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (y t) := by
  simpa only [smul_eq_mul] using integral_occupationMeasure_of_stronglyMeasurable y T hf

/-- Bundled `ProbabilityMeasure Y` given by the empirical occupation measure of $y$ over the
positive horizon $T + 1$. -/
noncomputable def occupationProbMeasure (y : ℕ → Y) (T : ℕ) : ProbabilityMeasure Y :=
  ⟨occupationMeasure y (T + 1), isProbabilityMeasure_occupationMeasure y (Nat.succ_ne_zero T)⟩

/-- Definitional equality for `MeasureTheory.occupationProbMeasure`. -/
lemma occupationProbMeasure_def (y : ℕ → Y) (T : ℕ) :
    occupationProbMeasure y T =
      ⟨occupationMeasure y (T + 1),
        isProbabilityMeasure_occupationMeasure y (Nat.succ_ne_zero T)⟩ :=
  rfl

/-- Coercion of `occupationProbMeasure y T` to `Measure Y` is `occupationMeasure y (T + 1)`. -/
@[simp, grind =]
lemma coe_occupationProbMeasure (y : ℕ → Y) (T : ℕ) :
    (occupationProbMeasure y T : Measure Y) = occupationMeasure y (T + 1) := rfl

/-- Evaluation of `occupationProbMeasure y T` on a set $s \subseteq Y$. -/
@[simp, grind =]
lemma occupationProbMeasure_apply (y : ℕ → Y) (T : ℕ) (s : Set Y) :
    occupationProbMeasure y T s = (occupationMeasure y (T + 1) s).toNNReal := rfl

/-- For a strongly measurable function $f : Y \to \mathbb{R}$, the integral of $f$ against the
empirical occupation measure along an orbit $t \mapsto \varphi(F^t x)$ equals the Birkhoff
average of $f \circ \varphi$ under $F$. -/
lemma integral_occupationMeasure_orbit_eq_birkhoffAverage {X : Type*} (F : X → X) (φ : X → Y)
    (x : X) (T : ℕ) {f : Y → ℝ} (hf : StronglyMeasurable f) :
    ∫ z, f z ∂(occupationMeasure (fun t ↦ φ (F^[t] x)) T) =
      birkhoffAverage ℝ F (f ∘ φ) T x := by
  rw [integral_occupationMeasure_of_stronglyMeasurable _ T hf, birkhoffAverage, birkhoffSum]
  rfl

/-- The multi-agent averaged empirical occupation measure
$\bar{\mu}_{y, T} = \frac{1}{N T} \sum_{i=1}^{N} \sum_{t=0}^{T-1} \delta_{y_i(t)}$ of $N$
trajectories $y : \mathrm{Fin}\,N \to \mathbb{N} \to Y$ over horizon $T \in \mathbb{N}$. -/
noncomputable def avgOccupationMeasure {N : ℕ} (y : Fin N → ℕ → Y) (T : ℕ) : Measure Y :=
  ((N : ℝ≥0∞) * (T : ℝ≥0∞))⁻¹ • ∑ i : Fin N, ∑ t ∈ Finset.range T, Measure.dirac (y i t)

/-- Definitional equality for `MeasureTheory.avgOccupationMeasure`. -/
lemma avgOccupationMeasure_def {N : ℕ} (y : Fin N → ℕ → Y) (T : ℕ) :
    avgOccupationMeasure y T =
      ((N : ℝ≥0∞) * (T : ℝ≥0∞))⁻¹ • ∑ i : Fin N, ∑ t ∈ Finset.range T, Measure.dirac (y i t) :=
  rfl

/-- With $N = 0$ agents, `avgOccupationMeasure` is the zero measure. -/
@[simp, grind =]
lemma avgOccupationMeasure_zero_agents (y : Fin 0 → ℕ → Y) (T : ℕ) :
    avgOccupationMeasure y T = 0 := by
  simp [avgOccupationMeasure]

/-- At horizon $T = 0$, `avgOccupationMeasure` is the zero measure. -/
@[simp, grind =]
lemma avgOccupationMeasure_zero_horizon {N : ℕ} (y : Fin N → ℕ → Y) :
    avgOccupationMeasure y 0 = 0 := by
  simp [avgOccupationMeasure]

/-- With a single agent ($N = 1$), `avgOccupationMeasure` reduces to `occupationMeasure`. -/
@[simp, grind =]
lemma avgOccupationMeasure_fin_one (y : Fin 1 → ℕ → Y) (T : ℕ) :
    avgOccupationMeasure y T = occupationMeasure (y 0) T := by
  simp [avgOccupationMeasure, occupationMeasure]

/-- `avgOccupationMeasure y T` is the uniform average of the individual empirical occupation
measures `occupationMeasure (y i) T` over $i \in \mathrm{Fin}\,N$. -/
lemma avgOccupationMeasure_eq_average {N : ℕ} (y : Fin N → ℕ → Y) (T : ℕ) :
    avgOccupationMeasure y T = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, occupationMeasure (y i) T := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have hmul : ((N : ℝ≥0∞) * (T : ℝ≥0∞))⁻¹ = (N : ℝ≥0∞)⁻¹ * (T : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hN)) (Or.inl (ENNReal.natCast_ne_top N))
  simp only [avgOccupationMeasure, occupationMeasure, hmul, mul_smul, Finset.smul_sum]

/-- Evaluation of `avgOccupationMeasure y T` on `Set.univ` equals $1$ when $N \neq 0$ and
$T \neq 0$. -/
lemma avgOccupationMeasure_univ {N : ℕ} (y : Fin N → ℕ → Y) {T : ℕ} (hN : N ≠ 0) (hT : T ≠ 0) :
    avgOccupationMeasure y T Set.univ = 1 := by
  rw [avgOccupationMeasure_eq_average]
  simp only [smul_apply, sum_apply, occupationMeasure_univ _ hT,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)

/-- For $N \neq 0$ and $T \neq 0$, `avgOccupationMeasure y T` is a probability measure. -/
lemma isProbabilityMeasure_avgOccupationMeasure {N : ℕ} (y : Fin N → ℕ → Y) {T : ℕ}
    (hN : N ≠ 0) (hT : T ≠ 0) : IsProbabilityMeasure (avgOccupationMeasure y T) :=
  ⟨avgOccupationMeasure_univ y hN hT⟩

/-- Bochner integral of a strongly measurable Banach-space-valued function against
`avgOccupationMeasure y T`. -/
lemma integral_avgOccupationMeasure_of_stronglyMeasurable {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (y : Fin N → ℕ → Y) (T : ℕ)
    {f : Y → E} (hf : StronglyMeasurable f) :
    ∫ z, f z ∂(avgOccupationMeasure y T) =
      ((N : ℝ) * (T : ℝ))⁻¹ • ∑ i : Fin N, ∑ t ∈ Finset.range T, f (y i t) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rw [avgOccupationMeasure_eq_average, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, integral_finsetSum_measure]
  · simp_rw [integral_occupationMeasure_of_stronglyMeasurable _ T hf, ← Finset.smul_sum,
      smul_smul, mul_inv]
  · intro i _
    rw [occupationMeasure]
    refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hT))
    exact integrable_finsetSum_measure.mpr fun t _ ↦
      integrable_dirac' hf eNorm_lt_top

/-- Bochner integral of any Banach-space-valued function against `avgOccupationMeasure y T` on a
space with measurable singletons. -/
lemma integral_avgOccupationMeasure {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSingletonClass Y] (y : Fin N → ℕ → Y) (T : ℕ) (f : Y → E) :
    ∫ z, f z ∂(avgOccupationMeasure y T) =
      ((N : ℝ) * (T : ℝ))⁻¹ • ∑ i : Fin N, ∑ t ∈ Finset.range T, f (y i t) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rw [avgOccupationMeasure_eq_average, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, integral_finsetSum_measure]
  · simp_rw [integral_occupationMeasure _ T f, ← Finset.smul_sum, smul_smul, mul_inv]
  · intro i _
    rw [occupationMeasure]
    refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hT))
    exact integrable_finsetSum_measure.mpr fun t _ ↦ integrable_dirac (by simp)

/-- Bundled `ProbabilityMeasure Y` given by the multi-agent averaged empirical occupation measure
over horizon $T + 1$ for $N \neq 0$ agents. -/
noncomputable def avgOccupationProbMeasure {N : ℕ} (hN : N ≠ 0) (y : Fin N → ℕ → Y) (T : ℕ) :
    ProbabilityMeasure Y :=
  ⟨avgOccupationMeasure y (T + 1),
    isProbabilityMeasure_avgOccupationMeasure y hN (Nat.succ_ne_zero T)⟩

/-- Definitional equality for `MeasureTheory.avgOccupationProbMeasure`. -/
lemma avgOccupationProbMeasure_def {N : ℕ} (hN : N ≠ 0) (y : Fin N → ℕ → Y) (T : ℕ) :
    avgOccupationProbMeasure hN y T =
      ⟨avgOccupationMeasure y (T + 1),
        isProbabilityMeasure_avgOccupationMeasure y hN (Nat.succ_ne_zero T)⟩ := rfl

/-- Coercion of `avgOccupationProbMeasure hN y T` to `Measure Y`. -/
@[simp, grind =]
lemma coe_avgOccupationProbMeasure {N : ℕ} (hN : N ≠ 0) (y : Fin N → ℕ → Y) (T : ℕ) :
    (avgOccupationProbMeasure hN y T : Measure Y) = avgOccupationMeasure y (T + 1) := rfl

/-- Evaluation of `avgOccupationProbMeasure hN y T` on a set $s \subseteq Y$. -/
@[simp, grind =]
lemma avgOccupationProbMeasure_apply {N : ℕ} (hN : N ≠ 0) (y : Fin N → ℕ → Y) (T : ℕ) (s : Set Y) :
    avgOccupationProbMeasure hN y T s = (avgOccupationMeasure y (T + 1) s).toNNReal := rfl

end OccupationMeasure

/-! ### Multi-agent weak convergence and Cesàro perturbation stability -/

section PerturbationStability

private lemma tendsto_cesaro_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, a t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (by positivity)
  set M : ℝ := ∑ t ∈ Finset.range N₀, |a t|
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max (max N₀ N₁) 1, fun T hT ↦ ?_⟩
  have hTN₀ : N₀ ≤ T := (le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hT)
  have hTN₁ : N₁ ≤ T := (le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hT)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right _ 1).trans hT))
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
  have hsplit : ∑ t ∈ Finset.range T, a t =
      (∑ t ∈ Finset.range N₀, a t) + ∑ t ∈ Finset.Ico N₀ T, a t :=
    (Finset.sum_range_add_sum_Ico a hTN₀).symm
  have htail : |∑ t ∈ Finset.Ico N₀ T, a t| ≤ (T : ℝ) * (ε / 2) := by
    calc |∑ t ∈ Finset.Ico N₀ T, a t|
        ≤ ∑ t ∈ Finset.Ico N₀ T, |a t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.Ico N₀ T, (ε / 2) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hlt := hN₀ t (Finset.mem_Ico.mp ht).1
          rw [Real.dist_eq, sub_zero] at hlt
          exact hlt.le
      _ = ((T - N₀ : ℕ) : ℝ) * (ε / 2) := by simp
      _ ≤ (T : ℝ) * (ε / 2) := by
          gcongr
          exact Nat.cast_le.mpr (Nat.sub_le T N₀)
  have hhead : |∑ t ∈ Finset.range N₀, a t| ≤ M := Finset.abs_sum_le_sum_abs _ _
  have hM_div : (T : ℝ)⁻¹ * M < ε / 2 := by
    have hT_gt : 2 * M / ε < (T : ℝ) := hN₁.trans_le (Nat.cast_le.mpr hTN₁)
    rw [inv_mul_eq_div, div_lt_iff₀ hT_pos]
    have hmul : 2 * M < (T : ℝ) * ε := (div_lt_iff₀ hε).mp hT_gt
    linarith
  calc (T : ℝ)⁻¹ * |∑ t ∈ Finset.range T, a t|
      ≤ (T : ℝ)⁻¹ * (|∑ t ∈ Finset.range N₀, a t| + |∑ t ∈ Finset.Ico N₀ T, a t|) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr hT_pos.le)
    _ ≤ (T : ℝ)⁻¹ * (M + (T : ℝ) * (ε / 2)) := by
        gcongr
    _ = (T : ℝ)⁻¹ * M + ε / 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- The uniform probability mixture `N⁻¹ • ∑ i : Fin N, ν i` of a nonempty finite family of
probability measures on `Y`. -/
noncomputable def avgProbMeasure {Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : N ≠ 0)
    (ν : Fin N → ProbabilityMeasure Y) : ProbabilityMeasure Y :=
  ⟨(N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, (ν i : Measure Y), by
    refine ⟨?_⟩
    simp only [smul_apply, sum_apply, measure_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)⟩

/-- Definitional unfolding of the underlying measure of `avgProbMeasure`. -/
@[simp, grind =]
theorem coe_avgProbMeasure {Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : N ≠ 0)
    (ν : Fin N → ProbabilityMeasure Y) :
    (avgProbMeasure hN ν : Measure Y) = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, (ν i : Measure Y) := rfl

/-- Constant-family specialization: averaging a constant family `fun _ ↦ ν` returns `ν`. -/
@[simp]
theorem avgProbMeasure_const {Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : N ≠ 0)
    (ν : ProbabilityMeasure Y) :
    avgProbMeasure hN (fun _ : Fin N ↦ ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s _
  simp only [coe_avgProbMeasure, smul_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N), one_mul]

/-- **Multi-agent weak convergence of averaged empirical occupation measures**: if each agent's
empirical occupation probability measure `occupationProbMeasure (y i) T` converges weakly to a
probability measure $\nu^{(i)}$, then `avgOccupationProbMeasure hN y T` converges weakly to the
probability mixture `avgProbMeasure hN ν` ($\frac{1}{N} \sum_{i=1}^N \nu^{(i)}$). -/
theorem tendsto_avgOccupationProbMeasure_mix {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {N : ℕ} (hN : N ≠ 0) {y : Fin N → ℕ → Y}
    {ν : Fin N → ProbabilityMeasure Y}
    (hy : ∀ i : Fin N, Tendsto (fun T ↦ occupationProbMeasure (y i) T) atTop (𝓝 (ν i))) :
    Tendsto (fun T ↦ avgOccupationProbMeasure hN y T) atTop (𝓝 (avgProbMeasure hN ν)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h_each : ∀ i : Fin N,
      Tendsto (fun T ↦ ∫ z, f z ∂(occupationProbMeasure (y i) T : Measure Y))
        atTop (𝓝 (∫ z, f z ∂(ν i : Measure Y))) := fun i ↦
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hy i) f
  have hsum : Tendsto (fun T ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ z, f z ∂(occupationProbMeasure (y i) T : Measure Y))
      atTop (𝓝 ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, f z ∂(ν i : Measure Y))) :=
    (tendsto_finsetSum Finset.univ fun i _ ↦ h_each i).const_mul (N : ℝ)⁻¹
  have hf_int : ∀ i : Fin N, Integrable (f : Y → ℝ) (ν i : Measure Y) := fun i ↦
    BoundedContinuousFunction.integrable (ν i : Measure Y) f
  have hrhs : ∫ z, f z ∂(avgProbMeasure hN ν : Measure Y) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ z, f z ∂(ν i : Measure Y) := by
    rw [coe_avgProbMeasure, integral_smul_measure,
      integral_finsetSum_measure (fun i _ ↦ hf_int i), ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul]
  rw [← hrhs] at hsum
  refine hsum.congr fun T ↦ ?_
  have hf_sm : StronglyMeasurable (f : Y → ℝ) := f.continuous.stronglyMeasurable
  rw [coe_avgOccupationProbMeasure,
    integral_avgOccupationMeasure_of_stronglyMeasurable y (T + 1) hf_sm]
  simp_rw [coe_occupationProbMeasure,
    integral_occupationMeasure_of_stronglyMeasurable _ (T + 1) hf_sm, smul_eq_mul,
    ← Finset.mul_sum, ← mul_assoc, mul_inv]

/-- Common-limit specialization of `tendsto_avgOccupationProbMeasure_mix`: if each agent's empirical
occupation probability measure converges weakly to a common probability measure $\nu$, then the
multi-agent average converges weakly to $\nu$. -/
theorem tendsto_avgOccupationProbMeasure {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {N : ℕ} (hN : N ≠ 0) {y : Fin N → ℕ → Y} {ν : ProbabilityMeasure Y}
    (hy : ∀ i : Fin N, Tendsto (fun T ↦ occupationProbMeasure (y i) T) atTop (𝓝 ν)) :
    Tendsto (fun T ↦ avgOccupationProbMeasure hN y T) atTop (𝓝 ν) := by
  simpa only [avgProbMeasure_const] using tendsto_avgOccupationProbMeasure_mix hN hy

/-- **Asymptotic perturbation stability of empirical occupation measures**: if two trajectories
$y_1, y_2 : \mathbb{N} \to Y$ eventually remain inside a compact set $K \subseteq Y$ of a
pseudometric space and satisfy $\mathrm{dist}(y_1(t), y_2(t)) \to 0$ as $t \to \infty$, then for
every bounded continuous observable $f : Y \to_b \mathbb{R}$, the difference of their empirical
occupation integrals converges to $0$. -/
theorem tendsto_integral_occupationMeasure_sub_of_tendsto_dist_zero {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {K : Set Y} (hK : IsCompact K) {y₁ y₂ : ℕ → Y}
    (hy₁ : ∀ᶠ t in atTop, y₁ t ∈ K) (hy₂ : ∀ᶠ t in atTop, y₂ t ∈ K)
    (hdist : Tendsto (fun t ↦ dist (y₁ t) (y₂ t)) atTop (𝓝 0))
    (f : Y →ᵇ ℝ) :
    Tendsto (fun T ↦ (∫ z, f z ∂(occupationMeasure y₁ T)) -
        (∫ z, f z ∂(occupationMeasure y₂ T))) atTop (𝓝 0) := by
  have huc : UniformContinuousOn f K :=
    hK.uniformContinuousOn_of_continuous f.continuous.continuousOn
  have hdiff_zero : Tendsto (fun t ↦ f (y₁ t) - f (y₂ t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hy₁
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hy₂
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hdist δ hδ
    refine ⟨max (max N₁ N₂) N₃, fun t ht ↦ ?_⟩
    have ht1 : N₁ ≤ t := (le_max_left N₁ N₂).trans ((le_max_left _ N₃).trans ht)
    have ht2 : N₂ ≤ t := (le_max_right N₁ N₂).trans ((le_max_left _ N₃).trans ht)
    have ht3 : N₃ ≤ t := (le_max_right _ N₃).trans ht
    have hdt : dist (y₁ t) (y₂ t) < δ := by
      have := hN₃ t ht3
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
    have hft := hucδ (y₁ t) (hN₁ t ht1) (y₂ t) (hN₂ t ht2) hdt
    rwa [Real.dist_eq, sub_zero, ← Real.dist_eq]
  have hces := tendsto_cesaro_zero hdiff_zero
  refine hces.congr fun T ↦ ?_
  have hf_sm : StronglyMeasurable (f : Y → ℝ) := f.continuous.stronglyMeasurable
  rw [integral_occupationMeasure_real_of_stronglyMeasurable y₁ T hf_sm,
    integral_occupationMeasure_real_of_stronglyMeasurable y₂ T hf_sm,
    Finset.sum_sub_distrib, mul_sub]

/-- **Weak-convergence transfer under compact asymptotic shadowing**: if two trajectories
$y_1, y_2 : \mathbb{N} \to Y$ eventually lie in a compact set $K \subseteq Y$ with
$\mathrm{dist}(y_1(t), y_2(t)) \to 0$ and the empirical occupation probability measures of $y_1$
converge weakly to $\nu$, then those of $y_2$ also converge weakly to $\nu$. -/
theorem tendsto_occupationProbMeasure_of_tendsto_dist_zero {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {K : Set Y} (hK : IsCompact K) {y₁ y₂ : ℕ → Y}
    (hy₁ : ∀ᶠ t in atTop, y₁ t ∈ K) (hy₂ : ∀ᶠ t in atTop, y₂ t ∈ K)
    (hdist : Tendsto (fun t ↦ dist (y₁ t) (y₂ t)) atTop (𝓝 0))
    {ν : ProbabilityMeasure Y}
    (hlim : Tendsto (fun T ↦ occupationProbMeasure y₁ T) atTop (𝓝 ν)) :
    Tendsto (fun T ↦ occupationProbMeasure y₂ T) atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim ⊢
  intro f
  have hsub := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_integral_occupationMeasure_sub_of_tendsto_dist_zero hK hy₁ hy₂ hdist f)
  have hcomb := (hlim f).sub hsub
  simpa only [sub_zero, coe_occupationProbMeasure, sub_sub_cancel] using hcomb

end PerturbationStability

/-! ### Almost-sure weak convergence of occupation measures -/

section WeakConvergence

/-- On a metric space with the Borel $\sigma$-algebra, two Borel probability measures that
integrate every bounded continuous real function identically are equal. -/
theorem ProbabilityMeasure.eq_of_forall_integral_eq {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν₁ ν₂ : ProbabilityMeasure Y}
    (h : ∀ f : Y →ᵇ ℝ, ∫ z, f z ∂(ν₁ : Measure Y) = ∫ z, f z ∂(ν₂ : Measure Y)) :
    ν₁ = ν₂ := by
  have h1 : Tendsto (fun _ : ℕ ↦ ν₁) atTop (𝓝 ν₁) := tendsto_const_nhds
  have h2 : Tendsto (fun _ : ℕ ↦ ν₁) atTop (𝓝 ν₂) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simpa only [h f] using tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

private lemma dist_birkhoffAverage_le_dist {X K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : X → X) (ψ : X → K) (x : X) (g d : C(K, ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    dist (birkhoffAverage ℝ F (g ∘ ψ) k x) (birkhoffAverage ℝ F (d ∘ ψ) k x) ≤ dist g d := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Real.dist_eq, birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le), birkhoffSum, birkhoffSum,
    ← Finset.sum_sub_distrib]
  calc (k : ℝ)⁻¹ * |∑ t ∈ Finset.range k, (g (ψ (F^[t] x)) - d (ψ (F^[t] x)))|
      ≤ (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, |g (ψ (F^[t] x)) - d (ψ (F^[t] x))| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (k : ℝ)⁻¹ * ∑ _t ∈ Finset.range k, dist g d := by
        gcongr with t _
        simpa only [Real.dist_eq] using
          ContinuousMap.dist_apply_le_dist (f := g) (g := d) (ψ (F^[t] x))
    _ = dist g d := by
        simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hk_pos.ne']

private lemma exists_measurable_into_compact {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Set Y} (hK : IsCompact K) {φ : X → Y} (hφ : Measurable φ) (hφK : ∀ᵐ x ∂μ, φ x ∈ K) :
    ∃ φK : X → K, Measurable φK ∧ (∀ x, φ x ∈ K → (φK x : Y) = φ x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hφK.exists
  let y₀ : K := ⟨φ x₀, hx₀⟩
  let φK : X → K := fun x ↦ if hx : φ x ∈ K then ⟨φ x, hx⟩ else y₀
  have hmem : MeasurableSet {x : X | φ x ∈ K} := hφ hK.measurableSet
  have hval : (fun x ↦ (φK x : Y)) = Set.piecewise {x : X | φ x ∈ K} φ (fun _ ↦ y₀.val) := by
    ext x
    simp only [φK, Set.piecewise, Set.mem_ofPred_eq]
    split_ifs <;> rfl
  have hmeas : Measurable φK := by
    refine Measurable.subtype_mk ?_
    change Measurable (fun x ↦ (φK x : Y))
    rw [hval]
    exact hφ.piecewise hmem measurable_const
  exact ⟨φK, hmeas, fun x hx ↦ by simp [φK, hx]⟩

private lemma integrable_comp_of_compact {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] {φK : X → K} (hφK : Measurable φK) (g : C(K, ℝ)) :
    Integrable (g ∘ φK) μ := by
  have hg_meas : Measurable (g ∘ φK) := g.continuous.measurable.comp hφK
  obtain ⟨C, hC⟩ :=
    (BoundedContinuousFunction.mkOfCompact g).isBounded_range.subset_closedBall 0
  refine Integrable.of_bound hg_meas.aestronglyMeasurable C (Eventually.of_forall fun x ↦ ?_)
  have hx := hC (Set.mem_range_self (φK x))
  simpa only [Metric.mem_closedBall, dist_zero_right,
    BoundedContinuousFunction.mkOfCompact_apply, Function.comp_apply] using hx

/-- Helper: uniform approximation of Birkhoff averages on a compact space from a dense subset of
$C(K, \mathbb{R})$ yields convergence for every continuous function on $K$. -/
private lemma exists_tendsto_birkhoffAverage_of_dense {X K : Type*} [TopologicalSpace K]
    [CompactSpace K] (F : X → X) (ψ : X → K) (x : X)
    {D : Set C(K, ℝ)} (hD : Dense D)
    (hconv : ∀ g ∈ D, ∃ l : ℝ, Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ ψ) T x) atTop (𝓝 l))
    (g : C(K, ℝ)) :
    ∃ l : ℝ, Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ ψ) T x) atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨d, hgd, hdD⟩ := Metric.dense_iff.mp hD g (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hgd
  obtain ⟨l, hl⟩ := hconv d hdD
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by positivity)
  refine ⟨max N 1, fun m hm n hn ↦ ?_⟩
  have h1 := dist_birkhoffAverage_le_dist F ψ x g d ((le_max_right N 1).trans hm)
  have h2 := hN m ((le_max_left N 1).trans hm) n ((le_max_left N 1).trans hn)
  have h3 := dist_birkhoffAverage_le_dist F ψ x g d ((le_max_right N 1).trans hn)
  calc dist (birkhoffAverage ℝ F (g ∘ ψ) m x) (birkhoffAverage ℝ F (g ∘ ψ) n x)
      ≤ dist (birkhoffAverage ℝ F (g ∘ ψ) m x) (birkhoffAverage ℝ F (d ∘ ψ) m x) +
        dist (birkhoffAverage ℝ F (d ∘ ψ) m x) (birkhoffAverage ℝ F (d ∘ ψ) n x) +
        dist (birkhoffAverage ℝ F (d ∘ ψ) n x) (birkhoffAverage ℝ F (g ∘ ψ) n x) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (birkhoffAverage ℝ F (d ∘ ψ) n x)]
        linarith
    _ = ε := by ring

/-- Helper: given a point $x \in X$ where Birkhoff averages of $g \circ \psi$ converge for every
$g \in C(K, \mathbb{R})$ on a compact metric space $K$, Riesz–Markov–Kakutani yields a Borel
probability measure $\nu_K$ on $K$ representing the limiting functional. -/
private lemma exists_probMeasure_representing_birkhoffAverage {X K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (F : X → X) (ψ : X → K) (x : X)
    (hconv : ∀ g : C(K, ℝ),
      ∃ l : ℝ, Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ ψ) T x) atTop (𝓝 l)) :
    ∃ νK : ProbabilityMeasure K, ∀ g : C(K, ℝ),
      Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ ψ) T x) atTop
        (𝓝 (∫ y, g y ∂(νK : Measure K))) := by
  let L : C(K, ℝ) → ℝ := fun g ↦ limUnder atTop (fun T ↦ birkhoffAverage ℝ F (g ∘ ψ) T x)
  have hL : ∀ g : C(K, ℝ), Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ ψ) T x) atTop (𝓝 (L g)) :=
    fun g ↦ tendsto_nhds_limUnder (hconv g)
  have hL_add : ∀ g₁ g₂ : C(K, ℝ), L (g₁ + g₂) = L g₁ + L g₂ := fun g₁ g₂ ↦ by
    have hsum : Tendsto (fun T ↦ birkhoffAverage ℝ F ((g₁ + g₂) ∘ ψ) T x) atTop
        (𝓝 (L g₁ + L g₂)) := by
      refine ((hL g₁).add (hL g₂)).congr fun T ↦ ?_
      simp [birkhoffAverage, birkhoffSum, Finset.sum_add_distrib, mul_add]
    exact tendsto_nhds_unique (hL (g₁ + g₂)) hsum
  have hL_smul : ∀ (c : ℝ) (g : C(K, ℝ)), L (c • g) = c * L g := fun c g ↦ by
    have hsm : Tendsto (fun T ↦ birkhoffAverage ℝ F ((c • g) ∘ ψ) T x) atTop
        (𝓝 (c * L g)) := by
      refine ((hL g).const_mul c).congr fun T ↦ ?_
      simp only [birkhoffAverage, birkhoffSum, Function.comp_apply, smul_apply,
        smul_eq_mul, ← Finset.mul_sum]
      ring
    exact tendsto_nhds_unique (hL (c • g)) hsm
  have hL_mono : ∀ ⦃g₁ g₂ : C(K, ℝ)⦄, g₁ ≤ g₂ → L g₁ ≤ L g₂ := fun g₁ g₂ hle ↦ by
    refine le_of_tendsto_of_tendsto' (hL g₁) (hL g₂) fun T ↦ ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ ↦ hle (ψ (F^[t] x)))
      (inv_nonneg.mpr (Nat.cast_nonneg T))
  have hL_one : L 1 = 1 := by
    have h1 : Tendsto (fun T ↦ birkhoffAverage ℝ F ((1 : C(K, ℝ)) ∘ ψ) T x) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [birkhoffAverage, birkhoffSum, Function.comp_apply, one_apply,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul,
        inv_mul_cancel₀ hT_ne]
    exact tendsto_nhds_unique (hL 1) h1
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g ↦ L g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ hL_add g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun c g ↦ hL_smul c g.toContinuousMap
      monotone' := fun _ _ hle ↦ hL_mono hle }
  let νK_meas : Measure K := RealRMK.rieszMeasure Λ
  have hνK_prob : IsProbabilityMeasure νK_meas := by
    refine ⟨?_⟩
    have hreal : νK_meas.real Set.univ = 1 := by
      let oneCc : C_c(K, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
      have h1 : ∫ y, oneCc y ∂νK_meas = Λ oneCc := RealRMK.integral_rieszMeasure Λ oneCc
      have h2 : ∫ y, oneCc y ∂νK_meas = νK_meas.real Set.univ := by
        change ∫ _y : K, (1 : ℝ) ∂νK_meas = νK_meas.real Set.univ
        simp
      rw [← h2, h1]
      exact hL_one
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal
  refine ⟨⟨νK_meas, hνK_prob⟩, fun g ↦ ?_⟩
  let gCc : C_c(K, ℝ) := ⟨g, HasCompactSupport.of_compactSpace g⟩
  have hint : ∫ y, g y ∂νK_meas = L g := RealRMK.integral_rieszMeasure Λ gCc
  simpa only [ProbabilityMeasure.coe_mk, hint] using hL g

/-- **Almost-sure weak convergence of perturbed empirical occupation measures**: let $(X, \mu, F)$
be a measure-preserving probability dynamical system, $Y$ a metric space with the Borel
$\sigma$-algebra, $K \subseteq Y$ a compact subset, and $\varphi : X \to Y$ a measurable map
satisfying $\varphi(x) \in K$ for $\mu$-almost every $x \in X$. Then for $\mu$-almost every
$x \in X$, there exists a Borel probability measure $\nu$ on $Y$ with $\nu(K^c) = 0$ such that
for every compact set $K' \subseteq Y$ and every trajectory $y : \mathbb{N} \to Y$ eventually
remaining in $K'$ with $\mathrm{dist}(y(t), \varphi(F^t x)) \to 0$, the empirical occupation
measures of $y$ converge weakly to $\nu$. -/
theorem ae_exists_weakLimit_perturbed_occupationMeasure
    {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} (hF : MeasurePreserving F μ μ)
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Set Y} (hK : IsCompact K) {φ : X → Y} (hφ : Measurable φ)
    (hφK : ∀ᵐ x ∂μ, φ x ∈ K) :
    ∀ᵐ x ∂μ, ∃ ν : ProbabilityMeasure Y, (ν : Measure Y) Kᶜ = 0 ∧
      ∀ ⦃K' : Set Y⦄, IsCompact K' → ∀ ⦃y : ℕ → Y⦄, (∀ᶠ t in atTop, y t ∈ K') →
        Tendsto (fun t ↦ dist (y t) (φ (F^[t] x))) atTop (𝓝 0) →
        Tendsto (fun T ↦ occupationProbMeasure y T) atTop (𝓝 ν) ∧
          ∀ f : Y →ᵇ ℝ, Tendsto (fun T ↦ ∫ z, f z ∂(occupationMeasure y T)) atTop
            (𝓝 (∫ z, f z ∂(ν : Measure Y))) := by
  obtain ⟨φK, hφK_meas, hφK_eq⟩ := exists_measurable_into_compact hK hφ hφK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(K, ℝ)
  have hD_ae : ∀ g ∈ D, ∀ᵐ x ∂μ,
      ∃ l : ℝ, Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ φK) T x) atTop (𝓝 l) := fun g _ ↦ by
    filter_upwards [hF.ae_tendsto_birkhoffAverage_condExp (integrable_comp_of_compact hφK_meas g)]
      with x hx
    exact ⟨_, hx⟩
  have hD_all : ∀ᵐ x ∂μ, ∀ g ∈ D,
      ∃ l : ℝ, Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ φK) T x) atTop (𝓝 l) :=
    (ae_ball_iff hD_count).mpr hD_ae
  have horbit_K : ∀ᵐ x ∂μ, ∀ t : ℕ, φ (F^[t] x) ∈ K :=
    ae_all_iff.mpr fun t ↦ (hF.iterate t).quasiMeasurePreserving.ae hφK
  filter_upwards [hD_all, horbit_K] with x hxD hxK
  have hx_all : ∀ g : C(K, ℝ),
      ∃ l : ℝ, Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ φK) T x) atTop (𝓝 l) :=
    exists_tendsto_birkhoffAverage_of_dense F φK x hD_dense hxD
  obtain ⟨νK, hνK⟩ := exists_probMeasure_representing_birkhoffAverage F φK x hx_all
  let ν : ProbabilityMeasure Y := νK.map Subtype.val
  refine ⟨ν, ?_, ?_⟩
  · change (νK : Measure K).map Subtype.val Kᶜ = 0
    rw [Measure.map_apply measurable_subtypeVal hK.measurableSet.compl]
    simp
  · intro K' hK' y hyK' hdist
    have hexact_int : ∀ f : Y →ᵇ ℝ,
        Tendsto (fun T ↦ ∫ z, f z ∂(occupationMeasure (fun t ↦ φ (F^[t] x)) T)) atTop
          (𝓝 (∫ z, f z ∂(ν : Measure Y))) := by
      intro f
      let g : C(K, ℝ) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩
      have hint_eq : ∫ z, f z ∂(ν : Measure Y) = ∫ z, g z ∂(νK : Measure K) := by
        change ∫ z, f z ∂((νK : Measure K).map Subtype.val) = _
        rw [integral_map measurable_subtypeVal.aemeasurable f.continuous.aestronglyMeasurable]
        rfl
      rw [hint_eq]
      refine (hνK g).congr fun T ↦ ?_
      rw [integral_occupationMeasure_orbit_eq_birkhoffAverage F φ x T
        f.continuous.stronglyMeasurable]
      simp only [birkhoffAverage, birkhoffSum, g]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        BoundedContinuousFunction.coe_toContinuousMap, hφK_eq _ (hxK t)]
    have hy_int : ∀ f : Y →ᵇ ℝ,
        Tendsto (fun T ↦ ∫ z, f z ∂(occupationMeasure y T)) atTop
          (𝓝 (∫ z, f z ∂(ν : Measure Y))) := by
      intro f
      have hsub := tendsto_integral_occupationMeasure_sub_of_tendsto_dist_zero (hK'.union hK)
        (hyK'.mono fun _ ht ↦ Or.inl ht) (Eventually.of_forall fun t ↦ Or.inr (hxK t)) hdist f
      have hadd := hsub.add (hexact_int f)
      simpa only [zero_add, sub_add_cancel] using hadd
    refine ⟨?_, hy_int⟩
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    exact (tendsto_add_atTop_iff_nat 1).mpr (hy_int f)

/-- **Almost-sure weak convergence of empirical occupation measures (exact orbit)**: under the
hypotheses of `ae_exists_weakLimit_perturbed_occupationMeasure`, for $\mu$-almost every $x \in X$
there exists a Borel probability measure $\nu$ on $Y$ with $\nu(K^c) = 0$ such that the empirical
occupation measures along $t \mapsto \varphi(F^t x)$ converge weakly to $\nu$. -/
theorem ae_exists_weakLimit_occupationMeasure
    {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} (hF : MeasurePreserving F μ μ)
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Set Y} (hK : IsCompact K) {φ : X → Y} (hφ : Measurable φ)
    (hφK : ∀ᵐ x ∂μ, φ x ∈ K) :
    ∀ᵐ x ∂μ, ∃ ν : ProbabilityMeasure Y, (ν : Measure Y) Kᶜ = 0 ∧
      Tendsto (fun T ↦ occupationProbMeasure (fun t ↦ φ (F^[t] x)) T) atTop (𝓝 ν) ∧
        ∀ f : Y →ᵇ ℝ, Tendsto (fun T ↦ ∫ z, f z ∂(occupationMeasure (fun t ↦ φ (F^[t] x)) T))
          atTop (𝓝 (∫ z, f z ∂(ν : Measure Y))) := by
  have horbit_K : ∀ᵐ x ∂μ, ∀ t : ℕ, φ (F^[t] x) ∈ K :=
    ae_all_iff.mpr fun t ↦ (hF.iterate t).quasiMeasurePreserving.ae hφK
  filter_upwards [ae_exists_weakLimit_perturbed_occupationMeasure hF hK hφ hφK, horbit_K]
    with x ⟨ν, hνK, hν⟩ hxK
  obtain ⟨hprob, hint⟩ :=
    hν hK (Eventually.of_forall hxK) (by simp only [dist_self]; exact tendsto_const_nhds)
  exact ⟨ν, hνK, hprob, hint⟩

/-- **Ergodic weak convergence of perturbed empirical occupation measures**: if $(X, \mu, F)$ is
ergodic on a probability space and $\varphi : X \to Y$ is a measurable map into a metric space
with $\varphi(x) \in K$ $\mu$-a.e. for a compact set $K \subseteq Y$, then for $\mu$-almost every
$x \in X$, every trajectory $y : \mathbb{N} \to Y$ eventually contained in a compact set $K'$ with
$\mathrm{dist}(y(t), \varphi(F^t x)) \to 0$ has empirical occupation measures converging weakly
to the unique deterministic pushforward probability measure $\varphi_*\mu$. -/
theorem ae_tendsto_perturbed_occupationMeasure_map_of_ergodic
    {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} (hErg : Ergodic F μ)
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Set Y} (hK : IsCompact K) {φ : X → Y} (hφ : Measurable φ)
    (hφK : ∀ᵐ x ∂μ, φ x ∈ K) :
    ∀ᵐ x ∂μ, ∀ ⦃K' : Set Y⦄, IsCompact K' → ∀ ⦃y : ℕ → Y⦄, (∀ᶠ t in atTop, y t ∈ K') →
      Tendsto (fun t ↦ dist (y t) (φ (F^[t] x))) atTop (𝓝 0) →
      Tendsto (fun T ↦ occupationProbMeasure y T) atTop
        (𝓝 (μ.map φ).toProbabilityMeasure) ∧
        ∀ f : Y →ᵇ ℝ, Tendsto (fun T ↦ ∫ z, f z ∂(occupationMeasure y T)) atTop
          (𝓝 (∫ z, f z ∂(μ.map φ))) := by
  obtain ⟨φK, hφK_meas, hφK_eq⟩ := exists_measurable_into_compact hK hφ hφK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(K, ℝ)
  have hg_int : ∀ g : C(K, ℝ), Integrable (g ∘ φK) μ := integrable_comp_of_compact hφK_meas
  have hD_all : ∀ᵐ x ∂μ, ∀ g ∈ D,
      Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ φK) T x) atTop (𝓝 (∫ z, g (φK z) ∂μ)) :=
    (ae_ball_iff hD_count).mpr fun g _ ↦ hErg.ae_tendsto_birkhoffAverage_integral (hg_int g)
  have horbit_K : ∀ᵐ x ∂μ, ∀ t : ℕ, φ (F^[t] x) ∈ K :=
    ae_all_iff.mpr fun t ↦ (hErg.toMeasurePreserving.iterate t).quasiMeasurePreserving.ae hφK
  filter_upwards [hD_all, horbit_K] with x hxD hxK
  have hx_all : ∀ g : C(K, ℝ),
      Tendsto (fun T ↦ birkhoffAverage ℝ F (g ∘ φK) T x) atTop (𝓝 (∫ z, g (φK z) ∂μ)) := by
    intro g
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨d, hgd, hdD⟩ := Metric.dense_iff.mp hD_dense g (ε / 3) (by positivity)
    rw [Metric.mem_ball, dist_comm] at hgd
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hxD d hdD) (ε / 3) (by positivity)
    refine ⟨max N 1, fun T hT ↦ ?_⟩
    have havg := dist_birkhoffAverage_le_dist F φK x g d ((le_max_right N 1).trans hT)
    have hint_diff : dist (∫ z, d (φK z) ∂μ) (∫ z, g (φK z) ∂μ) ≤ dist g d := by
      rw [Real.dist_eq]
      have hsub : ∫ z, d (φK z) ∂μ - ∫ z, g (φK z) ∂μ = ∫ z, (d (φK z) - g (φK z)) ∂μ :=
        (integral_sub (hg_int d) (hg_int g)).symm
      rw [hsub]
      calc |∫ z, (d (φK z) - g (φK z)) ∂μ|
          ≤ ∫ z, |d (φK z) - g (φK z)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _z, dist g d ∂μ := by
            refine integral_mono ((hg_int d).sub (hg_int g)).abs (integrable_const _) fun z ↦ ?_
            rw [abs_sub_comm]
            simpa only [Real.dist_eq] using
              ContinuousMap.dist_apply_le_dist (f := g) (g := d) (φK z)
        _ = dist g d := by simp [integral_const]
    have hmid := hN T ((le_max_left N 1).trans hT)
    calc dist (birkhoffAverage ℝ F (g ∘ φK) T x) (∫ z, g (φK z) ∂μ)
        ≤ dist (birkhoffAverage ℝ F (g ∘ φK) T x) (birkhoffAverage ℝ F (d ∘ φK) T x) +
          dist (birkhoffAverage ℝ F (d ∘ φK) T x) (∫ z, d (φK z) ∂μ) +
          dist (∫ z, d (φK z) ∂μ) (∫ z, g (φK z) ∂μ) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  intro K' hK' y hyK' hdist
  have hexact_int : ∀ f : Y →ᵇ ℝ,
      Tendsto (fun T ↦ ∫ z, f z ∂(occupationMeasure (fun t ↦ φ (F^[t] x)) T)) atTop
        (𝓝 (∫ z, f z ∂(μ.map φ))) := by
    intro f
    let g : C(K, ℝ) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩
    have hint_eq : ∫ z, f z ∂(μ.map φ) = ∫ z, g (φK z) ∂μ := by
      rw [integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hφK] with z hz
      simp only [g, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        BoundedContinuousFunction.coe_toContinuousMap, hφK_eq z hz]
    rw [hint_eq]
    refine (hx_all g).congr fun T ↦ ?_
    rw [integral_occupationMeasure_orbit_eq_birkhoffAverage F φ x T
      f.continuous.stronglyMeasurable]
    simp only [birkhoffAverage, birkhoffSum, g]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      BoundedContinuousFunction.coe_toContinuousMap, hφK_eq _ (hxK t)]
  have hy_int : ∀ f : Y →ᵇ ℝ,
      Tendsto (fun T ↦ ∫ z, f z ∂(occupationMeasure y T)) atTop
        (𝓝 (∫ z, f z ∂(μ.map φ))) := by
    intro f
    have hsub := tendsto_integral_occupationMeasure_sub_of_tendsto_dist_zero (hK'.union hK)
      (hyK'.mono fun _ ht ↦ Or.inl ht) (Eventually.of_forall fun t ↦ Or.inr (hxK t)) hdist f
    have hadd := hsub.add (hexact_int f)
    simpa only [zero_add, sub_add_cancel] using hadd
  refine ⟨?_, hy_int⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  exact (tendsto_add_atTop_iff_nat 1).mpr (hy_int f)

/-- **Ergodic weak convergence of empirical occupation measures (exact orbit)**: for an ergodic
probability dynamical system $(X, \mu, F)$ and a measurable map $\varphi : X \to Y$ into a metric
space with $\varphi(x) \in K$ $\mu$-a.e. for a compact set $K \subseteq Y$, the empirical
occupation measures along $t \mapsto \varphi(F^t x)$ converge weakly to $\varphi_*\mu$ for
$\mu$-almost every $x \in X$. -/
theorem ae_tendsto_occupationMeasure_map_of_ergodic
    {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : X → X} (hErg : Ergodic F μ)
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Set Y} (hK : IsCompact K) {φ : X → Y} (hφ : Measurable φ)
    (hφK : ∀ᵐ x ∂μ, φ x ∈ K) :
    ∀ᵐ x ∂μ, Tendsto (fun T ↦ occupationProbMeasure (fun t ↦ φ (F^[t] x)) T) atTop
        (𝓝 (μ.map φ).toProbabilityMeasure) ∧
      ∀ f : Y →ᵇ ℝ, Tendsto (fun T ↦ ∫ z, f z ∂(occupationMeasure (fun t ↦ φ (F^[t] x)) T))
        atTop (𝓝 (∫ z, f z ∂(μ.map φ))) := by
  have horbit_K : ∀ᵐ x ∂μ, ∀ t : ℕ, φ (F^[t] x) ∈ K :=
    ae_all_iff.mpr fun t ↦ (hErg.toMeasurePreserving.iterate t).quasiMeasurePreserving.ae hφK
  filter_upwards [ae_tendsto_perturbed_occupationMeasure_map_of_ergodic hErg hK hφ hφK, horbit_K]
    with x hx hxK
  exact hx hK (Eventually.of_forall hxK) (by simp only [dist_self]; exact tendsto_const_nhds)

end WeakConvergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  simp only [boolUniformMeasure, smul_apply, add_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul]
  rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma measurePreserving_not_boolUniformMeasure :
    MeasurePreserving Bool.not boolUniformMeasure boolUniformMeasure := by
  refine ⟨measurable_of_countable _, ?_⟩
  rw [boolUniformMeasure, Measure.map_smul, Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' (measurable_of_countable _),
    Bool.not_false, Bool.not_true, add_comm]
  exact (measurable_of_countable _).aemeasurable

private lemma ergodic_not_boolUniformMeasure :
    Ergodic Bool.not boolUniformMeasure := by
  refine Ergodic.of_preimage_eq measurePreserving_not_boolUniformMeasure fun s _ hs_pre ↦ ?_
  have hmem : ∀ b : Bool, b ∈ s ↔ (!b) ∈ s := fun b ↦ by
    change b ∈ s ↔ b ∈ Bool.not ⁻¹' s
    rw [hs_pre]
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hf : false ∈ s
  · right
    have ht : true ∈ s := (hmem false).mp hf
    have huniv : s = Set.univ := by
      ext b; cases b <;> simp [hf, ht]
    simp [huniv]
  · left
    have ht : true ∉ s := fun h ↦ hf ((hmem true).mp h)
    have hempty : s = ∅ := by
      ext b; cases b <;> simp [hf, ht]
    simp [hempty]

/-- Positive `[Nontrivial]` witness: boolean negation on `Bool` with the uniform probability
measure is ergodic, and its empirical occupation measures along the real embedding
`b ↦ if b then 1 else 0` converge weakly almost everywhere to the pushforward measure. -/
theorem exists_nontrivial_ergodic_occupation_limit :
    ∃ (μ : Measure Bool) (F : Bool → Bool) (φ : Bool → ℝ) (ν : ProbabilityMeasure ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ Ergodic F μ ∧ Measurable φ ∧
      (ν : Measure ℝ) = μ.map φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun T ↦ occupationProbMeasure (fun t ↦ φ (F^[t] x)) T) atTop (𝓝 ν) := by
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniformMeasure
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hφ : Measurable φ := measurable_of_countable φ
  have hK : IsCompact ({(0 : ℝ), 1} : Set ℝ) := isCompact_singleton.union isCompact_singleton
  have hφK : ∀ᵐ x ∂boolUniformMeasure, φ x ∈ ({(0 : ℝ), 1} : Set ℝ) :=
    Eventually.of_forall fun b ↦ by cases b <;> simp [φ]
  refine ⟨boolUniformMeasure, Bool.not, φ, (boolUniformMeasure.map φ).toProbabilityMeasure,
    inferInstance, isProbabilityMeasure_boolUniformMeasure, ergodic_not_boolUniformMeasure, hφ,
    rfl, ?_⟩
  filter_upwards [ae_tendsto_occupationMeasure_map_of_ergodic ergodic_not_boolUniformMeasure
    hK hφ hφK] with x hx
  exact hx.1

/-- Sharpness witness showing ergodicity cannot be dropped for uniqueness or identification with
$\varphi_*\mu$: for the identity map on `Bool` with the uniform probability measure $\mu$ and
$\varphi(b) = \mathbf{1}_{b = \mathrm{true}} \in \mathbb{R}$, both `false` and `true` have
positive measure, their occupation probability measures converge weakly to distinct Dirac
measures $\delta_0 \neq \delta_1$, and neither equals $\varphi_*\mu$. -/
theorem exists_nontrivial_nonergodic_distinct_occupation_limits :
    ∃ (μ : Measure Bool) (F : Bool → Bool) (φ : Bool → ℝ) (ν₀ ν₁ : ProbabilityMeasure ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ MeasurePreserving F μ μ ∧ ¬ Ergodic F μ ∧
      Measurable φ ∧ ν₀ ≠ ν₁ ∧ (ν₀ : Measure ℝ) ≠ μ.map φ ∧ (ν₁ : Measure ℝ) ≠ μ.map φ ∧
      Tendsto (fun T ↦ occupationProbMeasure (fun t ↦ φ (F^[t] false)) T) atTop (𝓝 ν₀) ∧
      Tendsto (fun T ↦ occupationProbMeasure (fun t ↦ φ (F^[t] true)) T) atTop (𝓝 ν₁) := by
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniformMeasure
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hφ : Measurable φ := measurable_of_countable φ
  let ν₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  let ν₁ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
  have hnot_erg : ¬ Ergodic (id : Bool → Bool) boolUniformMeasure := by
    intro hE
    have hval : boolUniformMeasure {false} = (2 : ℝ≥0∞)⁻¹ := by
      simp [boolUniformMeasure, Measure.dirac_apply']
    rcases hE.prob_eq_zero_or_one (s := {false}) (measurableSet_singleton false).nullMeasurableSet
        Filter.EventuallyEqSet.rfl with h0 | h1
    · rw [hval] at h0
      exact ENNReal.inv_ne_zero.mpr (by norm_num) h0
    · rw [hval] at h1
      have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 * 2 := congrArg (· * 2) h1
      rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at h2
      norm_num at h2
  have hmap_zero : boolUniformMeasure.map φ {0} = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply hφ (measurableSet_singleton 0)]
    have hpre : φ ⁻¹' {0} = {false} := by
      ext b; cases b <;> simp [φ]
    rw [hpre]
    simp [boolUniformMeasure, Measure.dirac_apply']
  have hmap_one : boolUniformMeasure.map φ {1} = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply hφ (measurableSet_singleton 1)]
    have hpre : φ ⁻¹' {1} = {true} := by
      ext b; cases b <;> simp [φ]
    rw [hpre]
    simp [boolUniformMeasure, Measure.dirac_apply']
  have hν₀_ne_ν₁ : ν₀ ≠ ν₁ := by
    intro h
    have hval := congrArg (fun m : ProbabilityMeasure ℝ ↦ (m : Measure ℝ) {0}) h
    simp [ν₀, ν₁, Measure.dirac_apply'] at hval
  have hν₀_ne_map : (ν₀ : Measure ℝ) ≠ boolUniformMeasure.map φ := by
    intro h
    have hval := congrArg (fun m : Measure ℝ ↦ m {0}) h
    simp only [ν₀, ProbabilityMeasure.coe_mk, hmap_zero] at hval
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply] at hval
    have h2 : (1 : ℝ≥0∞) * 2 = (2 : ℝ≥0∞)⁻¹ * 2 := congrArg (· * 2) hval
    rw [one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at h2
    norm_num at h2
  have hν₁_ne_map : (ν₁ : Measure ℝ) ≠ boolUniformMeasure.map φ := by
    intro h
    have hval := congrArg (fun m : Measure ℝ ↦ m {1}) h
    simp only [ν₁, ProbabilityMeasure.coe_mk, hmap_one] at hval
    rw [Measure.dirac_apply' _ (measurableSet_singleton 1),
      Set.indicator_of_mem (Set.mem_singleton 1), Pi.one_apply] at hval
    have h2 : (1 : ℝ≥0∞) * 2 = (2 : ℝ≥0∞)⁻¹ * 2 := congrArg (· * 2) hval
    rw [one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at h2
    norm_num at h2
  have hconst_occ : ∀ b : Bool, ∀ T : ℕ,
      occupationProbMeasure (fun t ↦ φ ((id : Bool → Bool)^[t] b)) T =
        ⟨Measure.dirac (φ b), Measure.dirac.isProbabilityMeasure⟩ := by
    intro b T
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    simp only [coe_occupationProbMeasure, occupationMeasure_apply _ _ hs, Function.iterate_id,
      id_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ProbabilityMeasure.coe_mk,
      Measure.dirac_apply' _ hs, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero T))
        (ENNReal.natCast_ne_top (T + 1)), one_mul]
  refine ⟨boolUniformMeasure, id, φ, ν₀, ν₁, inferInstance,
    isProbabilityMeasure_boolUniformMeasure, MeasurePreserving.id boolUniformMeasure, hnot_erg,
    hφ, hν₀_ne_ν₁, hν₀_ne_map, hν₁_ne_map, ?_, ?_⟩
  · simpa only [hconst_occ false, show φ false = 0 from rfl] using tendsto_const_nhds
  · simpa only [hconst_occ true, show φ true = 1 from rfl] using tendsto_const_nhds

end Witnesses

end MeasureTheory
