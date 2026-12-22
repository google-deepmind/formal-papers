module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Consensus-Based Optimization: Softmin Laplace Principle and Euler–Maruyama Dynamics

This module develops the standard Lean axioms analytical and probabilistic foundations of
consensus-based
optimization (CBO) on Euclidean space `EuclideanSpace ℝ (Fin d)`:

1. **Empirical Gibbs–Boltzmann softmin and zero-temperature centroid limit**: the finite-ensemble
   consensus point `ConsensusBased.softminPoint`, convex-hull containment, continuity and Borel
   measurability, the empirical minimizer index set `ConsensusBased.empiricalMinSet` and centroid
   `ConsensusBased.empiricalMinCentroid`, and convergence as `β → +∞`.
2. **Mean-field Gibbs weighted average, regularity classes, and Laplace principles**: the continuum
   Gibbs weighted average `ConsensusBased.meanFieldSoftmin`, the nonasymptotic quantitative Laplace
   principle (`ConsensusBased.norm_meanFieldSoftmin_sub_le`), Fornasier–Klock–Riedl objective
   regularity (`ConsensusBased.IsFKRRegularObjective`), well-prepared initial laws
   (`ConsensusBased.IsWellPreparedInitialLaw`), contractive isotropic parameters
   (`ConsensusBased.IsWellPreparedIsotropicParams`), and the asymptotic Laplace limit
   (`ConsensusBased.tendsto_meanFieldSoftmin_atTop`).
3. **Diffusion operators, Euler–Maruyama particle trajectories, and law invariance**: isotropic and
   anisotropic diffusion matrices, general and isotropic multi-step Euler–Maruyama trajectories and
   their finite-horizon representation `ConsensusBased.isotropicEulerMaruyamaFin`, consensus
   stationarity, constant-objective reflection symmetry, three-term Markov probability bounds
   (`ConsensusBased.fkrSuccessProbBound`), and law invariance onto the canonical product measure
   `ConsensusBased.cboCanonicalLaw`.

## Main declarations

- `ConsensusBased.softminPoint`, `ConsensusBased.softminPoint_const`,
  `ConsensusBased.softminPoint_fin_one`, `ConsensusBased.softminPoint_mem_convexHull`,
  `ConsensusBased.continuous_softminPoint`, `ConsensusBased.measurable_softminPoint`,
  `ConsensusBased.empiricalMinSet`, `ConsensusBased.empiricalMinCentroid`,
  `ConsensusBased.tendsto_softminPoint_empiricalMinCentroid`,
  `ConsensusBased.tendsto_softminPoint_of_unique_empiricalMin`: empirical softmin consensus point
  and zero-temperature ground-state centroid convergence.
- `ConsensusBased.meanFieldSoftmin`, `ConsensusBased.meanFieldSoftmin_dirac`,
  `ConsensusBased.norm_meanFieldSoftmin_sub_le`, `ConsensusBased.IsFKRRegularObjective`,
  `ConsensusBased.isFKRRegularObjective_const_mul_norm_sq`,
  `ConsensusBased.isFKRRegularObjective_norm_sq`, `ConsensusBased.IsWellPreparedInitialLaw`,
  `ConsensusBased.isWellPreparedInitialLaw_dirac`,
  `ConsensusBased.isWellPreparedInitialLaw_stdGaussian`,
  `ConsensusBased.isWellPreparedInitialLaw_map_add_stdGaussian`,
  `ConsensusBased.IsWellPreparedIsotropicParams`,
  `ConsensusBased.exists_horizon_isWellPreparedIsotropicParams`,
  `ConsensusBased.tendsto_meanFieldSoftmin_atTop`: mean-field Gibbs average, regularity and moment
  witnesses, and quantitative and asymptotic Laplace principles.
- `ConsensusBased.isotropicDiffusionMatrix`, `ConsensusBased.anisotropicDiffusionMatrix`,
  `ConsensusBased.eulerMaruyamaStep`, `ConsensusBased.eulerMaruyamaIterates`,
  `ConsensusBased.isotropicEulerMaruyamaIterates`, `ConsensusBased.isotropicEulerMaruyamaFin`,
  `ConsensusBased.isotropicEulerMaruyamaIterates_eq_fin`,
  `ConsensusBased.isotropicEulerMaruyamaFin_const`,
  `ConsensusBased.isotropicEulerMaruyamaIterates_const`,
  `ConsensusBased.isotropicEulerMaruyamaFin_fin_one`,
  `ConsensusBased.continuous_isotropicEulerMaruyamaFin`,
  `ConsensusBased.isotropicEulerMaruyamaFin_const_obj_reflect`: CBO diffusion matrices and
  Euler–Maruyama trajectories.
- `ConsensusBased.empiricalMean`, `ConsensusBased.fkrSuccessProbBound`,
  `ConsensusBased.fkrSuccessProbBound_le_one`,
  `ConsensusBased.tendsto_fkrSuccessProbBound_atBot`,
  `ConsensusBased.eventually_fkrSuccessProbBound_neg`,
  `ConsensusBased.tendsto_fkrSuccessProbBound_linear_atBot`,
  `ConsensusBased.norm_sub_sq_le_three_mul_add`,
  `ConsensusBased.fkrSuccessProbBound_le_prob_of_decomposition`,
  `ConsensusBased.fkrSuccessProbBound_le_prob_of_three_term_errors`,
  `ConsensusBased.cboCanonicalSpace`, `ConsensusBased.cboCanonicalLaw`,
  `ConsensusBased.hasLaw_cboCanonicalLaw`,
  `ConsensusBased.prob_isotropicEulerMaruyamaIterates_eq_canonical`: empirical mean, three-term
  Markov probability decomposition, canonical product law, and trajectory law invariance.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace ConsensusBased

private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {g : ι → X → E}
    (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {g : ι → α → E} {v : ι → E}
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (v i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) l (𝓝 (∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-! ### Empirical Gibbs–Boltzmann softmin and zero-temperature centroid limit -/

/-- Empirical Gibbs–Boltzmann softmin consensus point of an `N`-particle configuration
`x : Fin N → EuclideanSpace ℝ (Fin d)` at inverse temperature `β` for objective `f`. -/
noncomputable def softminPoint {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin N, Finset.univ.softmax (fun j ↦ -(β * f (x j))) k • x k

/-- Definitional expansion of `ConsensusBased.softminPoint`. -/
lemma softminPoint_def {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    softminPoint f β x = ∑ k : Fin N, Finset.univ.softmax (fun j ↦ -(β * f (x j))) k • x k :=
  rfl

/-- At a constant configuration `fun _ ↦ p` (`N ≥ 1`), `softminPoint` evaluates to `p`. -/
theorem softminPoint_const {d N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    softminPoint f β (fun _ : Fin N ↦ p) = p := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [softminPoint_def]
  have hw (k : Fin N) :
      Finset.univ.softmax (fun _ : Fin N ↦ -(β * f p)) k = (N : ℝ)⁻¹ := by
    simpa [Fintype.card_fin] using Finset.softmax_const Finset.univ_nonempty (-(β * f p)) k
  simp_rw [hw]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- For a single-particle ensemble (`N = 1`), `softminPoint` equals `x 0`. -/
@[simp]
theorem softminPoint_fin_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    softminPoint f β x = x 0 := by
  have hx : x = fun _ : Fin 1 ↦ x 0 := funext fun i ↦ congrArg x (Subsingleton.elim i 0)
  rw [hx, softminPoint_const]

/-- For `N ≥ 1`, `softminPoint f β x` lies in the convex hull of the particle positions. -/
theorem softminPoint_mem_convexHull {d N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    softminPoint f β x ∈ convexHull ℝ (Set.range x) := by
  rw [softminPoint_def]
  exact (convex_convexHull ℝ (Set.range x)).sum_mem
    (fun k _ ↦ Finset.univ.softmax_nonneg _ k)
    (Finset.sum_softmax Finset.univ_nonempty _)
    (fun k _ ↦ subset_convexHull ℝ (Set.range x) ⟨k, rfl⟩)

/-- If `f` is continuous, then `x ↦ softminPoint f β x` is continuous on particle configurations. -/
theorem continuous_softminPoint {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (β : ℝ) :
    Continuous
      (softminPoint f β : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hzero : (softminPoint f β :
        (Fin 0 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) = fun _ ↦ 0 := by
      funext x
      simp [softminPoint_def]
    rw [hzero]
    exact continuous_const
  · let _ : NeZero N := ⟨hN⟩
    have hden (x : Fin N → EuclideanSpace ℝ (Fin d)) :
        ∑ j : Fin N, Real.exp (-(β * f (x j))) ≠ 0 :=
      (Finset.univ.sum_exp_pos Finset.univ_nonempty (fun j : Fin N ↦ -(β * f (x j)))).ne'
    have hrew : (softminPoint f β :
        (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
        fun x ↦ ∑ k : Fin N,
          (Real.exp (-(β * f (x k))) / ∑ j : Fin N, Real.exp (-(β * f (x j)))) • x k := by
      funext x
      simp_rw [softminPoint_def, Finset.softmax_apply]
    rw [hrew]
    refine continuous_sum_finset Finset.univ fun k _ ↦ ?_
    have hw_cont : Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(β * f (x k))) / ∑ j : Fin N, Real.exp (-(β * f (x j)))) := by
      refine Continuous.div (by fun_prop) ?_ hden
      exact continuous_sum_finset Finset.univ fun j _ ↦ by fun_prop
    exact hw_cont.smul
      (continuous_apply k : Continuous fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x k)

/-- If `f` is Borel measurable, then `x ↦ softminPoint f β x` is Borel measurable. -/
theorem measurable_softminPoint {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (β : ℝ) :
    Measurable
      (softminPoint f β : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) := by
  have hrew : (softminPoint f β :
      (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ ∑ k : Fin N,
        (Real.exp (-(β * f (x k))) / ∑ j : Fin N, Real.exp (-(β * f (x j)))) • x k := by
    funext x
    simp_rw [softminPoint_def, Finset.softmax_apply]
  rw [hrew]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hw_meas : Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(β * f (x k))) / ∑ j : Fin N, Real.exp (-(β * f (x j)))) := by
    refine Measurable.div (by fun_prop) ?_
    exact Finset.measurable_sum Finset.univ fun j _ ↦ by fun_prop
  exact hw_meas.smul
    (measurable_pi_apply k : Measurable fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ x k)

/-- Set of particle indices attaining the minimum of `f ∘ x` across `Fin N` (`N ≥ 1`). -/
noncomputable def empiricalMinSet {d N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun k ↦ f (x k) = Finset.univ.inf' Finset.univ_nonempty (f ∘ x)

@[simp, grind =]
lemma mem_empiricalMinSet_iff {d N : ℕ} [NeZero N] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {k : Fin N} :
    k ∈ empiricalMinSet f x ↔ f (x k) = Finset.univ.inf' Finset.univ_nonempty (f ∘ x) := by
  classical
  simp [empiricalMinSet]

/-- For `N ≥ 1`, `empiricalMinSet f x` is nonempty. -/
theorem empiricalMinSet_nonempty {d N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (empiricalMinSet f x).Nonempty := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty (f ∘ x)
  exact ⟨k₀, mem_empiricalMinSet_iff.mpr hk₀.symm⟩

/-- Uniform centroid of the empirical minimizers of `f ∘ x` across `Fin N` (`N ≥ 1`). -/
noncomputable def empiricalMinCentroid {d N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((empiricalMinSet f x).card : ℝ)⁻¹ • ∑ k ∈ empiricalMinSet f x, x k

/-- Definitional expansion of `ConsensusBased.empiricalMinCentroid`. -/
lemma empiricalMinCentroid_def {d N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalMinCentroid f x =
      ((empiricalMinSet f x).card : ℝ)⁻¹ • ∑ k ∈ empiricalMinSet f x, x k :=
  rfl

/-- Zero-temperature limit of the empirical softmin: as `β → +∞`, `softminPoint f β x` converges to
the uniform centroid `empiricalMinCentroid f x` of the empirical minimizers. -/
theorem tendsto_softminPoint_empiricalMinCentroid {d N : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun β : ℝ ↦ softminPoint f β x) atTop (𝓝 (empiricalMinCentroid f x)) := by
  classical
  set S := empiricalMinSet f x
  have hncard :
      Set.ncard {j ∈ (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) |
        (f ∘ x) j = Finset.univ.inf' Finset.univ_nonempty (f ∘ x)} = S.card := by
    have hset :
        {j ∈ (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) |
          (f ∘ x) j = Finset.univ.inf' Finset.univ_nonempty (f ∘ x)} = (S : Set (Fin N)) := by
      ext j
      simp [S, Function.comp_apply]
    rw [hset, Set.ncard_coe_finset]
  have hterm (k : Fin N) :
      Tendsto (fun β : ℝ ↦ Finset.univ.softmax (fun j ↦ -(β * f (x j))) k • x k) atTop
        (𝓝 ((if k ∈ S then (S.card : ℝ)⁻¹ else 0) • x k)) := by
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte]
      have hmin : (f ∘ x) k = Finset.univ.inf' Finset.univ_nonempty (f ∘ x) :=
        mem_empiricalMinSet_iff.mp hk
      have hw := Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' Finset.univ_nonempty (f ∘ x) hmin
      rw [hncard] at hw
      exact hw.smul_const (x k)
    · simp only [hk, ↓reduceIte]
      have hne : (f ∘ x) k ≠ Finset.univ.inf' Finset.univ_nonempty (f ∘ x) := by
        simpa [S, Function.comp_apply] using hk
      have hle : Finset.univ.inf' Finset.univ_nonempty (f ∘ x) ≤ (f ∘ x) k :=
        Finset.univ.inf'_le (f ∘ x) (Finset.mem_univ k)
      have hlt : Finset.univ.inf' Finset.univ_nonempty (f ∘ x) < (f ∘ x) k :=
        lt_of_le_of_ne hle hne.symm
      exact (Finset.tendsto_softmax_neg_mul_atTop_of_gt Finset.univ_nonempty (f ∘ x) hlt).smul_const
        (x k)
  have hsum := tendsto_sum_finset (Finset.univ : Finset (Fin N)) fun k _ ↦ hterm k
  have hlim :
      (∑ k : Fin N, (if k ∈ S then (S.card : ℝ)⁻¹ else 0) • x k) = empiricalMinCentroid f x := by
    rw [empiricalMinCentroid_def, Finset.smul_sum]
    calc
      (∑ k : Fin N, (if k ∈ S then (S.card : ℝ)⁻¹ else 0) • x k)
        = ∑ k : Fin N, if k ∈ S then (S.card : ℝ)⁻¹ • x k else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      _ = ∑ k ∈ S, (S.card : ℝ)⁻¹ • x k := by
            rw [← Finset.sum_filter]
            congr 1
            ext k
            simp
  simp_rw [softminPoint_def]
  rwa [hlim] at hsum

/-- When `k₀ : Fin N` strictly minimizes `f ∘ x` among all particles, `softminPoint f β x`
converges to `x k₀` as `β → +∞`. -/
theorem tendsto_softminPoint_of_unique_empiricalMin {d N : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)} {k₀ : Fin N}
    (huniq : ∀ k : Fin N, k ≠ k₀ → f (x k₀) < f (x k)) :
    Tendsto (fun β : ℝ ↦ softminPoint f β x) atTop (𝓝 (x k₀)) := by
  have hS : empiricalMinSet f x = {k₀} := by
    ext k
    rw [mem_empiricalMinSet_iff, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hne
      have hlt := huniq k hne
      have hle : Finset.univ.inf' Finset.univ_nonempty (f ∘ x) ≤ f (x k₀) :=
        Finset.univ.inf'_le (f ∘ x) (Finset.mem_univ k₀)
      linarith
    · intro hk_eq
      rw [hk_eq]
      refine le_antisymm ?_ (Finset.univ.inf'_le (f ∘ x) (Finset.mem_univ k₀))
      refine Finset.univ.le_inf' Finset.univ_nonempty (f ∘ x) fun j _ ↦ ?_
      by_cases hne : j = k₀
      · rw [hne]
        exact le_rfl
      · exact (huniq j hne).le
  have hcent : empiricalMinCentroid f x = x k₀ := by
    simp [empiricalMinCentroid_def, hS]
  simpa only [hcent] using tendsto_softminPoint_empiricalMinCentroid f x

/-! ### Mean-field Gibbs weighted average and quantitative Laplace principle -/

/-- Continuum mean-field Gibbs–Boltzmann weighted average $\mathsf{m}_\beta[f, \rho]$ of a Borel
measure `ρ` on `EuclideanSpace ℝ (Fin d)` at inverse temperature `β`. -/
noncomputable def meanFieldSoftmin {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  (∫ x, Real.exp (-(β * f x)) ∂ρ)⁻¹ • ∫ x, Real.exp (-(β * f x)) • x ∂ρ

/-- Definitional expansion of `ConsensusBased.meanFieldSoftmin`. -/
lemma meanFieldSoftmin_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    meanFieldSoftmin f β ρ =
      (∫ x, Real.exp (-(β * f x)) ∂ρ)⁻¹ • ∫ x, Real.exp (-(β * f x)) • x ∂ρ :=
  rfl

/-- On a Dirac point mass `Measure.dirac p`, `meanFieldSoftmin` evaluates to `p`. -/
@[simp, grind =]
theorem meanFieldSoftmin_dirac {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    meanFieldSoftmin f β (Measure.dirac p) = p := by
  rw [meanFieldSoftmin_def, integral_dirac, integral_dirac, smul_smul,
    inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul]

/-- **Quantitative Laplace Principle**: for a finite measure `ρ` with finite first moment and
measurable objective `f` attaining a global minimum at `xStar`, if the sublevel set
`{x | f x - f xStar ≤ q}` has positive `ρ`-mass and `f x - f xStar` is at least `q + η` outside
the ball of radius `R` around `xStar`, then `meanFieldSoftmin f β ρ` lies within
`R + exp(-β η) / ρ.real {f - f xStar ≤ q} * ∫ ‖x - xStar‖ ∂ρ` of `xStar`. -/
theorem norm_meanFieldSoftmin_sub_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    {β R q η : ℝ} (hf : Measurable f) (hint : Integrable (fun x ↦ ‖x‖) ρ)
    (hβ : 0 < β) (hR : 0 ≤ R) (hq : 0 ≤ q) (hη : 0 < η)
    (hmin : ∀ x, f xStar ≤ f x)
    (hmass : 0 < ρ.real {x | f x - f xStar ≤ q})
    (hfar : ∀ x, R < ‖x - xStar‖ → q + η ≤ f x - f xStar) :
    ‖meanFieldSoftmin f β ρ - xStar‖ ≤
      R + Real.exp (-(β * η)) / ρ.real {x | f x - f xStar ≤ q} * ∫ x, ‖x - xStar‖ ∂ρ := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-(β * f x))
  let A_q : Set (EuclideanSpace ℝ (Fin d)) := {x | f x - f xStar ≤ q}
  let B_R : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x - xStar‖ ≤ R}
  have hAq_meas : MeasurableSet A_q :=
    measurableSet_le (hf.sub measurable_const) measurable_const
  have hBR_meas : MeasurableSet B_R :=
    measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  have hw_meas : Measurable w := by unfold w; fun_prop
  have hw_le (x : EuclideanSpace ℝ (Fin d)) : w x ≤ Real.exp (-(β * f xStar)) := by
    by_cases hx : ‖x - xStar‖ ≤ R
    · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hmin x) hβ.le))
    · have hgap : 0 < f x - f xStar :=
        (add_pos_of_nonneg_of_pos hq hη).trans_le (hfar x (lt_of_not_ge hx))
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hβ.le))
  have hw_int : Integrable w ρ := by
    refine (integrable_const (Real.exp (-(β * f xStar)))).mono' hw_meas.aestronglyMeasurable ?_
    exact ae_of_all ρ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hw_le x
  have hint_sub : Integrable (fun x ↦ ‖x - xStar‖) ρ := by
    refine (hint.add (integrable_const ‖xStar‖)).mono'
      (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable ?_
    exact ae_of_all ρ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_sub_le x xStar
  have hw_vec_int : Integrable (fun x ↦ w x • x) ρ := by
    refine (hint.const_mul (Real.exp (-(β * f xStar)))).mono'
      (hw_meas.aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
    exact ae_of_all ρ fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hw_le x) (norm_nonneg x)
  have hw_norm_int : Integrable (fun x ↦ w x * ‖x - xStar‖) ρ := by
    have hm_sub : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - xStar‖ :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
    refine (hint_sub.const_mul (Real.exp (-(β * f xStar)))).mono'
      (hw_meas.mul hm_sub).aestronglyMeasurable ?_
    exact ae_of_all ρ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hw_le x) (norm_nonneg _)
  set Z : ℝ := ∫ x, w x ∂ρ
  have hZ_lower : Real.exp (-(β * (f xStar + q))) * ρ.real A_q ≤ Z := by
    calc
      Real.exp (-(β * (f xStar + q))) * ρ.real A_q
        = ∫ _ in A_q, Real.exp (-(β * (f xStar + q))) ∂ρ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in A_q, w x ∂ρ := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top ρ A_q))
              hw_int.integrableOn hAq_meas fun x hx ↦ ?_
            have hfx : f x ≤ f xStar + q := by linarith [show f x - f xStar ≤ q from hx]
            exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hfx hβ.le))
      _ ≤ Z := setIntegral_le_integral hw_int (ae_of_all ρ fun _ ↦ Real.exp_nonneg _)
  have hZ_pos : 0 < Z := (mul_pos (Real.exp_pos _) hmass).trans_le hZ_lower
  have hdiff : meanFieldSoftmin f β ρ - xStar = Z⁻¹ • ∫ x, w x • (x - xStar) ∂ρ := by
    have hsub_eq : (fun x ↦ w x • (x - xStar)) = fun x ↦ w x • x - w x • xStar :=
      funext fun x ↦ smul_sub (w x) x xStar
    rw [meanFieldSoftmin_def, hsub_eq, integral_sub hw_vec_int (hw_int.smul_const xStar),
      integral_smul_const, smul_sub, smul_smul, inv_mul_cancel₀ hZ_pos.ne', one_smul]
  have hnorm_le : ‖meanFieldSoftmin f β ρ - xStar‖ ≤ Z⁻¹ * ∫ x, w x * ‖x - xStar‖ ∂ρ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ_pos.le)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all ρ fun x ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsplit :
      ∫ x, w x * ‖x - xStar‖ ∂ρ =
        (∫ x in B_R, w x * ‖x - xStar‖ ∂ρ) + ∫ x in B_Rᶜ, w x * ‖x - xStar‖ ∂ρ :=
    (integral_add_compl hBR_meas hw_norm_int).symm
  have hnear : ∫ x in B_R, w x * ‖x - xStar‖ ∂ρ ≤ R * Z := by
    calc
      ∫ x in B_R, w x * ‖x - xStar‖ ∂ρ
        ≤ ∫ x in B_R, R * w x ∂ρ := by
            refine setIntegral_mono_on hw_norm_int.integrableOn
              (hw_int.const_mul R).integrableOn hBR_meas fun x hx ↦ ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)
      _ = R * ∫ x in B_R, w x ∂ρ := integral_const_mul R _
      _ ≤ R * Z :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hw_int (ae_of_all ρ fun _ ↦ Real.exp_nonneg _)) hR
  have htail :
      ∫ x in B_Rᶜ, w x * ‖x - xStar‖ ∂ρ ≤
        Real.exp (-(β * (f xStar + q + η))) * ∫ x, ‖x - xStar‖ ∂ρ := by
    calc
      ∫ x in B_Rᶜ, w x * ‖x - xStar‖ ∂ρ
        ≤ ∫ x in B_Rᶜ, Real.exp (-(β * (f xStar + q + η))) * ‖x - xStar‖ ∂ρ := by
            refine setIntegral_mono_on hw_norm_int.integrableOn
              (hint_sub.const_mul _).integrableOn hBR_meas.compl fun x hx ↦ ?_
            have hfx : f xStar + q + η ≤ f x := by linarith [hfar x (lt_of_not_ge hx)]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hfx hβ.le))
      _ = Real.exp (-(β * (f xStar + q + η))) * ∫ x in B_Rᶜ, ‖x - xStar‖ ∂ρ :=
            integral_const_mul _ _
      _ ≤ Real.exp (-(β * (f xStar + q + η))) * ∫ x, ‖x - xStar‖ ∂ρ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hint_sub (ae_of_all ρ fun _ ↦ norm_nonneg _))
              (Real.exp_nonneg _)
  have htail_div :
      Z⁻¹ * (Real.exp (-(β * (f xStar + q + η))) * ∫ x, ‖x - xStar‖ ∂ρ) ≤
        Real.exp (-(β * η)) / ρ.real A_q * ∫ x, ‖x - xStar‖ ∂ρ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
    calc
      Z⁻¹ * Real.exp (-(β * (f xStar + q + η)))
        = Real.exp (-(β * (f xStar + q + η))) / Z := inv_mul_eq_div _ _
      _ ≤ Real.exp (-(β * (f xStar + q + η))) /
            (Real.exp (-(β * (f xStar + q))) * ρ.real A_q) :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) (mul_pos (Real.exp_pos _) hmass) hZ_lower
      _ = (Real.exp (-(β * (f xStar + q + η))) / Real.exp (-(β * (f xStar + q)))) / ρ.real A_q :=
            div_mul_eq_div_div _ _ _
      _ = Real.exp (-(β * η)) / ρ.real A_q := by
            rw [← Real.exp_sub]
            congr 2
            ring
  have hcomb :
      Z⁻¹ * ∫ x, w x * ‖x - xStar‖ ∂ρ ≤
        R + Z⁻¹ * (Real.exp (-(β * (f xStar + q + η))) * ∫ x, ‖x - xStar‖ ∂ρ) := by
    rw [hsplit, mul_add]
    have h₁ := mul_le_mul_of_nonneg_left hnear (inv_nonneg.mpr hZ_pos.le)
    have h₂ := mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hZ_pos.le)
    rw [mul_comm R Z, inv_mul_cancel_left₀ hZ_pos.ne'] at h₁
    linarith
  linarith

/-! ### FKR objective regularity, well-prepared initial law, and asymptotic Laplace principle -/

/-- Fornasier–Klock–Riedl objective regularity conditions (Assumptions A1–A3) for an objective
`f : EuclideanSpace ℝ (Fin d) → ℝ` around a strict global minimizer `xStar`. -/
structure IsFKRRegularObjective {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Either `f` is globally Lipschitz and bounded above relative to `f xStar`, or `f` is
  at-most-quadratically locally Lipschitz and quadratically coercive outside a ball. -/
  growthOrCoercive :
    (∃ (L_f : ℝ), L_f > 0 ∧ ∃ (M_f : ℝ), M_f ≥ 0 ∧
      (∀ x y, |f x - f y| ≤ L_f * ‖x - y‖) ∧ (∀ x, f x - f xStar ≤ M_f)) ∨
    (∃ (L_f : ℝ), L_f > 0 ∧ ∃ (R_q : ℝ), R_q ≥ 0 ∧ ∃ (c_q : ℝ), c_q > 0 ∧
      (∀ x y, |f x - f y| ≤ L_f * (1 + ‖x - xStar‖ + ‖y - xStar‖) * ‖x - y‖) ∧
      (∀ x, R_q < ‖x - xStar‖ → c_q * ‖x - xStar‖ ^ 2 ≤ f x - f xStar))
  /-- Local Hölder-type inverse continuity near `xStar` and strictly positive far-field gap. -/
  invContinuity :
    ∃ (R₀ : ℝ), R₀ > 0 ∧ ∃ (ν : ℝ), ν > 0 ∧ ∃ (η_exp : ℝ), η_exp > 0 ∧
      ∃ (f_inf : ℝ), f_inf > 0 ∧
        (∀ x, ‖x - xStar‖ ≤ R₀ → ν * ‖x - xStar‖ ^ (1 / η_exp) ≤ f x - f xStar) ∧
        (∀ x, R₀ < ‖x - xStar‖ → f_inf ≤ f x - f xStar)

/-- Every objective satisfying `IsFKRRegularObjective` is continuous on `ℝ^d`. -/
theorem IsFKRRegularObjective.continuous {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : IsFKRRegularObjective f xStar) :
    Continuous f := by
  rcases hf.growthOrCoercive with ⟨L_f, hL_f, _, _, hlip, _⟩ | ⟨L_f, hL_f, _, _, _, _, hlip, _⟩
  · rw [Metric.continuous_iff]
    intro x₀ ε hε
    refine ⟨ε / L_f, div_pos hε hL_f, fun x hx ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hx
    calc
      |f x - f x₀| ≤ L_f * ‖x - x₀‖ := hlip x x₀
      _ < L_f * (ε / L_f) := mul_lt_mul_of_pos_left hx hL_f
      _ = ε := mul_div_cancel₀ ε hL_f.ne'
  · rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    set K : ℝ := L_f * (2 + 2 * ‖x₀ - xStar‖)
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun {x} hx ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hx
    have hx1 : ‖x - x₀‖ < 1 := hx.trans_le (min_le_left _ _)
    have hxK : ‖x - x₀‖ < ε / K := hx.trans_le (min_le_right _ _)
    have hnorm : 1 + ‖x - xStar‖ + ‖x₀ - xStar‖ ≤ 2 + 2 * ‖x₀ - xStar‖ := by
      have htri : ‖x - xStar‖ ≤ ‖x - x₀‖ + ‖x₀ - xStar‖ :=
        norm_sub_le_norm_sub_add_norm_sub x x₀ xStar
      linarith
    calc
      |f x - f x₀| ≤ L_f * (1 + ‖x - xStar‖ + ‖x₀ - xStar‖) * ‖x - x₀‖ := hlip x x₀
      _ ≤ K * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hL_f.le) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hxK hK
      _ = ε := mul_div_cancel₀ ε hK.ne'

/-- If `IsFKRRegularObjective f xStar`, then `xStar` is a global minimizer of `f`. -/
theorem IsFKRRegularObjective.le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : IsFKRRegularObjective f xStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    f xStar ≤ f x := by
  obtain ⟨R₀, _, ν, hν, η_exp, _, f_inf, hf_inf, hnear, hfar⟩ := hf.invContinuity
  by_cases hx : ‖x - xStar‖ ≤ R₀
  · have h0 : 0 ≤ ν * ‖x - xStar‖ ^ (1 / η_exp) :=
      mul_nonneg hν.le (Real.rpow_nonneg (norm_nonneg (x - xStar)) _)
    linarith [hnear x hx]
  · linarith [hfar x (lt_of_not_ge hx)]

/-- Under `IsFKRRegularObjective f xStar`, `xStar` is the strict unique global minimizer of `f`. -/
theorem IsFKRRegularObjective.eq_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar x : EuclideanSpace ℝ (Fin d)} (hf : IsFKRRegularObjective f xStar) :
    f x = f xStar ↔ x = xStar := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨R₀, _, ν, hν, η_exp, hη, f_inf, hf_inf, hnear, hfar⟩ := hf.invContinuity
  by_cases hx : ‖x - xStar‖ ≤ R₀
  · have hle : ν * ‖x - xStar‖ ^ (1 / η_exp) ≤ 0 := by linarith [hnear x hx]
    have hnonneg : 0 ≤ ν * ‖x - xStar‖ ^ (1 / η_exp) :=
      mul_nonneg hν.le (Real.rpow_nonneg (norm_nonneg (x - xStar)) _)
    have hmul_zero : ν * ‖x - xStar‖ ^ (1 / η_exp) = 0 := le_antisymm hle hnonneg
    have hrpow_zero : ‖x - xStar‖ ^ (1 / η_exp) = 0 :=
      (mul_eq_zero.mp hmul_zero).resolve_left hν.ne'
    have hnorm_zero : ‖x - xStar‖ = 0 :=
      (Real.rpow_eq_zero (norm_nonneg _) (one_div_ne_zero hη.ne')).mp hrpow_zero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  · exfalso
    linarith [hfar x (lt_of_not_ge hx)]

/-- For any `c > 0`, the quadratic objective `x ↦ c * ‖x - xStar‖ ^ 2` satisfies
`IsFKRRegularObjective` at `xStar`. -/
theorem isFKRRegularObjective_const_mul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 < c)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    IsFKRRegularObjective (fun x ↦ c * ‖x - xStar‖ ^ 2) xStar := by
  refine ⟨Or.inr ⟨c, hc, 0, le_rfl, c, hc, ?_, ?_⟩,
    ⟨1, zero_lt_one, c, hc, 1 / 2, by positivity, c, hc, ?_, ?_⟩⟩
  · intro x y
    have hdiff :
        c * ‖x - xStar‖ ^ 2 - c * ‖y - xStar‖ ^ 2 =
          c * (‖x - xStar‖ + ‖y - xStar‖) * (‖x - xStar‖ - ‖y - xStar‖) := by ring
    rw [hdiff, abs_mul,
      abs_of_nonneg (mul_nonneg hc.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    have hrev : |‖x - xStar‖ - ‖y - xStar‖| ≤ ‖x - y‖ := by
      simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - xStar) (y - xStar)
    calc
      c * (‖x - xStar‖ + ‖y - xStar‖) * |‖x - xStar‖ - ‖y - xStar‖|
        ≤ c * (1 + ‖x - xStar‖ + ‖y - xStar‖) * |‖x - xStar‖ - ‖y - xStar‖| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc.le)
              (abs_nonneg _)
      _ ≤ c * (1 + ‖x - xStar‖ + ‖y - xStar‖) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left hrev (mul_nonneg hc.le (by positivity))
  · intro x _
    simp
  · intro x _
    have hexp : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hexp, Real.rpow_two]
    simp
  · intro x hx
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero]
    have hsq : 1 ≤ ‖x - xStar‖ ^ 2 := by nlinarith
    nlinarith

/-- The canonical quadratic objective `x ↦ ‖x - xStar‖ ^ 2` satisfies `IsFKRRegularObjective` at
`xStar`. -/
theorem isFKRRegularObjective_norm_sq {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) :
    IsFKRRegularObjective (fun x ↦ ‖x - xStar‖ ^ 2) xStar := by
  simpa only [one_mul] using isFKRRegularObjective_const_mul_norm_sq zero_lt_one xStar

/-- Well-prepared initial particle distribution `ρ₀` for CBO around `xStar`: `ρ₀` is a probability
measure with `xStar ∈ ρ₀.support` and finite fourth moment `∫ ‖x‖^4 ∂ρ₀ < ∞`. -/
structure IsWellPreparedInitialLaw {d : ℕ} (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- `ρ₀` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
  isProbabilityMeasure : IsProbabilityMeasure ρ₀
  /-- The global minimizer `xStar` belongs to the topological support of `ρ₀`. -/
  mem_support : xStar ∈ ρ₀.support
  /-- `ρ₀` has finite fourth moment. -/
  integrable_norm_pow_four : Integrable (fun x ↦ ‖x‖ ^ 4) ρ₀

/-- A well-prepared initial law has finite first moment `Integrable (fun x ↦ ‖x‖) ρ₀`. -/
theorem IsWellPreparedInitialLaw.integrable_norm {d : ℕ}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar) :
    Integrable (fun x ↦ ‖x‖) ρ₀ := by
  let _ := hρ₀.isProbabilityMeasure
  refine ((integrable_const (1 : ℝ)).add hρ₀.integrable_norm_pow_four).mono'
    continuous_norm.aestronglyMeasurable (ae_of_all ρ₀ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  by_cases hx : ‖x‖ ≤ 1
  · have h4 : 0 ≤ ‖x‖ ^ 4 := by positivity
    linarith
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hpow : ‖x‖ ≤ ‖x‖ ^ 4 := le_self_pow₀ hx1 (by norm_num)
    linarith

/-- A well-prepared initial law has finite second moment `Integrable (fun x ↦ ‖x‖ ^ 2) ρ₀`. -/
theorem IsWellPreparedInitialLaw.integrable_norm_sq {d : ℕ}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar) :
    Integrable (fun x ↦ ‖x‖ ^ 2) ρ₀ := by
  let _ := hρ₀.isProbabilityMeasure
  refine ((integrable_const (1 : ℝ)).add hρ₀.integrable_norm_pow_four).mono'
    (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all ρ₀ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]

/-- Under a well-prepared initial law, `x ↦ ‖x - y‖ ^ 2` is integrable for every `y`. -/
theorem IsWellPreparedInitialLaw.integrable_norm_sub_sq {d : ℕ}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x - y‖ ^ 2) ρ₀ := by
  let _ := hρ₀.isProbabilityMeasure
  refine ((hρ₀.integrable_norm_sq.const_mul 2).add (integrable_const (2 * ‖y‖ ^ 2))).mono'
    ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable
    (ae_of_all ρ₀ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  nlinarith [norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]

/-- The Dirac measure `Measure.dirac xStar` is a well-prepared initial law at `xStar`. -/
theorem isWellPreparedInitialLaw_dirac {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) :
    IsWellPreparedInitialLaw (Measure.dirac xStar) xStar := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact (Measure.mem_support_iff_forall xStar).mpr fun U hU ↦ by simp [mem_of_mem_nhds hU]
  · refine (integrable_const (‖xStar‖ ^ 4)).congr ?_
    exact Filter.EventuallyEq.symm (ae_iff.mpr (by simp))

/-- The standard Gaussian measure `stdGaussian (EuclideanSpace ℝ (Fin d))` is a well-prepared
initial law for every minimizer `xStar`. -/
theorem isWellPreparedInitialLaw_stdGaussian {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) :
    IsWellPreparedInitialLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) xStar := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [TauCeti.Probability.support_stdGaussian]
    exact Set.mem_univ xStar
  · have hchi : Integrable (fun r : ℝ ↦ r ^ 4)
        (TauCeti.Probability.chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) 1) :=
      TauCeti.Probability.integrable_pow_chiMeasure _ _ 4
    rw [← TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))] at hchi
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hchi

/-- Any translate `(stdGaussian (EuclideanSpace ℝ (Fin d))).map (· + y₀)` of the standard Gaussian
is a well-prepared initial law for every `xStar`. -/
theorem isWellPreparedInitialLaw_map_add_stdGaussian {d : ℕ}
    (y₀ xStar : EuclideanSpace ℝ (Fin d)) :
    IsWellPreparedInitialLaw
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (· + y₀)) xStar := by
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ z + y₀ := by fun_prop
  have hprob : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (· + y₀)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hprob, ?_, ?_⟩
  · have hhomeo : (fun z : EuclideanSpace ℝ (Fin d) ↦ z + y₀) = ⇑(Homeomorph.addRight y₀) := rfl
    rw [hhomeo, Measure.support_map_homeomorph, TauCeti.Probability.support_stdGaussian,
      Set.image_univ_of_surjective (Homeomorph.addRight y₀).surjective]
    exact Set.mem_univ xStar
  · rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    have h4 :=
      (isWellPreparedInitialLaw_stdGaussian (0 : EuclideanSpace ℝ (Fin d))).integrable_norm_pow_four
    refine ((h4.const_mul 8).add (integrable_const (8 * ‖y₀‖ ^ 4))).mono'
      ((continuous_norm.comp (continuous_id.add continuous_const)).pow 4).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖z + y₀‖ ^ 4)]
    have htri : ‖z + y₀‖ ≤ ‖z‖ + ‖y₀‖ := norm_add_le z y₀
    have hsq1 : (‖z + y₀‖) ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖y₀‖ ^ 2 := by
      nlinarith [norm_nonneg (z + y₀), sq_nonneg (‖z‖ - ‖y₀‖)]
    nlinarith [sq_nonneg (‖z + y₀‖ ^ 2), sq_nonneg (‖z‖ ^ 2 - ‖y₀‖ ^ 2)]

/-- Well-prepared isotropic CBO system parameters `(lam, σ, ε, T)`: contractive drift-diffusion
regime `d * σ^2 < 2 * lam` and horizon `T > 0` large enough for exponential variance decay below
`ε > 0`. -/
structure IsWellPreparedIsotropicParams {d : ℕ} (ρ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) (lam σ ε T : ℝ) : Prop where
  /-- Strictly positive consensus drift rate. -/
  lam_pos : 0 < lam
  /-- Strictly positive isotropic exploration noise rate. -/
  σ_pos : 0 < σ
  /-- Isotropic variance-contraction condition `d * σ^2 < 2 * lam`. -/
  drift_gt_diffusion : (d : ℝ) * σ ^ 2 < 2 * lam
  /-- Strictly positive mean-field optimization accuracy. -/
  ε_pos : 0 < ε
  /-- Strictly positive terminal time horizon. -/
  T_pos : 0 < T
  /-- Exponential variance-decay bound at horizon `T`. -/
  energy_decay_le :
    (1 / 2) * (∫ x, ‖x - xStar‖ ^ 2 ∂ρ₀) *
      Real.exp (-(1 / 2) * (2 * lam - (d : ℝ) * σ ^ 2) * T) ≤ ε

/-- Whenever `0 < lam`, `0 < σ`, `d * σ^2 < 2 * lam`, and `0 < ε`, there exists a finite horizon
`T > 0` satisfying `IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T`. -/
theorem exists_horizon_isWellPreparedIsotropicParams {d : ℕ}
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) (xStar : EuclideanSpace ℝ (Fin d))
    {lam σ ε : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hdrift : (d : ℝ) * σ ^ 2 < 2 * lam)
    (hε : 0 < ε) :
    ∃ T > 0, IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T := by
  set κ : ℝ := (1 / 2) * (2 * lam - (d : ℝ) * σ ^ 2)
  have hκ : 0 < κ := by dsimp [κ]; linarith
  set V₀ : ℝ := (1 / 2) * ∫ x, ‖x - xStar‖ ^ 2 ∂ρ₀
  have htend : Tendsto (fun T : ℝ ↦ V₀ * Real.exp (-(κ * T))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))).const_mul V₀
  have hev : ∀ᶠ T : ℝ in atTop, T > 0 ∧ V₀ * Real.exp (-(κ * T)) ≤ ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      htend.eventually (ge_mem_nhds hε)] with T hT hle
    exact ⟨hT, hle⟩
  obtain ⟨T, hT, hle⟩ := hev.exists
  refine ⟨T, hT, ⟨hlam, hσ, hdrift, hε, hT, ?_⟩⟩
  simpa only [V₀, κ, neg_mul] using hle

/-- **Asymptotic Laplace Principle**: under `IsFKRRegularObjective f xStar` and
`IsWellPreparedInitialLaw ρ₀ xStar`, `meanFieldSoftmin f β ρ₀` converges to `xStar` as
`β → +∞`. -/
theorem tendsto_meanFieldSoftmin_atTop {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hf : IsFKRRegularObjective f xStar) (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar) :
    Tendsto (fun β : ℝ ↦ meanFieldSoftmin f β ρ₀) atTop (𝓝 xStar) := by
  let _ := hρ₀.isProbabilityMeasure
  rw [Metric.tendsto_atTop]
  intro δ₀ hδ₀
  obtain ⟨R₀, hR₀, ν, hν, η_exp, hη_exp, f_inf, hf_inf, hnear, hfar₀⟩ := hf.invContinuity
  set r : ℝ := min (δ₀ / 2) R₀
  have hr_pos : 0 < r := lt_min (half_pos hδ₀) hR₀
  set gap : ℝ := min (ν * r ^ (1 / η_exp)) f_inf
  have hgap_pos : 0 < gap := lt_min (mul_pos hν (Real.rpow_pos_of_pos hr_pos _)) hf_inf
  set q : ℝ := gap / 2
  have hq_pos : 0 < q := half_pos hgap_pos
  have hfar (x : EuclideanSpace ℝ (Fin d)) (hx : r < ‖x - xStar‖) :
      q + q ≤ f x - f xStar := by
    rw [add_halves gap]
    by_cases hxR₀ : ‖x - xStar‖ ≤ R₀
    · calc
        gap ≤ ν * r ^ (1 / η_exp) := min_le_left _ _
        _ ≤ ν * ‖x - xStar‖ ^ (1 / η_exp) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hr_pos.le hx.le (by positivity)) hν.le
        _ ≤ f x - f xStar := hnear x hxR₀
    · exact (min_le_right _ _).trans (hfar₀ x (lt_of_not_ge hxR₀))
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | f x - f xStar < q} :=
    isOpen_lt (hf.continuous.sub continuous_const) continuous_const
  have hxStar_mem : xStar ∈ {x : EuclideanSpace ℝ (Fin d) | f x - f xStar < q} := by simp [hq_pos]
  have hpos_open : 0 < ρ₀ {x | f x - f xStar < q} :=
    (Measure.mem_support_iff_forall xStar).mp hρ₀.mem_support _ (hopen.mem_nhds hxStar_mem)
  have hpos_le : 0 < ρ₀ {x | f x - f xStar ≤ q} :=
    hpos_open.trans_le (measure_mono fun _ (hx : _ < q) ↦ le_of_lt hx)
  have hmass : 0 < ρ₀.real {x | f x - f xStar ≤ q} :=
    ENNReal.toReal_pos hpos_le.ne' (measure_ne_top ρ₀ _)
  set C : ℝ := (ρ₀.real {x | f x - f xStar ≤ q})⁻¹ * ∫ x, ‖x - xStar‖ ∂ρ₀
  have htend0 : Tendsto (fun β : ℝ ↦ Real.exp (-(β * q)) * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hq_pos))).mul_const C
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp htend0) (δ₀ / 2) (half_pos hδ₀)
  refine ⟨max B 1, fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := zero_lt_one.trans_le ((le_max_right B 1).trans hβ)
  have hlap := norm_meanFieldSoftmin_sub_le hf.continuous.measurable hρ₀.integrable_norm
    hβ_pos hr_pos.le hq_pos.le hq_pos hf.le hmass hfar
  have hsmall := hB β ((le_max_left B 1).trans hβ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hmass.le) (integral_nonneg fun _ ↦ norm_nonneg _)))] at hsmall
  have hdiv_eq :
      Real.exp (-(β * q)) / ρ₀.real {x | f x - f xStar ≤ q} * ∫ x, ‖x - xStar‖ ∂ρ₀ =
        Real.exp (-(β * q)) * C := by
    simp [C, div_eq_mul_inv, mul_assoc]
  rw [dist_eq_norm]
  have hr_le : r ≤ δ₀ / 2 := min_le_left _ _
  linarith [hlap, hdiv_eq]

/-! ### Diffusion matrices and Euler–Maruyama CBO trajectories -/

/-- Isotropic CBO diffusion matrix `‖x‖ • 1` on `Fin d`. -/
noncomputable def isotropicDiffusionMatrix {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ‖x‖ • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional expansion of `ConsensusBased.isotropicDiffusionMatrix`. -/
lemma isotropicDiffusionMatrix_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    isotropicDiffusionMatrix x = ‖x‖ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

@[simp, grind =]
lemma isotropicDiffusionMatrix_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    isotropicDiffusionMatrix x i j = if i = j then ‖x‖ else 0 := by
  simp [isotropicDiffusionMatrix_def, Matrix.one_apply]

@[simp]
lemma isotropicDiffusionMatrix_zero {d : ℕ} :
    isotropicDiffusionMatrix (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [isotropicDiffusionMatrix_def]

/-- Anisotropic coordinatewise CBO diffusion matrix `Matrix.diagonal (fun k ↦ x k)`. -/
noncomputable def anisotropicDiffusionMatrix {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun k ↦ x k

/-- Definitional expansion of `ConsensusBased.anisotropicDiffusionMatrix`. -/
lemma anisotropicDiffusionMatrix_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicDiffusionMatrix x = Matrix.diagonal fun k ↦ x k :=
  rfl

@[simp, grind =]
lemma anisotropicDiffusionMatrix_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    anisotropicDiffusionMatrix x i j = if i = j then x i else 0 := by
  simp [anisotropicDiffusionMatrix_def, Matrix.diagonal_apply]

@[simp]
lemma anisotropicDiffusionMatrix_zero {d : ℕ} :
    anisotropicDiffusionMatrix (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i j
  simp [anisotropicDiffusionMatrix_apply]

/-- Single Euler–Maruyama CBO update step from particle position `x` toward consensus point `xBar`
with step size `Δt`, drift `lam`, diffusion scale `σ`, drift map `F`, diffusion matrix `G`, and
Gaussian increment `η`. -/
noncomputable def eulerMaruyamaStep {d : ℕ} (Δt lam σ : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x xBar η : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + (Δt * lam) • F (xBar - x) +
    (Real.sqrt Δt * σ) • WithLp.toLp 2 ((G (xBar - x)) *ᵥ η.ofLp)

/-- Definitional expansion of `ConsensusBased.eulerMaruyamaStep`. -/
lemma eulerMaruyamaStep_def {d : ℕ} (Δt lam σ : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x xBar η : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep Δt lam σ F G x xBar η =
      x + (Δt * lam) • F (xBar - x) +
        (Real.sqrt Δt * σ) • WithLp.toLp 2 ((G (xBar - x)) *ᵥ η.ofLp) :=
  rfl

@[simp, grind =]
lemma eulerMaruyamaStep_apply {d : ℕ} (Δt lam σ : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x xBar η : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    eulerMaruyamaStep Δt lam σ F G x xBar η k =
      x k + Δt * lam * F (xBar - x) k + Real.sqrt Δt * σ * ((G (xBar - x)) *ᵥ η.ofLp) k := by
  simp [eulerMaruyamaStep_def]

@[simp]
lemma eulerMaruyamaStep_self {d : ℕ} (Δt lam σ : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : F 0 = 0) (hG : G 0 = 0) (x η : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep Δt lam σ F G x x η = x := by
  simp [eulerMaruyamaStep_def, hF, hG]

@[simp]
lemma eulerMaruyamaStep_isotropic_eq {d : ℕ} (Δt lam σ : ℝ)
    (x xBar η : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep Δt lam σ id isotropicDiffusionMatrix x xBar η =
      x + (Δt * lam) • (xBar - x) + (Real.sqrt Δt * σ * ‖xBar - x‖) • η := by
  ext k
  simp [eulerMaruyamaStep_def, isotropicDiffusionMatrix_def, Matrix.smul_mulVec, mul_assoc]

/-- Multi-step Euler–Maruyama CBO trajectory `ℕ → Fin N → EuclideanSpace ℝ (Fin d)` driven by
noise sequence `η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def eulerMaruyamaIterates {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 =>
    let xk := eulerMaruyamaIterates f β Δt lam σ F G x₀ η k
    let xBar := softminPoint f β xk
    fun i ↦ eulerMaruyamaStep Δt lam σ F G (xk i) xBar (η k i)

@[simp]
lemma eulerMaruyamaIterates_zero {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaIterates f β Δt lam σ F G x₀ η 0 = x₀ :=
  rfl

@[simp]
lemma eulerMaruyamaIterates_succ {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    eulerMaruyamaIterates f β Δt lam σ F G x₀ η (k + 1) =
      fun i ↦ eulerMaruyamaStep Δt lam σ F G
        (eulerMaruyamaIterates f β Δt lam σ F G x₀ η k i)
        (softminPoint f β (eulerMaruyamaIterates f β Δt lam σ F G x₀ η k))
        (η k i) :=
  rfl

/-- Isotropic multi-step Euler–Maruyama CBO trajectory (`F = id`,
`G = isotropicDiffusionMatrix`). -/
noncomputable def isotropicEulerMaruyamaIterates {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin N → EuclideanSpace ℝ (Fin d) :=
  eulerMaruyamaIterates f β Δt lam σ id isotropicDiffusionMatrix x₀ η

/-- Definitional expansion of `ConsensusBased.isotropicEulerMaruyamaIterates`. -/
lemma isotropicEulerMaruyamaIterates_def {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    isotropicEulerMaruyamaIterates f β Δt lam σ x₀ η =
      eulerMaruyamaIterates f β Δt lam σ id isotropicDiffusionMatrix x₀ η :=
  rfl

@[simp]
lemma isotropicEulerMaruyamaIterates_zero {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) :
    isotropicEulerMaruyamaIterates f β Δt lam σ x₀ η 0 = x₀ :=
  rfl

@[simp]
lemma isotropicEulerMaruyamaIterates_succ {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    isotropicEulerMaruyamaIterates f β Δt lam σ x₀ η (k + 1) =
      fun i ↦ eulerMaruyamaStep Δt lam σ id isotropicDiffusionMatrix
        (isotropicEulerMaruyamaIterates f β Δt lam σ x₀ η k i)
        (softminPoint f β (isotropicEulerMaruyamaIterates f β Δt lam σ x₀ η k))
        (η k i) :=
  rfl

/-- Finite-horizon `K`-step isotropic Euler–Maruyama CBO map taking `x₀` and finite noise array
`ηFin : Fin K → Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def isotropicEulerMaruyamaFin {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) :
    (K : ℕ) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      (Fin K → Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d))
  | 0, x₀, _ => x₀
  | K + 1, x₀, ηFin =>
    let xk := isotropicEulerMaruyamaFin f β Δt lam σ K x₀ (fun k ↦ ηFin k.castSucc)
    let xBar := softminPoint f β xk
    fun i ↦ eulerMaruyamaStep Δt lam σ id isotropicDiffusionMatrix (xk i) xBar (ηFin (Fin.last K) i)

@[simp]
lemma isotropicEulerMaruyamaFin_zero {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (ηFin : Fin 0 → Fin N → EuclideanSpace ℝ (Fin d)) :
    isotropicEulerMaruyamaFin f β Δt lam σ 0 x₀ ηFin = x₀ :=
  rfl

@[simp]
lemma isotropicEulerMaruyamaFin_succ {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (K : ℕ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (ηFin : Fin (K + 1) → Fin N → EuclideanSpace ℝ (Fin d)) :
    isotropicEulerMaruyamaFin f β Δt lam σ (K + 1) x₀ ηFin =
      fun i ↦ eulerMaruyamaStep Δt lam σ id isotropicDiffusionMatrix
        (isotropicEulerMaruyamaFin f β Δt lam σ K x₀ (fun k ↦ ηFin k.castSucc) i)
        (softminPoint f β (isotropicEulerMaruyamaFin f β Δt lam σ K x₀ (fun k ↦ ηFin k.castSucc)))
        (ηFin (Fin.last K) i) :=
  rfl

/-- The `K`-th iterate of `isotropicEulerMaruyamaIterates` depends only on the first `K` noise
vectors via `isotropicEulerMaruyamaFin`. -/
theorem isotropicEulerMaruyamaIterates_eq_fin {d N : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    isotropicEulerMaruyamaIterates f β Δt lam σ x₀ η K =
      isotropicEulerMaruyamaFin f β Δt lam σ K x₀ (fun k : Fin K ↦ η k.val) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [isotropicEulerMaruyamaIterates_succ, isotropicEulerMaruyamaFin_succ,
      Fin.val_castSucc, Fin.val_last, ih]

/-- Consensus stationarity: when `N ≥ 1` and all particles start at `p`, `isotropicEulerMaruyamaFin`
remains at `fun _ ↦ p` for every step horizon `K`. -/
theorem isotropicEulerMaruyamaFin_const {d N : ℕ} [NeZero N] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (K : ℕ) (p : EuclideanSpace ℝ (Fin d))
    (ηFin : Fin K → Fin N → EuclideanSpace ℝ (Fin d)) :
    isotropicEulerMaruyamaFin f β Δt lam σ K (fun _ : Fin N ↦ p) ηFin = fun _ ↦ p := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp [isotropicEulerMaruyamaFin_succ, ih, softminPoint_const]

/-- Consensus stationarity for `isotropicEulerMaruyamaIterates` when `N ≥ 1`. -/
theorem isotropicEulerMaruyamaIterates_const {d N : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (β Δt lam σ : ℝ) (p : EuclideanSpace ℝ (Fin d))
    (η : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    isotropicEulerMaruyamaIterates f β Δt lam σ (fun _ : Fin N ↦ p) η K = fun _ ↦ p := by
  rw [isotropicEulerMaruyamaIterates_eq_fin, isotropicEulerMaruyamaFin_const]

/-- Single-particle stationarity (`N = 1`): `isotropicEulerMaruyamaFin` is stationary for every
initial state `x₀ : Fin 1 → EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem isotropicEulerMaruyamaFin_fin_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β Δt lam σ : ℝ) (K : ℕ) (x₀ : Fin 1 → EuclideanSpace ℝ (Fin d))
    (ηFin : Fin K → Fin 1 → EuclideanSpace ℝ (Fin d)) :
    isotropicEulerMaruyamaFin f β Δt lam σ K x₀ ηFin = x₀ := by
  have hx₀ : x₀ = fun _ : Fin 1 ↦ x₀ 0 := funext fun i ↦ congrArg x₀ (Subsingleton.elim i 0)
  conv_lhs => rw [hx₀]
  rw [isotropicEulerMaruyamaFin_const, ← hx₀]

/-- Constant-objective reflection symmetry of `isotropicEulerMaruyamaFin`: for a constant objective
`fun _ ↦ c` and `N ≥ 1`, reflecting `x₀` across `y₀` and negating `ηFin` reflects the `K`-step
particle configuration across `y₀`. -/
theorem isotropicEulerMaruyamaFin_const_obj_reflect {d N : ℕ} [NeZero N] (c β Δt lam σ : ℝ)
    (K : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (ηFin : Fin K → Fin N → EuclideanSpace ℝ (Fin d)) :
    isotropicEulerMaruyamaFin (fun _ ↦ c) β Δt lam σ K (fun i ↦ (2 : ℝ) • y₀ - x₀ i)
        (fun k i ↦ -ηFin k i) =
      fun i ↦ (2 : ℝ) • y₀ - isotropicEulerMaruyamaFin (fun _ ↦ c) β Δt lam σ K x₀ ηFin i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [isotropicEulerMaruyamaFin_succ]
    rw [ih (fun k ↦ ηFin k.castSucc)]
    set u := isotropicEulerMaruyamaFin (fun _ ↦ c) β Δt lam σ K x₀ (fun k ↦ ηFin k.castSucc)
    have hsoft :
        softminPoint (fun _ ↦ c) β (fun i ↦ (2 : ℝ) • y₀ - u i) =
          (2 : ℝ) • y₀ - softminPoint (fun _ ↦ c) β u := by
      have hw (k : Fin N) :
          Finset.univ.softmax (fun _ : Fin N ↦ -(β * c)) k = (N : ℝ)⁻¹ := by
        simpa [Fintype.card_fin] using Finset.softmax_const Finset.univ_nonempty (-(β * c)) k
      simp_rw [softminPoint_def, hw, smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN, one_smul]
    funext i
    rw [hsoft]
    set xBar := softminPoint (fun _ ↦ c) β u
    have hdiff : ((2 : ℝ) • y₀ - xBar) - ((2 : ℝ) • y₀ - u i) = -(xBar - u i) := by abel
    simp only [eulerMaruyamaStep_isotropic_eq, hdiff, smul_neg, norm_neg]
    abel

/-- Canonical finite-horizon product sample space
`(Fin N → ℝ^d) × (Fin K → Fin N → ℝ^d)` for `N` particles over `K` Euler–Maruyama steps. -/
abbrev cboCanonicalSpace (d N K : ℕ) : Type :=
  (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin K → Fin N → EuclideanSpace ℝ (Fin d))

/-- Joint continuity of `isotropicEulerMaruyamaFin` on `cboCanonicalSpace d N K` when `f` is
continuous. -/
theorem continuous_isotropicEulerMaruyamaFin {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (β Δt lam σ : ℝ) (K : ℕ) :
    Continuous (fun p : cboCanonicalSpace d N K ↦
      isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) := by
  induction K with
  | zero => exact continuous_fst
  | succ K ih =>
    have hprev : Continuous (fun p : cboCanonicalSpace d N (K + 1) ↦
        isotropicEulerMaruyamaFin f β Δt lam σ K p.1 (fun k ↦ p.2 k.castSucc)) := by
      refine ih.comp (continuous_fst.prodMk ?_)
      exact continuous_pi fun k ↦ (continuous_apply k.castSucc).comp continuous_snd
    refine continuous_pi fun i ↦ ?_
    have hxi : Continuous (fun p : cboCanonicalSpace d N (K + 1) ↦
        isotropicEulerMaruyamaFin f β Δt lam σ K p.1 (fun k ↦ p.2 k.castSucc) i) :=
      (continuous_apply i).comp hprev
    have hxBar : Continuous (fun p : cboCanonicalSpace d N (K + 1) ↦
        softminPoint f β
          (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 (fun k ↦ p.2 k.castSucc))) :=
      (continuous_softminPoint hf β).comp hprev
    have hηi : Continuous (fun p : cboCanonicalSpace d N (K + 1) ↦ p.2 (Fin.last K) i) :=
      (continuous_apply i).comp ((continuous_apply (Fin.last K)).comp continuous_snd)
    have hstep :
        (fun p : cboCanonicalSpace d N (K + 1) ↦
          isotropicEulerMaruyamaFin f β Δt lam σ (K + 1) p.1 p.2 i) =
        fun p ↦
          let x := isotropicEulerMaruyamaFin f β Δt lam σ K p.1 (fun k ↦ p.2 k.castSucc) i
          let xBar := softminPoint f β
            (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 (fun k ↦ p.2 k.castSucc))
          x + (Δt * lam) • (xBar - x) + (Real.sqrt Δt * σ * ‖xBar - x‖) • p.2 (Fin.last K) i := by
      funext p
      simp [isotropicEulerMaruyamaFin_succ]
    rw [hstep]
    exact (hxi.add ((hxBar.sub hxi).const_smul (Δt * lam))).add
      ((continuous_const.mul (continuous_norm.comp (hxBar.sub hxi))).smul hηi)

/-! ### Empirical mean, FKR probability bound, and standard Lean axioms Markov three-term
  decomposition -/

/-- Empirical particle mean `(N : ℝ)⁻¹ • ∑ i : Fin N, X i` of an `N`-particle configuration. -/
noncomputable def empiricalMean {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, X i

/-- Definitional expansion of `ConsensusBased.empiricalMean`. -/
lemma empiricalMean_def {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalMean X = (N : ℝ)⁻¹ • ∑ i : Fin N, X i :=
  rfl

theorem empiricalMean_const {d N : ℕ} [NeZero N] (p : EuclideanSpace ℝ (Fin d)) :
    empiricalMean (fun _ : Fin N ↦ p) = p := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [empiricalMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]

@[simp]
theorem empiricalMean_fin_one {d : ℕ} (X : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    empiricalMean X = X 0 := by
  simp [empiricalMean_def]

/-- `empiricalMean` is continuous on `Fin N → EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_empiricalMean {d N : ℕ} :
    Continuous (@empiricalMean d N) := by
  rw [funext empiricalMean_def]
  exact (continuous_sum_finset Finset.univ fun i _ ↦ continuous_apply i).const_smul (N : ℝ)⁻¹

/-- Quantitative Fornasier–Klock–Riedl convergence-probability lower bound
`1 - (δ + ε_total⁻¹ * (C_NA * Δt + C_MFA * N⁻¹ + 6 * ε))`. -/
noncomputable def fkrSuccessProbBound (δ ε ε_total C_NA Δt C_MFA : ℝ) (N : ℕ) : ℝ :=
  1 - (δ + ε_total⁻¹ * (C_NA * Δt + C_MFA * (N : ℝ)⁻¹ + 6 * ε))

/-- Definitional expansion of `ConsensusBased.fkrSuccessProbBound`. -/
lemma fkrSuccessProbBound_def (δ ε ε_total C_NA Δt C_MFA : ℝ) (N : ℕ) :
    fkrSuccessProbBound δ ε ε_total C_NA Δt C_MFA N =
      1 - (δ + ε_total⁻¹ * (C_NA * Δt + C_MFA * (N : ℝ)⁻¹ + 6 * ε)) :=
  rfl

/-- Under nonnegative error parameters, `fkrSuccessProbBound` never exceeds `1`. -/
theorem fkrSuccessProbBound_le_one {δ ε ε_total C_NA Δt C_MFA : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hε_tot : 0 ≤ ε_total) (hC_NA : 0 ≤ C_NA) (hΔt : 0 ≤ Δt) (hC_MFA : 0 ≤ C_MFA) (N : ℕ) :
    fkrSuccessProbBound δ ε ε_total C_NA Δt C_MFA N ≤ 1 := by
  rw [fkrSuccessProbBound_def]
  have hsub : 0 ≤ δ + ε_total⁻¹ * (C_NA * Δt + C_MFA * (N : ℝ)⁻¹ + 6 * ε) :=
    add_nonneg hδ (mul_nonneg (inv_nonneg.mpr hε_tot)
      (add_nonneg (add_nonneg (mul_nonneg hC_NA hΔt)
        (mul_nonneg hC_MFA (inv_nonneg.mpr (Nat.cast_nonneg N))))
        (mul_nonneg (by norm_num) hε)))
  linarith

/-- As `ε_total → 0⁺` with fixed positive accuracy target `ε > 0` and nonnegative auxiliary
constants, `fkrSuccessProbBound` diverges to `-∞`. -/
theorem tendsto_fkrSuccessProbBound_atBot (δ : ℝ) {ε C_NA Δt C_MFA : ℝ} (hε : 0 < ε)
    (hC_NA : 0 ≤ C_NA) (hΔt : 0 ≤ Δt) (hC_MFA : 0 ≤ C_MFA) (N : ℕ) :
    Tendsto (fun ε_total : ℝ ↦ fkrSuccessProbBound δ ε ε_total C_NA Δt C_MFA N)
      (𝓝[>] 0) atBot := by
  set num : ℝ := C_NA * Δt + C_MFA * (N : ℝ)⁻¹ + 6 * ε
  have hnum : 0 < num :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg hC_NA hΔt)
        (mul_nonneg hC_MFA (inv_nonneg.mpr (Nat.cast_nonneg N))))
      (mul_pos (by norm_num) hε)
  have hinv : Tendsto (fun ε_total : ℝ ↦ ε_total⁻¹ * num) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_mul_const hnum
  have hadd : Tendsto (fun ε_total : ℝ ↦ δ + ε_total⁻¹ * num) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop hinv
  simpa only [Function.comp_def, fkrSuccessProbBound_def, sub_eq_add_neg] using
    (tendsto_const_nhds (x := (1 : ℝ))).add_atBot (tendsto_neg_atTop_atBot.comp hadd)

/-- For sufficiently small `ε_total > 0`, `fkrSuccessProbBound` is strictly negative. -/
theorem eventually_fkrSuccessProbBound_neg (δ : ℝ) {ε C_NA Δt C_MFA : ℝ} (hε : 0 < ε)
    (hC_NA : 0 ≤ C_NA) (hΔt : 0 ≤ Δt) (hC_MFA : 0 ≤ C_MFA) (N : ℕ) :
    ∀ᶠ ε_total : ℝ in 𝓝[>] 0, fkrSuccessProbBound δ ε ε_total C_NA Δt C_MFA N < 0 :=
  (tendsto_fkrSuccessProbBound_atBot δ hε hC_NA hΔt hC_MFA N).eventually (eventually_lt_atBot 0)

/-- When `C_NA = c * N` grows linearly in `N` (`c > 0`) at a fixed positive step size `Δt > 0` and
`ε_total > 0`, `fkrSuccessProbBound` diverges to `-∞` as `N → ∞`. -/
theorem tendsto_fkrSuccessProbBound_linear_atBot (δ ε : ℝ) {ε_total c Δt C_MFA : ℝ}
    (hε_tot : 0 < ε_total) (hc : 0 < c) (hΔt : 0 < Δt) (hC_MFA : 0 ≤ C_MFA) :
    Tendsto (fun N : ℕ ↦ fkrSuccessProbBound δ ε ε_total (c * (N : ℝ)) Δt C_MFA N)
      atTop atBot := by
  have hlin : Tendsto (fun N : ℕ ↦ ε_total⁻¹ * (c * Δt) * (N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity)
  have hadd := (tendsto_const_nhds (x := δ + ε_total⁻¹ * (6 * ε))).add_atTop hlin
  have hbot :
      Tendsto (fun N : ℕ ↦ 1 + -(δ + ε_total⁻¹ * (6 * ε) + ε_total⁻¹ * (c * Δt) * (N : ℝ)))
        atTop atBot :=
    (tendsto_const_nhds (x := (1 : ℝ))).add_atBot (tendsto_neg_atTop_atBot.comp hadd)
  refine tendsto_atBot_mono (fun N ↦ ?_) hbot
  rw [fkrSuccessProbBound_def]
  have hmfa : 0 ≤ ε_total⁻¹ * (C_MFA * (N : ℝ)⁻¹) :=
    mul_nonneg (inv_nonneg.mpr hε_tot.le)
      (mul_nonneg hC_MFA (inv_nonneg.mpr (Nat.cast_nonneg N)))
  linarith

/-- Three-term squared-norm triangle inequality:
`‖a - u‖ ^ 2 ≤ 3 * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - u‖ ^ 2)`. -/
theorem norm_sub_sq_le_three_mul_add {E : Type*} [SeminormedAddCommGroup E] (a b c u : E) :
    ‖a - u‖ ^ 2 ≤ 3 * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - u‖ ^ 2) := by
  have htri : ‖a - u‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - u‖ := by
    have heq : (a - b) + (b - c) + (c - u) = a - u := by abel
    have h₁ := norm_add_le ((a - b) + (b - c)) (c - u)
    have h₂ := norm_add_le (a - b) (b - c)
    rw [heq] at h₁
    linarith
  have hsq : ‖a - u‖ ^ 2 ≤ (‖a - b‖ + ‖b - c‖ + ‖c - u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖), sq_nonneg (‖b - c‖ - ‖c - u‖),
    sq_nonneg (‖c - u‖ - ‖a - b‖)]

/-- Standard Lean axioms Markov-on-good-event bound: if `Ω_δ` is measurable with `P.real Ω_δᶜ ≤ δ`
  and
`∫ ω in Ω_δ, ‖X ω - xStar‖ ^ 2 ∂P ≤ C_NA * Δt + C_MFA * N⁻¹ + 6 * ε`, then
`fkrSuccessProbBound` lower-bounds `P.real {ω | ‖X ω - xStar‖ ^ 2 ≤ ε_total}`. -/
theorem fkrSuccessProbBound_le_prob_of_decomposition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {Ω_δ : Set Ω}
    {δ ε ε_total C_NA Δt C_MFA : ℝ}
    (hΩ_δ : MeasurableSet Ω_δ) (hX : Measurable X)
    (hint : IntegrableOn (fun ω ↦ ‖X ω - xStar‖ ^ 2) Ω_δ P)
    (hcompl : P.real Ω_δᶜ ≤ δ) (hε_tot : 0 < ε_total)
    (herr : ∫ ω in Ω_δ, ‖X ω - xStar‖ ^ 2 ∂P ≤ C_NA * Δt + C_MFA * (N : ℝ)⁻¹ + 6 * ε) :
    fkrSuccessProbBound δ ε ε_total C_NA Δt C_MFA N ≤
      P.real {ω : Ω | ‖X ω - xStar‖ ^ 2 ≤ ε_total} := by
  let G : Set Ω := {ω : Ω | ‖X ω - xStar‖ ^ 2 ≤ ε_total}
  have hG : MeasurableSet G :=
    measurableSet_le ((continuous_norm.pow 2).measurable.comp (hX.sub measurable_const))
      measurable_const
  let B : Set Ω := Ω_δ ∩ Gᶜ
  have hB : MeasurableSet B := hΩ_δ.inter hG.compl
  have hmarkov : ε_total * P.real B ≤ ∫ ω in Ω_δ, ‖X ω - xStar‖ ^ 2 ∂P := by
    calc
      ε_total * P.real B
        = ∫ _ in B, ε_total ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B, ‖X ω - xStar‖ ^ 2 ∂P := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top P B))
              (hint.mono_set inter_subset_left) hB fun ω hω ↦ ?_
            exact le_of_not_ge hω.2
      _ ≤ ∫ ω in Ω_δ, ‖X ω - xStar‖ ^ 2 ∂P :=
            setIntegral_mono_set hint
              (ae_of_all _ fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun _ h ↦ h.1)
  have hPB : P.real B ≤ ε_total⁻¹ * (C_NA * Δt + C_MFA * (N : ℝ)⁻¹ + 6 * ε) := by
    rw [← le_div_iff₀' hε_tot, div_eq_inv_mul] at hmarkov
    exact hmarkov.trans (mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hε_tot.le))
  have hcov : Gᶜ ⊆ Ω_δᶜ ∪ B := fun ω hω ↦ by
    by_cases h1 : ω ∈ Ω_δ
    · exact Or.inr ⟨h1, hω⟩
    · exact Or.inl h1
  have hGc_le : P.real Gᶜ ≤ P.real Ω_δᶜ + P.real B :=
    (measureReal_mono hcov (measure_ne_top P _)).trans (measureReal_union_le Ω_δᶜ B)
  have hprob_compl : P.real Gᶜ = 1 - P.real G := probReal_compl_eq_one_sub hG
  rw [fkrSuccessProbBound_def]
  linarith

/-- Standard Lean axioms three-term Markov bound combining numerical discretization (`X_EM -
  Y_SDE`),
mean-field propagation of chaos (`Y_SDE - Z_MF`), and mean-field optimization accuracy
(`Z_MF - xStar`) on a high-probability event `Ω_δ`. -/
theorem fkrSuccessProbBound_le_prob_of_three_term_errors {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d N : ℕ}
    {X_EM Y_SDE Z_MF : Ω → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {Ω_δ : Set Ω}
    {δ ε ε_total C_NA Δt C_MFA : ℝ}
    (hΩ_δ : MeasurableSet Ω_δ) (hX : Measurable X_EM)
    (hintXY : IntegrableOn (fun ω ↦ ‖X_EM ω - Y_SDE ω‖ ^ 2) Ω_δ P)
    (hintYZ : IntegrableOn (fun ω ↦ ‖Y_SDE ω - Z_MF ω‖ ^ 2) Ω_δ P)
    (hintZ : IntegrableOn (fun ω ↦ ‖Z_MF ω - xStar‖ ^ 2) Ω_δ P)
    (hcompl : P.real Ω_δᶜ ≤ δ) (hε_tot : 0 < ε_total)
    (hNA : 3 * ∫ ω in Ω_δ, ‖X_EM ω - Y_SDE ω‖ ^ 2 ∂P ≤ C_NA * Δt)
    (hMFA : 3 * ∫ ω in Ω_δ, ‖Y_SDE ω - Z_MF ω‖ ^ 2 ∂P ≤ C_MFA * (N : ℝ)⁻¹)
    (hMF : (1 / 2) * ∫ ω in Ω_δ, ‖Z_MF ω - xStar‖ ^ 2 ∂P ≤ ε) :
    fkrSuccessProbBound δ ε ε_total C_NA Δt C_MFA N ≤
      P.real {ω : Ω | ‖X_EM ω - xStar‖ ^ 2 ≤ ε_total} := by
  have hsum_int :
      IntegrableOn
        (fun ω ↦ 3 * (‖X_EM ω - Y_SDE ω‖ ^ 2 + ‖Y_SDE ω - Z_MF ω‖ ^ 2 + ‖Z_MF ω - xStar‖ ^ 2))
        Ω_δ P :=
    ((hintXY.add hintYZ).add hintZ).const_mul 3
  have hintX : IntegrableOn (fun ω ↦ ‖X_EM ω - xStar‖ ^ 2) Ω_δ P := by
    refine hsum_int.mono'
      (((continuous_norm.pow 2).measurable.comp (hX.sub measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le_three_mul_add (X_EM ω) (Y_SDE ω) (Z_MF ω) xStar
  refine fkrSuccessProbBound_le_prob_of_decomposition P hΩ_δ hX hintX hcompl hε_tot ?_
  have hmono :
      ∫ ω in Ω_δ, ‖X_EM ω - xStar‖ ^ 2 ∂P ≤
        ∫ ω in Ω_δ,
          3 * (‖X_EM ω - Y_SDE ω‖ ^ 2 + ‖Y_SDE ω - Z_MF ω‖ ^ 2 + ‖Z_MF ω - xStar‖ ^ 2) ∂P :=
    setIntegral_mono_on hintX hsum_int hΩ_δ fun ω _ ↦
      norm_sub_sq_le_three_mul_add (X_EM ω) (Y_SDE ω) (Z_MF ω) xStar
  have h12 :
      Integrable (fun ω ↦ ‖X_EM ω - Y_SDE ω‖ ^ 2 + ‖Y_SDE ω - Z_MF ω‖ ^ 2)
        (P.restrict Ω_δ) :=
    hintXY.add hintYZ
  have hlin :
      (∫ ω in Ω_δ,
        3 * (‖X_EM ω - Y_SDE ω‖ ^ 2 + ‖Y_SDE ω - Z_MF ω‖ ^ 2 + ‖Z_MF ω - xStar‖ ^ 2) ∂P) =
      3 * (∫ ω in Ω_δ, ‖X_EM ω - Y_SDE ω‖ ^ 2 ∂P) +
        3 * (∫ ω in Ω_δ, ‖Y_SDE ω - Z_MF ω‖ ^ 2 ∂P) +
        3 * (∫ ω in Ω_δ, ‖Z_MF ω - xStar‖ ^ 2 ∂P) := by
    rw [integral_const_mul, integral_add h12 hintZ, integral_add hintXY hintYZ]
    ring
  linarith

/-! ### Canonical product law and trajectory law invariance -/

/-- Canonical finite-horizon CBO product probability measure
`ρ₀^⊗N ⊗ (stdGaussian^⊗N)^⊗K` on `cboCanonicalSpace d N K`. -/
noncomputable def cboCanonicalLaw {d : ℕ} (N K : ℕ)
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (cboCanonicalSpace d N K) :=
  (Measure.pi fun _ : Fin N ↦ ρ₀).prod
    (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Definitional expansion of `ConsensusBased.cboCanonicalLaw`. -/
lemma cboCanonicalLaw_def {d : ℕ} (N K : ℕ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    cboCanonicalLaw N K ρ₀ =
      (Measure.pi fun _ : Fin N ↦ ρ₀).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  rfl

/-- Whenever `ρ₀` is a probability measure, `cboCanonicalLaw N K ρ₀` is a probability measure. -/
instance isProbabilityMeasure_cboCanonicalLaw {d N K : ℕ}
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ₀] :
    IsProbabilityMeasure (cboCanonicalLaw N K ρ₀) := by
  rw [cboCanonicalLaw_def]
  infer_instance

/-- Any mutually independent particle-and-noise realization `(X₀, η)` with marginal laws `ρ₀` and
`stdGaussian` induces `cboCanonicalLaw N K ρ₀` on its finite-horizon prefix. -/
theorem hasLaw_cboCanonicalLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d N : ℕ} {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρ₀]
    {X₀ : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    {η : Ω → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) ρ₀ P)
    (hη : ∀ (k : ℕ) (i : Fin N),
      HasLaw (fun ω ↦ η ω k i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : iIndepFun (Sum.elim (fun i ω ↦ X₀ ω i) (fun (p : ℕ × Fin N) ω ↦ η ω p.1 p.2)) P)
    (K : ℕ) :
    HasLaw (fun ω : Ω ↦ (X₀ ω, fun (k : Fin K) (i : Fin N) ↦ η ω k.val i))
      (cboCanonicalLaw N K ρ₀) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let J := Fin N ⊕ (Σ _ : Fin K, Fin N)
  let emb : J → Fin N ⊕ (ℕ × Fin N) := Sum.map id fun p ↦ (p.1.val, p.2)
  have hemb : Function.Injective emb := by
    rintro (i₁ | ⟨k₁, i₁⟩) (i₂ | ⟨k₂, i₂⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · have hp := Sum.inr.inj h
      have hk : k₁ = k₂ := Fin.ext (Prod.mk.inj hp).1
      have hi : i₁ = i₂ := (Prod.mk.inj hp).2
      subst hk hi
      rfl
  let μ : J → Measure E := Sum.elim (fun _ ↦ ρ₀) (fun _ ↦ stdGaussian E)
  let _hprobμ (j : J) : IsProbabilityMeasure (μ j) := by
    rcases j with i | p <;> dsimp [μ] <;> infer_instance
  have hindepJ :
      iIndepFun (fun (j : J) (ω : Ω) ↦
        (Sum.elim (fun i ω ↦ X₀ ω i) (fun (p : ℕ × Fin N) ω ↦ η ω p.1 p.2)) (emb j) ω) P :=
    hindep.precomp hemb
  have hlawJ (j : J) :
      HasLaw (fun ω ↦
        (Sum.elim (fun i ω ↦ X₀ ω i) (fun (p : ℕ × Fin N) ω ↦ η ω p.1 p.2)) (emb j) ω)
        (μ j) P := by
    rcases j with i | ⟨k, i⟩
    · exact hX₀ i
    · exact hη k.val i
  have hpi : HasLaw
      (fun (ω : Ω) (j : J) ↦
        (Sum.elim (fun i ω ↦ X₀ ω i) (fun (p : ℕ × Fin N) ω ↦ η ω p.1 p.2)) (emb j) ω)
      (Measure.pi μ) P :=
    hindepJ.hasLaw_pi hlawJ
  have hmp₁ : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi fun _ : J ↦ E)
      (Measure.pi μ)
      ((Measure.pi fun _ : Fin N ↦ ρ₀).prod
        (Measure.pi fun _ : (Σ _ : Fin K, Fin N) ↦ stdGaussian E)) :=
    measurePreserving_sumPiEquivProdPi μ
  have hmp₂ : MeasurePreserving
      (Prod.map (id : (Fin N → E) → (Fin N → E))
        (MeasurableEquiv.piCurry fun (_ : Fin K) (_ : Fin N) ↦ E))
      ((Measure.pi fun _ : Fin N ↦ ρ₀).prod
        (Measure.pi fun _ : (Σ _ : Fin K, Fin N) ↦ stdGaussian E))
      (cboCanonicalLaw N K ρ₀) := by
    rw [cboCanonicalLaw_def]
    exact (MeasurePreserving.id _).prod
      (TauCeti.measurePreserving_piCurry fun (_ : Fin K) (_ : Fin N) ↦ stdGaussian E)
  exact (hmp₂.comp hmp₁).fun_comp_hasLaw hpi

/-- **Law-Invariance Theorem**: on any probability space `(Ω, P)`, the squared-error tail
probability of the `K`-step isotropic Euler–Maruyama CBO empirical mean coincides with its value
under `cboCanonicalLaw N K ρ₀`. -/
theorem prob_isotropicEulerMaruyamaIterates_eq_canonical
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {X₀ : Ω → Fin N → EuclideanSpace ℝ (Fin d)}
    {η : Ω → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f)
    (hX₀ : ∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) ρ₀ P)
    (hη : ∀ (k : ℕ) (i : Fin N),
      HasLaw (fun ω ↦ η ω k i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : iIndepFun (Sum.elim (fun i ω ↦ X₀ ω i) (fun (p : ℕ × Fin N) ω ↦ η ω p.1 p.2)) P)
    (β Δt lam σ : ℝ) (K : ℕ) (ε_total : ℝ) :
    P.real
        {ω : Ω |
          ‖empiricalMean (isotropicEulerMaruyamaIterates f β Δt lam σ (X₀ ω) (η ω) K) -
            xStar‖ ^ 2 ≤ ε_total} =
      (cboCanonicalLaw N K ρ₀).real
        {p : cboCanonicalSpace d N K |
          ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
            xStar‖ ^ 2 ≤ ε_total} := by
  simp_rw [isotropicEulerMaruyamaIterates_eq_fin]
  have hlaw := hasLaw_cboCanonicalLaw P hX₀ hη hindep K
  have hmeas : MeasurableSet
      {p : cboCanonicalSpace d N K |
        ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) -
          xStar‖ ^ 2 ≤ ε_total} := by
    refine measurableSet_le ?_ measurable_const
    exact ((continuous_norm.pow 2).comp
      ((continuous_empiricalMean.comp
        (continuous_isotropicEulerMaruyamaFin hf β Δt lam σ K)).sub continuous_const)).measurable
  exact hlaw.measureReal_eq hmeas

end ConsensusBased
