/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Moments.WeakConvergence
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import PaperLib.Probability.Moments.StieltjesCarleman
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Process-Level Method of Moments in the Lévy–Prokhorov Metric and Finite-Measure Bridges

This module develops process-level method-of-moments limit theorems in the Lévy–Prokhorov uniform
topology on $C(K, \mathcal{P}(\mathbb{R}))$ for compact parameter spaces $K$ on top of the
canonical probability-measure moment-determinacy API in
`PaperLib.Probability.Moments.CarlemanWeakConvergence` and
`PaperLib.Probability.Moments.StieltjesCarleman`, factors the finite-measure
`MeasureTheory.IsMomentDeterminateOn` interface onto `ProbabilityTheory.IsMomentDeterminateOn` and
`ProbabilityTheory.IsStieltjesMomentDeterminate`, and bridges it to TauCeti's canonical
`MeasureTheory.Measure.IsMomentDeterminate` (`TauCeti.Probability.Moments.Determinacy`) and
method of moments (`TauCeti.Probability.Moments.WeakConvergence`).

## Main declarations

- **Canonical process-level method of moments on $C(K, \mathcal{P}(\mathbb{R}))$**:
  `ProbabilityTheory.continuous_of_continuous_moments_of_isMomentDeterminateOn`,
  `ProbabilityTheory.continuous_levyProkhorov_of_continuous_moments`,
  `ProbabilityTheory.tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments`,
  `ProbabilityTheory.exists_finset_moment_bound_levyProkhorov`,
  `ProbabilityTheory.tendsto_measure_sup_levyProkhorov_of_moments`,
  `ProbabilityTheory.tendsto_measureReal_sup_levyProkhorov_of_moments`,
  `ProbabilityTheory.tendstoInMeasure_continuousMap_levyProkhorov_of_moments`.
- **Finite-measure determinacy bridge**: `MeasureTheory.IsMomentDeterminateOn`,
  `MeasureTheory.isMomentDeterminateOn_coe_iff`,
  `MeasureTheory.isMomentDeterminate_iff_isMomentDeterminateOn_univ`,
  `MeasureTheory.isMomentDeterminate_coe_iff`,
  `MeasureTheory.isMomentDeterminateOn_Ici_coe_iff`,
  `MeasureTheory.Measure.IsMomentDeterminate.isMomentDeterminateOn`,
  `MeasureTheory.isMomentDeterminate_dirac`,
  `MeasureTheory.isMomentDeterminate_dirac_one`,
  `MeasureTheory.isMomentDeterminateOn_Ici_dirac_one`,
  `MeasureTheory.exists_isProbabilityMeasure_not_isMomentDeterminate`,
  `MeasureTheory.exists_isProbabilityMeasure_not_isMomentDeterminateOn_Ici`.
- **Finite-measure Carleman criteria**: `MeasureTheory.isMomentDeterminate_of_carleman`,
  `MeasureTheory.isMomentDeterminate_of_not_summable_rpow`,
  `MeasureTheory.isMomentDeterminateOn_Ici_of_stieltjesCarleman`,
  `MeasureTheory.isMomentDeterminateOn_Ici_of_not_summable_rpow`.
- **Measure-space method-of-moments wrappers**:
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn`,
  `MeasureTheory.ProbabilityMeasure.exists_integral_pow_eq_of_tendsto_integral_pow`,
  `MeasureTheory.ProbabilityMeasure.exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman`,
  `MeasureTheory.ProbabilityMeasure.continuous_of_continuous_moments_of_isMomentDeterminateOn`,
  `MeasureTheory.ProbabilityMeasure.continuous_levyProkhorov_of_continuous_moments`,
  `MeasureTheory.ProbabilityMeasure.tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments`,
  `MeasureTheory.ProbabilityMeasure.exists_finset_moment_bound_levyProkhorov`,
  `MeasureTheory.ProbabilityMeasure.tendsto_measure_sup_levyProkhorov_of_moments`,
  `MeasureTheory.ProbabilityMeasure.tendsto_measureReal_sup_levyProkhorov_of_moments`,
  `MeasureTheory.ProbabilityMeasure.tendstoInMeasure_continuousMap_levyProkhorov_of_moments`.

## References

* T. Carleman, *Les fonctions quasi-analytiques*, Gauthier–Villars (1926).
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999).
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer (2017).
* Hoang Dung Trinh, Khanh Duy Trinh, *Beta Laguerre processes in a high temperature regime*,
  arXiv:2004.14613 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ## Section 1: Process-Level Method of Moments on `C(K, LevyProkhorov (ProbabilityMeasure ℝ))` -/

namespace ProbabilityTheory

section ProcessLevelMethodOfMoments

/-- **Continuity of a measure-valued curve from continuity of its moments**: if $s \subseteq
\mathbb{R}$ is closed, every $\mu(t)$ is moment-determinate on $s$, and each moment curve
$t \mapsto \int x^k \, d\mu(t)$ is continuous on a topological space $K$, then $\mu$ is continuous
in the weak topology on `ProbabilityMeasure ℝ`. -/
theorem continuous_of_continuous_moments_of_isMomentDeterminateOn
    {K : Type*} [TopologicalSpace K] {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ}
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t))
    (hcont : ∀ k : ℕ, Continuous (fun t : K ↦ ∫ x, x ^ k ∂(μ t : Measure ℝ))) :
    Continuous μ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  exact tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn hs
    (Eventually.of_forall fun t ↦ (hdet t).measure_compl_eq_zero) (hdet t₀)
    (fun k ↦ Eventually.of_forall fun t ↦ (hdet t).integrable_pow k)
    (fun k ↦ (hcont k).continuousAt)

/-- **Continuity in the Lévy–Prokhorov metric from continuity of moments**: under the hypotheses of
`continuous_of_continuous_moments_of_isMomentDeterminateOn`, the curve
$t \mapsto \mathrm{LevyProkhorov.ofMeasure}(\mu(t))$ is continuous. -/
theorem continuous_levyProkhorov_of_continuous_moments
    {K : Type*} [TopologicalSpace K] {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ}
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t))
    (hcont : ∀ k : ℕ, Continuous (fun t : K ↦ ∫ x, x ^ k ∂(μ t : Measure ℝ))) :
    Continuous (fun t : K ↦ LevyProkhorov.ofMeasure (μ t)) :=
  LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
    (continuous_of_continuous_moments_of_isMomentDeterminateOn hs hdet hcont)

/-- **Deterministic process-level method of moments on a compact space $K$**: if $s \subseteq
\mathbb{R}$ is closed, each limiting marginal $\mu(t)$ is moment-determinate on $s$ with continuous
moment curves $m(k)$, and the moments of $\mu_i(t)$ converge uniformly on $K$ to $m(k)$ along a
filter $l$, then $\mu$ is continuous and $\mu_i \to \mu$ uniformly on $K$ in the Lévy–Prokhorov
metric. -/
theorem tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → K → ProbabilityMeasure ℝ} {μ : K → ProbabilityMeasure ℝ} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hμs_supp : ∀ᶠ i in l, ∀ t : K, (μs i t : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) (μs i t : Measure ℝ))
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂(μ t : Measure ℝ) = m k t)
    (hunif : ∀ k : ℕ,
      TendstoUniformly (fun i t ↦ ∫ x, x ^ k ∂(μs i t : Measure ℝ)) (m k) l) :
    Continuous μ ∧
      TendstoUniformly (fun i t ↦ LevyProkhorov.ofMeasure (μs i t))
        (fun t ↦ LevyProkhorov.ofMeasure (μ t)) l := by
  classical
  have hμ_cont : Continuous μ :=
    continuous_of_continuous_moments_of_isMomentDeterminateOn hs hdet fun k ↦ by
      simpa only [hμ_mom k] using hm_cont k
  refine ⟨hμ_cont, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ i in l,
      ∃ t : K, ε ≤ dist (LevyProkhorov.ofMeasure (μ t)) (LevyProkhorov.ofMeasure (μs i t)) := by
    rw [Filter.Frequently]
    intro hev
    exact hnot (hev.mono fun i hi t ↦ lt_of_not_ge fun hge ↦ hi ⟨t, hge⟩)
  let A : Set ι :=
    {i | ∃ t : K, ε ≤ dist (LevyProkhorov.ofMeasure (μ t)) (LevyProkhorov.ofMeasure (μs i t))}
  have hne : NeBot (l ⊓ 𝓟 A) := by
    rw [Filter.inf_principal_neBot_iff]
    intro B hB
    have hfre := hfreq.and_eventually hB
    rcases hfre.exists with ⟨i, hiA, hiB⟩
    exact ⟨i, hiB, hiA⟩
  obtain ⟨t_def⟩ : Nonempty K := by
    rcases hfreq.exists with ⟨_, t, _⟩
    exact ⟨t⟩
  let tOf : ι → K := fun i ↦ if h : i ∈ A then Classical.choose h else t_def
  obtain ⟨U, hU_le⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 A)
  have hU_l : (U : Filter ι) ≤ l := hU_le.trans inf_le_left
  have hU_A : ∀ᶠ i in (U : Filter ι), i ∈ A :=
    hU_le (Filter.mem_inf_of_right (Filter.mem_principal_self A))
  have hU_ge : ∀ᶠ i in (U : Filter ι),
      ε ≤ dist (LevyProkhorov.ofMeasure (μ (tOf i))) (LevyProkhorov.ofMeasure (μs i (tOf i))) :=
    hU_A.mono fun i hi ↦ by
      simp only [tOf, dite_eq_left hi]
      exact Classical.choose_spec hi
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.ultrafilter_le_nhds (U.map tOf) (by simp)
  have ht_tend : Tendsto tOf (U : Filter ι) (𝓝 t₀) := ht₀
  have hmom_U (k : ℕ) :
      Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) (U : Filter ι)
        (𝓝 (∫ x, x ^ k ∂(μ t₀ : Measure ℝ))) := by
    rw [hμ_mom k t₀, Metric.tendsto_nhds]
    intro η hη
    have h1 : ∀ᶠ i in (U : Filter ι),
        dist (m k (tOf i)) (∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) < η / 2 :=
      ((Metric.tendstoUniformly_iff.mp (hunif k) (η / 2) (half_pos hη)).filter_mono hU_l).mono
        fun i hi ↦ hi (tOf i)
    have h2 : ∀ᶠ i in (U : Filter ι), dist (m k (tOf i)) (m k t₀) < η / 2 :=
      Metric.tendsto_nhds.mp (((hm_cont k).tendsto t₀).comp ht_tend) (η / 2) (half_pos hη)
    filter_upwards [h1, h2] with i hi1 hi2
    calc dist (∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) (m k t₀)
      _ ≤ dist (∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) (m k (tOf i)) +
            dist (m k (tOf i)) (m k t₀) := dist_triangle _ _ _
      _ = dist (m k (tOf i)) (∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) +
            dist (m k (tOf i)) (m k t₀) := by rw [dist_comm]
      _ < η / 2 + η / 2 := add_lt_add hi1 hi2
      _ = η := add_halves η
  have hweak_U : Tendsto (fun i ↦ μs i (tOf i)) (U : Filter ι) (𝓝 (μ t₀)) :=
    tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn hs
      ((hμs_supp.filter_mono hU_l).mono fun i hi ↦ hi (tOf i))
      (hdet t₀)
      (fun k ↦ ((hμs_int k).filter_mono hU_l).mono fun i hi ↦ hi (tOf i))
      hmom_U
  have hLP_cont : Continuous (fun t : K ↦ LevyProkhorov.ofMeasure (μ t)) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp hμ_cont
  have hdist_zero :
      Tendsto (fun i ↦ dist (LevyProkhorov.ofMeasure (μ (tOf i)))
        (LevyProkhorov.ofMeasure (μs i (tOf i)))) (U : Filter ι) (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μ (tOf i))) (U : Filter ι)
        (𝓝 (LevyProkhorov.ofMeasure (μ t₀))) := (hLP_cont.tendsto t₀).comp ht_tend
    have h2 : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μs i (tOf i))) (U : Filter ι)
        (𝓝 (LevyProkhorov.ofMeasure (μ t₀))) :=
      (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto (μ t₀)).comp hweak_U
    simpa only [dist_self] using h1.dist h2
  have hU_lt : ∀ᶠ i in (U : Filter ι),
      dist (LevyProkhorov.ofMeasure (μ (tOf i))) (LevyProkhorov.ofMeasure (μs i (tOf i))) < ε :=
    hdist_zero.eventually (gt_mem_nhds hε)
  rcases (hU_ge.and hU_lt).exists with ⟨_, hge, hlt⟩
  exact not_lt_of_ge hge hlt

/-- **Finite-moment Lévy–Prokhorov neighborhood lemma on a compact space $K$**: under the
hypotheses of `tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments`, for every
$\varepsilon > 0$ there exist $K_0 \in \mathbb{N}$ and $\delta > 0$ such that any curve
$\nu : K \to \mathcal{P}(\mathbb{R})$ supported on $s$ with integrable moments within $\delta$ of
$m(k)$ uniformly on $K$ for all $k \le K_0$ lies within $\varepsilon$ of $\mu$ uniformly on $K$ in
the Lévy–Prokhorov metric. -/
theorem exists_finset_moment_bound_levyProkhorov
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂(μ t : Measure ℝ) = m k t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₀ : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ ν : K → ProbabilityMeasure ℝ,
        (∀ t : K, (ν t : Measure ℝ) sᶜ = 0) →
        (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) (ν t : Measure ℝ)) →
        (∀ k ≤ K₀, ∀ t : K, |∫ x, x ^ k ∂(ν t : Measure ℝ) - m k t| < δ) →
        ∀ t : K, dist (LevyProkhorov.ofMeasure (ν t)) (LevyProkhorov.ofMeasure (μ t)) < ε := by
  by_contra hnot
  push Not at hnot
  have hbad (n : ℕ) : ∃ ν : K → ProbabilityMeasure ℝ,
      (∀ t : K, (ν t : Measure ℝ) sᶜ = 0) ∧
      (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) (ν t : Measure ℝ)) ∧
      (∀ k ≤ n, ∀ t : K, |∫ x, x ^ k ∂(ν t : Measure ℝ) - m k t| < 1 / ((n : ℝ) + 1)) ∧
      ∃ t : K, ε ≤ dist (LevyProkhorov.ofMeasure (ν t)) (LevyProkhorov.ofMeasure (μ t)) :=
    hnot n (1 / ((n : ℝ) + 1)) (by positivity)
  choose ν hν_supp hν_int hν_close hν_far using hbad
  have hunif (k : ℕ) :
      TendstoUniformly (fun n t ↦ ∫ x, x ^ k ∂(ν n t : Measure ℝ)) (m k) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    filter_upwards [eventually_ge_atTop (max k N)] with n hn t
    have hkn : k ≤ n := (le_max_left k N).trans hn
    have hNn : N ≤ n := (le_max_right k N).trans hn
    have hlt : 1 / ((n : ℝ) + 1) < η := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 / η < (n : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hNn.trans (Nat.le_succ n)))
      have h2 := (div_lt_iff₀ hη).mp h1
      linarith
    rw [Real.dist_eq, abs_sub_comm]
    exact (hν_close n k hkn t).trans hlt
  have hLP_unif := (tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments hs hm_cont
    (Eventually.of_forall hν_supp) (fun k ↦ Eventually.of_forall fun n ↦ hν_int n k)
    hdet hμ_mom hunif).2
  have hev := Metric.tendstoUniformly_iff.mp hLP_unif ε hε
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨t, ht⟩ := hν_far n
  exact not_lt_of_ge ht (by rw [dist_comm]; exact hn t)

/-- **Probabilistic process-level method of moments on varying measure spaces** (`ℝ≥0∞`-measure
version): if random continuous measure-valued processes $\mu_i(\omega) \in
C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$ on $(\Omega_i, P_i)$ are eventually
$P_i$-a.e. supported on a closed set $s$ with all polynomial moments integrable, and for every
$k \in \mathbb{N}$ the uniform moment deviation on $K$ converges to $0$ in $P_i$-measure, then the
uniform Lévy–Prokhorov distance $\mathrm{edist}(\mu_i(\omega), \mu)$ converges to $0$ in
$P_i$-measure. -/
theorem tendsto_measure_sup_levyProkhorov_of_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t).toMeasure)
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ∀ i, Ω i → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hmom : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ P i {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ P i {ω | ENNReal.ofReal ε ≤ edist (μs i ω) μ}) l (𝓝 0) := by
  obtain ⟨K₀, δ, hδ, hbound⟩ := exists_finset_moment_bound_levyProkhorov hs hm_cont
    (μ := fun t ↦ (μ t).toMeasure) hdet hμ_mom hε
  have hsum_zero : Tendsto (fun i ↦ ∑ k ∈ Finset.range (K₀ + 1), P i {ω | ENNReal.ofReal δ ≤
      ⨆ t : K, ENNReal.ofReal
        |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (K₀ + 1)) fun k _ ↦ hmom k δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hμs_supp, hμs_int] with i hsupp hint
  let N : Set (Ω i) :=
    {ω | ¬ ((∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0) ∧
      (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ)))}
  have hN : P i N = 0 := by
    have hae := hsupp.and hint
    rwa [ae_iff] at hae
  have hsub : {ω : Ω i | ENNReal.ofReal ε ≤ edist (μs i ω) μ} ⊆
      N ∪ ⋃ k ∈ Finset.range (K₀ + 1), {ω : Ω i | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|} := by
    intro ω hω
    by_cases hgood : (∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0) ∧
        (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    · refine Or.inr ?_
      have hdist_ge : ε ≤ dist (μs i ω) μ := by
        simp only [mem_ofPred_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hω
        exact hω
      have hnot_all : ¬ ∀ k ≤ K₀, ∀ t : K,
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t| < δ := by
        intro hall
        have hlt_all : ∀ t : K, dist (μs i ω t) (μ t) < ε :=
          hbound (fun t ↦ (μs i ω t).toMeasure) hgood.1 hgood.2 hall
        have hlt_sup : dist (μs i ω) μ < ε := (ContinuousMap.dist_lt_iff hε).mpr hlt_all
        exact not_lt_of_ge hdist_ge hlt_sup
      push Not at hnot_all
      obtain ⟨k, hk, t, ht⟩ := hnot_all
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
      exact (ENNReal.ofReal_le_ofReal ht).trans (le_iSup (fun t' : K ↦
        ENNReal.ofReal |∫ x, x ^ k ∂((μs i ω t').toMeasure : Measure ℝ) - m k t'|) t)
    · exact Or.inl hgood
  calc P i {ω | ENNReal.ofReal ε ≤ edist (μs i ω) μ}
    _ ≤ P i (N ∪ ⋃ k ∈ Finset.range (K₀ + 1), {ω : Ω i | ENNReal.ofReal δ ≤
          ⨆ t : K, ENNReal.ofReal
            |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) := measure_mono hsub
    _ ≤ P i N + P i (⋃ k ∈ Finset.range (K₀ + 1), {ω : Ω i | ENNReal.ofReal δ ≤
          ⨆ t : K, ENNReal.ofReal
            |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) := measure_union_le _ _
    _ ≤ ∑ k ∈ Finset.range (K₀ + 1), P i {ω : Ω i | ENNReal.ofReal δ ≤
          ⨆ t : K, ENNReal.ofReal
            |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|} := by
        rw [hN, zero_add]
        exact measure_biUnion_finset_le _ _

/-- **Probabilistic process-level method of moments on varying finite-measure spaces**
(`Measure.real` and `dist` version). -/
theorem tendsto_measureReal_sup_levyProkhorov_of_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)]
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t).toMeasure)
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ∀ i, Ω i → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hmom : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ (P i).real {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (μs i ω) μ}) l (𝓝 0) := by
  have hmom_enn : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ P i {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0) := fun k δ hδ ↦ by
    have h := hmom k δ hδ
    simp_rw [measureReal_def,
      ENNReal.tendsto_toReal_zero_iff (fun i ↦ measure_ne_top (P i) _)] at h
    exact h
  have htend := tendsto_measure_sup_levyProkhorov_of_moments hs hm_cont hdet hμ_mom
    hμs_supp hμs_int hmom_enn hε
  have hset (i : ι) : {ω : Ω i | ε ≤ dist (μs i ω) μ} =
      {ω : Ω i | ENNReal.ofReal ε ≤ edist (μs i ω) μ} := by
    ext ω
    simp only [mem_ofPred_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  simp_rw [hset, measureReal_def,
    ENNReal.tendsto_toReal_zero_iff (fun i ↦ measure_ne_top (P i) _)]
  exact htend

/-- **Process-level method of moments in `MeasureTheory.TendstoInMeasure`**: on a fixed measure
space $(\Omega, P)$, if continuous measure-valued processes
$\mu_i : \Omega \to C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$ are eventually $P$-a.e.
supported on a closed set $s$ with all polynomial moments integrable and each continuous moment
process $M_k(i) : \Omega \to C(K, \mathbb{R})$ converges in $P$-measure to
$m_k \in C(K, \mathbb{R})$ along $l$, then $\mu_i \to \mu$ in $P$-measure in
$C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$. -/
theorem tendstoInMeasure_continuousMap_levyProkhorov_of_moments
    {ι K Ω : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → C(K, ℝ)}
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t).toMeasure)
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ι → Ω → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    {M : ℕ → ι → Ω → C(K, ℝ)}
    (hM : ∀ k i ω t, M k i ω t = ∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ))
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂P, ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hM_tend : ∀ k : ℕ, TendstoInMeasure P (M k) l (fun _ ↦ m k)) :
    TendstoInMeasure P μs l (fun _ ↦ μ) := by
  refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hmom : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ P {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0) := fun k δ hδ ↦ by
    have h := hM_tend k (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    have hset (i : ι) : {ω : Ω | ENNReal.ofReal δ ≤ edist (M k i ω) (m k)} =
        {ω : Ω | ENNReal.ofReal δ ≤
          ⨆ t : K, ENNReal.ofReal
            |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [ContinuousMap.edist_eq_iSup]
      simp_rw [edist_dist, Real.dist_eq, hM]
    simpa only [hset] using h
  have htend := tendsto_measure_sup_levyProkhorov_of_moments (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    hs (fun k ↦ (m k).continuous) hdet hμ_mom hμs_supp hμs_int hmom hεr
  simpa only [ENNReal.ofReal_toReal hε_top] using htend

end ProcessLevelMethodOfMoments

end ProbabilityTheory

/-! ## Section 2: Finite-Measure Moment Determinacy Bridge onto `ProbabilityTheory` -/

namespace MeasureTheory

section MomentDeterminacy

/-- A Borel measure $\mu$ on $\mathbb{R}$ is *moment-determinate on $s \subseteq \mathbb{R}$* if
$\mu$ is finite and, whenever $\mu \ne 0$, its normalized probability measure
$(\mu(\mathbb{R}))^{-1} \mu$ satisfies `ProbabilityTheory.IsMomentDeterminateOn s`. Equivalently
(see `isMomentDeterminateOn_iff`), $\mu$ is a finite measure supported on $s$ with all polynomial
moments integrable that is uniquely determined among all such finite measures by its moments. -/
@[expose] def IsMomentDeterminateOn (s : Set ℝ) (μ : Measure ℝ) : Prop :=
  ∃ (hfin : IsFiniteMeasure μ), ∀ (hμ : μ ≠ 0),
    ProbabilityTheory.IsMomentDeterminateOn s
      ⟨(μ Set.univ)⁻¹ • μ, ⟨by
        simp [ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp hμ)
          hfin.measure_univ_lt_top.ne]⟩⟩

private lemma integrable_smul_measure_iff {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤)
    {μ : Measure ℝ} {f : ℝ → ℝ} :
    Integrable f (c • μ) ↔ Integrable f μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_measure hc_top⟩
  have hinv_top : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
  have h1 := h.smul_measure hinv_top
  rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hc_top, one_smul] at h1

theorem isMomentDeterminateOn_iff {s : Set ℝ} {μ : Measure ℝ} :
    IsMomentDeterminateOn s μ ↔
      IsFiniteMeasure μ ∧ μ sᶜ = 0 ∧ (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
        ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν sᶜ = 0 →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) →
          (∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) → ν = μ := by
  constructor
  · rintro ⟨hfin, hdet⟩
    by_cases hμ0 : μ = 0
    · subst hμ0
      refine ⟨hfin, by simp, fun _ ↦ integrable_zero_measure, fun ν hνfin _ _ hmom ↦ ?_⟩
      have h0 := hmom 0
      simp only [pow_zero, integral_const, smul_eq_mul, mul_one, measureReal_def,
        FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at h0
      rw [← Measure.measure_univ_eq_zero, ← ENNReal.ofReal_toReal hνfin.measure_univ_lt_top.ne, h0,
        ENNReal.ofReal_zero]
    · have hc0 : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ0
      have hc_top : μ Set.univ ≠ ⊤ := hfin.measure_univ_lt_top.ne
      have hcinv0 : (μ Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hc_top
      have hcinv_top : (μ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
      have hp := hdet hμ0
      refine ⟨hfin, ?_, fun k ↦ ?_, fun ν hνfin hνs hν_int hmom ↦ ?_⟩
      · have hs0 : (μ Set.univ)⁻¹ * μ sᶜ = 0 := by simpa using hp.measure_compl_eq_zero
        exact (mul_eq_zero.mp hs0).resolve_left hcinv0
      · exact (integrable_smul_measure_iff hcinv0 hcinv_top).mp (hp.integrable_pow k)
      · have h0 := hmom 0
        simp only [pow_zero, integral_const, smul_eq_mul, mul_one, measureReal_def] at h0
        have hν_univ : ν Set.univ = μ Set.univ := by
          rw [← ENNReal.ofReal_toReal hνfin.measure_univ_lt_top.ne,
            ← ENNReal.ofReal_toReal hc_top, h0]
        let νp : ProbabilityMeasure ℝ :=
          ⟨(μ Set.univ)⁻¹ • ν, ⟨by simp [hν_univ, ENNReal.inv_mul_cancel hc0 hc_top]⟩⟩
        have heq_p := hp.eq_of_forall_integral_pow_eq (ν := νp)
          (by simp [νp, hνs]) fun k ↦ by
            refine ⟨(integrable_smul_measure_iff hcinv0 hcinv_top).mpr (hν_int k), ?_⟩
            change ∫ x : ℝ, x ^ k ∂((μ Set.univ)⁻¹ • ν) = ∫ x : ℝ, x ^ k ∂((μ Set.univ)⁻¹ • μ)
            rw [integral_smul_measure, integral_smul_measure, hmom k]
        have hsmul : (μ Set.univ)⁻¹ • ν = (μ Set.univ)⁻¹ • μ := congrArg Subtype.val heq_p
        calc ν = (μ Set.univ) • ((μ Set.univ)⁻¹ • ν) := by
              rw [smul_smul, ENNReal.mul_inv_cancel hc0 hc_top, one_smul]
          _ = (μ Set.univ) • ((μ Set.univ)⁻¹ • μ) := by rw [hsmul]
          _ = μ := by rw [smul_smul, ENNReal.mul_inv_cancel hc0 hc_top, one_smul]
  · rintro ⟨hfin, hμs, hμ_int, huniq⟩
    refine ⟨hfin, fun hμ0 ↦ ?_⟩
    have hc0 : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ0
    have hc_top : μ Set.univ ≠ ⊤ := hfin.measure_univ_lt_top.ne
    have hcinv_top : (μ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
    have hcr_pos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hc0 hc_top
    refine ⟨by simp [hμs], fun k ↦ (hμ_int k).smul_measure hcinv_top, fun νp hνs hν ↦ ?_⟩
    let ν : Measure ℝ := (μ Set.univ) • (νp : Measure ℝ)
    have hνfin : IsFiniteMeasure ν := ⟨by simp [ν, hfin.measure_univ_lt_top]⟩
    have hν_eq : ν = μ := huniq ν hνfin (by simp [ν, hνs])
      (fun k ↦ (hν k).1.smul_measure hc_top) fun k ↦ by
        have hk := (hν k).2
        change ∫ x : ℝ, x ^ k ∂(νp : Measure ℝ) = ∫ x : ℝ, x ^ k ∂((μ Set.univ)⁻¹ • μ) at hk
        rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv] at hk
        change ∫ x : ℝ, x ^ k ∂((μ Set.univ) • (νp : Measure ℝ)) = _
        rw [integral_smul_measure, smul_eq_mul, hk, ← mul_assoc,
          mul_inv_cancel₀ hcr_pos.ne', one_mul]
    apply ProbabilityMeasure.toMeasure_injective
    change (νp : Measure ℝ) = (μ Set.univ)⁻¹ • μ
    calc (νp : Measure ℝ) = (μ Set.univ)⁻¹ • ((μ Set.univ) • (νp : Measure ℝ)) := by
          rw [smul_smul, ENNReal.inv_mul_cancel hc0 hc_top, one_smul]
      _ = (μ Set.univ)⁻¹ • μ := by dsimp only [ν] at hν_eq; rw [hν_eq]

/-- Propositional equality characterization of `MeasureTheory.IsMomentDeterminateOn`. -/
lemma isMomentDeterminateOn_def (s : Set ℝ) (μ : Measure ℝ) :
    IsMomentDeterminateOn s μ =
      (IsFiniteMeasure μ ∧ μ sᶜ = 0 ∧ (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
        ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν sᶜ = 0 →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) →
          (∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) → ν = μ) :=
  propext isMomentDeterminateOn_iff

/-- Bridge between `MeasureTheory.IsMomentDeterminateOn` on a coerced probability measure and
`ProbabilityTheory.IsMomentDeterminateOn`. -/
theorem isMomentDeterminateOn_coe_iff {s : Set ℝ} {μ : ProbabilityMeasure ℝ} :
    IsMomentDeterminateOn s (μ : Measure ℝ) ↔ ProbabilityTheory.IsMomentDeterminateOn s μ := by
  have hne : (μ : Measure ℝ) ≠ 0 := by
    intro h0
    have h1 : (μ : Measure ℝ) Set.univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  have hnorm :
      (⟨((μ : Measure ℝ) Set.univ)⁻¹ • (μ : Measure ℝ), ⟨by simp⟩⟩ : ProbabilityMeasure ℝ) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp
  refine ⟨fun ⟨_, hdet⟩ ↦ hnorm ▸ hdet hne, fun hdet ↦ ⟨inferInstance, fun _ ↦ hnorm.symm ▸ hdet⟩⟩

theorem IsMomentDeterminateOn.isFiniteMeasure {s : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminateOn s μ) : IsFiniteMeasure μ := hμ.1

theorem IsMomentDeterminateOn.measure_compl_eq_zero {s : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminateOn s μ) : μ sᶜ = 0 := (isMomentDeterminateOn_iff.mp hμ).2.1

theorem IsMomentDeterminateOn.integrable_pow {s : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminateOn s μ) (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ :=
  (isMomentDeterminateOn_iff.mp hμ).2.2.1 k

theorem IsMomentDeterminateOn.eq_of_forall_integral_pow_eq {s : Set ℝ} {μ ν : Measure ℝ}
    (hμ : IsMomentDeterminateOn s μ) [IsFiniteMeasure ν] (hνs : ν sᶜ = 0)
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) : ν = μ :=
  (isMomentDeterminateOn_iff.mp hμ).2.2.2 ν ‹IsFiniteMeasure ν› hνs hν_int hmom

/-- Moment determinacy transfers to any smaller support set carrying full $\mu$-measure. -/
theorem IsMomentDeterminateOn.mono {s t : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminateOn t μ) (hst : s ⊆ t) (hμs : μ sᶜ = 0) :
    IsMomentDeterminateOn s μ :=
  ⟨hμ.1, fun h0 ↦ (hμ.2 h0).mono hst (by simp [hμs])⟩

/-- For a probability measure $\mu$ supported on $s$ with all polynomial moments integrable,
uniqueness among probability measures supported on $s$ implies `IsMomentDeterminateOn s μ`. -/
theorem IsMomentDeterminateOn.of_probabilityMeasure {s : Set ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμs : μ sᶜ = 0)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (huniq : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν sᶜ = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) →
      (∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) → ν = μ) :
    IsMomentDeterminateOn s μ := by
  let μp : ProbabilityMeasure ℝ := ⟨μ, ‹IsProbabilityMeasure μ›⟩
  exact isMomentDeterminateOn_coe_iff (μ := μp).mpr
    ⟨hμs, hμ_int, fun ν hνs hν ↦ ProbabilityMeasure.toMeasure_injective
      (huniq (ν : Measure ℝ) inferInstance hνs (fun k ↦ (hν k).1) (fun k ↦ (hν k).2))⟩

/-- Equivalence between `MeasureTheory.Measure.IsMomentDeterminate` and
`MeasureTheory.IsMomentDeterminateOn Set.univ`. -/
theorem isMomentDeterminate_iff_isMomentDeterminateOn_univ {μ : Measure ℝ} :
    μ.IsMomentDeterminate ↔ IsMomentDeterminateOn Set.univ μ := by
  constructor
  · intro h
    refine isMomentDeterminateOn_iff.mpr ⟨h.isFiniteMeasure, by simp, h.integrable_pow,
      fun ν _ _ hν_int hmom ↦ h.eq_of_forall_integral_pow_eq hν_int hmom⟩
  · intro h
    refine ⟨h.integrable_pow, fun {ν} hν_int hmom ↦ ?_⟩
    have : IsFiniteMeasure ν := by simpa [integrable_const_iff] using hν_int 0
    exact h.eq_of_forall_integral_pow_eq (by simp) hν_int hmom

/-- Bridge between `MeasureTheory.Measure.IsMomentDeterminate` on a coerced probability measure and
`ProbabilityTheory.IsMomentDeterminate`. -/
theorem isMomentDeterminate_coe_iff {μ : ProbabilityMeasure ℝ} :
    (μ : Measure ℝ).IsMomentDeterminate ↔ ProbabilityTheory.IsMomentDeterminate μ :=
  isMomentDeterminate_iff_isMomentDeterminateOn_univ.trans <|
    isMomentDeterminateOn_coe_iff.trans
      ProbabilityTheory.isMomentDeterminate_iff_isMomentDeterminateOn_univ.symm

/-- Bridge between `MeasureTheory.IsMomentDeterminateOn (Set.Ici 0)` on a coerced probability
measure and `ProbabilityTheory.IsStieltjesMomentDeterminate`. -/
theorem isMomentDeterminateOn_Ici_coe_iff {μ : ProbabilityMeasure ℝ} :
    IsMomentDeterminateOn (Set.Ici (0 : ℝ)) (μ : Measure ℝ) ↔
      ProbabilityTheory.IsStieltjesMomentDeterminate μ :=
  isMomentDeterminateOn_coe_iff.trans
    ProbabilityTheory.isStieltjesMomentDeterminate_iff_isMomentDeterminateOn_Ici.symm

theorem Measure.IsMomentDeterminate.isMomentDeterminateOn {s : Set ℝ} {μ : Measure ℝ}
    (hμ : μ.IsMomentDeterminate) (hμs : μ sᶜ = 0) : IsMomentDeterminateOn s μ :=
  (isMomentDeterminate_iff_isMomentDeterminateOn_univ.mp hμ).mono (subset_univ s) hμs

/-- Every Dirac probability measure `Measure.dirac a` on $\mathbb{R}$ is moment-determinate. -/
theorem isMomentDeterminate_dirac (a : ℝ) : (Measure.dirac a).IsMomentDeterminate :=
  .of_isCompact_of_measure_compl_eq_zero (K := {a}) isCompact_singleton (by simp)

/-- The Dirac probability measure at $1$ is moment-determinate on $\mathbb{R}$. -/
theorem isMomentDeterminate_dirac_one : (Measure.dirac (1 : ℝ)).IsMomentDeterminate :=
  isMomentDeterminate_dirac 1

/-- The Dirac probability measure at $1$ is moment-determinate on $[0, \infty)$. -/
theorem isMomentDeterminateOn_Ici_dirac_one :
    IsMomentDeterminateOn (Set.Ici (0 : ℝ)) (Measure.dirac (1 : ℝ)) :=
  isMomentDeterminate_dirac_one.isMomentDeterminateOn (by
    rw [Measure.dirac_apply' _ isClosed_Ici.isOpen_compl.measurableSet]
    simp)

/-- There exists a Borel probability measure supported on $[0, \infty)$ with all polynomial
moments integrable that is not moment-determinate on $[0, \infty)$ (realized by the standard
log-normal law). -/
theorem exists_isProbabilityMeasure_not_isMomentDeterminateOn_Ici :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
      ¬ IsMomentDeterminateOn (Set.Ici (0 : ℝ)) μ := by
  obtain ⟨μ, hsupp, hint, hnot⟩ :=
    ProbabilityTheory.exists_integrable_pow_not_isStieltjesMomentDeterminate
  exact ⟨(μ : Measure ℝ), inferInstance, hsupp, hint,
    fun hdet ↦ hnot (isMomentDeterminateOn_Ici_coe_iff.mp hdet)⟩

/-- There exists a Borel probability measure on $\mathbb{R}$ with all polynomial moments
integrable that is not moment-determinate (realized by the standard log-normal law via
Heyde's perturbation). -/
theorem exists_isProbabilityMeasure_not_isMomentDeterminate :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧ ¬ μ.IsMomentDeterminate := by
  obtain ⟨μ, hprob, hsupp, hint, hnot⟩ :=
    exists_isProbabilityMeasure_not_isMomentDeterminateOn_Ici
  exact ⟨μ, hprob, hint, fun hdet ↦
    hnot (hdet.isMomentDeterminateOn (by simpa only [compl_Ici] using hsupp))⟩

end MomentDeterminacy

/-! ## Section 3: Finite-Measure Univariate Carleman Determinacy (Hamburger and Stieltjes) -/

section CarlemanDeterminacy

/-- **Univariate Carleman's theorem (Hamburger moment problem on $\mathbb{R}$)**: if $\mu$ is a
finite Borel measure on $\mathbb{R}$ with all polynomial moments integrable and
`ProbabilityTheory.SatisfiesCarlemanSeries (fun n ↦ Real.sqrt (∫ x, x ^ (2 * n) ∂μ))`, then $\mu$
is moment-determinate on $\mathbb{R}$. -/
theorem isMomentDeterminate_of_carleman {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hcarl : ProbabilityTheory.SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂μ))) :
    μ.IsMomentDeterminate := by
  refine isMomentDeterminate_iff_isMomentDeterminateOn_univ.mpr ⟨‹IsFiniteMeasure μ›, fun hμ0 ↦ ?_⟩
  have hc0 : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ0
  have hc_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hcinv_top : (μ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
  have hcr_pos : 0 < ((μ Set.univ)⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hc_top) hcinv_top
  refine ProbabilityTheory.isMomentDeterminate_iff_isMomentDeterminateOn_univ.mp
    (ProbabilityTheory.isMomentDeterminate_of_carleman
      (fun k ↦ (hμ_int k).smul_measure hcinv_top) ?_)
  have heq : (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂((μ Set.univ)⁻¹ • μ))) =
      fun n : ℕ ↦ Real.sqrt ((μ Set.univ)⁻¹).toReal * Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂μ) := by
    ext n
    rw [integral_smul_measure, smul_eq_mul, Real.sqrt_mul hcr_pos.le]
  change ProbabilityTheory.SatisfiesCarlemanSeries
    (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂((μ Set.univ)⁻¹ • μ)))
  rw [heq]
  exact ProbabilityTheory.satisfiesCarlemanSeries_const_mul (Real.sqrt_pos.mpr hcr_pos) hcarl

/-- **Hamburger Carleman determinacy via divergent inverse-root series**: if $\mu$ is a finite
Borel measure on $\mathbb{R}$ with all polynomial moments integrable and
$\sum_{n=1}^\infty (\int x^{2n} \, d\mu)^{-1/(2n)} = \infty$, then $\mu$ is moment-determinate. -/
theorem isMomentDeterminate_of_not_summable_rpow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      (∫ x : ℝ, x ^ (2 * (n + 1)) ∂μ) ^ (-(1 : ℝ) / (2 * ((n : ℝ) + 1))))) :
    μ.IsMomentDeterminate := by
  refine isMomentDeterminate_of_carleman hμ_int (Or.inr ?_)
  have hterm : (fun n : ℕ ↦
      (Real.sqrt (∫ x : ℝ, x ^ (2 * (n + 1)) ∂μ)) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ (∫ x : ℝ, x ^ (2 * (n + 1)) ∂μ) ^ (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
    ext n
    have hnn : 0 ≤ ∫ x : ℝ, x ^ (2 * (n + 1)) ∂μ :=
      integral_nonneg fun x ↦ (even_two_mul (n + 1)).pow_nonneg x
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1
    field_simp
  rwa [hterm]

/-- **Univariate Carleman's theorem (Stieltjes moment problem on $[0, \infty)$)**: if $\mu$ is a
finite Borel measure on $\mathbb{R}$ with $\mu((-\infty, 0)) = 0$, all polynomial moments
integrable, and
`ProbabilityTheory.SatisfiesCarlemanSeries (fun k ↦ Real.sqrt (∫ x, x ^ k ∂μ))`, then $\mu$ is
moment-determinate on `Set.Ici 0`. -/
theorem isMomentDeterminateOn_Ici_of_stieltjesCarleman {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_supp : μ (Set.Iio 0) = 0)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hcarl : ProbabilityTheory.SatisfiesCarlemanSeries
      (fun k : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ k ∂μ))) :
    IsMomentDeterminateOn (Set.Ici (0 : ℝ)) μ := by
  refine ⟨‹IsFiniteMeasure μ›, fun hμ0 ↦ ?_⟩
  have hc0 : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ0
  have hc_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hcinv_top : (μ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
  have hcr_pos : 0 < ((μ Set.univ)⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hc_top) hcinv_top
  refine ProbabilityTheory.isStieltjesMomentDeterminate_iff_isMomentDeterminateOn_Ici.mp
    (ProbabilityTheory.isStieltjesMomentDeterminate_of_carleman
      (by simp [hμ_supp]) (fun k ↦ (hμ_int k).smul_measure hcinv_top) ?_)
  have heq : (fun k : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ k ∂((μ Set.univ)⁻¹ • μ))) =
      fun k : ℕ ↦ Real.sqrt ((μ Set.univ)⁻¹).toReal * Real.sqrt (∫ x : ℝ, x ^ k ∂μ) := by
    ext k
    rw [integral_smul_measure, smul_eq_mul, Real.sqrt_mul hcr_pos.le]
  change ProbabilityTheory.SatisfiesCarlemanSeries
    (fun k : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ k ∂((μ Set.univ)⁻¹ • μ)))
  rw [heq]
  exact ProbabilityTheory.satisfiesCarlemanSeries_const_mul (Real.sqrt_pos.mpr hcr_pos) hcarl

/-- **Stieltjes Carleman determinacy via divergent $m_k^{-1/(2k)}$ series**: if $\mu$ is a finite
Borel measure on $\mathbb{R}$ with $\mu((-\infty, 0)) = 0$, all polynomial moments integrable, and
$\sum_{k=1}^\infty (\int x^k \, d\mu)^{-1/(2k)} = \infty$, then $\mu$ is moment-determinate on
`Set.Ici 0`. -/
theorem isMomentDeterminateOn_Ici_of_not_summable_rpow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_supp : μ (Set.Iio 0) = 0)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hdiv : ¬ Summable (fun k : ℕ ↦
      (∫ x : ℝ, x ^ (k + 1) ∂μ) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))))) :
    IsMomentDeterminateOn (Set.Ici (0 : ℝ)) μ := by
  refine isMomentDeterminateOn_Ici_of_stieltjesCarleman hμ_supp hμ_int (Or.inr ?_)
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]; simpa [not_le, ← Iio_def] using hμ_supp
  have hterm : (fun k : ℕ ↦
      (Real.sqrt (∫ x : ℝ, x ^ (k + 1) ∂μ)) ^ (-(1 : ℝ) / ((k : ℝ) + 1))) =
      fun k : ℕ ↦ (∫ x : ℝ, x ^ (k + 1) ∂μ) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))) := by
    ext k
    have hnn : 0 ≤ ∫ x : ℝ, x ^ (k + 1) ∂μ :=
      integral_nonneg_of_ae (hae.mono fun x hx ↦ pow_nonneg hx (k + 1))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1
    field_simp
  rwa [hterm]

end CarlemanDeterminacy

/-! ## Section 4: `MeasureTheory.ProbabilityMeasure` Method-of-Moments Wrappers -/

namespace ProbabilityMeasure

section GeneralMethodOfMoments

/-- **General Method of Moments (Billingsley's Theorem 30.2 on a closed support set)**: if $s
\subseteq \mathbb{R}$ is closed, $\mu$ is moment-determinate on $s$, and probability measures
$\mu_i$ eventually supported on $s$ have all polynomial moments eventually integrable and
converging to the moments of $\mu$ along a filter $l$, then $\mu_i \to \mu$ weakly along $l$. -/
theorem tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn
    {ι : Type*} {l : Filter ι} {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) sᶜ = 0)
    (hdet : IsMomentDeterminateOn s (μ : Measure ℝ))
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) :=
  ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn hs hμs_supp
    (isMomentDeterminateOn_coe_iff.mp hdet) hμs_int hμs_lim

/-- **Existence of a limiting probability measure realizing converging moments**: if $s \subseteq
\mathbb{R}$ is closed and probability measures $\mu_i$ eventually supported on $s$ have all
polynomial moments eventually integrable and converging along a nontrivial filter $l$ to $m(k)$,
then there exists a probability measure $\mu$ supported on $s$ with all moments integrable and
equal to $m(k)$. -/
theorem exists_integral_pow_eq_of_tendsto_integral_pow
    {ι : Type*} {l : Filter ι} [NeBot l] {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (m k))) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) sᶜ = 0 ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) ∧
        ∫ x, x ^ k ∂(μ : Measure ℝ) = m k :=
  ProbabilityTheory.exists_integral_pow_eq_of_tendsto_integral_pow hs hμs_supp hμs_int hμs_lim

/-- **Existence, Stieltjes Carleman determinacy, and weak convergence from converging nonnegative
moments**: if probability measures $\mu_i$ eventually supported on $[0, \infty)$ have moments
converging along a nontrivial filter $l$ to $m(k)$ satisfying Stieltjes' Carleman condition, then
there exists a unique moment-determinate limit probability measure $\mu$ on $[0, \infty)$ realizing
$m$ with $\mu_i \to \mu$ weakly. -/
theorem exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μs : ι → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) (Set.Iio 0) = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (m k)))
    (hcarl : ProbabilityTheory.SatisfiesCarlemanSeries (fun k : ℕ ↦ Real.sqrt (m k))) :
    ∃ μ : ProbabilityMeasure ℝ,
      IsMomentDeterminateOn (Set.Ici (0 : ℝ)) (μ : Measure ℝ) ∧
      (∀ k : ℕ, ∫ x, x ^ k ∂(μ : Measure ℝ) = m k) ∧
      Tendsto μs l (𝓝 μ) := by
  obtain ⟨μ, hdet, hmom, htend⟩ :=
    ProbabilityTheory.exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman
      hμs_supp hμs_int hμs_lim hcarl
  exact ⟨μ, isMomentDeterminateOn_Ici_coe_iff.mpr hdet, hmom, htend⟩

end GeneralMethodOfMoments

section ProcessLevelMethodOfMoments

/-- **Continuity of a measure-valued curve from continuity of its moments**: if $s \subseteq
\mathbb{R}$ is closed, every $\mu(t)$ is moment-determinate on $s$, and each moment curve
$t \mapsto \int x^k \, d\mu(t)$ is continuous on a topological space $K$, then $\mu$ is continuous
in the weak topology on `ProbabilityMeasure ℝ`. -/
theorem continuous_of_continuous_moments_of_isMomentDeterminateOn
    {K : Type*} [TopologicalSpace K] {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ}
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t : Measure ℝ))
    (hcont : ∀ k : ℕ, Continuous (fun t : K ↦ ∫ x, x ^ k ∂(μ t : Measure ℝ))) :
    Continuous μ :=
  ProbabilityTheory.continuous_of_continuous_moments_of_isMomentDeterminateOn hs
    (fun t ↦ isMomentDeterminateOn_coe_iff.mp (hdet t)) hcont

/-- **Continuity in the Lévy–Prokhorov metric from continuity of moments**: under the hypotheses of
`continuous_of_continuous_moments_of_isMomentDeterminateOn`, the curve
$t \mapsto \mathrm{LevyProkhorov.ofMeasure}(\mu(t))$ is continuous. -/
theorem continuous_levyProkhorov_of_continuous_moments
    {K : Type*} [TopologicalSpace K] {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ}
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t : Measure ℝ))
    (hcont : ∀ k : ℕ, Continuous (fun t : K ↦ ∫ x, x ^ k ∂(μ t : Measure ℝ))) :
    Continuous (fun t : K ↦ LevyProkhorov.ofMeasure (μ t)) :=
  ProbabilityTheory.continuous_levyProkhorov_of_continuous_moments hs
    (fun t ↦ isMomentDeterminateOn_coe_iff.mp (hdet t)) hcont

/-- **Deterministic process-level method of moments on a compact space $K$**: if $s \subseteq
\mathbb{R}$ is closed, each limiting marginal $\mu(t)$ is moment-determinate on $s$ with continuous
moment curves $m(k)$, and the moments of $\mu_i(t)$ converge uniformly on $K$ to $m(k)$ along a
filter $l$, then $\mu$ is continuous and $\mu_i \to \mu$ uniformly on $K$ in the Lévy–Prokhorov
metric. -/
theorem tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → K → ProbabilityMeasure ℝ} {μ : K → ProbabilityMeasure ℝ} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hμs_supp : ∀ᶠ i in l, ∀ t : K, (μs i t : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) (μs i t : Measure ℝ))
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂(μ t : Measure ℝ) = m k t)
    (hunif : ∀ k : ℕ,
      TendstoUniformly (fun i t ↦ ∫ x, x ^ k ∂(μs i t : Measure ℝ)) (m k) l) :
    Continuous μ ∧
      TendstoUniformly (fun i t ↦ LevyProkhorov.ofMeasure (μs i t))
        (fun t ↦ LevyProkhorov.ofMeasure (μ t)) l :=
  ProbabilityTheory.tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments hs hm_cont
    hμs_supp hμs_int (fun t ↦ isMomentDeterminateOn_coe_iff.mp (hdet t)) hμ_mom hunif

/-- **Finite-moment Lévy–Prokhorov neighborhood lemma on a compact space $K$**: under the
hypotheses of `tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments`, for every
$\varepsilon > 0$ there exist $K_0 \in \mathbb{N}$ and $\delta > 0$ such that any curve
$\nu : K \to \mathcal{P}(\mathbb{R})$ supported on $s$ with integrable moments within $\delta$ of
$m(k)$ uniformly on $K$ for all $k \le K_0$ lies within $\varepsilon$ of $\mu$ uniformly on $K$ in
the Lévy–Prokhorov metric. -/
theorem exists_finset_moment_bound_levyProkhorov
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂(μ t : Measure ℝ) = m k t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₀ : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ ν : K → ProbabilityMeasure ℝ,
        (∀ t : K, (ν t : Measure ℝ) sᶜ = 0) →
        (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) (ν t : Measure ℝ)) →
        (∀ k ≤ K₀, ∀ t : K, |∫ x, x ^ k ∂(ν t : Measure ℝ) - m k t| < δ) →
        ∀ t : K, dist (LevyProkhorov.ofMeasure (ν t)) (LevyProkhorov.ofMeasure (μ t)) < ε :=
  ProbabilityTheory.exists_finset_moment_bound_levyProkhorov hs hm_cont
    (fun t ↦ isMomentDeterminateOn_coe_iff.mp (hdet t)) hμ_mom hε

/-- **Probabilistic process-level method of moments on varying measure spaces** (`ℝ≥0∞`-measure
version): if random continuous measure-valued processes $\mu_i(\omega) \in
C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$ on $(\Omega_i, P_i)$ are eventually
$P_i$-a.e. supported on a closed set $s$ with all polynomial moments integrable, and for every
$k \in \mathbb{N}$ the uniform moment deviation on $K$ converges to $0$ in $P_i$-measure, then the
uniform Lévy–Prokhorov distance $\mathrm{edist}(\mu_i(\omega), \mu)$ converges to $0$ in
$P_i$-measure. -/
theorem tendsto_measure_sup_levyProkhorov_of_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s ((μ t).toMeasure : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ∀ i, Ω i → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hmom : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ P i {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ P i {ω | ENNReal.ofReal ε ≤ edist (μs i ω) μ}) l (𝓝 0) :=
  ProbabilityTheory.tendsto_measure_sup_levyProkhorov_of_moments hs hm_cont
    (fun t ↦ isMomentDeterminateOn_coe_iff.mp (hdet t)) hμ_mom hμs_supp hμs_int hmom hε

/-- **Probabilistic process-level method of moments on varying finite-measure spaces**
(`Measure.real` and `dist` version). -/
theorem tendsto_measureReal_sup_levyProkhorov_of_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)]
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s ((μ t).toMeasure : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ∀ i, Ω i → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hmom : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ (P i).real {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (μs i ω) μ}) l (𝓝 0) :=
  ProbabilityTheory.tendsto_measureReal_sup_levyProkhorov_of_moments hs hm_cont
    (fun t ↦ isMomentDeterminateOn_coe_iff.mp (hdet t)) hμ_mom hμs_supp hμs_int hmom hε

/-- **Process-level method of moments in `MeasureTheory.TendstoInMeasure`**: on a fixed measure
space $(\Omega, P)$, if continuous measure-valued processes
$\mu_i : \Omega \to C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$ are eventually $P$-a.e.
supported on a closed set $s$ with all polynomial moments integrable and each continuous moment
process $M_k(i) : \Omega \to C(K, \mathbb{R})$ converges in $P$-measure to
$m_k \in C(K, \mathbb{R})$ along $l$, then $\mu_i \to \mu$ in $P$-measure in
$C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$. -/
theorem tendstoInMeasure_continuousMap_levyProkhorov_of_moments
    {ι K Ω : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → C(K, ℝ)}
    (hdet : ∀ t : K, IsMomentDeterminateOn s ((μ t).toMeasure : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ι → Ω → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    {M : ℕ → ι → Ω → C(K, ℝ)}
    (hM : ∀ k i ω t, M k i ω t = ∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ))
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂P, ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hM_tend : ∀ k : ℕ, TendstoInMeasure P (M k) l (fun _ ↦ m k)) :
    TendstoInMeasure P μs l (fun _ ↦ μ) :=
  ProbabilityTheory.tendstoInMeasure_continuousMap_levyProkhorov_of_moments hs
    (fun t ↦ isMomentDeterminateOn_coe_iff.mp (hdet t)) hμ_mom hM hμs_supp hμs_int hM_tend

end ProcessLevelMethodOfMoments

end ProbabilityMeasure

end MeasureTheory
