module

public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.PartitionOfUnity

/-!
# Continuous-Path Multi-Output Gaussian Processes and Rank-1 Kriging

This module develops path-space Gaussianity on `C(X, F)` for compact metric domains `X`,
multi-output covariance kernels and Gaussian processes taking values in `EuclideanSpace ℝ ι`,
and batch and rank-1 simple-kriging mean/covariance updates:

1. **Measurability and Path-Space Gaussianity on `C(X, F)`**:
   `ProbabilityTheory.measurable_continuousMap_iff`,
   `ProbabilityTheory.aemeasurable_continuousMap_iff`,
   `ProbabilityTheory.hasGaussianLaw_continuousMap`, and Fernique $L^p$ corollaries
   (`ProbabilityTheory.HasGaussianLaw.memLp_continuousMap`,
   `ProbabilityTheory.HasGaussianLaw.memLp_norm_continuousMap`,
   `ProbabilityTheory.HasGaussianLaw.memLp_iSup_norm_eval`).
2. **Multi-Output Covariance Kernels and Mean-Covariance Gaussian Processes**:
   `ProbabilityTheory.flattenMultiProcess`, `ProbabilityTheory.flattenMultiMean`,
   `ProbabilityTheory.flattenMultiKernel`, `ProbabilityTheory.IsMultiCovarianceKernel`,
   `ProbabilityTheory.IsMeanCovMultiGaussianProcess`, symmetry, diagonal nonnegativity,
   Cauchy–Schwarz bounds, and path-space Gaussian lifting.
3. **Batch and Rank-1 Multi-Output Kriging Conditioning**:
   `ProbabilityTheory.multiKrigingObsCov`, `ProbabilityTheory.multiKrigingPredMean`,
   `ProbabilityTheory.multiKrigingPredCov`, `ProbabilityTheory.gpStepMean`,
   `ProbabilityTheory.gpStepCov`, `ProbabilityTheory.IsMultiCovarianceKernel.gpStepCov`,
   `ProbabilityTheory.IsMultiCovarianceKernel.gpStepCov_diag_le`,
   `ProbabilityTheory.gpStepMeanCont`, `ProbabilityTheory.gpStepCovCont`,
   `ProbabilityTheory.standardBorel_continuousMap_euclidean`, and
   `ProbabilityTheory.exists_gpStepCov_degenerate_sharpness_witness`.

## References

* Jack M. Buckingham, Sebastian Rojas Gonzalez, Juergen Branke, *Knowledge Gradient for
  Multi-Objective Bayesian Optimization with Decoupled Evaluations*, arXiv:2302.01310 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory TopologicalSpace WithLp
open scoped ComplexOrder ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-- Scoped `IsTopologicalAddGroup` instance on `EuclideanSpace ℝ ι` without requiring
`[Fintype ι]`. -/
scoped instance instIsTopologicalAddGroupEuclideanSpace {ι : Type*} :
    IsTopologicalAddGroup (EuclideanSpace ℝ ι) where
  continuous_add := (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
    (continuous_add.comp (((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_fst).prodMk
      ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_snd)))
  continuous_neg := (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
    (continuous_neg.comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)))

/-- Scoped `ContinuousSMul` instance on `EuclideanSpace ℝ ι` without requiring `[Fintype ι]`. -/
scoped instance instContinuousSMulEuclideanSpace {ι : Type*} :
    ContinuousSMul ℝ (EuclideanSpace ℝ ι) where
  continuous_smul := (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
    (continuous_smul.comp (continuous_fst.prodMk
      ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_snd)))

/-! ### 1. Measurability and Path-Space Gaussianity on `C(X, F)` -/

private lemma secondCountable_of_compact_metric (X : Type*) [PseudoMetricSpace X] [CompactSpace X] :
    SecondCountableTopology X :=
  Metric.secondCountable_of_almost_dense_set fun ε hε ↦ by
    obtain ⟨t, _, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded
      (isCompact_univ (X := X)).totallyBounded ε hε
    exact ⟨t, ht_fin.countable, fun x ↦ by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ x))
      exact ⟨y, hy, (Metric.mem_ball.1 hxy).le⟩⟩

section ContinuousMapMeasurability

variable {X F Ω : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [MeasurableSpace Ω] {P : Measure Ω}

/-- On a compact metric space `X`, a map `f : Ω → C(X, F)` into a second-countable Banach space
`F` is Borel measurable if and only if each coordinate evaluation `ω ↦ f ω x` is measurable. -/
theorem measurable_continuousMap_iff (f : Ω → C(X, F)) :
    Measurable f ↔ ∀ x : X, Measurable (fun ω ↦ f ω x) :=
  ContinuousMap.measurable_iff_eval

/-- On a compact metric space `X`, a map `f : Ω → C(X, F)` into a second-countable Banach space
`F` is `P`-a.e. measurable if and only if each coordinate evaluation `ω ↦ f ω x` is `P`-a.e.
measurable. -/
theorem aemeasurable_continuousMap_iff (f : Ω → C(X, F)) :
    AEMeasurable f P ↔ ∀ x : X, AEMeasurable (fun ω ↦ f ω x) P := by
  refine ⟨fun hf x ↦ (ContinuousMap.measurable_eval x).comp_aemeasurable hf, fun hf ↦ ?_⟩
  have : SecondCountableTopology X := secondCountable_of_compact_metric X
  have : SeparableSpace X := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD_count.to_subtype
  let g₀ : D → Ω → F := fun d ↦ (hf d.val).mk (fun ω ↦ f ω d.val)
  obtain ⟨S, hNS, hS_meas, hPS⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (ae_all_iff.2 fun d : D ↦ show ∀ᵐ ω ∂P, f ω d.val = g₀ d ω from (hf d.val).ae_eq_mk))
  have hedist_eq : ∀ h q : C(X, F), edist h q = ⨆ d : D, edist (h d.val) (q d.val) := fun h q ↦ by
    refine le_antisymm ?_ (iSup_le fun d ↦ by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist d.val))
    set M : ℝ≥0∞ := ⨆ d : D, edist (h d.val) (q d.val)
    by_cases hM : M = ⊤
    · simp [hM]
    · have hM_coe : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hM
      rw [← hM_coe, edist_dist, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      refine (ContinuousMap.dist_le ENNReal.toReal_nonneg).2 fun x ↦
        ((isClosed_le (h.continuous.dist q.continuous) continuous_const).closure_subset_iff.2
          fun y hy ↦ ?_) (hD_dense.closure_eq ▸ Set.mem_univ x)
      have hle : edist (h y) (q y) ≤ M := le_iSup (fun d : D ↦ edist (h d.val) (q d.val)) ⟨y, hy⟩
      rwa [← hM_coe, edist_dist, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
  have : SeparableSpace C(X, F) := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq C(X, F)
  let p : ℕ → ℕ → Ω → Prop := fun n k ω ↦ (⨆ d : D, edist (g₀ d ω) (q k d.val)) < (2 : ℝ≥0∞)⁻¹ ^ n
  have hp_meas : ∀ n k, MeasurableSet {ω | p n k ω} := fun n k ↦ measurableSet_lt
    (Measurable.iSup fun d ↦ ((hf d.val).measurable_mk).edist measurable_const) measurable_const
  classical
  let φ : ℕ → Ω → ℕ := fun n ω ↦ if h : ∃ k, p n k ω then Nat.find h else 0
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦ measurable_to_countable' fun k ↦ by
    rcases k with _ | k
    · rw [show φ n ⁻¹' {0} = {ω | p n 0 ω} ∪ (⋃ m, {ω | p n m ω})ᶜ by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_compl_iff, Set.mem_iUnion, not_exists, φ]
        split_ifs with h
        · exact ⟨fun h0 ↦ Or.inl (h0 ▸ Nat.find_spec h),
            fun h0 ↦ h0.elim (Nat.find_eq_zero h).2 fun hall ↦ absurd h (not_exists.2 hall)⟩
        · push Not at h; simp [h]]
      exact (hp_meas n 0).union (MeasurableSet.iUnion (hp_meas n)).compl
    · rw [show φ n ⁻¹' {k + 1} =
          {ω | p n (k + 1) ω} ∩ ⋂ j ∈ Finset.range (k + 1), {ω | p n j ω}ᶜ by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, φ]
        split_ifs with h
        · rw [Nat.find_eq_iff]
        · push Not at h; simp [h (k + 1)]]
      exact (hp_meas n (k + 1)).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hp_meas n j).compl)
  let h_approx : ℕ → Ω → C(X, F) := fun n ω ↦ if ω ∈ S then 0 else q (φ n ω)
  let g : Ω → C(X, F) := fun ω ↦ if ω ∈ S then 0 else f ω
  refine ⟨g, measurable_of_tendsto_metrizable (f := h_approx)
      (fun n ↦ Measurable.ite hS_meas measurable_const (measurable_from_top.comp (hφ_meas n)))
      (tendsto_pi_nhds.2 fun ω ↦ ?_),
    by filter_upwards [compl_mem_ae_iff.2 hPS] with ω hω; have hω' : ω ∉ S := hω; simp [g, hω']⟩
  by_cases hω : ω ∈ S
  · simp [h_approx, g, hω]
  · have hωN : ∀ d : D, f ω d.val = g₀ d ω := fun d ↦ by
      by_contra hnot; exact hω (hNS fun hall ↦ hnot (hall d))
    rw [EMetric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))) ε hε
    refine ⟨N, fun n hn ↦ lt_of_lt_of_le ?_ (hN n hn)⟩
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := EMetric.mem_closure_iff.1 (hq_dense (f ω))
      ((2 : ℝ≥0∞)⁻¹ ^ n) (ENNReal.pow_pos (by norm_num) n)
    have hex : ∃ m, p n m ω := ⟨k, by
      dsimp [p]; rw [iSup_congr fun d ↦ by rw [← hωN d], ← hedist_eq (f ω) (q k)]
      exact hk⟩
    have hspec : p n (φ n ω) ω := by simp only [φ]; rw [dite_eq_left hex]; exact Nat.find_spec hex
    simp only [h_approx, g, hω, ↓reduceIte]
    have hdist_lt : edist (q (φ n ω)) (f ω) < (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [edist_comm, hedist_eq (f ω) (q (φ n ω)), iSup_congr fun d ↦ by rw [hωN d]]
      exact hspec
    exact hdist_lt

end ContinuousMapMeasurability

section POUApprox

private structure POUCoverData (X : Type*) [MetricSpace X] [CompactSpace X] (k : ℕ) where
  n : ℕ
  xs : Fin n → X
  ρ : Fin n → C(X, ℝ)
  nonneg : ∀ i x, 0 ≤ ρ i x
  sum_eq_one : ∀ x, ∑ i, ρ i x = 1
  dist_lt : ∀ i x, ρ i x ≠ 0 → dist x (xs i) < 1 / ((k : ℝ) + 1)

private noncomputable def exists_pouCoverData (X : Type*) [MetricSpace X] [CompactSpace X]
    (k : ℕ) : POUCoverData X k := by
  classical
  let hsub := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (1 / ((k : ℝ) + 1))) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (by positivity)⟩)
  let s := hsub.choose
  let xs : Fin s.card → X := fun i ↦ (s.equivFin.symm i).val
  have hpou := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i : Fin s.card ↦ Metric.isOpen_ball (x := xs i) (ε := 1 / ((k : ℝ) + 1)))
    isCompact_univ fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hsub.choose_spec hx)
      exact Set.mem_iUnion.2 ⟨s.equivFin ⟨y, hy⟩, by simpa [xs] using hxy⟩
  obtain ⟨hsupp, hsum, hrange, _⟩ := hpou.choose_spec
  exact ⟨s.card, xs, hpou.choose, fun i x ↦ (hrange i x).1,
    fun x ↦ by simpa using hsum (Set.mem_univ x),
    fun i x hx ↦ Metric.mem_ball.1 (hsupp i (subset_tsupport _ hx))⟩

private noncomputable def pouApproxEval {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (ρ : Fin n → C(X, ℝ)) :
    (Fin n → F) →L[ℝ] C(X, F) :=
  ∑ i : Fin n,
    { toFun := fun v ↦ (ρ i) • ContinuousMap.const X (v i)
      map_add' := fun u v ↦ by ext x; simp [smul_add]
      map_smul' := fun c v ↦ by ext x; simp [smul_smul, mul_comm]
      cont := ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp; fun_prop) }

private noncomputable def pouApproxOp {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (xs : Fin n → X) (ρ : Fin n → C(X, ℝ)) :
    C(X, F) →L[ℝ] C(X, F) :=
  (pouApproxEval ρ).comp
    ({ toFun := fun g i ↦ g (xs i)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ by ext i; rfl
       cont := continuous_pi fun i ↦ continuous_eval_const (xs i) } :
      C(X, F) →L[ℝ] (Fin n → F))

private lemma tendsto_pouApproxOp {X F : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : ∀ k : ℕ, POUCoverData X k) (g : C(X, F)) :
    Tendsto (fun k ↦ pouApproxOp (C k).xs (C k).ρ g) atTop (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := ContinuousMap.uniform_continuity g (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  refine eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun x ↦ ?_) (half_lt_self hε)
  have hgx : g x = ∑ i : Fin (C k).n, (C k).ρ i x • g x := by
    rw [← Finset.sum_smul, (C k).sum_eq_one x, one_smul]
  have happ : pouApproxOp (C k).xs (C k).ρ g x =
      ∑ i : Fin (C k).n, (C k).ρ i x • g ((C k).xs i) := by
    dsimp [pouApproxOp, pouApproxEval]; simp
  rw [sub_apply, happ]
  conv_lhs => rw [hgx, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin (C k).n, ((C k).ρ i x • g ((C k).xs i) - (C k).ρ i x • g x)‖
    _ ≤ ∑ i : Fin (C k).n, ‖(C k).ρ i x • g ((C k).xs i) - (C k).ρ i x • g x‖ := norm_sum_le _ _
    _ = ∑ i : Fin (C k).n, (C k).ρ i x * dist (g ((C k).xs i)) (g x) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg ((C k).nonneg i x), dist_eq_norm]
    _ ≤ ∑ i : Fin (C k).n, (C k).ρ i x * (ε / 2) := Finset.sum_le_sum fun i _ ↦ by
      by_cases hρ : (C k).ρ i x = 0
      · simp [hρ]
      · refine mul_le_mul_of_nonneg_left (huc ?_).le ((C k).nonneg i x)
        rw [dist_comm]
        refine lt_trans ((C k).dist_lt i x hρ) ?_
        have hK_le : (K : ℝ) ≤ k := Nat.cast_le.2 hk
        have h1 : 1 / ((k : ℝ) + 1) < 1 / (1 / δ) := by gcongr; linarith
        simpa using h1
    _ = ε / 2 := by rw [← Finset.sum_mul, (C k).sum_eq_one x, one_mul]

end POUApprox

section ContinuousMapGaussian

variable {X F Ω : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace Ω] {P : Measure Ω}

section LimitGaussian

private lemma hasGaussianLaw_real_of_tendsto_ae
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ℕ → Ω' → ℝ} {Y : Ω' → ℝ}
    (hX : ∀ k, HasGaussianLaw (X k) Q) (hY : AEMeasurable Y Q)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Y ω))) :
    HasGaussianLaw Y Q := by
  let μ : ℕ → ℝ := fun k ↦ Q[X k]
  let v : ℕ → ℝ≥0 := fun k ↦ Var[X k; Q].toNNReal
  have hchar_k : ∀ k (t : ℝ),
      charFun (Q.map (X k)) t = Complex.exp (t * μ k * Complex.I - (v k : ℝ) * t ^ 2 / 2) :=
    fun k t ↦ by rw [(hX k).map_eq_gaussianReal, charFun_gaussianReal]
  have hchar_tendsto : ∀ t : ℝ,
      Tendsto (fun k ↦ charFun (Q.map (X k)) t) atTop (𝓝 (charFun (Q.map Y) t)) := fun t ↦ by
    have heq_k : ∀ k, charFun (Q.map (X k)) t =
        ∫ ω, Complex.exp ((t : ℂ) * (X k ω : ℂ) * Complex.I) ∂Q :=
      fun k ↦ by rw [charFun_apply_real, integral_map (hX k).aemeasurable (by fun_prop)]
    rw [charFun_apply_real, integral_map hY (by fun_prop)]; simp_rw [heq_k]
    have hcont_t : Continuous fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hcont_t.measurable.comp_aemeasurable (hX k).aemeasurable).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ fun ω ↦ ?_)
      (by filter_upwards [hlim] with ω hω; exact (hcont_t.tendsto _).comp hω)
    rw [show (t : ℂ) * (X k ω : ℂ) * Complex.I = ((t * X k ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let φ : ℝ → ℂ := fun t ↦ charFun (Q.map Y) t
  have hφ_cont : Continuous φ := by
    have : IsProbabilityMeasure (Q.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
    rw [show φ = fun t : ℝ ↦ ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(Q.map Y) from
      funext fun t ↦ charFun_apply_real t]
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun t ↦ (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun x ↦ ?_) (integrable_const 1) (ae_of_all _ fun x ↦ by fun_prop)
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhds_nhds.1 (hφ_cont.tendsto 0) (1 / 2) (by norm_num)
  let t₀ : ℝ := δ₀ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ₀_pos
  have hφ_t₀ : 1 / 2 < ‖φ t₀‖ := by
    have hdist : ‖φ t₀ - 1‖ < 1 / 2 := by
      simpa [t₀, φ, charFun_zero, probReal_univ, dist_eq_norm,
        Real.norm_of_nonneg ht₀_pos.le] using hδ₀ (x := t₀)
          (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact half_lt_self hδ₀_pos)
    have htri := norm_sub_norm_le (1 : ℂ) (φ t₀); rw [norm_one, norm_sub_rev] at htri; linarith
  have hv_ev : ∀ᶠ k in atTop, (v k : ℝ) ≤ 4 / t₀ ^ 2 := by
    filter_upwards [(tendsto_order.1 ((continuous_norm.tendsto _).comp (hchar_tendsto t₀))).1
      (1 / 4) (by linarith)] with k hk
    dsimp only [Function.comp_def] at hk
    have hnorm_k : ‖charFun (Q.map (X k)) t₀‖ = Real.exp (-((v k : ℝ) * t₀ ^ 2 / 2)) := by
      rw [hchar_k k t₀, Complex.norm_exp]; congr 1
      rw [show (t₀ : ℂ) * (μ k : ℂ) * Complex.I - (v k : ℂ) * (t₀ : ℂ) ^ 2 / 2 =
          ((-((v k : ℝ) * t₀ ^ 2 / 2) : ℝ) : ℂ) + ((t₀ * μ k : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hnorm_k] at hk
    have hexp2 : Real.exp (-2) < 1 / 4 := by
      have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have he2 : 4 < Real.exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
    rw [le_div_iff₀ (sq_pos_of_pos ht₀_pos)]; linarith [Real.exp_lt_exp.1 (hexp2.trans hk)]
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hv_ev
  let M_v : ℝ := max (4 / t₀ ^ 2) ((Finset.range (K₁ + 1)).sup' (by simp) (fun k ↦ (v k : ℝ)))
  have hv_bdd : ∀ k, (v k : ℝ) ≤ M_v := fun k ↦ if hk : K₁ ≤ k then
    (hK₁ k hk).trans (le_max_left _ _) else
    (Finset.le_sup' (fun k ↦ (v k : ℝ)) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  let ψ : ℕ → ℝ → ℝ := fun R u ↦ max 0 (min 1 (u - (R : ℝ)))
  have hψ_bdd : ∀ R u, 0 ≤ ψ R u ∧ ψ R u ≤ 1 := fun R u ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hψ_cont : ∀ R, Continuous (ψ R) := fun R ↦ by dsimp [ψ]; fun_prop
  have hψ_Y_tendsto : Tendsto (fun R : ℕ ↦ ∫ ω, ψ R (|Y ω|) ∂Q) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun R ↦ ((hψ_cont R).comp continuous_abs).measurable.comp_aemeasurable hY
        |>.aestronglyMeasurable) (integrable_const 1)
      (fun R ↦ ae_of_all _ fun ω ↦ by
        dsimp; exact abs_le.2 ⟨by linarith [(hψ_bdd R (|Y ω|)).1], (hψ_bdd R (|Y ω|)).2⟩)
      (ae_of_all _ fun ω ↦ by
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt (|Y ω|)
        exact tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ max_eq_left
          ((min_le_right _ _).trans (by have : (R₀ : ℝ) ≤ R := Nat.cast_le.2 hR; linarith)))
    simpa using hdom
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hψ_Y_tendsto).2 (1 / 4) (by norm_num)).exists
  have hψ_X_tendsto :
      Tendsto (fun k ↦ ∫ ω, ψ R (|X k ω|) ∂Q) atTop (𝓝 (∫ ω, ψ R (|Y ω|) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((hψ_cont R).comp continuous_abs).measurable.comp_aemeasurable
        (hX k).aemeasurable |>.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ae_of_all _ fun ω ↦ by
        dsimp; exact abs_le.2 ⟨by linarith [(hψ_bdd R (|X k ω|)).1], (hψ_bdd R (|X k ω|)).2⟩)
      (by filter_upwards [hlim] with ω hω
          exact (((hψ_cont R).comp continuous_abs).tendsto _).comp hω)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 ((tendsto_order.1 hψ_X_tendsto).2 (1 / 2) (by linarith))
  have hMv_nonneg : 0 ≤ M_v := le_trans (NNReal.coe_nonneg (v 0)) (hv_bdd 0)
  let c : ℝ := Real.sqrt (4 * M_v + 1)
  have hc_pos : 0 < c := by positivity
  have hμ_ev : ∀ k ≥ K₂, |μ k| ≤ c + (R : ℝ) + 1 := fun k hk ↦ by
    have hcheb : Q {ω | c ≤ |X k ω - μ k|} ≤ ENNReal.ofReal (1 / 4) := by
      refine (meas_ge_le_variance_div_sq ((hX k).memLp (by simp)) hc_pos).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [show Var[X k; Q] = (v k : ℝ) from (Real.coe_toNNReal _ (variance_nonneg _ _)).symm,
        Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hv_bdd k]
    have htail : Q {ω | (R : ℝ) + 1 ≤ |X k ω|} ≤ ENNReal.ofReal (1 / 2) := by
      let s_R : Set ℝ := {u : ℝ | (R : ℝ) + 1 ≤ |u|}
      have hs_R : MeasurableSet s_R := isClosed_le continuous_const continuous_abs |>.measurableSet
      have hint_R : Integrable (fun u : ℝ ↦ ψ R (|u|)) (Q.map (X k)) :=
        Integrable.mono' (integrable_const (1 : ℝ))
          ((hψ_cont R).comp continuous_abs).measurable.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            dsimp; exact abs_le.2 ⟨by linarith [(hψ_bdd R (|u|)).1], (hψ_bdd R (|u|)).2⟩)
      change Q (X k ⁻¹' s_R) ≤ ENNReal.ofReal (1 / 2)
      rw [← Measure.map_apply_of_aemeasurable (hX k).aemeasurable hs_R,
        ← lintegral_indicator_one hs_R]
      calc ∫⁻ u, s_R.indicator 1 u ∂(Q.map (X k))
        _ ≤ ∫⁻ u, ENNReal.ofReal (ψ R (|u|)) ∂(Q.map (X k)) := lintegral_mono fun u ↦ by
          by_cases hu : u ∈ s_R
          · simp [s_R, hu, ψ,
              min_eq_left (show (1 : ℝ) ≤ |u| - (R : ℝ) by dsimp [s_R] at hu; linarith)]
          · simp [hu]
        _ = ENNReal.ofReal (∫ ω, ψ R (|X k ω|) ∂Q) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_R (ae_of_all _ fun u ↦ (hψ_bdd R (|u|)).1),
            integral_map (hX k).aemeasurable (by fun_prop)]
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (hK₂ k hk).le
    have hex : ∃ ω, |X k ω - μ k| < c ∧ |X k ω| < (R : ℝ) + 1 := by
      by_contra hnot; push Not at hnot
      have hle1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) :=
        calc (1 : ℝ≥0∞) = Q Set.univ := measure_univ.symm
          _ ≤ Q ({ω | c ≤ |X k ω - μ k|} ∪ {ω | (R : ℝ) + 1 ≤ |X k ω|}) :=
            measure_mono fun ω _ ↦ if h1 : c ≤ |X k ω - μ k| then Or.inl h1
              else Or.inr (hnot ω (lt_of_not_ge h1))
          _ ≤ Q {ω | c ≤ |X k ω - μ k|} + Q {ω | (R : ℝ) + 1 ≤ |X k ω|} := measure_union_le _ _
          _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) := add_le_add hcheb htail
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hle1; norm_num at hle1
    obtain ⟨ω, hω1, hω2⟩ := hex
    have habs : |μ k| ≤ |X k ω - μ k| + |X k ω| := by
      calc |μ k| = |(X k ω) - (X k ω - μ k)| := by ring_nf
        _ ≤ |X k ω - μ k| + |X k ω| := by rw [add_comm]; exact abs_sub _ _
    linarith
  let M_μ : ℝ := max (c + (R : ℝ) + 1) ((Finset.range (K₂ + 1)).sup' (by simp) (fun k ↦ |μ k|))
  have hμ_bdd : ∀ k, |μ k| ≤ M_μ := fun k ↦ if hk : K₂ ≤ k then
    (hμ_ev k hk).trans (le_max_left _ _) else
    (Finset.le_sup' (fun k ↦ |μ k|) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  obtain ⟨μ₀, -, ψ₁, hψ₁_mono, hψ₁_tendsto⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_Icc (-M_μ) M_μ)
    (fun k ↦ ⟨neg_le_of_abs_le (hμ_bdd k), le_of_abs_le (hμ_bdd k)⟩)
  obtain ⟨v₀_real, hv₀_mem, ψ₂, hψ₂_mono, hψ₂_tendsto⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_Icc 0 M_v) (fun k ↦ ⟨NNReal.coe_nonneg _, hv_bdd (ψ₁ k)⟩)
  rw [closure_Icc] at hv₀_mem
  let v₀ : ℝ≥0 := ⟨v₀_real, hv₀_mem.1⟩
  have hchar_eq : charFun (Q.map Y) = charFun (gaussianReal μ₀ v₀) := by
    ext t; rw [charFun_gaussianReal]
    have hcont_exp : Continuous fun p : ℝ × ℝ ↦
        Complex.exp ((t : ℂ) * (p.1 : ℂ) * Complex.I - (p.2 : ℂ) * (t : ℂ) ^ 2 / 2) := by fun_prop
    refine tendsto_nhds_unique ((hchar_tendsto t).comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop) ?_
    exact ((hcont_exp.tendsto (μ₀, v₀_real)).comp
      ((hψ₁_tendsto.comp hψ₂_mono.tendsto_atTop).prodMk_nhds hψ₂_tendsto)).congr fun k ↦
        (hchar_k (ψ₁ (ψ₂ k)) t).symm
  have : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  exact ⟨hY, by rw [Measure.ext_of_charFun hchar_eq]; infer_instance⟩

end LimitGaussian

omit [CompleteSpace F] in
/-- **Path-space Gaussianity on `C(X, F)`**: on a compact metric space `X`, a stochastic process
`f : Ω → C(X, F)` into a Polish Banach space `F` has a Gaussian law on `C(X, F)` whenever all
pointwise evaluations `ω ↦ f ω x` are `P`-a.e. measurable and all finite-dimensional marginals
`ω ↦ (f ω (xs i))_{i : Fin n}` have Gaussian laws. -/
theorem hasGaussianLaw_continuousMap [IsProbabilityMeasure P] (f : Ω → C(X, F))
    (hf_meas : ∀ x : X, AEMeasurable (fun ω ↦ f ω x) P)
    (hf_fdd : ∀ (n : ℕ) (xs : Fin n → X), HasGaussianLaw (fun ω i ↦ f ω (xs i)) P) :
    HasGaussianLaw f P := by
  have hf_ae : AEMeasurable f P := (aemeasurable_continuousMap_iff f).2 hf_meas
  let C : ∀ k : ℕ, POUCoverData X k := exists_pouCoverData X
  refine ⟨hf_ae, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  have hXk_gauss : ∀ k : ℕ, HasGaussianLaw (L ∘ pouApproxOp (C k).xs (C k).ρ ∘ f) P := fun k ↦ by
    have heq : (L ∘ pouApproxOp (C k).xs (C k).ρ ∘ f) =
        (L.comp (pouApproxEval (C k).ρ)) ∘ (fun ω i ↦ f ω ((C k).xs i)) := by
      ext ω; simp [pouApproxOp]
    rw [heq]; exact (hf_fdd (C k).n (C k).xs).map (L.comp (pouApproxEval (C k).ρ))
  have hLf_gauss : HasGaussianLaw (L ∘ f) P := hasGaussianLaw_real_of_tendsto_ae hXk_gauss
    (L.continuous.measurable.comp_aemeasurable hf_ae)
    (ae_of_all _ fun ω ↦ (L.continuous.tendsto (f ω)).comp (tendsto_pouApproxOp C (f ω)))
  refine ⟨P[L ∘ f], Var[L ∘ f; P].toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hf_ae]
  exact hLf_gauss.map_eq_gaussianReal

omit [MeasurableSpace F] [BorelSpace F] in
/-- **Fernique $L^p$ integrability in path space**: a `C(X, F)`-valued Gaussian random element
belongs to `L^p(P)` for every finite `p < ∞`. -/
theorem HasGaussianLaw.memLp_continuousMap {f : Ω → C(X, F)} (hf : HasGaussianLaw f P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp f p P :=
  hf.memLp hp

omit [MeasurableSpace F] [BorelSpace F] in
/-- **Fernique $L^p$ integrability of the supremum norm**: for a `C(X, F)`-valued Gaussian random
element `f`, `ω ↦ ‖f ω‖` belongs to `L^p(P)` for every finite `p < ∞`. -/
theorem HasGaussianLaw.memLp_norm_continuousMap {f : Ω → C(X, F)} (hf : HasGaussianLaw f P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ‖f ω‖) p P :=
  (hf.memLp_continuousMap hp).norm

omit [MeasurableSpace F] [BorelSpace F] in
/-- **Fernique $L^p$ integrability of the pointwise supremum**: on a nonempty compact metric space
`X`, `ω ↦ ⨆ x : X, ‖f ω x‖` belongs to `L^p(P)` for every finite `p < ∞`. -/
theorem HasGaussianLaw.memLp_iSup_norm_eval [Nonempty X] {f : Ω → C(X, F)}
    (hf : HasGaussianLaw f P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ⨆ x : X, ‖f ω x‖) p P := by
  have heq : (fun ω ↦ ⨆ x : X, ‖f ω x‖) = (fun ω ↦ ‖f ω‖) := by
    ext ω
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun x ↦ (f ω).norm_coe_le_norm x
    · exact (ContinuousMap.norm_le_of_nonempty (f ω)).2 fun x ↦
        le_ciSup (f := fun y : X ↦ ‖f ω y‖) ⟨‖f ω‖, Set.forall_mem_range.2 (f ω).norm_coe_le_norm⟩ x
  rw [heq]
  exact hf.memLp_norm_continuousMap hp

omit [MeasurableSpace F] [BorelSpace F] in
/-- Bochner integrability of a `C(X, F)`-valued Gaussian random element. -/
theorem HasGaussianLaw.integrable_continuousMap {f : Ω → C(X, F)} (hf : HasGaussianLaw f P) :
    Integrable f P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  exact (hf.memLp_continuousMap ENNReal.one_ne_top).integrable le_rfl

end ContinuousMapGaussian

/-! ### 2. Multi-Output Covariance Kernels and Mean-Covariance Gaussian Processes -/

section MultiOutputProcess

variable {X ι : Type*}

/-- Flattens a multi-output stochastic process `f : X → Ω → EuclideanSpace ℝ ι` into a scalar
process indexed by space-output pairs `X × ι`. -/
@[expose] def flattenMultiProcess {Ω : Type*} (f : X → Ω → EuclideanSpace ℝ ι) : X × ι → Ω → ℝ :=
  fun p ω ↦ f p.1 ω p.2

theorem flattenMultiProcess_def {Ω : Type*} (f : X → Ω → EuclideanSpace ℝ ι) :
    flattenMultiProcess f = fun p ω ↦ f p.1 ω p.2 := rfl

@[simp, grind =]
theorem flattenMultiProcess_apply {Ω : Type*} (f : X → Ω → EuclideanSpace ℝ ι)
    (x : X) (i : ι) (ω : Ω) : flattenMultiProcess f (x, i) ω = f x ω i := rfl

/-- Flattens a multi-output mean function `m : X → EuclideanSpace ℝ ι` into a scalar mean
indexed by `X × ι`. -/
@[expose] def flattenMultiMean (m : X → EuclideanSpace ℝ ι) : X × ι → ℝ := fun p ↦ m p.1 p.2

theorem flattenMultiMean_def (m : X → EuclideanSpace ℝ ι) :
    flattenMultiMean m = fun p ↦ m p.1 p.2 := rfl

@[simp, grind =]
theorem flattenMultiMean_apply (m : X → EuclideanSpace ℝ ι) (x : X) (i : ι) :
    flattenMultiMean m (x, i) = m x i := rfl

/-- Flattens a matrix-valued multi-output covariance kernel `K : X → X → Matrix ι ι ℝ` into a
scalar covariance kernel on `(X × ι) × (X × ι)`. -/
@[expose] def flattenMultiKernel (K : X → X → Matrix ι ι ℝ) : (X × ι) → (X × ι) → ℝ :=
  fun p q ↦ K p.1 q.1 p.2 q.2

theorem flattenMultiKernel_def (K : X → X → Matrix ι ι ℝ) :
    flattenMultiKernel K = fun p q ↦ K p.1 q.1 p.2 q.2 := rfl

@[simp, grind =]
theorem flattenMultiKernel_apply (K : X → X → Matrix ι ι ℝ) (x x' : X) (i j : ι) :
    flattenMultiKernel K (x, i) (x', j) = K x x' i j := rfl

/-- A matrix-valued kernel `K : X → X → Matrix ι ι ℝ` is a **multi-output covariance kernel** if
its flattened scalar kernel on `X × ι` is a positive-semidefinite covariance kernel. -/
@[expose] def IsMultiCovarianceKernel (K : X → X → Matrix ι ι ℝ) : Prop :=
  IsCovarianceKernel (flattenMultiKernel K)

theorem isMultiCovarianceKernel_def (K : X → X → Matrix ι ι ℝ) :
    IsMultiCovarianceKernel K = IsCovarianceKernel (flattenMultiKernel K) := rfl

@[simp, grind =]
theorem isMultiCovarianceKernel_iff {K : X → X → Matrix ι ι ℝ} :
    IsMultiCovarianceKernel K ↔ IsCovarianceKernel (flattenMultiKernel K) := Iff.rfl

namespace IsMultiCovarianceKernel

/-- Cross-symmetry of a multi-output covariance kernel: `K x x' i j = K x' x j i`. -/
theorem symm {K : X → X → Matrix ι ι ℝ} (hK : IsMultiCovarianceKernel K) (x x' : X) (i j : ι) :
    K x x' i j = K x' x j i := IsCovarianceKernel.symm hK (x, i) (x', j)

/-- Diagonal nonnegativity of a multi-output covariance kernel: `0 ≤ K x x i i`. -/
theorem diag_nonneg {K : X → X → Matrix ι ι ℝ} (hK : IsMultiCovarianceKernel K) (x : X) (i : ι) :
    0 ≤ K x x i i := IsCovarianceKernel.diag_nonneg hK (x, i)

/-- Cauchy–Schwarz bound for a multi-output covariance kernel:
`(K x x' i j) ^ 2 ≤ K x x i i * K x' x' j j`. -/
theorem sq_le_mul {K : X → X → Matrix ι ι ℝ} (hK : IsMultiCovarianceKernel K)
    (x x' : X) (i j : ι) : (K x x' i j) ^ 2 ≤ K x x i i * K x' x' j j := by
  simpa only [sq_abs, flattenMultiKernel_apply] using
    IsCovarianceKernel.sq_le_mul_diag hK (x, i) (x', j)

/-- Zero-diagonal degeneracy: if `K x x i i = 0`, then `K x' x j i = 0` for all `x'` and `j`. -/
theorem eq_zero_of_diag_zero {K : X → X → Matrix ι ι ℝ} (hK : IsMultiCovarianceKernel K)
    {x : X} {i : ι} (h0 : K x x i i = 0) (x' : X) (j : ι) : K x' x j i = 0 :=
  sq_eq_zero_iff.mp (le_antisymm (by simpa [h0] using hK.sq_le_mul x' x j i) (sq_nonneg _))

/-- Left zero-diagonal degeneracy: if `K x x i i = 0`, then `K x x' i j = 0` for all `x'` and `j`.
-/
theorem eq_zero_of_diag_zero_left {K : X → X → Matrix ι ι ℝ} (hK : IsMultiCovarianceKernel K)
    {x : X} {i : ι} (h0 : K x x i i = 0) (x' : X) (j : ι) : K x x' i j = 0 := by
  rw [hK.symm x x' i j]; exact hK.eq_zero_of_diag_zero h0 x' j

end IsMultiCovarianceKernel

/-- A multi-output stochastic process `f : X → Ω → EuclideanSpace ℝ ι` is a **mean-covariance
multi-output Gaussian process** with mean `m` and covariance kernel `K` under `P` if its
coordinate flattening `flattenMultiProcess f` satisfies `IsMeanCovGaussianProcess` with mean
`flattenMultiMean m` and kernel `flattenMultiKernel K`. -/
@[expose] def IsMeanCovMultiGaussianProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (f : X → Ω → EuclideanSpace ℝ ι) (m : X → EuclideanSpace ℝ ι)
    (K : X → X → Matrix ι ι ℝ) (P : Measure Ω) : Prop :=
  IsMeanCovGaussianProcess (flattenMultiProcess f) (flattenMultiMean m) (flattenMultiKernel K) P

theorem isMeanCovMultiGaussianProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (f : X → Ω → EuclideanSpace ℝ ι) (m : X → EuclideanSpace ℝ ι)
    (K : X → X → Matrix ι ι ℝ) (P : Measure Ω) :
    IsMeanCovMultiGaussianProcess f m K P =
      IsMeanCovGaussianProcess (flattenMultiProcess f) (flattenMultiMean m)
        (flattenMultiKernel K) P := rfl

@[simp, grind =]
theorem isMeanCovMultiGaussianProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : X → Ω → EuclideanSpace ℝ ι} {m : X → EuclideanSpace ℝ ι}
    {K : X → X → Matrix ι ι ℝ} {P : Measure Ω} :
    IsMeanCovMultiGaussianProcess f m K P ↔
      IsMeanCovGaussianProcess (flattenMultiProcess f) (flattenMultiMean m)
        (flattenMultiKernel K) P := Iff.rfl

namespace IsMeanCovMultiGaussianProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {f : X → Ω → EuclideanSpace ℝ ι} {m : X → EuclideanSpace ℝ ι}
  {K : X → X → Matrix ι ι ℝ}

/-- The covariance kernel `K` of a `IsMeanCovMultiGaussianProcess` is a multi-output covariance
kernel. -/
theorem isMultiCovarianceKernel (h : IsMeanCovMultiGaussianProcess f m K P) :
    IsMultiCovarianceKernel K := h.isCovarianceKernel

/-- The ambient measure `P` of a `IsMeanCovMultiGaussianProcess` is a probability measure. -/
theorem isProbabilityMeasure (h : IsMeanCovMultiGaussianProcess f m K P) :
    IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure

/-- Coordinate expectation formula: `∫ ω, f x ω i ∂P = m x i`. -/
theorem integral_eval_coord (h : IsMeanCovMultiGaussianProcess f m K P) (x : X) (i : ι) :
    ∫ ω, f x ω i ∂P = m x i := h.integral_eq (x, i)

/-- Coordinate cross-covariance formula: `cov[fun ω ↦ f x ω i, fun ω ↦ f x' ω j; P] = K x x' i j`.
-/
theorem covariance_eval_coord (h : IsMeanCovMultiGaussianProcess f m K P) (x x' : X) (i j : ι) :
    cov[fun ω ↦ f x ω i, fun ω ↦ f x' ω j; P] = K x x' i j := h.covariance_eq (x, i) (x', j)

/-- Univariate Gaussian marginal law of any coordinate evaluation `ω ↦ f x ω i`. -/
theorem hasLaw_eval_coord (h : IsMeanCovMultiGaussianProcess f m K P) (x : X) (i : ι) :
    HasLaw (fun ω ↦ f x ω i) (gaussianReal (m x i) (K x x i i).toNNReal) P := h.hasLaw_eval (x, i)

/-- Joint multivariate Gaussian law of any finite family of space-output coordinate evaluations
`ps : κ → X × ι`. -/
theorem hasLaw_toLp_coords {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : IsMeanCovMultiGaussianProcess f m K P) (ps : κ → X × ι) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun k ↦ f (ps k).1 ω (ps k).2)
      (multivariateGaussian (WithLp.toLp 2 fun k ↦ m (ps k).1 (ps k).2)
        (Matrix.of fun k l ↦ K (ps k).1 (ps l).1 (ps k).2 (ps l).2)) P := h.hasLaw_toLp ps

/-- Multivariate Gaussian law of a single-site evaluation `ω ↦ f x ω` in `EuclideanSpace ℝ ι`. -/
theorem hasLaw_eval [Fintype ι] [DecidableEq ι]
    (h : IsMeanCovMultiGaussianProcess f m K P) (x : X) :
    HasLaw (fun ω ↦ f x ω) (multivariateGaussian (m x) (K x x)) P := by
  simpa only [show (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ f x ω i) = fun ω ↦ f x ω from by ext ω i; rfl,
    show (WithLp.toLp 2 fun i : ι ↦ m x i) = m x from by ext i; rfl,
    show (Matrix.of fun i j : ι ↦ K x x i j) = K x x from by ext i j; rfl]
    using h.hasLaw_toLp_coords (fun i : ι ↦ (x, i))

/-- Path-space Gaussianity: if `f : Ω → C(X, EuclideanSpace ℝ ι)` has continuous paths on a compact
metric space `X` and `IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) m K P`, then `f` has a
Gaussian law on `C(X, EuclideanSpace ℝ ι)`. -/
theorem hasGaussianLaw_continuousMap [MetricSpace X] [CompactSpace X] [Finite ι]
    {g : Ω → C(X, EuclideanSpace ℝ ι)}
    (h : IsMeanCovMultiGaussianProcess (fun x ω ↦ g ω x) m K P) : HasGaussianLaw g P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure; cases nonempty_fintype ι
  refine ProbabilityTheory.hasGaussianLaw_continuousMap g (fun x ↦
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun i ↦ h.isGaussianProcess.aemeasurable (x, i))) (fun n xs ↦ ?_)
  classical
  let I : Finset (X × ι) := Finset.univ.image (fun p : Fin n × ι ↦ (xs p.1, p.2))
  let L : (I → ℝ) →L[ℝ] (Fin n → EuclideanSpace ℝ ι) :=
    { toFun := fun v k ↦ WithLp.toLp 2 fun j : ι ↦
        v ⟨(xs k, j), Finset.mem_image.2 ⟨(k, j), Finset.mem_univ _, rfl⟩⟩
      map_add' := fun _ _ ↦ by ext k j; rfl
      map_smul' := fun _ _ ↦ by ext k j; rfl
      cont := continuous_pi fun k ↦
        (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun j ↦ continuous_apply _) }
  rw [show (fun ω (k : Fin n) ↦ g ω (xs k)) =
    L ∘ (fun ω ↦ I.restrict (flattenMultiProcess (fun x ω ↦ g ω x) · ω)) from by ext ω k j; rfl]
  exact (h.isGaussianProcess.hasGaussianLaw I).map L

/-- Pushing a continuous-path `IsMeanCovMultiGaussianProcess` forward along the path map `g`
yields the canonical coordinate evaluation `IsMeanCovMultiGaussianProcess` on `P.map g`. -/
theorem map_continuousMap [MetricSpace X] [Finite ι]
    {g : Ω → C(X, EuclideanSpace ℝ ι)} (hg : AEMeasurable g P)
    (h : IsMeanCovMultiGaussianProcess (fun x ω ↦ g ω x) m K P) :
    IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) m K (P.map g) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance
  cases nonempty_fintype ι; rw [isMeanCovMultiGaussianProcess_iff]
  have hcoord : ∀ x i, Continuous (fun γ : C(X, EuclideanSpace ℝ ι) ↦ γ x i) := fun x i ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_eval_const x)
  refine ⟨⟨fun I ↦ ?_⟩, ?_, ?_⟩
  · have hcont : Continuous
        (fun γ : C(X, EuclideanSpace ℝ ι) ↦ I.restrict (flattenMultiProcess (fun x γ ↦ γ x) · γ)) :=
      continuous_pi fun p ↦ hcoord p.val.1 p.val.2
    refine ⟨hcont.aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hcont.aemeasurable hg]
    exact (h.isGaussianProcess.hasGaussianLaw I).isGaussian_map
  · rintro ⟨x, i⟩
    change ∫ γ : C(X, EuclideanSpace ℝ ι), γ x i ∂(P.map g) = m x i
    rw [integral_map hg (hcoord x i).aestronglyMeasurable]; exact h.integral_eval_coord x i
  · rintro ⟨x, i⟩ ⟨x', j⟩
    change cov[fun γ : C(X, EuclideanSpace ℝ ι) ↦ γ x i,
      fun γ : C(X, EuclideanSpace ℝ ι) ↦ γ x' j; P.map g] = K x x' i j
    rw [covariance_map (hcoord x i).aestronglyMeasurable (hcoord x' j).aestronglyMeasurable hg]
    exact h.covariance_eval_coord x x' i j

end IsMeanCovMultiGaussianProcess

end MultiOutputProcess

/-! ### 3. Batch and Rank-1 Multi-Output Kriging Conditioning -/

section MultiKriging

variable {X ι : Type*}

/-- Observation covariance matrix `K_nn + diag(v)` for `N` space-output observations `obs` with
diagonal noise variances `v`. -/
@[expose] noncomputable def multiKrigingObsCov (K : X → X → Matrix ι ι ℝ) {N : ℕ}
    (obs : Fin N → X × ι) (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun a b ↦ flattenMultiKernel K (obs a) (obs b)) + Matrix.diagonal v

theorem multiKrigingObsCov_def (K : X → X → Matrix ι ι ℝ) {N : ℕ}
    (obs : Fin N → X × ι) (v : Fin N → ℝ) :
    multiKrigingObsCov K obs v =
      Matrix.of (fun a b ↦ flattenMultiKernel K (obs a) (obs b)) + Matrix.diagonal v := rfl

@[simp, grind =]
theorem multiKrigingObsCov_apply (K : X → X → Matrix ι ι ℝ) {N : ℕ}
    (obs : Fin N → X × ι) (v : Fin N → ℝ) [DecidableEq (Fin N)] (a b : Fin N) :
    multiKrigingObsCov K obs v a b =
      K (obs a).1 (obs b).1 (obs a).2 (obs b).2 + if a = b then v a else 0 := by
  dsimp [multiKrigingObsCov, flattenMultiKernel]; simp [Matrix.diagonal_apply]

/-- Batch multi-output simple-kriging predictive mean vector at site `x : X`, wrapping
`ProbabilityTheory.simpleKrigingPredMean` on `X × ι`. -/
@[expose] noncomputable def multiKrigingPredMean (m : X → EuclideanSpace ℝ ι)
    (K : X → X → Matrix ι ι ℝ) {N : ℕ} (obs : Fin N → X × ι) (v : Fin N → ℝ)
    (y : Fin N → ℝ) (x : X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (simpleKrigingPredMean (multiKrigingObsCov K obs v)
    (Matrix.of fun i a ↦ flattenMultiKernel K (x, i) (obs a)) y
    (fun a ↦ flattenMultiMean m (obs a)) (fun i ↦ flattenMultiMean m (x, i)))

theorem multiKrigingPredMean_def (m : X → EuclideanSpace ℝ ι)
    (K : X → X → Matrix ι ι ℝ) {N : ℕ} (obs : Fin N → X × ι) (v : Fin N → ℝ)
    (y : Fin N → ℝ) (x : X) :
    multiKrigingPredMean m K obs v y x =
      WithLp.toLp 2 (simpleKrigingPredMean (multiKrigingObsCov K obs v)
        (Matrix.of fun i a ↦ flattenMultiKernel K (x, i) (obs a)) y
        (fun a ↦ flattenMultiMean m (obs a)) (fun i ↦ flattenMultiMean m (x, i))) := rfl

@[simp, grind =]
theorem multiKrigingPredMean_apply (m : X → EuclideanSpace ℝ ι)
    (K : X → X → Matrix ι ι ℝ) {N : ℕ} (obs : Fin N → X × ι) (v : Fin N → ℝ)
    (y : Fin N → ℝ) (x : X) (i : ι) :
    multiKrigingPredMean m K obs v y x i =
      simpleKrigingPredMean (multiKrigingObsCov K obs v)
        (Matrix.of fun j a ↦ flattenMultiKernel K (x, j) (obs a)) y
        (fun a ↦ flattenMultiMean m (obs a)) (fun j ↦ flattenMultiMean m (x, j)) i := rfl

/-- Batch multi-output simple-kriging predictive covariance matrix between `x` and `x'`, wrapping
`ProbabilityTheory.simpleKrigingPredCov` on `X × ι`. -/
@[expose] noncomputable def multiKrigingPredCov (K : X → X → Matrix ι ι ℝ) {N : ℕ}
    (obs : Fin N → X × ι) (v : Fin N → ℝ) (x x' : X) : Matrix ι ι ℝ :=
  (simpleKrigingPredCov
    (Matrix.of fun u w : ι ⊕ ι ↦
      flattenMultiKernel K (Sum.elim (fun i ↦ (x, i)) (fun j ↦ (x', j)) u)
        (Sum.elim (fun i ↦ (x, i)) (fun j ↦ (x', j)) w))
    (Matrix.of fun u a ↦
      flattenMultiKernel K (Sum.elim (fun i ↦ (x, i)) (fun j ↦ (x', j)) u) (obs a))
    (multiKrigingObsCov K obs v)).submatrix Sum.inl Sum.inr

theorem multiKrigingPredCov_def (K : X → X → Matrix ι ι ℝ) {N : ℕ}
    (obs : Fin N → X × ι) (v : Fin N → ℝ) (x x' : X) :
    multiKrigingPredCov K obs v x x' =
      (simpleKrigingPredCov
        (Matrix.of fun u w : ι ⊕ ι ↦
          flattenMultiKernel K (Sum.elim (fun i ↦ (x, i)) (fun j ↦ (x', j)) u)
            (Sum.elim (fun i ↦ (x, i)) (fun j ↦ (x', j)) w))
        (Matrix.of fun u a ↦
          flattenMultiKernel K (Sum.elim (fun i ↦ (x, i)) (fun j ↦ (x', j)) u) (obs a))
        (multiKrigingObsCov K obs v)).submatrix Sum.inl Sum.inr := rfl

@[simp, grind =]
theorem multiKrigingPredCov_apply (K : X → X → Matrix ι ι ℝ) {N : ℕ}
    (obs : Fin N → X × ι) (v : Fin N → ℝ) (x x' : X) (i j : ι) :
    multiKrigingPredCov K obs v x x' i j =
      K x x' i j - ∑ a : Fin N, ∑ b : Fin N,
        K x (obs a).1 i (obs a).2 * (multiKrigingObsCov K obs v)⁻¹ a b *
          K x' (obs b).1 j (obs b).2 := by
  simp only [multiKrigingPredCov_def, Matrix.submatrix_apply, simpleKrigingPredCov_apply,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, flattenMultiKernel_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ rfl

/-- Zero-observation (`N = 0`) reduction of `ProbabilityTheory.multiKrigingPredMean` to the prior
mean `m`. -/
@[simp, grind =]
theorem multiKrigingPredMean_zero (m : X → EuclideanSpace ℝ ι)
    (K : X → X → Matrix ι ι ℝ) (obs : Fin 0 → X × ι) (v : Fin 0 → ℝ) (y : Fin 0 → ℝ) :
    multiKrigingPredMean m K obs v y = m := by
  ext x i; simp [multiKrigingPredMean_apply, simpleKrigingPredMean_apply]

/-- Zero-observation (`N = 0`) reduction of `ProbabilityTheory.multiKrigingPredCov` to the prior
covariance kernel `K`. -/
@[simp, grind =]
theorem multiKrigingPredCov_zero (K : X → X → Matrix ι ι ℝ)
    (obs : Fin 0 → X × ι) (v : Fin 0 → ℝ) : multiKrigingPredCov K obs v = K := by
  ext x x' i j; simp [multiKrigingPredCov_apply]

/-- Rank-1 sequential multi-output kriging mean update after observing `y₀` at `(x₀, i₀)` with
noise variance `v₀`. -/
@[expose] noncomputable def gpStepMean (m : X → EuclideanSpace ℝ ι) (K : X → X → Matrix ι ι ℝ)
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) (y₀ : ℝ) (x : X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ m x i + (K x x₀ i i₀ / (K x₀ x₀ i₀ i₀ + v₀)) * (y₀ - m x₀ i₀)

theorem gpStepMean_def (m : X → EuclideanSpace ℝ ι) (K : X → X → Matrix ι ι ℝ)
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) (y₀ : ℝ) :
    gpStepMean m K x₀ i₀ v₀ y₀ =
      fun x ↦ WithLp.toLp 2 fun i ↦
        m x i + (K x x₀ i i₀ / (K x₀ x₀ i₀ i₀ + v₀)) * (y₀ - m x₀ i₀) := rfl

@[simp, grind =]
theorem gpStepMean_apply (m : X → EuclideanSpace ℝ ι) (K : X → X → Matrix ι ι ℝ)
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) (y₀ : ℝ) (x : X) (i : ι) :
    gpStepMean m K x₀ i₀ v₀ y₀ x i =
      m x i + (K x x₀ i i₀ / (K x₀ x₀ i₀ i₀ + v₀)) * (y₀ - m x₀ i₀) := rfl

/-- Rank-1 sequential multi-output kriging covariance update after observing `(x₀, i₀)` with
noise variance `v₀`. -/
@[expose] noncomputable def gpStepCov (K : X → X → Matrix ι ι ℝ)
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) (x x' : X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ K x x' i j - (K x x₀ i i₀ * K x₀ x' i₀ j) / (K x₀ x₀ i₀ i₀ + v₀)

theorem gpStepCov_def (K : X → X → Matrix ι ι ℝ) (x₀ : X) (i₀ : ι) (v₀ : ℝ) :
    gpStepCov K x₀ i₀ v₀ =
      fun x x' ↦ Matrix.of fun i j ↦
        K x x' i j - (K x x₀ i i₀ * K x₀ x' i₀ j) / (K x₀ x₀ i₀ i₀ + v₀) := rfl

@[simp, grind =]
theorem gpStepCov_apply (K : X → X → Matrix ι ι ℝ)
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) (x x' : X) (i j : ι) :
    gpStepCov K x₀ i₀ v₀ x x' i j =
      K x x' i j - (K x x₀ i i₀ * K x₀ x' i₀ j) / (K x₀ x₀ i₀ i₀ + v₀) := rfl

private lemma multiKrigingObsCov_finOne_inv (K : X → X → Matrix ι ι ℝ)
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) :
    (multiKrigingObsCov K (fun _ : Fin 1 ↦ (x₀, i₀)) (fun _ ↦ v₀))⁻¹ 0 0 =
      (K x₀ x₀ i₀ i₀ + v₀)⁻¹ := by
  rw [show multiKrigingObsCov K (fun _ : Fin 1 ↦ (x₀, i₀)) (fun _ ↦ v₀) =
        Matrix.of fun _ _ : Fin 1 ↦ K x₀ x₀ i₀ i₀ + v₀ by
      ext a b; fin_cases a; fin_cases b; simp,
    Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one]
  simp [Ring.inverse_eq_inv']

/-- Single-observation (`N = 1`) reduction of `ProbabilityTheory.multiKrigingPredMean` to
`ProbabilityTheory.gpStepMean`. -/
theorem multiKrigingPredMean_one (m : X → EuclideanSpace ℝ ι)
    (K : X → X → Matrix ι ι ℝ) (x₀ : X) (i₀ : ι) (v₀ y₀ : ℝ) :
    multiKrigingPredMean m K (fun _ : Fin 1 ↦ (x₀, i₀)) (fun _ ↦ v₀) (fun _ ↦ y₀) =
      gpStepMean m K x₀ i₀ v₀ y₀ := by
  ext x i
  rw [multiKrigingPredMean_apply, simpleKrigingPredMean_apply, gpStepMean_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply, flattenMultiKernel_apply, Pi.sub_apply,
    flattenMultiMean_apply, multiKrigingObsCov_finOne_inv, div_eq_mul_inv]
  ring

/-- Single-observation (`N = 1`) reduction of `ProbabilityTheory.multiKrigingPredCov` to
`ProbabilityTheory.gpStepCov` for any multi-output covariance kernel `K`. -/
theorem multiKrigingPredCov_one {K : X → X → Matrix ι ι ℝ}
    (hK : IsMultiCovarianceKernel K) (x₀ : X) (i₀ : ι) (v₀ : ℝ) :
    multiKrigingPredCov K (fun _ : Fin 1 ↦ (x₀, i₀)) (fun _ ↦ v₀) =
      gpStepCov K x₀ i₀ v₀ := by
  ext x x' i j
  rw [multiKrigingPredCov_apply, gpStepCov_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    multiKrigingObsCov_finOne_inv, hK.symm x' x₀ j i₀, div_eq_mul_inv]
  ring

/-- **Kernel preservation under rank-1 kriging updates**: if `K` is a multi-output covariance kernel
and `0 ≤ v₀`, then `gpStepCov K x₀ i₀ v₀` is again a multi-output covariance kernel. -/
theorem IsMultiCovarianceKernel.gpStepCov {K : X → X → Matrix ι ι ℝ}
    (hK : IsMultiCovarianceKernel K) (x₀ : X) (i₀ : ι) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) :
    IsMultiCovarianceKernel (ProbabilityTheory.gpStepCov K x₀ i₀ v₀) := by
  classical
  set d : ℝ := K x₀ x₀ i₀ i₀ + v₀
  rcases eq_or_lt_of_le (add_nonneg (hK.diag_nonneg x₀ i₀) hv₀) with hd0 | hd_pos
  · have hK0 : K x₀ x₀ i₀ i₀ = 0 := by linarith [hK.diag_nonneg x₀ i₀]
    rwa [show ProbabilityTheory.gpStepCov K x₀ i₀ v₀ = K by
      ext x x' i j; simp [ProbabilityTheory.gpStepCov_apply, hK.eq_zero_of_diag_zero hK0 x i]]
  · intro I
    let K_nn : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ d
    let K_mm : Matrix I I ℝ := Matrix.of fun p q : I ↦ flattenMultiKernel K p.val q.val
    let K_mn : Matrix I Unit ℝ := Matrix.of fun p _ ↦ flattenMultiKernel K p.val (x₀, i₀)
    have hK_nn_posdef : K_nn.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext u v; rfl) fun x hx ↦ ?_
      have hx0 : x () ≠ 0 := fun h0 ↦ hx (funext fun () ↦ h0)
      rw [show star x ⬝ᵥ (K_nn *ᵥ x) = x () ^ 2 * d by
        simp [dotProduct, Matrix.mulVec, K_nn, sq]; ring]
      exact mul_pos (sq_pos_of_ne_zero hx0) hd_pos
    have hinv : K_nn⁻¹ = Matrix.of fun _ _ ↦ d⁻¹ := Matrix.inv_eq_right_inv (by
      ext u v; simp only [Matrix.mul_apply, K_nn, Matrix.of_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single () (fun b _ hb ↦ absurd (Subsingleton.elim b ()) hb)
        (fun h ↦ absurd (Finset.mem_univ ()) h)]
      exact mul_inv_cancel₀ hd_pos.ne')
    have hschur : (Matrix.of fun p q : I ↦
        flattenMultiKernel (ProbabilityTheory.gpStepCov K x₀ i₀ v₀) p.val q.val) =
        simpleKrigingPredCov K_mm K_mn K_nn := by
      ext p q
      rw [simpleKrigingPredCov_apply, hinv]
      simp [flattenMultiKernel, ProbabilityTheory.gpStepCov, K_mm, K_mn, Matrix.mul_apply,
        Function.swap, hK.symm q.val.1 x₀ q.val.2 i₀, div_eq_mul_inv, d]
      ring
    let idx : Unit ⊕ I → (insert (x₀, i₀) I : Finset (X × ι)) :=
      Sum.elim (fun _ ↦ ⟨(x₀, i₀), Finset.mem_insert_self _ _⟩)
        (fun p : I ↦ ⟨p.val, Finset.mem_insert_of_mem p.property⟩)
    let B₁ : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ := (Matrix.of fun y y' :
      (insert (x₀, i₀) I : Finset (X × ι)) ↦ flattenMultiKernel K y.val y'.val).submatrix idx idx
    let B₂ : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ := Matrix.fromBlocks (Matrix.of fun _ _ ↦ v₀) 0 0 0
    have hB₂ : B₂.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
      · ext u w; rcases u with u | u <;> rcases w with w | w <;> simp [B₂]
      · rw [show star z ⬝ᵥ (B₂ *ᵥ z) = z (Sum.inl ()) ^ 2 * v₀ by
          simp [dotProduct, Matrix.mulVec, B₂, Fintype.sum_sum_type, sq]; ring]
        exact mul_nonneg (sq_nonneg _) hv₀
    have hblock : Matrix.fromBlocks K_nn K_mnᵀ K_mn K_mm = B₁ + B₂ := by
      ext u w; rcases u with u | u <;> rcases w with w | w
      · simp [B₁, B₂, idx, K_nn, d, add_comm]
      · simp only [fromBlocks_apply₁₂, transpose_apply, Matrix.add_apply, B₁, B₂, idx, K_mn,
          Matrix.submatrix_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply,
          add_zero]
        exact IsCovarianceKernel.symm hK w.val (x₀, i₀)
      · simp [B₁, B₂, idx, K_mn]
      · simp [B₁, B₂, idx, K_mm]
    rw [hschur]; exact posSemidef_simpleKrigingPredCov hK_nn_posdef
      (hblock ▸ ((hK (insert (x₀, i₀) I)).submatrix idx).add hB₂)

/-- **Pointwise variance reduction under rank-1 kriging**: for any multi-output covariance kernel
`K` and `0 ≤ v₀`, the diagonal predictive variance satisfies
`gpStepCov K x₀ i₀ v₀ x x i i ≤ K x x i i`. -/
theorem IsMultiCovarianceKernel.gpStepCov_diag_le {K : X → X → Matrix ι ι ℝ}
    (hK : IsMultiCovarianceKernel K) (x₀ : X) (i₀ : ι) {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
    (x : X) (i : ι) :
    ProbabilityTheory.gpStepCov K x₀ i₀ v₀ x x i i ≤ K x x i i := by
  rw [ProbabilityTheory.gpStepCov_apply, hK.symm x₀ x i₀ i]
  linarith [div_nonneg (mul_self_nonneg (K x x₀ i i₀))
    (add_nonneg (hK.diag_nonneg x₀ i₀) hv₀)]

section Continuity

variable [TopologicalSpace X]

/-- Continuity of `ProbabilityTheory.gpStepMean` in `x : X` when `m` and `K` are continuous. -/
theorem continuous_gpStepMean [Finite ι] {m : X → EuclideanSpace ℝ ι} (hm : Continuous m)
    {K : X → X → Matrix ι ι ℝ} (hK : Continuous (fun p : X × X ↦ K p.1 p.2))
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) (y₀ : ℝ) : Continuous (gpStepMean m K x₀ i₀ v₀ y₀) := by
  cases nonempty_fintype ι
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hm)).add
    (((((continuous_apply_apply i i₀).comp hK).comp
      (continuous_id.prodMk continuous_const)).div_const _).mul_const _)

/-- Joint continuity of `ProbabilityTheory.gpStepCov` in `(x, x') : X × X` when `K` is jointly
continuous. -/
theorem continuous_gpStepCov {K : X → X → Matrix ι ι ℝ}
    (hK : Continuous (fun p : X × X ↦ K p.1 p.2)) (x₀ : X) (i₀ : ι) (v₀ : ℝ) :
    Continuous (fun p : X × X ↦ gpStepCov K x₀ i₀ v₀ p.1 p.2) :=
  continuous_matrix fun i j ↦ ((continuous_apply_apply i j).comp hK).sub
    (((((continuous_apply_apply i i₀).comp hK).comp (continuous_fst.prodMk continuous_const)).mul
      (((continuous_apply_apply i₀ j).comp hK).comp
        (continuous_const.prodMk continuous_snd))).div_const _)

/-- Continuous-map wrapper for the rank-1 sequential kriging predictive mean
`ProbabilityTheory.gpStepMean`. -/
@[expose] noncomputable def gpStepMeanCont [Finite ι] (m : C(X, EuclideanSpace ℝ ι))
    (K : C(X × X, Matrix ι ι ℝ)) (x₀ : X) (i₀ : ι) (v₀ : ℝ) (y₀ : ℝ) :
    C(X, EuclideanSpace ℝ ι) where
  toFun := gpStepMean m (fun x x' ↦ K (x, x')) x₀ i₀ v₀ y₀
  continuous_toFun := continuous_gpStepMean m.continuous K.continuous x₀ i₀ v₀ y₀

theorem gpStepMeanCont_def [Finite ι] (m : C(X, EuclideanSpace ℝ ι))
    (K : C(X × X, Matrix ι ι ℝ)) (x₀ : X) (i₀ : ι) (v₀ : ℝ) (y₀ : ℝ) :
    (gpStepMeanCont m K x₀ i₀ v₀ y₀ : X → EuclideanSpace ℝ ι) =
      gpStepMean m (fun x x' ↦ K (x, x')) x₀ i₀ v₀ y₀ := rfl

@[simp, grind =]
theorem gpStepMeanCont_apply [Finite ι] (m : C(X, EuclideanSpace ℝ ι))
    (K : C(X × X, Matrix ι ι ℝ)) (x₀ : X) (i₀ : ι) (v₀ : ℝ) (y₀ : ℝ) (x : X) (i : ι) :
    gpStepMeanCont m K x₀ i₀ v₀ y₀ x i =
      m x i + (K (x, x₀) i i₀ / (K (x₀, x₀) i₀ i₀ + v₀)) * (y₀ - m x₀ i₀) := rfl

/-- Continuous-map wrapper for the rank-1 sequential kriging predictive covariance kernel
`ProbabilityTheory.gpStepCov`. -/
@[expose] noncomputable def gpStepCovCont (K : C(X × X, Matrix ι ι ℝ))
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) : C(X × X, Matrix ι ι ℝ) where
  toFun p := gpStepCov (fun x x' ↦ K (x, x')) x₀ i₀ v₀ p.1 p.2
  continuous_toFun := continuous_gpStepCov K.continuous x₀ i₀ v₀

theorem gpStepCovCont_def (K : C(X × X, Matrix ι ι ℝ)) (x₀ : X) (i₀ : ι) (v₀ : ℝ) :
    (gpStepCovCont K x₀ i₀ v₀ : X × X → Matrix ι ι ℝ) =
      fun p ↦ gpStepCov (fun x x' ↦ K (x, x')) x₀ i₀ v₀ p.1 p.2 := rfl

@[simp, grind =]
theorem gpStepCovCont_apply (K : C(X × X, Matrix ι ι ℝ))
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) (p : X × X) (i j : ι) :
    gpStepCovCont K x₀ i₀ v₀ p i j =
      K p i j - (K (p.1, x₀) i i₀ * K (x₀, p.2) i₀ j) / (K (x₀, x₀) i₀ i₀ + v₀) := rfl

end Continuity

end MultiKriging

/-! ### 4. Standard Borel Structure on `C(X, EuclideanSpace ℝ ι)` and Sharpness Witness -/

section StandardBorelAndWitness

/-- On a compact metric space `X` and finite index type `ι`, the continuous path space
`C(X, EuclideanSpace ℝ ι)` is a standard Borel space (being Polish). -/
lemma standardBorel_continuousMap_euclidean
    (X ι : Type*) [MetricSpace X] [CompactSpace X] [Finite ι] :
    StandardBorelSpace C(X, EuclideanSpace ℝ ι) := by
  have : Fintype ι := Fintype.ofFinite ι
  have : SecondCountableTopology X := secondCountable_of_compact_metric X
  have : PolishSpace C(X, EuclideanSpace ℝ ι) :=
    { toSecondCountableTopology := ContinuousMap.instSecondCountableTopology
      toIsCompletelyMetrizableSpace := MetricSpace.toIsCompletelyMetrizableSpace }
  exact standardBorel_of_polish

/-- **Degenerate zero-variance sharpness witness for `ProbabilityTheory.gpStepCov`**: when the
prior kernel `K₀` vanishes identically and observation noise `v₀ = 0`, `gpStepCov K₀ () 0 0`
remains a valid multi-output covariance kernel equal to `0`, and when `K₁ () () 0 0 = 1` with
noiseless observation `v₀ = 0`, the posterior variance at `((), 0)` collapses sharply to `0`. -/
theorem exists_gpStepCov_degenerate_sharpness_witness :
    (∃ (K₀ : Unit → Unit → Matrix (Fin 1) (Fin 1) ℝ),
      IsMultiCovarianceKernel K₀ ∧ IsMultiCovarianceKernel (gpStepCov K₀ () 0 0) ∧
      gpStepCov K₀ () 0 0 () () 0 0 = 0) ∧
    (∃ (K₁ : Unit → Unit → Matrix (Fin 1) (Fin 1) ℝ),
      IsMultiCovarianceKernel K₁ ∧ K₁ () () 0 0 = 1 ∧
      gpStepCov K₁ () 0 0 () () 0 0 = 0) := by
  let K₀ : Unit → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  have hK₀ : IsMultiCovarianceKernel K₀ := fun I ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext u v; rfl) fun z ↦ by
      rw [show star z ⬝ᵥ ((Matrix.of fun p q : I ↦ flattenMultiKernel K₀ p.val q.val) *ᵥ z) = 0 by
        simp [dotProduct, Matrix.mulVec, K₀, flattenMultiKernel]]
  let K₁ : Unit → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ Matrix.of fun _ _ ↦ 1
  have hK₁ : IsMultiCovarianceKernel K₁ := fun I ↦ by
    classical
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext u v; rfl) fun z ↦ ?_
    rw [show star z ⬝ᵥ ((Matrix.of fun p q : I ↦ flattenMultiKernel K₁ p.val q.val) *ᵥ z) =
        (∑ u : I, z u) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, K₁, flattenMultiKernel, Matrix.of_apply,
        Pi.star_apply, RCLike.star_def, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum,
        one_mul]
      rw [Finset.sum_comm]]
    exact sq_nonneg _
  exact ⟨⟨K₀, hK₀, hK₀.gpStepCov () 0 le_rfl, by simp [gpStepCov_apply, K₀]⟩,
    ⟨K₁, hK₁, by simp [K₁], by simp [gpStepCov_apply, K₁]⟩⟩

end StandardBorelAndWitness

end ProbabilityTheory
