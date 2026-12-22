module

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Kernel Maximum Mean Discrepancy, Weak-* Metrization, and Empirical Concentration

This module develops the kernel maximum mean discrepancy (MMD) for bounded continuous
positive-semidefinite kernels on compact spaces, its weak-* metrization of `ProbabilityMeasure V`
via dense continuous-function series kernels, and non-asymptotic expectation and McDiarmid
concentration bounds for empirical measures.

## Main declarations

* `ProbabilityTheory.KernelMMD.kernelMMD`, `kernelMMD_sq_eq`, `kernelMMD_eq_iSup`,
  `continuous_kernelMeanEmbedding`, `continuous_kernelMMD`: MMD distance, double-integral
  expansion, variational RKHS unit-ball formula, and weak-* continuity.
* `ProbabilityTheory.KernelMMD.normalizedTestFn`, `seriesKernel`, `weakStarTestSeq`,
  `weakStarSeriesKernel`, `kernelMMD_weakStarSeriesKernel_sq_eq_tsum`,
  `kernelMMD_weakStarSeriesKernel_eq_zero_iff`,
  `tendsto_probabilityMeasure_iff_kernelMMD_tendsto_zero`,
  `weakStarMMDMetricSpace`, `metricSpace_topology_eq`: weak-* metrizing series kernel and metric
  space structure on `ProbabilityMeasure V`.
* `ProbabilityTheory.KernelMMD.hasBoundedDifferences_kernelMMD_empirical`,
  `integral_kernelMMD_empirical_le`, `measureReal_kernelMMD_empirical_pi_ge_le`,
  `measureReal_kernelMMD_empirical_ge_le`: empirical MMD expectation and McDiarmid tail bounds.

## References

* Andrew Warren, Anton Afanassiev, Forest Kobayashi, Young-Heon Kim, Geoffrey Schiebinger,
  *Principal Curves In Metric Spaces And The Space Of Probability Measures*, arXiv:2505.04168
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory TauCeti.Probability
open scoped BoundedContinuousFunction InnerProductSpace Topology

namespace ProbabilityTheory.KernelMMD

private lemma abs_integral_le_const {V : Type*} [MeasurableSpace V] (ρ : ProbabilityMeasure V)
    {f : V → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂(ρ : Measure V)| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (ρ : Measure V)) (f := f) (C := C)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  simpa [Real.norm_eq_abs] using h

private lemma integral_le_const {V : Type*} [MeasurableSpace V] (ρ : ProbabilityMeasure V)
    {f : V → ℝ} (hf : Integrable f (ρ : Measure V)) {C : ℝ} (hC : ∀ x, f x ≤ C) :
    ∫ x, f x ∂(ρ : Measure V) ≤ C := by
  refine (integral_mono hf (integrable_const (μ := (ρ : Measure V)) C) hC).trans_eq ?_
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-! ### 1. Kernel MMD Distance on Compact Spaces -/

section KernelMMD

private lemma featureMap_kolmogorovSpace {V : Type*} {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (x : V) :
    let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
    RKHS.featureMap hK.KolmogorovSpace x = hK.kolmogorovFeature x := by
  let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
  have h1 : ⟪RKHS.featureMap hK.KolmogorovSpace x - hK.kolmogorovFeature x,
      RKHS.featureMap hK.KolmogorovSpace x⟫_ℝ =
      (RKHS.featureMap hK.KolmogorovSpace x - hK.kolmogorovFeature x) x :=
    RKHS.inner_featureMap _ x
  have h2 : ⟪RKHS.featureMap hK.KolmogorovSpace x - hK.kolmogorovFeature x,
      hK.kolmogorovFeature x⟫_ℝ =
      (RKHS.featureMap hK.KolmogorovSpace x - hK.kolmogorovFeature x) x := by
    simp [real_inner_comm]
  rw [inner_sub_right, h1, h2, sub_self]

private lemma meanEmbedding_kolmogorovSpace {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (μ : Measure V) :
    let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
    RKHS.meanEmbedding hK.KolmogorovSpace μ = hK.kernelMeanEmbedding μ := by
  dsimp only
  let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  rw [RKHS.meanEmbedding_def, Matrix.PosSemidef.kernelMeanEmbedding_def]
  simp_rw [featureMap_kolmogorovSpace hK]

/-- The kernel maximum mean discrepancy (MMD) between two probability measures `μ` and `ν` with
respect to a positive-semidefinite kernel `K : V → V → ℝ`, factored onto `RKHS.mmd` on
`hK.KolmogorovSpace`. -/
noncomputable def kernelMMD {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (μ ν : ProbabilityMeasure V) : ℝ :=
  letI : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  RKHS.mmd hK.KolmogorovSpace (μ : Measure V) (ν : Measure V)

/-- Definitional unfolding of `ProbabilityTheory.KernelMMD.kernelMMD`. -/
theorem kernelMMD_def {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (μ ν : ProbabilityMeasure V) :
    kernelMMD hK μ ν =
      ‖hK.kernelMeanEmbedding (μ : Measure V) - hK.kernelMeanEmbedding (ν : Measure V)‖ := by
  let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  rw [kernelMMD, RKHS.mmd_def, meanEmbedding_kolmogorovSpace, meanEmbedding_kolmogorovSpace]

/-- The kernel MMD is always nonnegative. -/
theorem kernelMMD_nonneg {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (μ ν : ProbabilityMeasure V) : 0 ≤ kernelMMD hK μ ν := by
  let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  exact RKHS.mmd_nonneg _ _

/-- The kernel MMD between a probability measure and itself vanishes. -/
@[simp] theorem kernelMMD_self {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (μ : ProbabilityMeasure V) : kernelMMD hK μ μ = 0 := by
  let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  exact RKHS.mmd_self _

/-- Symmetry of the kernel MMD. -/
theorem kernelMMD_comm {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (μ ν : ProbabilityMeasure V) :
    kernelMMD hK μ ν = kernelMMD hK ν μ := by
  let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  exact RKHS.mmd_comm _ _

/-- Triangle inequality for the kernel MMD. -/
theorem kernelMMD_triangle {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (μ ν ρ : ProbabilityMeasure V) :
    kernelMMD hK μ ρ ≤ kernelMMD hK μ ν + kernelMMD hK ν ρ := by
  let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  exact RKHS.mmd_triangle _ _ _

/-- Squared kernel MMD expressed as a double-integral energy expansion for a jointly continuous
positive-semidefinite kernel on a compact space. -/
theorem kernelMMD_sq_eq {V : Type*} [TopologicalSpace V] [CompactSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) (μ ν : ProbabilityMeasure V) :
    (kernelMMD hK μ ν) ^ 2 =
      ∫ y, ∫ x, K x y ∂(μ : Measure V) ∂(μ : Measure V) -
        2 * ∫ y, ∫ x, K x y ∂(μ : Measure V) ∂(ν : Measure V) +
        ∫ y, ∫ x, K x y ∂(ν : Measure V) ∂(ν : Measure V) := by
  rw [kernelMMD_def]
  exact hK.norm_kernelMeanEmbedding_sub_sq
    (hK.integrable_kolmogorovFeature hKc (μ : Measure V))
    (hK.integrable_kolmogorovFeature hKc (ν : Measure V))

/-- Variational RKHS unit-ball representation of the kernel MMD on a compact space:
`kernelMMD hK μ ν = sup_{‖f‖ ≤ 1} |∫ f dμ - ∫ f dν|`. -/
theorem kernelMMD_eq_iSup {V : Type*} [TopologicalSpace V] [CompactSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) (μ ν : ProbabilityMeasure V) :
    let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
    kernelMMD hK μ ν =
      ⨆ (f : hK.KolmogorovSpace) (_ : ‖f‖ ≤ 1),
        |∫ x, f x ∂(μ : Measure V) - ∫ x, f x ∂(ν : Measure V)| := by
  let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
  have hfeat : RKHS.featureMap hK.KolmogorovSpace = hK.kolmogorovFeature :=
    funext (featureMap_kolmogorovSpace hK)
  have hμ : Integrable (RKHS.featureMap hK.KolmogorovSpace) (μ : Measure V) := by
    rw [hfeat]; exact hK.integrable_kolmogorovFeature hKc (μ : Measure V)
  have hν : Integrable (RKHS.featureMap hK.KolmogorovSpace) (ν : Measure V) := by
    rw [hfeat]; exact hK.integrable_kolmogorovFeature hKc (ν : Measure V)
  change RKHS.mmd hK.KolmogorovSpace (μ : Measure V) (ν : Measure V) = _
  rw [RKHS.mmd_eq_sSup_unitBall hμ hν]
  set F : hK.KolmogorovSpace → ℝ :=
    fun f ↦ |∫ x, f x ∂(μ : Measure V) - ∫ x, f x ∂(ν : Measure V)|
  have hbdd : BddAbove (Set.range fun f : hK.KolmogorovSpace ↦ ⨆ (_ : ‖f‖ ≤ 1), F f) := by
    refine ⟨RKHS.mmd hK.KolmogorovSpace (μ : Measure V) (ν : Measure V), ?_⟩
    rintro _ ⟨f, rfl⟩
    dsimp only
    by_cases hf : ‖f‖ ≤ 1
    · rw [ciSup_pos hf]
      exact (RKHS.abs_integral_sub_le_norm_mul_mmd f hμ hν).trans
        (by simpa using mul_le_mul_of_nonneg_right hf (RKHS.mmd_nonneg _ _))
    · rw [ciSup_neg hf, Real.sSup_empty]
      exact RKHS.mmd_nonneg _ _
  refine le_antisymm
    (csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp [F]⟩ ?_)
    (ciSup_le fun f ↦ ?_)
  · rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    exact (ciSup_pos hf).symm.trans_le (le_ciSup hbdd f)
  · by_cases hf : ‖f‖ ≤ 1
    · rw [ciSup_pos hf]
      refine le_csSup ⟨RKHS.mmd hK.KolmogorovSpace (μ : Measure V) (ν : Measure V), ?_⟩
        ⟨f, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hf), rfl⟩
      rintro _ ⟨g, hg, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hg
      exact (RKHS.abs_integral_sub_le_norm_mul_mmd g hμ hν).trans
        (by simpa using mul_le_mul_of_nonneg_right hg (RKHS.mmd_nonneg _ _))
    · rw [ciSup_neg hf, Real.sSup_empty]
      exact Real.sSup_nonneg (by rintro _ ⟨g, _, rfl⟩; exact abs_nonneg _)

private lemma continuous_integral_kernel {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) (σ : ProbabilityMeasure V) :
    Continuous (fun y : V ↦ ∫ x, K x y ∂(σ : Measure V)) := by
  have hsymm (x y : V) : K x y = K y x := by simpa using (hK.isHermitian.apply x y).symm
  have heq : (fun y : V ↦ ∫ x, K x y ∂(σ : Measure V)) =
      fun y ↦ ⟪hK.kernelMeanEmbedding (σ : Measure V), hK.kolmogorovFeature y⟫_ℝ := by
    funext y; simp_rw [hsymm _ y]
    rw [real_inner_comm, hK.inner_kolmogorovFeature_kernelMeanEmbedding
      (hK.integrable_kolmogorovFeature hKc (σ : Measure V))]
  rw [heq]
  exact (innerSL ℝ (hK.kernelMeanEmbedding (σ : Measure V))).continuous.comp
    (hK.continuous_kolmogorovFeature hKc)

/-- On a compact space, the kernel mean embedding of a jointly continuous positive-semidefinite
kernel is continuous with respect to the topology of weak convergence on `ProbabilityMeasure V`. -/
theorem continuous_kernelMeanEmbedding {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) :
    Continuous (fun μ : ProbabilityMeasure V ↦ hK.kernelMeanEmbedding (μ : Measure V)) := by
  rw [continuous_iff_continuousAt]; intro μ₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε ^ 2 / 7; have hδ : 0 < δ := by positivity
  let Φ : V → C(V, ℝ) := fun y ↦ ⟨fun x ↦ K x y, hKc.comp (continuous_id.prodMk continuous_const)⟩
  let Φb : V → V →ᵇ ℝ := fun y ↦ BoundedContinuousFunction.mkOfCompact (Φ y)
  have hΦb_cont : Continuous Φb :=
    (ContinuousMap.isometryEquivBoundedOfCompact (α := V) (β := ℝ)).continuous.comp
      (ContinuousMap.continuous_of_continuous_uncurry Φ (hKc.comp continuous_swap))
  obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun y : V ↦ {y' : V | dist (Φb y') (Φb y) < δ})
    (fun y ↦ Metric.isOpen_ball.preimage hΦb_cont)
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, by simpa using hδ⟩
  have hneigh : ∀ᶠ (μ : ProbabilityMeasure V) in 𝓝 μ₀,
      ∀ y₀ ∈ s, |∫ x, Φb y₀ x ∂(μ : Measure V) - ∫ x, Φb y₀ x ∂(μ₀ : Measure V)| < δ :=
    (Filter.eventually_all_finset s).mpr fun y₀ _ ↦ (Metric.tendsto_nhds.mp
      ((ProbabilityMeasure.continuous_integral (Φb y₀)).tendsto μ₀)
      δ hδ).mono fun μ hμ ↦ by simpa [Real.dist_eq] using hμ
  refine hneigh.mono fun μ hμ ↦ ?_
  have hdiff (y : V) : |∫ x, K x y ∂(μ : Measure V) - ∫ x, K x y ∂(μ₀ : Measure V)| ≤ 3 * δ := by
    have hy := hs_cover (Set.mem_univ y); simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨y₀, hy₀s, hy₀_dist⟩ := hy
    have hint_diff (ρ : ProbabilityMeasure V) :
        |∫ x, K x y ∂(ρ : Measure V) - ∫ x, Φb y₀ x ∂(ρ : Measure V)| ≤ δ := by
      change |∫ x, (Φ y) x ∂(ρ : Measure V) - ∫ x, (Φb y₀) x ∂(ρ : Measure V)| ≤ δ
      rw [← integral_sub (ContinuousMap.integrable (Φ y) (ρ : Measure V))
        (BoundedContinuousFunction.integrable (ρ : Measure V) (Φb y₀))]
      exact abs_integral_le_const ρ fun x ↦ (BoundedContinuousFunction.norm_coe_le_norm
        (Φb y - Φb y₀) x).trans ((dist_eq_norm (Φb y) (Φb y₀)).symm ▸ hy₀_dist.le)
    have h1 := hint_diff μ; have h2 := (hμ y₀ hy₀s).le; have h3 := hint_diff μ₀
    rw [abs_sub_comm (∫ x, K x y ∂(μ₀ : Measure V)) (∫ x, Φb y₀ x ∂(μ₀ : Measure V))] at h3
    linarith [abs_sub_le (∫ x, K x y ∂(μ : Measure V)) (∫ x, Φb y₀ x ∂(μ : Measure V))
      (∫ x, K x y ∂(μ₀ : Measure V)), abs_sub_le (∫ x, Φb y₀ x ∂(μ : Measure V))
      (∫ x, Φb y₀ x ∂(μ₀ : Measure V)) (∫ x, K x y ∂(μ₀ : Measure V))]
  have hμInt := hK.integrable_kolmogorovFeature hKc (μ : Measure V)
  have hμ₀Int := hK.integrable_kolmogorovFeature hKc (μ₀ : Measure V)
  have hpair (ρ : ProbabilityMeasure V) (hρInt : Integrable hK.kolmogorovFeature (ρ : Measure V)) :
      |⟪hK.kernelMeanEmbedding (μ : Measure V) - hK.kernelMeanEmbedding (μ₀ : Measure V),
          hK.kernelMeanEmbedding (ρ : Measure V)⟫_ℝ| ≤ 3 * δ := by
    rw [inner_sub_left, hK.inner_kernelMeanEmbedding hμInt hρInt,
      hK.inner_kernelMeanEmbedding hμ₀Int hρInt,
      ← integral_sub ((continuous_integral_kernel hK hKc μ).integrable_of_compactSpace)
        ((continuous_integral_kernel hK hKc μ₀).integrable_of_compactSpace)]
    exact abs_integral_le_const ρ hdiff
  have hsq_lt : dist (hK.kernelMeanEmbedding (μ : Measure V))
      (hK.kernelMeanEmbedding (μ₀ : Measure V)) ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_right]
    have h67 : 6 * δ < ε ^ 2 := by simp only [δ]; linarith [sq_pos_of_pos hε]
    linarith [(le_abs_self _).trans (hpair μ hμInt), (neg_le_abs _).trans (hpair μ₀ hμ₀Int)]
  nlinarith [dist_nonneg (x := hK.kernelMeanEmbedding (μ : Measure V))
    (y := hK.kernelMeanEmbedding (μ₀ : Measure V)), hsq_lt]

/-- Joint continuity of `kernelMMD` on `ProbabilityMeasure V × ProbabilityMeasure V` in the
topology of weak convergence when `K` is jointly continuous on a compact space `V`. -/
theorem continuous_kernelMMD {V : Type*} [TopologicalSpace V] [CompactSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) :
    Continuous (fun p : ProbabilityMeasure V × ProbabilityMeasure V ↦ kernelMMD hK p.1 p.2) := by
  have hcont := continuous_kernelMeanEmbedding hK hKc
  simp_rw [kernelMMD_def]
  exact ((hcont.comp continuous_fst).sub (hcont.comp continuous_snd)).norm

end KernelMMD

/-! ### 2. Canonical Weak-* Metrizing Series Kernel on Compact Metric Spaces -/

section WeakStarSeries

private lemma summable_half_pow : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) := by
  simpa [pow_succ, one_div] using summable_geometric_two.mul_right (2⁻¹ : ℝ)

private lemma tsum_half_pow : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) = 1 := by
  simp_rw [pow_succ, tsum_mul_right, ← one_div, tsum_geometric_two]; norm_num

/-- Normalization of `g n : C(V, ℝ)` by `1 + ‖g n‖`, ensuring `‖normalizedTestFn g n‖ ≤ 1`. -/
noncomputable def normalizedTestFn {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (n : ℕ) : C(V, ℝ) :=
  (1 + ‖g n‖)⁻¹ • g n

/-- Definitional unfolding of `ProbabilityTheory.KernelMMD.normalizedTestFn`. -/
theorem normalizedTestFn_def {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (n : ℕ) : normalizedTestFn g n = (1 + ‖g n‖)⁻¹ • g n := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.KernelMMD.normalizedTestFn`. -/
@[simp, grind =]
theorem normalizedTestFn_apply {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (n : ℕ) (x : V) : normalizedTestFn g n x = (1 + ‖g n‖)⁻¹ * g n x := by
  rw [normalizedTestFn_def]; rfl

/-- Every normalized test function has sup norm at most `1`. -/
theorem norm_normalizedTestFn_le_one {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (n : ℕ) : ‖normalizedTestFn g n‖ ≤ 1 := by
  rw [normalizedTestFn_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (by linarith [norm_nonneg (g n)]))]
  exact (inv_mul_le_iff₀ (by linarith [norm_nonneg (g n)])).mpr (by linarith)

/-- Every normalized test function satisfies `|normalizedTestFn g n x| ≤ 1` everywhere. -/
theorem abs_normalizedTestFn_apply_le_one {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (n : ℕ) (x : V) : |normalizedTestFn g n x| ≤ 1 :=
  (ContinuousMap.norm_coe_le_norm (normalizedTestFn g n) x).trans
    (norm_normalizedTestFn_le_one g n)

/-- The dyadically weighted series kernel
`∑' n, (2⁻¹) ^ (n + 1) * normalizedTestFn g n x * normalizedTestFn g n y`. -/
noncomputable def seriesKernel {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (x y : V) : ℝ :=
  ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * normalizedTestFn g n x * normalizedTestFn g n y

/-- Definitional unfolding of `ProbabilityTheory.KernelMMD.seriesKernel`. -/
theorem seriesKernel_def {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (x y : V) :
    seriesKernel g x y =
      ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * normalizedTestFn g n x * normalizedTestFn g n y := by rfl

private lemma abs_seriesKernel_term_le (n : ℕ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(2⁻¹ : ℝ) ^ (n + 1) * a * b| ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) _)]
  calc
    (2⁻¹ : ℝ) ^ (n + 1) * |a| * |b| ≤ (2⁻¹ : ℝ) ^ (n + 1) * 1 * 1 := by gcongr
    _ = (2⁻¹ : ℝ) ^ (n + 1) := by ring

/-- Joint continuity of `seriesKernel g` on `V × V` via the Weierstrass M-test. -/
theorem continuous_seriesKernel {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) : Continuous (Function.uncurry (seriesKernel g)) := by
  change Continuous (fun p : V × V ↦
    ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * normalizedTestFn g n p.1 * normalizedTestFn g n p.2)
  refine continuous_tsum (fun n ↦ by fun_prop) summable_half_pow fun n p ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_seriesKernel_term_le n (abs_normalizedTestFn_apply_le_one g n p.1)
    (abs_normalizedTestFn_apply_le_one g n p.2)

private lemma summable_seriesKernel_term {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (x y : V) :
    Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * normalizedTestFn g n x * normalizedTestFn g n y) :=
  Summable.of_norm_bounded summable_half_pow fun n ↦ by
    rw [Real.norm_eq_abs]
    exact abs_seriesKernel_term_le n (abs_normalizedTestFn_apply_le_one g n x)
      (abs_normalizedTestFn_apply_le_one g n y)

/-- Positive semidefiniteness of `seriesKernel g`. -/
theorem posSemidef_seriesKernel {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) : Matrix.PosSemidef (seriesKernel g) := by
  refine ⟨?_, fun f ↦ ?_⟩
  · ext x y; change seriesKernel g y x = seriesKernel g x y
    simp_rw [seriesKernel_def]; exact tsum_congr fun n ↦ by ring
  · have hterm (x y : V) (cx cy : ℝ) : Summable (fun n : ℕ ↦
        cx * ((2⁻¹ : ℝ) ^ (n + 1) * normalizedTestFn g n x * normalizedTestFn g n y) * cy) :=
      ((summable_seriesKernel_term g x y).mul_left cx).mul_right cy
    have hsum_eq : (f.sum fun x cx ↦ f.sum fun y cy ↦ star cx * seriesKernel g x y * cy) =
        ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * (f.sum fun x cx ↦ cx * normalizedTestFn g n x) ^ 2 := by
      simp_rw [star_trivial, seriesKernel_def, Finsupp.sum, ← tsum_mul_left, ← tsum_mul_right]
      simp_rw [← Summable.tsum_finsetSum (s := f.support) fun y _ ↦ hterm _ y (f _) (f y)]
      rw [← Summable.tsum_finsetSum (s := f.support) fun x _ ↦
        summable_sum fun y _ ↦ hterm x y (f x) (f y)]
      refine tsum_congr fun n ↦ ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hfactor : ∀ y : V, f x * ((2⁻¹ : ℝ) ^ (n + 1) * normalizedTestFn g n x *
          normalizedTestFn g n y) * f y =
          (2⁻¹ : ℝ) ^ (n + 1) * (f x * normalizedTestFn g n x) * (f y * normalizedTestFn g n y) :=
        fun y ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum, mul_assoc]
    rw [hsum_eq]; exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)

/-- Diagonal bounds `0 ≤ seriesKernel g x x ≤ 1`. -/
theorem seriesKernel_diag_le_one {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (g : ℕ → C(V, ℝ)) (x : V) : 0 ≤ seriesKernel g x x ∧ seriesKernel g x x ≤ 1 := by
  rw [seriesKernel_def]
  refine ⟨tsum_nonneg fun n ↦ ?_, ?_⟩
  · rw [show (2⁻¹ : ℝ) ^ (n + 1) * normalizedTestFn g n x * normalizedTestFn g n x =
      (2⁻¹ : ℝ) ^ (n + 1) * normalizedTestFn g n x ^ 2 by ring]
    exact mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)
  · refine (Summable.tsum_le_tsum (fun n ↦ ?_) (summable_seriesKernel_term g x x)
      summable_half_pow).trans_eq tsum_half_pow
    exact (le_abs_self _).trans (abs_seriesKernel_term_le n
      (abs_normalizedTestFn_apply_le_one g n x) (abs_normalizedTestFn_apply_le_one g n x))

private lemma integral_integral_seriesKernel {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] (g : ℕ → C(V, ℝ))
    (ρ₁ ρ₂ : ProbabilityMeasure V) :
    ∫ y, ∫ x, seriesKernel g x y ∂(ρ₁ : Measure V) ∂(ρ₂ : Measure V) =
      ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * (∫ x, normalizedTestFn g n x ∂(ρ₁ : Measure V)) *
        (∫ y, normalizedTestFn g n y ∂(ρ₂ : Measure V)) := by
  have hnorm_le (σ : ProbabilityMeasure V) {F : ℕ → V → ℝ}
      (hF : ∀ n, Integrable (F n) (σ : Measure V)) (hbd : ∀ n x, |F n x| ≤ (2⁻¹ : ℝ) ^ (n + 1)) :
      Summable fun n ↦ ∫ x, ‖F n x‖ ∂(σ : Measure V) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
      integral_le_const σ (hF n).norm fun x ↦ by rw [Real.norm_eq_abs]; exact hbd n x)
      summable_half_pow
  have hinner (y : V) : ∫ x, seriesKernel g x y ∂(ρ₁ : Measure V) = ∑' n : ℕ,
      (2⁻¹ : ℝ) ^ (n + 1) * (∫ x, normalizedTestFn g n x ∂(ρ₁ : Measure V)) *
        normalizedTestFn g n y := by
    simp_rw [seriesKernel_def]
    rw [← integral_tsum_of_summable_integral_norm
      (fun n ↦ ((ContinuousMap.integrable (normalizedTestFn g n) (ρ₁ : Measure V)).const_mul
        ((2⁻¹ : ℝ) ^ (n + 1))).mul_const _)
      (hnorm_le ρ₁ (fun n ↦ ((ContinuousMap.integrable (normalizedTestFn g n)
        (ρ₁ : Measure V)).const_mul _).mul_const _) fun n x ↦ abs_seriesKernel_term_le n
          (abs_normalizedTestFn_apply_le_one g n x) (abs_normalizedTestFn_apply_le_one g n y))]
    exact tsum_congr fun n ↦ by rw [integral_mul_const, integral_const_mul]
  simp_rw [hinner]
  rw [← integral_tsum_of_summable_integral_norm
    (fun n ↦ (ContinuousMap.integrable (normalizedTestFn g n) (ρ₂ : Measure V)).const_mul _)
    (hnorm_le ρ₂
      (fun n ↦ (ContinuousMap.integrable (normalizedTestFn g n) (ρ₂ : Measure V)).const_mul _)
      fun n y ↦ by
        simpa only [mul_assoc] using abs_seriesKernel_term_le n
          (abs_integral_le_const ρ₁ (abs_normalizedTestFn_apply_le_one g n))
          (abs_normalizedTestFn_apply_le_one g n y))]
  exact tsum_congr fun n ↦ by rw [integral_const_mul, mul_assoc]

private lemma summable_seriesKernel_integral_term {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [MeasurableSpace V] (g : ℕ → C(V, ℝ)) (ρ₁ ρ₂ : ProbabilityMeasure V) :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) *
      (∫ x, normalizedTestFn g n x ∂(ρ₁ : Measure V)) *
      (∫ y, normalizedTestFn g n y ∂(ρ₂ : Measure V)) :=
  Summable.of_norm_bounded summable_half_pow fun n ↦ by
    rw [Real.norm_eq_abs]
    exact abs_seriesKernel_term_le n
      (abs_integral_le_const ρ₁ (abs_normalizedTestFn_apply_le_one g n))
      (abs_integral_le_const ρ₂ (abs_normalizedTestFn_apply_le_one g n))

/-- Exact series expansion for the squared kernel MMD of `seriesKernel g`. -/
theorem kernelMMD_seriesKernel_sq_eq_tsum {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] (g : ℕ → C(V, ℝ))
    (μ ν : ProbabilityMeasure V) :
    (kernelMMD (posSemidef_seriesKernel g) μ ν) ^ 2 =
      ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * (∫ x, normalizedTestFn g n x ∂(μ : Measure V) -
        ∫ x, normalizedTestFn g n x ∂(ν : Measure V)) ^ 2 := by
  rw [kernelMMD_sq_eq (posSemidef_seriesKernel g) (continuous_seriesKernel g),
    integral_integral_seriesKernel g μ μ, integral_integral_seriesKernel g μ ν,
    integral_integral_seriesKernel g ν ν]
  have h1 := summable_seriesKernel_integral_term g μ μ
  have h2 := summable_seriesKernel_integral_term g μ ν
  have h3 := summable_seriesKernel_integral_term g ν ν
  rw [← tsum_mul_left, ← h1.tsum_sub (h2.mul_left 2), ← (h1.sub (h2.mul_left 2)).tsum_add h3]
  exact tsum_congr fun n ↦ by ring

/-- Canonical dense sequence in `C(V, ℝ)` on a compact metric space `V`. -/
noncomputable def weakStarTestSeq (V : Type*) [MetricSpace V] [CompactSpace V] : ℕ → C(V, ℝ) :=
  Classical.choose (TopologicalSpace.exists_dense_seq C(V, ℝ))

/-- The canonical sequence `weakStarTestSeq V` has dense range in `C(V, ℝ)`. -/
theorem denseRange_weakStarTestSeq (V : Type*) [MetricSpace V] [CompactSpace V] :
    DenseRange (weakStarTestSeq V) :=
  Classical.choose_spec (TopologicalSpace.exists_dense_seq C(V, ℝ))

/-- Canonical weak-* metrizing series kernel on a compact metric space `V`. -/
noncomputable def weakStarSeriesKernel (V : Type*) [MetricSpace V] [CompactSpace V] : V → V → ℝ :=
  seriesKernel (weakStarTestSeq V)

/-- Definitional unfolding of `ProbabilityTheory.KernelMMD.weakStarSeriesKernel`. -/
theorem weakStarSeriesKernel_def (V : Type*) [MetricSpace V] [CompactSpace V] :
    weakStarSeriesKernel V = seriesKernel (weakStarTestSeq V) := by rfl

/-- Joint continuity of `weakStarSeriesKernel V`. -/
theorem continuous_weakStarSeriesKernel (V : Type*) [MetricSpace V] [CompactSpace V] :
    Continuous (Function.uncurry (weakStarSeriesKernel V)) := by
  rw [weakStarSeriesKernel_def]; exact continuous_seriesKernel (weakStarTestSeq V)

/-- Positive semidefiniteness of `weakStarSeriesKernel V`. -/
theorem posSemidef_weakStarSeriesKernel (V : Type*) [MetricSpace V] [CompactSpace V] :
    Matrix.PosSemidef (weakStarSeriesKernel V) := by
  rw [weakStarSeriesKernel_def]; exact posSemidef_seriesKernel (weakStarTestSeq V)

/-- Diagonal bounds `0 ≤ weakStarSeriesKernel V x x ≤ 1`. -/
theorem weakStarSeriesKernel_diag_le_one (V : Type*) [MetricSpace V] [CompactSpace V] (x : V) :
    0 ≤ weakStarSeriesKernel V x x ∧ weakStarSeriesKernel V x x ≤ 1 := by
  rw [weakStarSeriesKernel_def]; exact seriesKernel_diag_le_one (weakStarTestSeq V) x

/-- Exact series expansion for the squared kernel MMD of `weakStarSeriesKernel V`. -/
theorem kernelMMD_weakStarSeriesKernel_sq_eq_tsum {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] (μ ν : ProbabilityMeasure V) :
    (kernelMMD (posSemidef_weakStarSeriesKernel V) μ ν) ^ 2 =
      ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) *
        (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V) -
          ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν : Measure V)) ^ 2 :=
  kernelMMD_seriesKernel_sq_eq_tsum (weakStarTestSeq V) μ ν

private lemma summable_weakStar_sq_term {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] (μ ν : ProbabilityMeasure V) :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) *
      (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V) -
        ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν : Measure V)) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_half_pow.mul_left 4)
  have hb (ρ : ProbabilityMeasure V) :=
    abs_integral_le_const ρ (abs_normalizedTestFn_apply_le_one (weakStarTestSeq V) n)
  have hdiff : |∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V) -
      ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν : Measure V)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hb μ, hb ν])
  have hsq : (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V) -
      ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν : Measure V)) ^ 2 ≤ 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact sq_le_sq' (by linarith [abs_le.mp hdiff]) (abs_le.mp hdiff).2
  simpa only [mul_comm (4 : ℝ)] using
    mul_le_mul_of_nonneg_left hsq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (n + 1))

/-- The MMD induced by `weakStarSeriesKernel V` separates probability measures on compact
metric Borel spaces. -/
theorem kernelMMD_weakStarSeriesKernel_eq_zero_iff (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (μ ν : ProbabilityMeasure V) :
    kernelMMD (posSemidef_weakStarSeriesKernel V) μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ kernelMMD_self _ _⟩
  have hsq : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) *
      (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V) -
        ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν : Measure V)) ^ 2 = 0 := by
    rw [← kernelMMD_weakStarSeriesKernel_sq_eq_tsum, h0]; norm_num
  have hseq_eq (n : ℕ) :
      ∫ x, weakStarTestSeq V n x ∂(μ : Measure V) =
        ∫ x, weakStarTestSeq V n x ∂(ν : Measure V) := by
    have hterm : (2⁻¹ : ℝ) ^ (n + 1) *
        (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V) -
          ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν : Measure V)) ^ 2 = 0 :=
      le_antisymm (((summable_weakStar_sq_term μ ν).le_tsum n fun _ _ ↦ by positivity).trans_eq hsq)
        (by positivity)
    rcases mul_eq_zero.mp hterm with hpow | hdiff
    · exact absurd hpow (pow_ne_zero _ (by norm_num))
    · have hnorm_eq : ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V) =
          ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(ν : Measure V) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
      simp only [normalizedTestFn_apply, integral_const_mul] at hnorm_eq
      exact mul_left_cancel₀ (inv_ne_zero (by linarith [norm_nonneg (weakStarTestSeq V n)]))
        hnorm_eq
  have hall : ∀ φ : C(V, ℝ),
      ∫ x, φ x ∂(μ : Measure V) = ∫ x, φ x ∂(ν : Measure V) := fun φ ↦
    congrFun (Continuous.ext_on (denseRange_weakStarTestSeq V)
      TauCeti.continuous_integral_continuousMap TauCeti.continuous_integral_continuousMap
      (by rintro _ ⟨n, rfl⟩; exact hseq_eq n)) φ
  exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding V).injective
    (FiniteMeasure.ext_of_forall_integral_eq fun f ↦ hall f.toContinuousMap)

/-- Characterization of weak-* convergence on `ProbabilityMeasure V` in terms of the MMD of
`weakStarSeriesKernel V`. -/
theorem tendsto_probabilityMeasure_iff_kernelMMD_tendsto_zero {V : Type*} [MetricSpace V]
    [CompactSpace V] [MeasurableSpace V] [BorelSpace V] {α : Type*}
    {μs : α → ProbabilityMeasure V} {l : Filter α} {μ : ProbabilityMeasure V} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ kernelMMD (posSemidef_weakStarSeriesKernel V) (μs i) μ) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcont : Continuous (fun ν : ProbabilityMeasure V ↦
        kernelMMD (posSemidef_weakStarSeriesKernel V) ν μ) :=
      (continuous_kernelMMD (posSemidef_weakStarSeriesKernel V)
        (continuous_weakStarSeriesKernel V)).comp (continuous_id.prodMk continuous_const)
    have h0 : Tendsto (fun ν : ProbabilityMeasure V ↦
        kernelMMD (posSemidef_weakStarSeriesKernel V) ν μ) (𝓝 μ) (𝓝 0) := by
      simpa [kernelMMD_self] using hcont.tendsto μ
    exact h0.comp h
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨n, hn_dist⟩ := Metric.denseRange_iff.mp (denseRange_weakStarTestSeq V)
      f.toContinuousMap (ε / 3) (by positivity)
    let c : ℝ := (1 + ‖weakStarTestSeq V n‖) ^ 2 * (2 : ℝ) ^ (n + 1)
    have hc_pos : 0 < c := by positivity
    have hmul : Tendsto (fun i ↦
        c * (kernelMMD (posSemidef_weakStarSeriesKernel V) (μs i) μ) ^ 2) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (h.pow 2)
    refine (hmul.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 3) ^ 2))).mono
      fun i hi ↦ ?_
    have hle_tsum : (2⁻¹ : ℝ) ^ (n + 1) *
        (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μs i : Measure V) -
          ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V)) ^ 2 ≤
        (kernelMMD (posSemidef_weakStarSeriesKernel V) (μs i) μ) ^ 2 := by
      rw [kernelMMD_weakStarSeriesKernel_sq_eq_tsum]
      exact (summable_weakStar_sq_term (μs i) μ).le_tsum n fun _ _ ↦ by positivity
    have hscale :
        (∫ x, weakStarTestSeq V n x ∂(μs i : Measure V) -
          ∫ x, weakStarTestSeq V n x ∂(μ : Measure V)) ^ 2 =
          c * ((2⁻¹ : ℝ) ^ (n + 1) *
            (∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μs i : Measure V) -
              ∫ x, normalizedTestFn (weakStarTestSeq V) n x ∂(μ : Measure V)) ^ 2) := by
      simp only [normalizedTestFn_apply, integral_const_mul, ← mul_sub, mul_pow, inv_pow, c]
      have h1pos : 1 + ‖weakStarTestSeq V n‖ ≠ 0 := by linarith [norm_nonneg (weakStarTestSeq V n)]
      field_simp [h1pos]
    have hgn_sq : (∫ x, weakStarTestSeq V n x ∂(μs i : Measure V) -
        ∫ x, weakStarTestSeq V n x ∂(μ : Measure V)) ^ 2 < (ε / 3) ^ 2 :=
      hscale ▸ (mul_le_mul_of_nonneg_left hle_tsum hc_pos.le).trans_lt hi
    have hgn : |∫ x, weakStarTestSeq V n x ∂(μs i : Measure V) -
        ∫ x, weakStarTestSeq V n x ∂(μ : Measure V)| < ε / 3 :=
      abs_lt_of_sq_lt_sq hgn_sq (by positivity)
    have happrox (ρ : ProbabilityMeasure V) :
        |∫ x, f x ∂(ρ : Measure V) - ∫ x, weakStarTestSeq V n x ∂(ρ : Measure V)| ≤ ε / 3 := by
      rw [← integral_sub (BoundedContinuousFunction.integrable (ρ : Measure V) f)
        (ContinuousMap.integrable (weakStarTestSeq V n) (ρ : Measure V))]
      exact abs_integral_le_const ρ fun x ↦ by
        rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist x).trans hn_dist.le
    rw [Real.dist_eq]
    have h3 := happrox μ; rw [abs_sub_comm] at h3
    linarith [abs_sub_le (∫ x, f x ∂(μs i : Measure V))
      (∫ x, weakStarTestSeq V n x ∂(μs i : Measure V)) (∫ x, f x ∂(μ : Measure V)),
      abs_sub_le (∫ x, weakStarTestSeq V n x ∂(μs i : Measure V))
      (∫ x, weakStarTestSeq V n x ∂(μ : Measure V)) (∫ x, f x ∂(μ : Measure V)), happrox (μs i)]

@[instance_reducible]
private noncomputable def weakStarMMDMetricAux (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] : MetricSpace (ProbabilityMeasure V) where
  dist μ ν := kernelMMD (posSemidef_weakStarSeriesKernel V) μ ν
  dist_self := kernelMMD_self _
  dist_comm := kernelMMD_comm _
  dist_triangle := kernelMMD_triangle _
  eq_of_dist_eq_zero := (kernelMMD_weakStarSeriesKernel_eq_zero_iff V _ _).mp

private lemma tendsto_id_nhds_metric_iff {X : Type*} (m : PseudoMetricSpace X) (l : Filter X)
    (x : X) :
    @Tendsto X X id l (@nhds X m.toUniformSpace.toTopologicalSpace x) ↔
      Tendsto (fun y ↦ @dist X m.toDist y x) l (𝓝 0) := by
  let _ : PseudoMetricSpace X := m
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  simp

private lemma weakStarMMDMetricAux_topology_eq (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    (inferInstance : TopologicalSpace (ProbabilityMeasure V)) =
      (weakStarMMDMetricAux V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let tW : TopologicalSpace (ProbabilityMeasure V) := inferInstance
  let tM : TopologicalSpace (ProbabilityMeasure V) :=
    (weakStarMMDMetricAux V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  refine TopologicalSpace.ext_nhds fun μ ↦ le_antisymm ?_ ?_
  · change @Tendsto (ProbabilityMeasure V) (ProbabilityMeasure V) id (@nhds _ tW μ) (@nhds _ tM μ)
    exact (tendsto_id_nhds_metric_iff (weakStarMMDMetricAux V).toPseudoMetricSpace
      (@nhds _ tW μ) μ).mpr ((tendsto_probabilityMeasure_iff_kernelMMD_tendsto_zero (V := V)).mp
        (@tendsto_id _ (@nhds _ tW μ)))
  · change @Tendsto (ProbabilityMeasure V) (ProbabilityMeasure V) id (@nhds _ tM μ) (@nhds _ tW μ)
    exact (tendsto_probabilityMeasure_iff_kernelMMD_tendsto_zero (V := V)).mpr
      ((tendsto_id_nhds_metric_iff (weakStarMMDMetricAux V).toPseudoMetricSpace
        (@nhds _ tM μ) μ).mp (@tendsto_id _ (@nhds _ tM μ)))

/-- Explicit metric space structure on `ProbabilityMeasure V` induced by
`weakStarSeriesKernel V`, with underlying topology equal to the weak-* topology. -/
@[instance_reducible]
noncomputable def weakStarMMDMetricSpace (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] : MetricSpace (ProbabilityMeasure V) :=
  (weakStarMMDMetricAux V).replaceTopology (weakStarMMDMetricAux_topology_eq V)

/-- Distance under `weakStarMMDMetricSpace V` equals
`kernelMMD (posSemidef_weakStarSeriesKernel V)`. -/
@[simp] theorem weakStarMMDMetricSpace_dist (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (μ ν : ProbabilityMeasure V) :
    @dist (ProbabilityMeasure V) (weakStarMMDMetricSpace V).toDist μ ν =
      kernelMMD (posSemidef_weakStarSeriesKernel V) μ ν := by rfl

/-- The topology induced by `weakStarMMDMetricSpace V` coincides with the canonical weak-*
topology on `ProbabilityMeasure V`. -/
theorem metricSpace_topology_eq (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ProbabilityMeasure V)) := by rfl

end WeakStarSeries

/-! ### 3. Empirical MMD Expectation and McDiarmid Concentration Bounds -/

section EmpiricalConcentration

private lemma integral_empirical {V : Type*} [TopologicalSpace V] [T2Space V] [MeasurableSpace V]
    [BorelSpace V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → V) (f : V → E) :
    ∫ z, f z ∂(empiricalMeasureOfFintype x : Measure V) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i : κ, f (x i) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype]
  exact integral_empiricalFiniteMeasure_of_measurableSingletonClass f

private lemma kernelMMD_empirical_sq_eq {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [T2Space V] [MeasurableSpace V] [BorelSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) (μ : ProbabilityMeasure V) {M : ℕ}
    [Nonempty (Fin M)] (x : Fin M → V) :
    (kernelMMD hK μ (empiricalMeasureOfFintype x)) ^ 2 =
      (∫ y, ∫ z, K z y ∂(μ : Measure V) ∂(μ : Measure V)) -
        2 * ((M : ℝ)⁻¹ * ∑ m : Fin M, ∫ z, K z (x m) ∂(μ : Measure V)) +
        (M : ℝ)⁻¹ ^ 2 * ∑ m₁ : Fin M, ∑ m₂ : Fin M, K (x m₁) (x m₂) := by
  rw [kernelMMD_sq_eq hK hKc]
  have hcross : ∫ y, ∫ z, K z y ∂(μ : Measure V) ∂(empiricalMeasureOfFintype x : Measure V) =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ z, K z (x m) ∂(μ : Measure V) := by
    rw [integral_empirical]; simp [smul_eq_mul]
  have hinner (y : V) : ∫ z, K z y ∂(empiricalMeasureOfFintype x : Measure V) =
      (M : ℝ)⁻¹ * ∑ m₁ : Fin M, K (x m₁) y := by
    rw [integral_empirical]; simp [smul_eq_mul]
  have hdiag : ∫ y, ∫ z, K z y ∂(empiricalMeasureOfFintype x : Measure V)
        ∂(empiricalMeasureOfFintype x : Measure V) =
      (M : ℝ)⁻¹ ^ 2 * ∑ m₁ : Fin M, ∑ m₂ : Fin M, K (x m₁) (x m₂) := by
    simp_rw [hinner]
    rw [integral_empirical]
    simp only [Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]; ring
  rw [hcross, hdiag]

private lemma measurable_kernelMMD_empirical {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [T2Space V] [MeasurableSpace V] [BorelSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) (μ : ProbabilityMeasure V) {M : ℕ}
    [Nonempty (Fin M)] :
    Measurable (fun x : Fin M → V ↦ kernelMMD hK μ (empiricalMeasureOfFintype x)) := by
  have hK_meas : Measurable (Function.uncurry K) :=
    hKc.measurable_prod_of_sigmaCompact_of_compact
  have hsq_meas :
      Measurable (fun x : Fin M → V ↦ (kernelMMD hK μ (empiricalMeasureOfFintype x)) ^ 2) := by
    simp_rw [kernelMMD_empirical_sq_eq hK hKc μ]
    have h1 : Measurable (fun x : Fin M → V ↦ ∑ m : Fin M, ∫ z, K z (x m) ∂(μ : Measure V)) :=
      Finset.measurable_sum Finset.univ fun m _ ↦
        (continuous_integral_kernel hK hKc μ).measurable.comp (measurable_pi_apply m)
    have h2 : Measurable (fun x : Fin M → V ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, K (x m₁) (x m₂)) :=
      Finset.measurable_sum Finset.univ fun m₁ _ ↦ Finset.measurable_sum Finset.univ fun m₂ _ ↦
        hK_meas.comp (Measurable.prodMk (measurable_pi_apply m₁) (measurable_pi_apply m₂))
    exact (measurable_const.sub ((h1.const_mul _).const_mul 2)).add (h2.const_mul _)
  rw [show (fun x : Fin M → V ↦ kernelMMD hK μ (empiricalMeasureOfFintype x)) =
      fun x ↦ Real.sqrt ((kernelMMD hK μ (empiricalMeasureOfFintype x)) ^ 2) from
    funext fun x ↦ (Real.sqrt_sq (kernelMMD_nonneg hK _ _)).symm]
  exact Real.continuous_sqrt.measurable.comp hsq_meas

/-- Coordinatewise bounded-differences property for the empirical kernel MMD
`x ↦ kernelMMD hK μ (empiricalMeasureOfFintype x)` on `(Fin M → V)` with uniform coordinate
constant `2 * √B / M` whenever `∀ x, K x x ≤ B`. -/
theorem hasBoundedDifferences_kernelMMD_empirical {V : Type*} [TopologicalSpace V] [T2Space V]
    [MeasurableSpace V] [BorelSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    {B : ℝ} (hKB : ∀ x, K x x ≤ B) (μ : ProbabilityMeasure V) {M : ℕ} [Nonempty (Fin M)] :
    HasBoundedDifferences (fun x : Fin M → V ↦ kernelMMD hK μ (empiricalMeasureOfFintype x))
      (fun _ ↦ 2 * Real.sqrt B / M) := by
  classical
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  have htri1 : kernelMMD hK μ (empiricalMeasureOfFintype x) -
      kernelMMD hK μ (empiricalMeasureOfFintype x') ≤
        kernelMMD hK (empiricalMeasureOfFintype x) (empiricalMeasureOfFintype x') := by
    linarith [kernelMMD_triangle hK μ (empiricalMeasureOfFintype x')
      (empiricalMeasureOfFintype x), kernelMMD_comm hK (empiricalMeasureOfFintype x')
      (empiricalMeasureOfFintype x)]
  have htri2 : kernelMMD hK μ (empiricalMeasureOfFintype x') -
      kernelMMD hK μ (empiricalMeasureOfFintype x) ≤
        kernelMMD hK (empiricalMeasureOfFintype x) (empiricalMeasureOfFintype x') := by
    linarith [kernelMMD_triangle hK μ (empiricalMeasureOfFintype x)
      (empiricalMeasureOfFintype x')]
  refine (abs_sub_le_iff.mpr ⟨htri1, htri2⟩).trans ?_
  rw [kernelMMD_def, Matrix.PosSemidef.kernelMeanEmbedding_def,
    Matrix.PosSemidef.kernelMeanEmbedding_def, integral_empirical, integral_empirical,
    ← smul_sub, ← Finset.sum_sub_distrib, Fintype.card_fin]
  have hsum : (∑ j : Fin M, (hK.kolmogorovFeature (x j) - hK.kolmogorovFeature (x' j))) =
      hK.kolmogorovFeature (x i) - hK.kolmogorovFeature (x' i) :=
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [hxx' j hji, sub_self])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))]
  have hfeat (z : V) : ‖hK.kolmogorovFeature z‖ ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((hK.norm_kolmogorovFeature_sq z).symm ▸ hKB z)
  calc
    (M : ℝ)⁻¹ * ‖hK.kolmogorovFeature (x i) - hK.kolmogorovFeature (x' i)‖
      ≤ (M : ℝ)⁻¹ * (‖hK.kolmogorovFeature (x i)‖ + ‖hK.kolmogorovFeature (x' i)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg M))
    _ ≤ (M : ℝ)⁻¹ * (Real.sqrt B + Real.sqrt B) :=
        mul_le_mul_of_nonneg_left (add_le_add (hfeat (x i)) (hfeat (x' i)))
          (inv_nonneg.mpr (Nat.cast_nonneg M))
    _ = 2 * Real.sqrt B / M := by ring

/-- Non-asymptotic expectation bound `𝔼[MMD(μ, μ̂_M)] ≤ √(B / M)` for `M` independent
`μ`-distributed samples and any jointly continuous PSD kernel `K` satisfying `K x x ≤ B`. -/
theorem integral_kernelMMD_empirical_le {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [T2Space V] [MeasurableSpace V] [BorelSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) {B : ℝ} (hKB : ∀ x, K x x ≤ B)
    (μ : ProbabilityMeasure V) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : ℕ) (hM : 0 < M) {X : Fin M → Ω → V}
    (hXm : ∀ m, Measurable (X m)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ m, P.map (X m) = (μ : Measure V)) :
    let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    ∫ ω, kernelMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω)) ∂P ≤ Real.sqrt (B / M) := by
  intro
  let Z : Ω → ℝ := fun ω ↦ kernelMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω))
  have hZ_meas : Measurable Z :=
    (measurable_kernelMMD_empirical hK hKc μ).comp (Measurable.of_eval hXm)
  obtain ⟨v₀⟩ := μ.nonempty
  let C : ℝ := (∑ _ : Fin M, 2 * Real.sqrt B / M) +
    |kernelMMD hK μ (empiricalMeasureOfFintype (fun _ : Fin M ↦ v₀))|
  have hZC (ω : Ω) : ‖Z ω‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact (hasBoundedDifferences_kernelMMD_empirical hK hKB μ).abs_le_sum_add_abs _ (fun m ↦ X m ω)
  have hZ_mem : MemLp Z 2 P := MemLp.of_bound hZ_meas.aestronglyMeasurable C (ae_of_all P hZC)
  have hcs : (∫ ω, Z ω ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by
    simpa using TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hZ_mem
      (memLp_const (1 : ℝ))
  have hK_meas : Measurable (Function.uncurry K) :=
    hKc.measurable_prod_of_sigmaCompact_of_compact
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMaxOn ⟨(v₀, v₀), Set.mem_univ _⟩
    (continuous_abs.comp hKc).continuousOn
  set CK : ℝ := |K p₀.1 p₀.2|
  have hCK (x y : V) : |K x y| ≤ CK := hp₀ (Set.mem_univ (x, y))
  set I : ℝ := ∫ y, ∫ x, K x y ∂(μ : Measure V) ∂(μ : Measure V)
  have hcross_int (m : Fin M) : Integrable (fun ω ↦ ∫ z, K z (X m ω) ∂(μ : Measure V)) P :=
    (integrable_const CK).mono'
      ((continuous_integral_kernel hK hKc μ).measurable.comp (hXm m)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_integral_le_const μ fun z ↦ hCK z (X m ω))
  have hpair_int (m₁ m₂ : Fin M) : Integrable (fun ω ↦ K (X m₁ ω) (X m₂ ω)) P :=
    (integrable_const CK).mono' (hK_meas.comp ((hXm m₁).prodMk (hXm m₂))).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using hCK (X m₁ ω) (X m₂ ω))
  have hcross_val (m : Fin M) : ∫ ω, ∫ z, K z (X m ω) ∂(μ : Measure V) ∂P = I := by
    have hm := integral_map (hXm m).aemeasurable
      ((continuous_integral_kernel hK hKc μ).aestronglyMeasurable (μ := P.map (X m)))
    rw [hX_law m] at hm
    exact hm.symm
  have hpair_val (m₁ m₂ : Fin M) :
      ∫ ω, K (X m₁ ω) (X m₂ ω) ∂P = if m₁ = m₂ then ∫ x, K x x ∂(μ : Measure V) else I := by
    split_ifs with h12
    · subst h12
      have hm := integral_map (hXm m₁).aemeasurable
        ((hKc.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
          (μ := P.map (X m₁)))
      rw [hX_law m₁] at hm
      exact hm.symm
    · have hmap : P.map (fun ω ↦ (X m₁ ω, X m₂ ω)) = (μ : Measure V).prod (μ : Measure V) := by
        rw [(hX_indep.indepFun h12).map_prod_eq_prod_map_map (hXm m₁).aemeasurable
          (hXm m₂).aemeasurable, hX_law m₁, hX_law m₂]
      have hprod_int : Integrable (Function.uncurry K) ((μ : Measure V).prod (μ : Measure V)) :=
        (integrable_const CK).mono' hK_meas.aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, Function.uncurry_apply_pair]; exact hCK p.1 p.2)
      have hm := integral_map ((hXm m₁).prodMk (hXm m₂)).aemeasurable
        (hK_meas.aestronglyMeasurable (μ := P.map fun ω ↦ (X m₁ ω, X m₂ ω)))
      rw [hmap, integral_prod_symm _ hprod_int] at hm
      exact hm.symm
  have hsum1 : Integrable (fun ω ↦ ∑ m : Fin M, ∫ z, K z (X m ω) ∂(μ : Measure V)) P :=
    integrable_finsetSum _ fun m _ ↦ hcross_int m
  have hsum2 : Integrable (fun ω ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, K (X m₁ ω) (X m₂ ω)) P :=
    integrable_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦ hpair_int m₁ m₂
  have hEZ2 : ∫ ω, Z ω ^ 2 ∂P = I - 2 * ((M : ℝ)⁻¹ * ∑ m : Fin M,
      ∫ ω, ∫ z, K z (X m ω) ∂(μ : Measure V) ∂P) +
      (M : ℝ)⁻¹ ^ 2 * ∑ m₁ : Fin M, ∑ m₂ : Fin M, ∫ ω, K (X m₁ ω) (X m₂ ω) ∂P := by
    have hfun : (fun ω ↦ Z ω ^ 2) = fun ω ↦ I - 2 * ((M : ℝ)⁻¹ *
        ∑ m : Fin M, ∫ z, K z (X m ω) ∂(μ : Measure V)) +
        (M : ℝ)⁻¹ ^ 2 * ∑ m₁ : Fin M, ∑ m₂ : Fin M, K (X m₁ ω) (X m₂ ω) :=
      funext fun ω ↦ kernelMMD_empirical_sq_eq hK hKc μ (fun m ↦ X m ω)
    rw [hfun, integral_add ((integrable_const I).sub ((hsum1.const_mul ((M : ℝ)⁻¹)).const_mul 2))
        (hsum2.const_mul ((M : ℝ)⁻¹ ^ 2)) (f := fun ω ↦ I - 2 * ((M : ℝ)⁻¹ *
          ∑ m : Fin M, ∫ z, K z (X m ω) ∂(μ : Measure V))),
      integral_sub (integrable_const I) ((hsum1.const_mul ((M : ℝ)⁻¹)).const_mul 2)
        (f := fun _ ↦ I),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun m _ ↦ hcross_int m,
      integral_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦ hpair_int m₁ m₂]
    congr 2; exact Finset.sum_congr rfl fun m₁ _ ↦ integral_finsetSum _ fun m₂ _ ↦ hpair_int m₁ m₂
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum_ite : (∑ m₁ : Fin M, ∑ m₂ : Fin M,
      (if m₁ = m₂ then ∫ x, K x x ∂(μ : Measure V) else I)) =
      (M : ℝ) * (∫ x, K x x ∂(μ : Measure V)) + ((M : ℝ) ^ 2 - (M : ℝ)) * I := by
    have hrow (m₁ : Fin M) : (∑ m₂ : Fin M,
        (if m₁ = m₂ then ∫ x, K x x ∂(μ : Measure V) else I)) =
        (∫ x, K x x ∂(μ : Measure V)) + ((M : ℝ) - 1) * I := by
      have hsub : (∑ m₂ : Fin M, (if m₁ = m₂ then ∫ x, K x x ∂(μ : Measure V) else I)) =
          (∑ m₂ : Fin M, if m₁ = m₂ then ∫ x, K x x ∂(μ : Measure V) - I else 0) +
            ∑ _ : Fin M, I := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m₂ _ ↦ by split_ifs <;> ring
      rw [hsub, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ m₁) h,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hEZ2_le : ∫ ω, Z ω ^ 2 ∂P ≤ B / M := by
    rw [hEZ2]; simp_rw [hcross_val, hpair_val, hsum_ite, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hI_nn : 0 ≤ I := by
      have hμInt := hK.integrable_kolmogorovFeature hKc (μ : Measure V)
      rw [show I = ⟪hK.kernelMeanEmbedding (μ : Measure V),
          hK.kernelMeanEmbedding (μ : Measure V)⟫_ℝ from
        (hK.inner_kernelMeanEmbedding hμInt hμInt).symm, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hdiag_le : ∫ x, K x x ∂(μ : Measure V) ≤ B :=
      integral_le_const μ (hKc.comp (continuous_id.prodMk continuous_id)).integrable_of_compactSpace
        hKB
    rw [show I - 2 * ((M : ℝ)⁻¹ * ((M : ℝ) * I)) + (M : ℝ)⁻¹ ^ 2 *
        ((M : ℝ) * (∫ x, K x x ∂(μ : Measure V)) + ((M : ℝ) ^ 2 - (M : ℝ)) * I) =
        (∫ x, K x x ∂(μ : Measure V) - I) / M by field_simp [hM_ne]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
  calc
    ∫ ω, Z ω ∂P = Real.sqrt ((∫ ω, Z ω ∂P) ^ 2) :=
      (Real.sqrt_sq (integral_nonneg fun ω ↦ kernelMMD_nonneg hK _ _)).symm
    _ ≤ Real.sqrt (B / M) := Real.sqrt_le_sqrt (hcs.trans hEZ2_le)

/-- McDiarmid exponential concentration inequality for the empirical kernel MMD on the product
space `(Fin M → V, Measure.pi (fun _ ↦ μ))`. -/
theorem measureReal_kernelMMD_empirical_pi_ge_le {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [T2Space V] [MeasurableSpace V] [BorelSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) {B : ℝ} (hB : 0 < B) (hKB : ∀ x, K x x ≤ B)
    (μ : ProbabilityMeasure V) (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let Ppi : Measure (Fin M → V) := Measure.pi (fun _ : Fin M ↦ (μ : Measure V))
    Ppi.real {x | t + (∫ x', kernelMMD hK μ (empiricalMeasureOfFintype x') ∂Ppi) ≤
        kernelMMD hK μ (empiricalMeasureOfFintype x)} ≤ Real.exp (-(M : ℝ) * t ^ 2 / (2 * B)) := by
  intro _ Ppi
  have htail := (hasBoundedDifferences_kernelMMD_empirical hK hKB μ).measureReal_sub_integral_ge_le
    (fun _ : Fin M ↦ (μ : Measure V)) (measurable_kernelMMD_empirical hK hKc μ) ht
  have hset : {x : Fin M → V | t + (∫ x', kernelMMD hK μ (empiricalMeasureOfFintype x') ∂Ppi) ≤
      kernelMMD hK μ (empiricalMeasureOfFintype x)} =
      {x : Fin M → V | t ≤ kernelMMD hK μ (empiricalMeasureOfFintype x) -
        ∫ x', kernelMMD hK μ (empiricalMeasureOfFintype x') ∂Ppi} := by
    ext x; simp only [Set.mem_ofPred_eq]; exact Iff.symm le_sub_iff_add_le
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hexp : (-2 * t ^ 2 / ∑ _ : Fin M, (2 * Real.sqrt B / M) ^ 2) =
      -(M : ℝ) * t ^ 2 / (2 * B) := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow,
      Real.sq_sqrt hB.le]; field_simp [hB.ne', hM_ne]
  rw [hset]; exact htail.trans_eq (congrArg Real.exp hexp)

/-- McDiarmid exponential concentration inequality for the empirical kernel MMD of `M`
independent `μ`-distributed random variables on any probability space `(Ω, P)`. -/
theorem measureReal_kernelMMD_empirical_ge_le {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [T2Space V] [MeasurableSpace V] [BorelSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) {B : ℝ} (hB : 0 < B) (hKB : ∀ x, K x x ≤ B)
    (μ : ProbabilityMeasure V) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ℕ) (hM : 0 < M) {X : Fin M → Ω → V}
    (hXm : ∀ m, Measurable (X m)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ m, P.map (X m) = (μ : Measure V)) {t : ℝ} (ht : 0 ≤ t) :
    let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    P.real {ω | t + (∫ ω', kernelMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω')) ∂P) ≤
        kernelMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω))} ≤
      Real.exp (-(M : ℝ) * t ^ 2 / (2 * B)) := by
  intro
  let Ppi : Measure (Fin M → V) := Measure.pi (fun _ : Fin M ↦ (μ : Measure V))
  let φ : Ω → (Fin M → V) := fun ω m ↦ X m ω
  have hφ_meas : Measurable φ := Measurable.of_eval hXm
  have hφ_map : P.map φ = Ppi := by
    rw [hX_indep.map_fun_eq_pi_map (fun m ↦ (hXm m).aemeasurable)]
    congr 1; funext m; exact hX_law m
  let f : (Fin M → V) → ℝ := fun x ↦ kernelMMD hK μ (empiricalMeasureOfFintype x)
  have hf_meas : Measurable f := measurable_kernelMMD_empirical hK hKc μ
  have hI : (∫ ω', f (φ ω') ∂P) = ∫ x', f x' ∂Ppi := by
    rw [← hφ_map, integral_map hφ_meas.aemeasurable hf_meas.aestronglyMeasurable]
  let S : Set (Fin M → V) := {x | t + (∫ x', f x' ∂Ppi) ≤ f x}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hf_meas
  have hpre : {ω | t + (∫ ω', kernelMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω')) ∂P) ≤
      kernelMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω))} = φ ⁻¹' S := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, f, φ, hI]
  rw [hpre, Measure.real_def, ← Measure.map_apply hφ_meas hS_meas, hφ_map, ← Measure.real_def]
  exact measureReal_kernelMMD_empirical_pi_ge_le hK hKc hB hKB μ M hM ht

end EmpiricalConcentration

end ProbabilityTheory.KernelMMD
