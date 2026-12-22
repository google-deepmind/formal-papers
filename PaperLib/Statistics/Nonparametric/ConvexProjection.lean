module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Lineality-Subspace Convex Projections, Localized Bellec Oracle Bounds, and Euclidean Chaining

Reusable Hilbert-space and Gaussian concentration infrastructure for shape-restricted regression:
1. **Lineality-subspace splitting of `Optimization.metricProj`**: orthogonal decomposition
   `metricProj K y = metricProj (K ∩ Lᗮ) y + L.starProjection y` and Pythagorean error identity.
2. **Localized inner-product suprema and deterministic Bellec bound**: `s`-Lipschitzness of
   `Optimization.localizedInnerSup` and star-shaped rescaling bounds around `metricProj K μstar`.
3. **Strict sub-Gaussian tail, Bellec oracle inequality, and subspace tails**: strict `< exp(...)`
   Chernoff bound, coordinate-to-vector `stdGaussian` bridge, high-probability (`> 1 - exp (-x)`)
   and expected risk bounds, and Hsu–Kakade–Zhang tail bounds for `‖L.starProjection (z ω)‖ ^ 2`.
4. **Continuous Euclidean Dudley chaining and sub-Gaussian tail maxima**: entropy integral bound
   `12 * σ * dudleyEntropyIntegral (Metric.diam F) F` over bounded `F ⊆ EuclideanSpace ℝ ι`,
   expectation bounds for finite maxima under sub-Gaussian tails, and an isotonic `ℝ³` witness.

## Main declarations

- `Optimization.nonempty_inter_orthogonal_of_add_mem`,
  `Optimization.metricProj_eq_inter_orthogonal_add_starProjection`,
  `Optimization.norm_metricProj_add_sub_sq_eq`, `Optimization.localizedInnerSup`,
  `Optimization.lipschitzWith_localizedInnerSup`,
  `Optimization.norm_metricProj_add_sub_sq_le_of_localizedInnerSup_le`,
  `Optimization.norm_metricProj_add_sub_sq_le_max_of_localizedInnerSup_le`.
- `ProbabilityTheory.HasSubgaussianMGF.measureReal_ge_lt_of_pos`,
  `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussianCoord`,
  `ProbabilityTheory.measureReal_sub_integral_gt_le_of_lipschitzWith_gaussianCoord`,
  `ProbabilityTheory.measureReal_sub_integral_ge_le_of_lipschitzWith_gaussianCoord`,
  `ProbabilityTheory.bellec_localized_metricProj_prob_gt`,
  `ProbabilityTheory.bellec_localized_metricProj_max_prob_gt`,
  `ProbabilityTheory.integrable_norm_metricProj_add_sub_sq_gaussianCoord`,
  `ProbabilityTheory.bellec_localized_metricProj_integral_le`,
  `ProbabilityTheory.integrable_norm_starProjection_sq_gaussianCoord`,
  `ProbabilityTheory.integral_norm_starProjection_sq_gaussianCoord`,
  `ProbabilityTheory.measureReal_norm_starProjection_sq_gt_finrank_gaussianCoord_le`,
  `ProbabilityTheory.measureReal_norm_starProjection_sq_gt_gaussianCoord_le`,
  `ProbabilityTheory.integrableOn_dudleyEntropyIntegrand_of_isBounded`,
  `ProbabilityTheory.integral_sSup_inner_sub_le_dudleyEntropyIntegral`,
  `ProbabilityTheory.integral_sup'_le_sup'_integral_add_of_tail`,
  `ProbabilityTheory.integral_sup'_univ_fin_le_add_of_tail`,
  `ProbabilityTheory.exists_isotonic_projection_oracle_witness`.

## References

* Sabyasachi Chatterjee, *An Improved Global Risk Bound in Concave Regression*, arXiv:1512.04658
  (2015) (source licensed under CC0 1.0).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology

namespace Optimization

/-! ### 1. Lineality-subspace decomposition of Hilbert metric projections -/

section LinealityDecomposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Intersecting a closed set `K` with `Lᗮ` yields a closed set. -/
theorem isClosed_inter_orthogonal {K : Set H} (hclosed : IsClosed K) (L : Submodule ℝ H) :
    IsClosed (K ∩ (Lᗮ : Set H)) := by
  rw [show (Lᗮ : Set H) = ⋂ v ∈ (L : Set H), {x : H | ⟪v, x⟫_ℝ = 0} by
    ext x; simp [Submodule.mem_orthogonal]]
  exact hclosed.inter (isClosed_biInter fun _ _ ↦
    isClosed_eq (continuous_const.inner continuous_id) continuous_const)

/-- Intersecting a convex set `K` with `Lᗮ` yields a convex set. -/
theorem convex_inter_orthogonal {K : Set H} (hconv : Convex ℝ K) (L : Submodule ℝ H) :
    Convex ℝ (K ∩ (Lᗮ : Set H)) := hconv.inter Lᗮ.convex

/-- If `K` is invariant under `L`-shifts, then `Lᗮ.starProjection x ∈ K ∩ Lᗮ` for `x ∈ K`. -/
theorem starProjection_orthogonal_mem_inter {K : Set H} {L : Submodule ℝ H}
    [L.HasOrthogonalProjection] (hKL : ∀ x ∈ K, ∀ v ∈ L, x + v ∈ K) {x : H} (hx : x ∈ K) :
    (Lᗮ.starProjection x : H) ∈ K ∩ (Lᗮ : Set H) := by
  rw [Submodule.starProjection_orthogonal_val]
  exact ⟨by simpa [sub_eq_add_neg] using hKL x hx _ (L.neg_mem (L.starProjection_apply_mem x)),
    L.sub_starProjection_mem_orthogonal x⟩

/-- If `K` is nonempty and invariant under translation by `L`, then `K ∩ Lᗮ` is nonempty. -/
theorem nonempty_inter_orthogonal_of_add_mem {K : Set H} (hne : K.Nonempty) (L : Submodule ℝ H)
    [L.HasOrthogonalProjection] (hKL : ∀ x ∈ K, ∀ v ∈ L, x + v ∈ K) :
    (K ∩ (Lᗮ : Set H)).Nonempty :=
  let ⟨x₀, hx₀⟩ := hne; ⟨Lᗮ.starProjection x₀, starProjection_orthogonal_mem_inter hKL hx₀⟩

section Complete
variable [CompleteSpace H]

/-- Metric projection onto `K ∩ Lᗮ` is invariant under translation by elements of `L`. -/
theorem metricProj_inter_orthogonal_add_mem {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {L : Submodule ℝ H} [L.HasOrthogonalProjection]
    (hKL : ∀ x ∈ K, ∀ v ∈ L, x + v ∈ K) (y : H) {v : H} (hv : v ∈ L) :
    metricProj (K ∩ (Lᗮ : Set H)) (y + v) = metricProj (K ∩ (Lᗮ : Set H)) y := by
  have hne' := nonempty_inter_orthogonal_of_add_mem hne L hKL
  have hcl' := isClosed_inter_orthogonal hclosed L
  have hcv' := convex_inter_orthogonal hconv L
  set p := metricProj (K ∩ (Lᗮ : Set H)) y
  have hp_mem := metricProj_mem hne' hcl' hcv' y
  symm; refine (eq_metricProj_iff hne' hcl' hcv').mpr ⟨hp_mem, fun u hu ↦ ?_⟩
  have horth : ⟪v, u - p⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (L.mem_orthogonal' _).mp (Lᗮ.sub_mem hu.2 hp_mem.2) v hv
  rw [show y + v - p = (y - p) + v by abel, inner_add_left, horth, add_zero]
  exact inner_sub_metricProj_le_zero hne' hcl' hcv' y hu

/-- Metric projection of `Lᗮ.starProjection y` onto `K ∩ Lᗮ` equals that of `y`. -/
theorem metricProj_inter_orthogonal_starProjection {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (L : Submodule ℝ H) [L.HasOrthogonalProjection]
    (hKL : ∀ x ∈ K, ∀ v ∈ L, x + v ∈ K) (y : H) :
    metricProj (K ∩ (Lᗮ : Set H)) (Lᗮ.starProjection y) = metricProj (K ∩ (Lᗮ : Set H)) y := by
  rw [Submodule.starProjection_orthogonal_val, sub_eq_add_neg]
  exact metricProj_inter_orthogonal_add_mem hne hclosed hconv hKL y
    (L.neg_mem (L.starProjection_apply_mem y))

/-- Orthogonal decomposition `metricProj K y = metricProj (K ∩ Lᗮ) y + L.starProjection y`. -/
theorem metricProj_eq_inter_orthogonal_add_starProjection {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (L : Submodule ℝ H) [L.HasOrthogonalProjection]
    (hKL : ∀ x ∈ K, ∀ v ∈ L, x + v ∈ K) (y : H) :
    metricProj K y = metricProj (K ∩ (Lᗮ : Set H)) y + L.starProjection y := by
  have hne' := nonempty_inter_orthogonal_of_add_mem hne L hKL
  have hcl' := isClosed_inter_orthogonal hclosed L
  have hcv' := convex_inter_orthogonal hconv L
  set p := metricProj (K ∩ (Lᗮ : Set H)) y
  have hp_mem := metricProj_mem hne' hcl' hcv' y
  symm; refine (eq_metricProj_iff hne hclosed hconv).mpr
    ⟨hKL p hp_mem.1 _ (L.starProjection_apply_mem y), fun u hu ↦ ?_⟩
  have hu_orth := starProjection_orthogonal_mem_inter hKL hu
  have horth1 : ⟪(y - L.starProjection y) - p,
      (L.starProjection u : H) - L.starProjection y⟫_ℝ = 0 :=
    (L.mem_orthogonal' _).mp (Lᗮ.sub_mem (L.sub_starProjection_mem_orthogonal y) hp_mem.2) _
      (L.sub_mem (L.starProjection_apply_mem u) (L.starProjection_apply_mem y))
  have horth2 : ⟪(L.starProjection y : H), (Lᗮ.starProjection u : H) - p⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (L.mem_orthogonal' _).mp (Lᗮ.sub_mem hu_orth.2 hp_mem.2) _ (L.starProjection_apply_mem y)
  rw [show y - (p + L.starProjection y) = (y - L.starProjection y) - p by abel,
    show u - (p + L.starProjection y) =
      ((Lᗮ.starProjection u : H) - p) + ((L.starProjection u : H) - L.starProjection y) by
        rw [Submodule.starProjection_orthogonal_val]; abel,
    inner_add_right, horth1, add_zero,
    show (y - L.starProjection y) - p = (y - p) - L.starProjection y by abel,
    inner_sub_left, horth2, sub_zero]
  exact inner_sub_metricProj_le_zero hne' hcl' hcv' y hu_orth

/-- For `μ ∈ Lᗮ`, `metricProj K μ` coincides with `metricProj (K ∩ Lᗮ) μ`. -/
theorem metricProj_eq_inter_orthogonal_of_mem_orthogonal {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {L : Submodule ℝ H} [L.HasOrthogonalProjection]
    (hKL : ∀ x ∈ K, ∀ v ∈ L, x + v ∈ K) {μ : H} (hμ : μ ∈ Lᗮ) :
    metricProj K μ = metricProj (K ∩ (Lᗮ : Set H)) μ := by
  rw [metricProj_eq_inter_orthogonal_add_starProjection hne hclosed hconv L hKL μ,
    L.eq_starProjection_of_mem_orthogonal L.zero_mem (by simpa using hμ), add_zero]

/-- Pythagorean decomposition of `‖metricProj K (θstar + z) - θstar‖ ^ 2` along `L`. -/
theorem norm_metricProj_add_sub_sq_eq {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (L : Submodule ℝ H) [L.HasOrthogonalProjection]
    (hKL : ∀ x ∈ K, ∀ v ∈ L, x + v ∈ K) (θstar z : H) :
    ‖metricProj K (θstar + z) - θstar‖ ^ 2 =
      ‖metricProj (K ∩ (Lᗮ : Set H)) (Lᗮ.starProjection θstar + z) - Lᗮ.starProjection θstar‖ ^ 2 +
        ‖(L.starProjection z : H)‖ ^ 2 := by
  have hne' := nonempty_inter_orthogonal_of_add_mem hne L hKL
  have hcl' := isClosed_inter_orthogonal hclosed L
  have hcv' := convex_inter_orthogonal hconv L
  have hshift : metricProj (K ∩ (Lᗮ : Set H)) (θstar + z) =
      metricProj (K ∩ (Lᗮ : Set H)) (Lᗮ.starProjection θstar + z) := by
    rw [show θstar + z = (Lᗮ.starProjection θstar + z) + L.starProjection θstar by
      rw [Submodule.starProjection_orthogonal_val]; abel]
    exact metricProj_inter_orthogonal_add_mem hne hclosed hconv hKL _
      (L.starProjection_apply_mem θstar)
  have hdiff : metricProj K (θstar + z) - θstar =
      (metricProj (K ∩ (Lᗮ : Set H)) (Lᗮ.starProjection θstar + z) - Lᗮ.starProjection θstar) +
        L.starProjection z := by
    rw [metricProj_eq_inter_orthogonal_add_starProjection hne hclosed hconv L hKL (θstar + z),
      hshift, map_add, Submodule.starProjection_orthogonal_val]; abel
  have horth : ⟪metricProj (K ∩ (Lᗮ : Set H)) (Lᗮ.starProjection θstar + z) -
      Lᗮ.starProjection θstar, (L.starProjection z : H)⟫_ℝ = 0 :=
    (L.mem_orthogonal' _).mp (Lᗮ.sub_mem (metricProj_mem hne' hcl' hcv' _).2
      (Lᗮ.starProjection_apply_mem θstar)) _ (L.starProjection_apply_mem z)
  rw [hdiff, norm_add_sq_real, horth, mul_zero, add_zero]
end Complete
end LinealityDecomposition

/-! ### 2. Localized inner-product suprema and deterministic Bellec inequality -/

section LocalizedSupremum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Localized inner-product supremum `sup {⟪z, θ - θ₀⟫_ℝ | θ ∈ A ∩ closedBall θ₀ s}`. -/
noncomputable def localizedInnerSup (A : Set H) (θ₀ : H) (s : ℝ) (z : H) : ℝ :=
  sSup ((fun θ ↦ ⟪z, θ - θ₀⟫_ℝ) '' (A ∩ Metric.closedBall θ₀ s))

/-- Definitional unfolding of `Optimization.localizedInnerSup`. -/
theorem localizedInnerSup_def (A : Set H) (θ₀ : H) (s : ℝ) (z : H) :
    localizedInnerSup A θ₀ s z =
      sSup ((fun θ ↦ ⟪z, θ - θ₀⟫_ℝ) '' (A ∩ Metric.closedBall θ₀ s)) := rfl

@[simp, grind =] theorem localizedInnerSup_empty (θ₀ : H) (s : ℝ) (z : H) :
    localizedInnerSup (∅ : Set H) θ₀ s z = 0 := by simp [localizedInnerSup_def]

@[simp, grind =] theorem localizedInnerSup_zero_right (A : Set H) (θ₀ : H) (s : ℝ) :
    localizedInnerSup A θ₀ s 0 = 0 := by
  rw [localizedInnerSup_def]
  rcases (A ∩ Metric.closedBall θ₀ s).eq_empty_or_nonempty with he | ⟨θ, hθ⟩
  · simp [he]
  · rw [show (fun x : H ↦ ⟪(0 : H), x - θ₀⟫_ℝ) '' (A ∩ Metric.closedBall θ₀ s) = {0} from
      Set.ext fun r ↦ ⟨fun ⟨_, _, hr⟩ ↦ by simp [← hr],
        fun hr ↦ ⟨θ, hθ, (inner_zero_left _).trans (Set.mem_singleton_iff.mp hr).symm⟩⟩,
      csSup_singleton]

private lemma inner_sub_le_mul_norm_of_mem_closedBall {θ₀ θ : H} {s : ℝ}
    (hball : θ ∈ Metric.closedBall θ₀ s) (z : H) : ⟪z, θ - θ₀⟫_ℝ ≤ s * ‖z‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  exact (real_inner_le_norm z (θ - θ₀)).trans
    ((mul_le_mul_of_nonneg_left hball (norm_nonneg z)).trans_eq (mul_comm _ _))

/-- For `0 ≤ s`, the localized inner-product image set is bounded above by `s * ‖z‖`. -/
theorem bddAbove_image_inner_inter_closedBall (A : Set H) (θ₀ : H) {s : ℝ} (_hs : 0 ≤ s) (z : H) :
    BddAbove ((fun θ ↦ ⟪z, θ - θ₀⟫_ℝ) '' (A ∩ Metric.closedBall θ₀ s)) :=
  ⟨s * ‖z‖, by rintro _ ⟨θ, ⟨_, hb⟩, rfl⟩; exact inner_sub_le_mul_norm_of_mem_closedBall hb z⟩

/-- Every `θ ∈ A` with `‖θ - θ₀‖ ≤ s` (`0 ≤ s`) satisfies `⟪z, θ - θ₀⟫_ℝ ≤ localizedInnerSup`. -/
theorem inner_sub_le_localizedInnerSup {A : Set H} {θ₀ θ : H} {s : ℝ} (hs : 0 ≤ s) (hθ : θ ∈ A)
    (hdist : ‖θ - θ₀‖ ≤ s) (z : H) : ⟪z, θ - θ₀⟫_ℝ ≤ localizedInnerSup A θ₀ s z :=
  le_csSup (bddAbove_image_inner_inter_closedBall A θ₀ hs z)
    ⟨θ, ⟨hθ, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩, rfl⟩

/-- When `θ₀ ∈ A` and `0 ≤ s`, `localizedInnerSup A θ₀ s z` is nonnegative. -/
theorem localizedInnerSup_nonneg {A : Set H} {θ₀ : H} (hθ₀ : θ₀ ∈ A) {s : ℝ} (hs : 0 ≤ s)
    (z : H) : 0 ≤ localizedInnerSup A θ₀ s z := by
  have h0 : ‖θ₀ - θ₀‖ ≤ s := by rw [sub_self, norm_zero]; exact hs
  simpa only [sub_self, inner_zero_right] using inner_sub_le_localizedInnerSup hs hθ₀ h0 z

/-- Cauchy–Schwarz upper bound `localizedInnerSup A θ₀ s z ≤ s * ‖z‖` for `0 ≤ s`. -/
theorem localizedInnerSup_le_mul_norm (A : Set H) (θ₀ : H) {s : ℝ} (hs : 0 ≤ s) (z : H) :
    localizedInnerSup A θ₀ s z ≤ s * ‖z‖ := by
  rw [localizedInnerSup_def]
  rcases (A ∩ Metric.closedBall θ₀ s).eq_empty_or_nonempty with he | hne
  · simp only [he, image_empty, Real.sSup_empty]; positivity
  · exact csSup_le (hne.image _) (by rintro _ ⟨θ, ⟨_, hb⟩, rfl⟩; exact
      inner_sub_le_mul_norm_of_mem_closedBall hb z)

/-- Set-inclusion monotonicity of `localizedInnerSup` when `θ₀ ∈ A ⊆ B` and `0 ≤ s`. -/
theorem localizedInnerSup_mono_set {A B : Set H} {θ₀ : H} {s : ℝ} (hs : 0 ≤ s) (hAB : A ⊆ B)
    (hθ₀ : θ₀ ∈ A) (z : H) : localizedInnerSup A θ₀ s z ≤ localizedInnerSup B θ₀ s z :=
  csSup_le_csSup (bddAbove_image_inner_inter_closedBall B θ₀ hs z)
    (Set.Nonempty.image _ ⟨θ₀, hθ₀, Metric.mem_closedBall_self hs⟩)
    (image_mono (inter_subset_inter_left _ hAB))

/-- For `0 ≤ s`, `z ↦ localizedInnerSup A θ₀ s z` is `Real.toNNReal s`-Lipschitz on `H`. -/
theorem lipschitzWith_localizedInnerSup (A : Set H) (θ₀ : H) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith (Real.toNNReal s) (localizedInnerSup A θ₀ s) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal s hs, Real.dist_eq, dist_eq_norm]
  rcases (A ∩ Metric.closedBall θ₀ s).eq_empty_or_nonempty with he | hne
  · simp only [localizedInnerSup_def, he, image_empty, Real.sSup_empty, sub_self, abs_zero]
    positivity
  · have hsub : ∀ w₁ w₂ : H,
        localizedInnerSup A θ₀ s w₁ - localizedInnerSup A θ₀ s w₂ ≤ s * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
      rw [sub_le_iff_le_add, localizedInnerSup_def]; refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hball : ‖θ - θ₀‖ ≤ s := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ.2
      linarith [inner_sub_le_localizedInnerSup hs hθ.1 hball w₂,
        inner_sub_le_mul_norm_of_mem_closedBall hθ.2 (w₁ - w₂),
        show ⟪w₁, θ - θ₀⟫_ℝ = ⟪w₂, θ - θ₀⟫_ℝ + ⟪w₁ - w₂, θ - θ₀⟫_ℝ by
          rw [← inner_add_left, add_sub_cancel]]
    exact abs_sub_le_iff.mpr ⟨hsub z₁ z₂, by simpa [norm_sub_rev] using hsub z₂ z₁⟩

/-- Continuity of `z ↦ localizedInnerSup A θ₀ s z` for `0 ≤ s`. -/
theorem continuous_localizedInnerSup (A : Set H) (θ₀ : H) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (localizedInnerSup A θ₀ s) := (lipschitzWith_localizedInnerSup A θ₀ hs).continuous

section DeterministicBound
variable [CompleteSpace H]

/-- Deterministic localized projection inequality around any anchor `θ₀ ∈ K`. -/
theorem norm_metricProj_add_sub_sq_le_of_localizedInnerSup_le_of_mem {K : Set H}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {θ₀ : H} (hθ₀ : θ₀ ∈ K) (μstar z : H)
    {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u)
    (hloc : localizedInnerSup K θ₀ s z ≤ s ^ 2 / 2 + s * u) :
    ‖metricProj K (μstar + z) - μstar‖ ^ 2 ≤
      ‖μstar - θ₀‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 2 * u ^ 2 := by
  have hne : K.Nonempty := ⟨θ₀, hθ₀⟩
  set θhat := metricProj K (μstar + z)
  have hθhat : θhat ∈ K := metricProj_mem hne hclosed hconv (μstar + z)
  have hvi := inner_sub_metricProj_le_zero hne hclosed hconv (μstar + z) hθ₀
  have hpol : ‖θhat - μstar‖ ^ 2 - ‖μstar - θ₀‖ ^ 2 =
      2 * ⟪θhat - μstar, θhat - θ₀⟫_ℝ - ‖θhat - θ₀‖ ^ 2 := by
    have h1 : ‖θhat - μstar‖ ^ 2 =
        ‖θhat - θ₀‖ ^ 2 - 2 * ⟪θhat - θ₀, μstar - θ₀⟫_ℝ + ‖μstar - θ₀‖ ^ 2 := by
      rw [← norm_sub_sq_real (θhat - θ₀) (μstar - θ₀),
        show (θhat - θ₀) - (μstar - θ₀) = θhat - μstar by abel]
    have h2 : ⟪θhat - μstar, θhat - θ₀⟫_ℝ = ‖θhat - θ₀‖ ^ 2 - ⟪θhat - θ₀, μstar - θ₀⟫_ℝ := by
      rw [show θhat - μstar = (θhat - θ₀) - (μstar - θ₀) by abel, inner_sub_left,
        real_inner_self_eq_norm_sq, real_inner_comm (μstar - θ₀) (θhat - θ₀)]
    linarith
  have hinner_le : ⟪θhat - μstar, θhat - θ₀⟫_ℝ ≤ ⟪z, θhat - θ₀⟫_ℝ := by
    rw [show (μstar + z) - θhat = z - (θhat - μstar) by abel,
      show θ₀ - θhat = -(θhat - θ₀) by abel, inner_neg_right, inner_sub_left] at hvi; linarith
  set r := ‖θhat - θ₀‖
  rcases le_or_gt r s with hrs | hrs
  · have h1 := (inner_sub_le_localizedInnerSup hs.le hθhat hrs z).trans hloc
    nlinarith [sq_nonneg r, sq_nonneg (s / 2 - u), sq_nonneg s, sq_nonneg u]
  · have hr_pos : 0 < r := hs.trans hrs
    have hsr_nn : 0 ≤ s / r := div_nonneg hs.le hr_pos.le
    set θtilde := (1 - s / r) • θ₀ + (s / r) • θhat
    have htilde_mem := hconv hθ₀ hθhat (sub_nonneg.mpr ((div_le_one hr_pos).mpr hrs.le)) hsr_nn
      (sub_add_cancel _ _)
    have htilde_sub : θtilde - θ₀ = (s / r) • (θhat - θ₀) := by
      dsimp only [θtilde]; rw [sub_smul, one_smul, smul_sub]; abel
    have htilde_norm : ‖θtilde - θ₀‖ ≤ s := by
      rw [htilde_sub, norm_smul, Real.norm_of_nonneg hsr_nn, div_mul_cancel₀ s hr_pos.ne']
    have h1 : (s / r) * ⟪z, θhat - θ₀⟫_ℝ ≤ s ^ 2 / 2 + s * u := by
      rw [← real_inner_smul_right, ← htilde_sub]
      exact (inner_sub_le_localizedInnerSup hs.le htilde_mem htilde_norm z).trans hloc
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hr_pos.le hs.le)
    have hlhs : r / s * (s / r * ⟪z, θhat - θ₀⟫_ℝ) = ⟪z, θhat - θ₀⟫_ℝ := by
      field_simp [hs.ne', hr_pos.ne']
    have hrhs : r / s * (s ^ 2 / 2 + s * u) = r * (s / 2 + u) := by field_simp [hs.ne']
    nlinarith [sq_nonneg (r - (s / 2 + u)), sq_nonneg (s / 2 - u), sq_nonneg s]

/-- Deterministic localized projection inequality centered at `θ₀ := metricProj K μstar`. -/
theorem norm_metricProj_add_sub_sq_le_of_localizedInnerSup_le {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (μstar z : H) {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u)
    (hloc : localizedInnerSup K (metricProj K μstar) s z ≤ s ^ 2 / 2 + s * u) :
    ‖metricProj K (μstar + z) - μstar‖ ^ 2 ≤
      ‖μstar - metricProj K μstar‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 2 * u ^ 2 :=
  norm_metricProj_add_sub_sq_le_of_localizedInnerSup_le_of_mem hclosed hconv
    (metricProj_mem hne hclosed hconv μstar) μstar z hs hu hloc

/-- Maximum-envelope corollary of `norm_metricProj_add_sub_sq_le_of_localizedInnerSup_le`. -/
theorem norm_metricProj_add_sub_sq_le_max_of_localizedInnerSup_le {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (μstar z : H) {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u)
    (hloc : localizedInnerSup K (metricProj K μstar) s z ≤ s ^ 2 / 2 + s * u) :
    ‖metricProj K (μstar + z) - μstar‖ ^ 2 ≤
      ‖μstar - metricProj K μstar‖ ^ 2 + 2 * max (s ^ 2) (4 * u ^ 2) :=
  (norm_metricProj_add_sub_sq_le_of_localizedInnerSup_le hne hclosed hconv μstar z hs hu
    hloc).trans (by linarith [le_max_left (s ^ 2) (4 * u ^ 2), le_max_right (s ^ 2) (4 * u ^ 2)])
end DeterministicBound
end LocalizedSupremum
end Optimization

namespace ProbabilityTheory

/-! ### 3. Strict sub-Gaussian tail, Gaussian coordinate bridge, and Bellec oracle bounds -/

section StrictSubgaussianTail

private lemma measureReal_ge_lt_of_pos_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {c : ℝ≥0} (hY : HasSubgaussianMGF Y c P)
    (hm : Measurable Y) (hc : 0 < c) {v : ℝ} (hv : 0 < v) :
    P.real {ω | v ≤ Y ω} < Real.exp (-v ^ 2 / (2 * c)) := by
  have hc' : (0 : ℝ) < c := mod_cast hc
  set lam : ℝ := v / c; have hlam : 0 < lam := div_pos hv hc'
  set E : Set Ω := {ω | v ≤ Y ω}; have hEm : MeasurableSet E := measurableSet_le measurable_const hm
  have hEc_pos : 0 < P Eᶜ := by
    rw [pos_iff_ne_zero]; intro hzero
    have hle := integral_mono_ae (integrable_const v) hY.integrable (ae_iff.mpr hzero)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hY.integral_eq_zero] at hle; linarith
  let f : Ω → ℝ := fun ω ↦ Real.exp (lam * Y ω); have hf_int := hY.integrable_exp_mul lam
  have hpos_compl : 0 < ∫ ω in Eᶜ, f ω ∂P := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
      hf_int.integrableOn, Set.inter_eq_right.mpr fun _ _ ↦ (Real.exp_pos _).ne']; exact hEc_pos
  have hle_E : Real.exp (lam * v) * P.real E ≤ ∫ ω in E, f ω ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P E))
      hf_int.integrableOn hEm fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam.le)
  have hsum : Real.exp (lam * v) * P.real E < Real.exp ((c : ℝ) * lam ^ 2 / 2) :=
    (lt_add_of_le_of_pos hle_E hpos_compl).trans_le
      ((integral_add_compl hEm hf_int).trans_le (hY.mgf_le lam))
  have hmul := mul_lt_mul_of_pos_left hsum (Real.exp_pos (-(lam * v)))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  refine hmul.trans_eq (congrArg Real.exp ?_); dsimp only [lam]; field_simp [hc'.ne']; ring

/-- **Strict one-sided sub-Gaussian upper-tail bound**: if `Y` has a `c`-sub-Gaussian MGF (`c > 0`)
on a probability space, then `P.real {ω | v ≤ Y ω} < exp (-v ^ 2 / (2 * c))` for all `v > 0`. -/
theorem HasSubgaussianMGF.measureReal_ge_lt_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {c : ℝ≥0} (hY : HasSubgaussianMGF Y c P)
    (hc : 0 < c) {v : ℝ} (hv : 0 < v) :
    P.real {ω | v ≤ Y ω} < Real.exp (-v ^ 2 / (2 * c)) := by
  let Y' : Ω → ℝ := hY.aemeasurable.mk Y; have hae : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hset : ({ω | v ≤ Y ω} : Set Ω) =ᵐ[P] {ω | v ≤ Y' ω} :=
    hae.mono fun ω (hω : Y ω = Y' ω) ↦ show v ≤ Y ω ↔ v ≤ Y' ω by rw [hω]
  rw [measureReal_congr hset]
  exact measureReal_ge_lt_of_pos_measurable (hY.congr hae) hY.aemeasurable.measurable_mk hc hv
end StrictSubgaussianTail

section GaussianCoordBridge

/-- Any finite-coordinate Euclidean vector with Gaussian coordinate laws is `AEMeasurable`. -/
theorem aemeasurable_of_gaussianCoord {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    AEMeasurable z P := by
  have : Countable ι := Finite.to_countable
  exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable
    (AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable)

/-- When `σ = 0`, a finite-coordinate Euclidean vector with `N(0, σ ^ 2)` coordinates is `0` a.e. -/
theorem ae_eq_zero_of_gaussianCoord_zero {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {z : Ω → EuclideanSpace ℝ ι}
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩) P) :
    ∀ᵐ ω ∂P, z ω = 0 := by
  have : Countable ι := Finite.to_countable
  have hcoord : ∀ i : ι, ∀ᵐ ω ∂P, (z ω).ofLp i = 0 := fun i ↦ by
    have hmap : P.map (fun ω ↦ (z ω).ofLp i) = gaussianReal 0 0 := by
      have hv0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by ext; simp
      exact hv0 ▸ (hlaw i).map_eq
    rw [gaussianReal_zero_var] at hmap
    have hm : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton (0 : ℝ)).compl
    have h1 := Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable hm
    rw [hmap, Measure.dirac_apply' 0 hm] at h1; exact ae_iff.mpr (h1.symm.trans (by simp))
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω; ext i; exact hω i

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- When `0 < σ`, rescaling `z` by `σ⁻¹` yields law `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem hasLaw_inv_smul_stdGaussian_of_pos {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ σ⁻¹ • z ω) (stdGaussian (EuclideanSpace ℝ ι)) P := by
  let gCoord : ι → Ω → ℝ := fun i ω ↦ σ⁻¹ * (z ω).ofLp i
  have hg_law : ∀ i : ι, HasLaw (gCoord i) (gaussianReal 0 1) P := fun i ↦ by
    have h1 := gaussianReal_const_mul (hlaw i) σ⁻¹
    have hvar : NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg _) * ⟨σ ^ 2, sq_nonneg σ⟩ = 1 := by
      apply NNReal.eq; change (σ⁻¹) ^ 2 * σ ^ 2 = 1
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]
    rw [mul_zero, hvar] at h1; exact h1
  have hg_indep : iIndepFun gCoord P := hindep.comp (fun _ x ↦ σ⁻¹ * x) (fun _ ↦ by fun_prop)
  have hpi_map : P.map (fun ω i ↦ gCoord i ω) = Measure.pi (fun _ : ι ↦ gaussianReal 0 1) :=
    (hg_indep.map_fun_eq_pi_map fun i ↦ (hg_law i).aemeasurable).trans
      (congrArg Measure.pi (funext fun i ↦ (hg_law i).map_eq))
  have hpi_aem := AEMeasurable.of_eval fun i ↦ (hg_law i).aemeasurable
  refine ⟨(WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable hpi_aem, ?_⟩
  change P.map ((WithLp.toLp 2) ∘ (fun ω i ↦ gCoord i ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_toLp 2 _).aemeasurable hpi_aem,
    hpi_map, map_pi_eq_stdGaussian]

/-- Every random vector in `EuclideanSpace ℝ ι` with independent `N(0, σ ^ 2)` coordinates is
`σ ^ 2`-sub-Gaussian (`IsSubgaussianVec`). -/
theorem isSubgaussianVec_of_gaussianCoord {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IsSubgaussianVec z ⟨σ ^ 2, sq_nonneg σ⟩ P := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hid : HasSubgaussianMGF id v (gaussianReal 0 v) :=
    ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
  exact isSubgaussianVec_euclideanSpace_of_iIndepFun hindep fun i ↦
    (HasSubgaussianMGF.id_map_iff (hlaw i).aemeasurable).mp ((hlaw i).map_eq ▸ hid)

/-- **Sharp Gaussian coordinate Lipschitz MGF concentration**. -/
theorem hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussianCoord
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {L : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith L f) :
    HasSubgaussianMGF (fun ω ↦ f (z ω) - ∫ ω', f (z ω') ∂P) ((Real.toNNReal σ * L) ^ 2) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hz0 := ae_eq_zero_of_gaussianCoord_zero hlaw
    have hmean : ∫ ω', f (z ω') ∂P = f 0 := by
      rw [integral_congr_ae (hz0.mono fun ω (hω : z ω = 0) ↦ show f (z ω) = f 0 by rw [hω])]; simp
    have hzero : HasSubgaussianMGF (fun _ : Ω ↦ (0 : ℝ)) ((Real.toNNReal 0 * L) ^ 2) P := by simp
    exact hzero.congr (hz0.mono fun ω (hω : z ω = 0) ↦
      show (0 : ℝ) = f (z ω) - ∫ ω', f (z ω') ∂P by simp [hω, hmean])
  · have hg := hasLaw_inv_smul_stdGaussian_of_pos hσ_pos hindep hlaw
    let F : EuclideanSpace ℝ ι → ℝ := fun x ↦ f (σ • x)
    have hF_lip : LipschitzWith (Real.toNNReal σ * L) F := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have h1 := hf.dist_le_mul (σ • x) (σ • y)
      rw [dist_eq_norm (σ • x) (σ • y), ← smul_sub, norm_smul, Real.norm_of_nonneg hσ_pos.le,
        ← dist_eq_norm] at h1
      push_cast [Real.coe_toNNReal σ hσ_pos.le]; linarith
    let G : EuclideanSpace ℝ ι → ℝ := fun x ↦ F x - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι)
    have hG_meas : Measurable G := (hF_lip.continuous.sub continuous_const).measurable
    have hid : ∀ ω, f (z ω) = F (σ⁻¹ • z ω) := fun _ ↦ by
      simp [F, smul_smul, mul_inv_cancel₀ hσ_pos.ne']
    have hmean : ∫ ω', f (z ω') ∂P = ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ ι) := by
      simp_rw [hid]
      rw [← hg.map_eq, integral_map hg.aemeasurable hF_lip.continuous.aestronglyMeasurable]
    have hmap_id := (HasSubgaussianMGF.id_map_iff hG_meas.aemeasurable).mpr
      (hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hF_lip)
    rw [← hg.map_eq, AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable hg.aemeasurable]
      at hmap_id
    exact ((HasSubgaussianMGF.id_map_iff (hG_meas.comp_aemeasurable hg.aemeasurable)).mp
      hmap_id).congr (.of_forall fun ω ↦ by
        dsimp only [G, Function.comp_apply]; rw [← hid ω, hmean])

/-- Every `L`-Lipschitz function of an independent-coordinate `N(0, σ ^ 2)` vector is integrable. -/
theorem integrable_of_lipschitzWith_gaussianCoord {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hσ : 0 ≤ σ) (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {L : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith L f) :
    Integrable (fun ω ↦ f (z ω)) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub := hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussianCoord hσ hindep hlaw hf
  exact (hsub.integrable.add (integrable_const (∫ ω', f (z ω') ∂P))).congr
    (.of_forall fun _ ↦ sub_add_cancel _ _)

/-- **Gaussian coordinate Lipschitz concentration**: for `0 < σ`, `0 < L`, and `0 ≤ t`,
`P.real {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)} ≤ exp (-t ^ 2 / (2 * L ^ 2))`. -/
theorem measureReal_sub_integral_ge_le_of_lipschitzWith_gaussianCoord
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {L : ℝ≥0} (hL : 0 < L) {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith L f)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)} ≤
      Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hL' : (0 : ℝ) < L := mod_cast hL
  have hc : 0 < (Real.toNNReal σ * L) ^ 2 := pow_pos (mul_pos (Real.toNNReal_pos.mpr hσ) hL) 2
  have hle := (hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussianCoord hσ.le hindep hlaw
    hf).measure_ge_le_of_pos hc (ε := σ * t) (mul_nonneg hσ.le ht)
  rw [show {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)} =
      {ω | σ * t ≤ f (z ω) - ∫ ω', f (z ω') ∂P} by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  refine hle.trans_eq (congrArg Real.exp ?_)
  push_cast [Real.coe_toNNReal σ hσ.le]; field_simp [hσ.ne', hL'.ne']

/-- **Strict Gaussian coordinate Lipschitz tail bound** for `0 < σ`, `0 < L`, and `0 < t`. -/
theorem measureReal_sub_integral_ge_lt_of_lipschitzWith_gaussianCoord
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {L : ℝ≥0} (hL : 0 < L) {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith L f)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)} <
      Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hL' : (0 : ℝ) < L := mod_cast hL
  have hc : 0 < (Real.toNNReal σ * L) ^ 2 := pow_pos (mul_pos (Real.toNNReal_pos.mpr hσ) hL) 2
  have hlt := (hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussianCoord hσ.le hindep hlaw
    hf).measureReal_ge_lt_of_pos hc (v := σ * t) (mul_pos hσ ht)
  rw [show {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)} =
      {ω | σ * t ≤ f (z ω) - ∫ ω', f (z ω') ∂P} by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  refine hlt.trans_eq (congrArg Real.exp ?_)
  push_cast [Real.coe_toNNReal σ hσ.le]; field_simp [hσ.ne', hL'.ne']

/-- **Gaussian coordinate Lipschitz concentration (strict threshold)** for all `0 ≤ σ`, `0 < L`,
and `0 ≤ t`. -/
theorem measureReal_sub_integral_gt_le_of_lipschitzWith_gaussianCoord
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {L : ℝ≥0} (hL : 0 < L) {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith L f)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∫ ω', f (z ω') ∂P + σ * t < f (z ω)} ≤
      Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hz0 := ae_eq_zero_of_gaussianCoord_zero hlaw
    have hmean : ∫ ω', f (z ω') ∂P = f 0 := by
      rw [integral_congr_ae (hz0.mono fun ω (hω : z ω = 0) ↦ show f (z ω) = f 0 by rw [hω])]; simp
    have hnull : P {ω | ∫ ω', f (z ω') ∂P + 0 * t < f (z ω)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hz0] with ω hω; simp [hω, hmean]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · have hsub : {ω | ∫ ω', f (z ω') ∂P + σ * t < f (z ω)} ⊆
        {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)} := fun _ (h : _ < _) ↦ le_of_lt h
    exact (measureReal_mono hsub).trans
      (measureReal_sub_integral_ge_le_of_lipschitzWith_gaussianCoord hσ_pos hindep hlaw hL hf ht)
end GaussianCoordBridge

section BellecAndSubspace
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

private lemma lipschitzWith_one_norm_euclidean :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y

/-- **Bellec's localized convex projection oracle inequality (additive high-probability form)**. -/
theorem bellec_localized_metricProj_prob_gt {K : Set (EuclideanSpace ℝ ι)} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (μstar : EuclideanSpace ℝ ι)
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {s : ℝ} (hs : 0 < s)
    (hloc : ∫ ω, Optimization.localizedInnerSup K (Optimization.metricProj K μstar) s (z ω) ∂P ≤
      s ^ 2 / 2) {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) < P.real {ω |
      ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤
        ‖μstar - Optimization.metricProj K μstar‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2 * x} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set θ₀ := Optimization.metricProj K μstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hae_univ : ({ω | ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤
        ‖μstar - θ₀‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 4 * (0 : ℝ) ^ 2 * x} : Set Ω) =ᵐ[P] Set.univ :=
      (ae_eq_zero_of_gaussianCoord_zero hlaw).mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        change ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤ _
        rw [hω, add_zero, norm_sub_rev θ₀ μstar]; nlinarith [sq_nonneg s]⟩
    rw [measureReal_congr hae_univ, probReal_univ]; linarith [Real.exp_pos (-x)]
  · let f := Optimization.localizedInnerSup K θ₀ s
    have hf_lip := Optimization.lipschitzWith_localizedInnerSup K θ₀ hs.le
    set t : ℝ := s * √(2 * x)
    have htail := measureReal_sub_integral_ge_lt_of_lipschitzWith_gaussianCoord hσ_pos hindep hlaw
      (Real.toNNReal_pos.mpr hs) hf_lip (mul_pos hs (Real.sqrt_pos.mpr (by positivity))) (t := t)
    rw [show -t ^ 2 / (2 * (Real.toNNReal s : ℝ) ^ 2) = -x by
      dsimp only [t]; rw [Real.coe_toNNReal s hs.le, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hs.ne']] at htail
    set E : Set Ω := {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)}
    have hEm : NullMeasurableSet E P := (hf_lip.continuous.measurable.comp_aemeasurable
      (aemeasurable_of_gaussianCoord hlaw)).nullMeasurable measurableSet_Ici
    have hcompl_gt : 1 - Real.exp (-x) < P.real Eᶜ := by
      rw [probReal_compl_eq_one_sub₀ hEm]; linarith
    have hsub_ev : Eᶜ ⊆ {ω | ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤
        ‖μstar - θ₀‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2 * x} := fun ω hω ↦ by
      have hlt_f : f (z ω) < ∫ ω', f (z ω') ∂P + σ * t := not_le.mp hω
      set u : ℝ := σ * √(2 * x)
      have hloc_ω : f (z ω) ≤ s ^ 2 / 2 + s * u := by dsimp only [t, u] at hlt_f ⊢; linarith
      have hdet := Optimization.norm_metricProj_add_sub_sq_le_of_localizedInnerSup_le
        hne hclosed hconv μstar (z ω) hs (by positivity) hloc_ω
      have hu_sq : 2 * u ^ 2 = 4 * σ ^ 2 * x := by
        dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      change ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤ _; linarith
    exact hcompl_gt.trans_le (measureReal_mono hsub_ev)

/-- **Bellec's localized convex projection oracle inequality (`2 * max` high-probability form)**. -/
theorem bellec_localized_metricProj_max_prob_gt {K : Set (EuclideanSpace ℝ ι)} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (μstar : EuclideanSpace ℝ ι)
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {s : ℝ} (hs : 0 < s)
    (hloc : ∫ ω, Optimization.localizedInnerSup K (Optimization.metricProj K μstar) s (z ω) ∂P ≤
      s ^ 2 / 2) {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) < P.real {ω |
      ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤
        ‖μstar - Optimization.metricProj K μstar‖ ^ 2 + 2 * max (s ^ 2) (8 * σ ^ 2 * x)} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : {ω | ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤
      ‖μstar - Optimization.metricProj K μstar‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2 * x} ⊆
      {ω | ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤
      ‖μstar - Optimization.metricProj K μstar‖ ^ 2 + 2 * max (s ^ 2) (8 * σ ^ 2 * x)} :=
    fun _ (hω : _ ≤ _) ↦ by
      change _ ≤ _; linarith [le_max_left (s ^ 2) (8 * σ ^ 2 * x),
        le_max_right (s ^ 2) (8 * σ ^ 2 * x)]
  exact (bellec_localized_metricProj_prob_gt hne hclosed hconv μstar hσ hindep hlaw hs hloc
    hx).trans_le (measureReal_mono hsub)

/-- Unconditional integrability of `ω ↦ ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2`
under independent `N(0, σ ^ 2)` coordinates (`0 ≤ σ`). -/
theorem integrable_norm_metricProj_add_sub_sq_gaussianCoord
    (K : Set (EuclideanSpace ℝ ι)) (μstar : EuclideanSpace ℝ ι)
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Integrable (fun ω ↦ ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let errNorm : EuclideanSpace ℝ ι → ℝ := fun w ↦ ‖Optimization.metricProj K (μstar + w) - μstar‖
  have herr_lip : LipschitzWith 1 errNorm := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have h1 := abs_norm_sub_norm_le (Optimization.metricProj K (μstar + w₁) - μstar)
      (Optimization.metricProj K (μstar + w₂) - μstar)
    have h2 := (Optimization.lipschitzWith_one_metricProj K).dist_le_mul (μstar + w₁) (μstar + w₂)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub] at h2
    exact h1.trans ((le_of_eq (congrArg norm (by abel))).trans h2)
  have herr_aem := (herr_lip.continuous.pow 2).measurable.comp_aemeasurable
    (aemeasurable_of_gaussianCoord hlaw)
  have hsub_e := hasSubgaussianMGF_sub_integral_of_lipschitzWith_gaussianCoord
    hσ hindep hlaw herr_lip
  set m_e : ℝ := ∫ ω', errNorm (z ω') ∂P
  have hY_sq := (hsub_e.hasTwoSidedSubGammaMGF.memLp 2).integrable_sq
  refine Integrable.mono' ((hY_sq.const_mul 2).add (integrable_const (2 * m_e ^ 2)))
    herr_aem.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg ((errNorm (z ω) - m_e) - m_e)]

/-- **Bellec's localized convex projection oracle inequality (expectation form)**. -/
theorem bellec_localized_metricProj_integral_le {K : Set (EuclideanSpace ℝ ι)} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (μstar : EuclideanSpace ℝ ι)
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {s : ℝ} (hs : 0 < s)
    (hloc : ∫ ω, Optimization.localizedInnerSup K (Optimization.metricProj K μstar) s (z ω) ∂P ≤
      s ^ 2 / 2) :
    ∫ ω, ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ∂P ≤
      ‖μstar - Optimization.metricProj K μstar‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set θ₀ := Optimization.metricProj K μstar; set A₀ : ℝ := ‖μstar - θ₀‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [integral_congr_ae ((ae_eq_zero_of_gaussianCoord_zero hlaw).mono fun ω hω ↦
      show ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 = ‖θ₀ - μstar‖ ^ 2 by
        simp [hω, θ₀]), integral_const, probReal_univ, smul_eq_mul, one_mul, norm_sub_rev]
    dsimp only [A₀]; nlinarith [sq_nonneg s]
  · let errSq : Ω → ℝ := fun ω ↦ ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2
    have herr_int := integrable_norm_metricProj_add_sub_sq_gaussianCoord K μstar hσ_pos.le
      hindep hlaw
    let W : Ω → ℝ := fun ω ↦ max (errSq ω - A₀) 0
    have hW_int : Integrable W P := (herr_int.sub (integrable_const A₀)).sup (integrable_const 0)
    have hW_tail : ∀ t : ℝ, 0 < t → P.real {ω | t < W ω} ≤ Real.exp (-(1 / (4 * σ ^ 2)) * t) := by
      intro t ht; set x : ℝ := t / (4 * σ ^ 2)
      have hprob := bellec_localized_metricProj_prob_gt hne hclosed hconv μstar hσ_pos.le
        hindep hlaw hs hloc (div_pos ht (by positivity) : 0 < x)
      rw [show 4 * σ ^ 2 * x = t by dsimp only [x]; field_simp [hσ_pos.ne']] at hprob
      change 1 - Real.exp (-x) < P.real {ω | errSq ω ≤ A₀ + t} at hprob
      have hset : {ω | t < W ω} = {ω | errSq ω ≤ A₀ + t}ᶜ := by
        ext ω; simp only [W, Set.mem_ofPred_eq, Set.mem_compl_iff, lt_max_iff, not_le]
        exact ⟨fun h ↦ by rcases h with h1 | h2 <;> linarith, fun h ↦ Or.inl (by linarith)⟩
      have hnm : NullMeasurableSet {ω | errSq ω ≤ A₀ + t} P :=
        herr_int.aemeasurable.nullMeasurable measurableSet_Iic
      rw [hset, probReal_compl_eq_one_sub₀ hnm, show -(1 / (4 * σ ^ 2)) * t = -x by
        dsimp only [x]; ring]; linarith
    have hW_le : ∫ ω, W ω ∂P ≤ 4 * σ ^ 2 := by
      rw [hW_int.integral_eq_integral_meas_lt (.of_forall fun _ ↦ le_max_right _ _)]
      have ha_neg : -(1 / (4 * σ ^ 2)) < 0 := neg_lt_zero.mpr (by positivity)
      have hmeas_lt : AEStronglyMeasurable (fun t : ℝ ↦ P.real {ω | t < W ω})
          (volume.restrict (Ioi 0)) := (Antitone.measurable fun _ _ hst ↦
        measureReal_mono (show {ω | _ < W ω} ⊆ {ω | _ < W ω} from
          fun _ h ↦ lt_of_le_of_lt hst h)).aestronglyMeasurable
      have hint_lhs : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < W ω}) (Ioi 0) :=
        Integrable.mono' (integrableOn_exp_mul_Ioi ha_neg 0) hmeas_lt
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]; exact hW_tail t ht)
      refine (setIntegral_mono_on hint_lhs (integrableOn_exp_mul_Ioi ha_neg 0) measurableSet_Ioi
        fun t ht ↦ hW_tail t ht).trans_eq ?_
      rw [integral_exp_mul_Ioi ha_neg 0, mul_zero, Real.exp_zero]; field_simp [hσ_pos.ne']
    calc ∫ ω, errSq ω ∂P
        ≤ ∫ ω, (A₀ + W ω) ∂P := integral_mono herr_int ((integrable_const A₀).add hW_int)
            fun ω ↦ by linarith [le_max_left (errSq ω - A₀) 0]
      _ = A₀ + ∫ ω, W ω ∂P := by
          rw [integral_add (integrable_const A₀) hW_int, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ A₀ + 4 * σ ^ 2 := by linarith

private lemma inner_transpose_mul_self_toEuclideanLin_eq [DecidableEq ι] {κ : Type*} [Fintype κ]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ = ‖M.toEuclideanLin x‖ ^ 2 := by
  classical
  have hmul : (Mᵀ * M).toEuclideanLin x = Mᵀ.toEuclideanLin (M.toEuclideanLin x) := by
    simp [Matrix.toEuclideanLin]
  rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

private lemma exists_orthonormal_row_matrix [DecidableEq ι]
    (L : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∃ M : Matrix (Fin (Module.finrank ℝ L)) ι ℝ,
      (∀ x : EuclideanSpace ℝ ι,
        ‖M.toEuclideanLin x‖ ^ 2 = ‖(L.starProjection x : EuclideanSpace ℝ ι)‖ ^ 2) ∧
      (Mᵀ * M).trace = (Module.finrank ℝ L : ℝ) ∧ M * Mᵀ = 1 := by
  let b := stdOrthonormalBasis ℝ L
  let v : Fin (Module.finrank ℝ L) → EuclideanSpace ℝ ι := fun k ↦ (b k : EuclideanSpace ℝ ι)
  let M : Matrix (Fin (Module.finrank ℝ L)) ι ℝ := Matrix.of fun k i ↦ (v k).ofLp i
  have hv_proj : ∀ (k : Fin (Module.finrank ℝ L)) (x : EuclideanSpace ℝ ι),
      ⟪b k, L.orthogonalProjectionOnto x⟫_ℝ = ⟪v k, x⟫_ℝ := fun k x ↦ by
    change ⟪v k, (L.starProjection x : EuclideanSpace ℝ ι)⟫_ℝ = ⟪v k, x⟫_ℝ
    have horth := L.starProjection_inner_eq_zero x (v k) (b k).property
    rw [inner_sub_left, sub_eq_zero, real_inner_comm (v k) x,
      real_inner_comm (v k) (L.starProjection x : EuclideanSpace ℝ ι)] at horth; exact horth.symm
  have hMv : ∀ (k : Fin (Module.finrank ℝ L)) (x : EuclideanSpace ℝ ι),
      (M.toEuclideanLin x).ofLp k = ⟪v k, x⟫_ℝ := fun k x ↦ by
    simp [M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, mul_comm]
  refine ⟨M, fun x ↦ ?_, ?_, ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [hMv, ← hv_proj]; rw [b.sum_sq_inner_right]; rfl
  · rw [Matrix.trace_transpose_mul_self_eq_sum_sq]
    have hrow : ∀ k : Fin (Module.finrank ℝ L), (∑ i : ι, M k i ^ 2) = 1 := fun k ↦ by
      have hn : ‖v k‖ = 1 := b.orthonormal.1 k
      rw [← one_pow 2, ← hn, EuclideanSpace.real_norm_sq_eq]; rfl
    simp [hrow]
  · ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M,
      Matrix.of_apply]
    rw [show (∑ i : ι, (v k₁).ofLp i * (v k₂).ofLp i) = ⟪b k₁, b k₂⟫_ℝ by
      change _ = ⟪v k₁, v k₂⟫_ℝ; simp [PiLp.inner_apply, mul_comm]]
    by_cases h : k₁ = k₂
    · subst h; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 k₁, one_pow]
    · simp [h, b.orthonormal.2 h]

/-- Integrability of `ω ↦ ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2` under independent
`N(0, σ ^ 2)` coordinates (`0 ≤ σ`). -/
theorem integrable_norm_starProjection_sq_gaussianCoord
    (L : Submodule ℝ (EuclideanSpace ℝ ι)) {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Integrable (fun ω ↦ ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2) P := by
  have hz2 : Integrable (fun ω ↦ ‖z ω‖ ^ 2) P :=
    (integrable_norm_metricProj_add_sub_sq_gaussianCoord Set.univ 0 hσ hindep hlaw).congr
      (.of_forall fun _ ↦ by simp)
  have hae := ((L.starProjection.continuous.norm.pow 2).measurable.comp_aemeasurable
    (aemeasurable_of_gaussianCoord hlaw)).aestronglyMeasurable
  refine Integrable.mono' (hz2.const_mul (‖L.starProjection‖ ^ 2)) hae (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.starProjection.le_opNorm (z ω)) 2

/-- **Exact expectation of squared orthogonal projection norm** onto `L`. -/
theorem integral_norm_starProjection_sq_gaussianCoord
    (L : Submodule ℝ (EuclideanSpace ℝ ι)) {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P =
      (Module.finrank ℝ L : ℝ) * σ ^ 2 := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [integral_congr_ae ((ae_eq_zero_of_gaussianCoord_zero hlaw).mono fun ω hω ↦
      show ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2 = 0 by simp [hω])]; simp
  · obtain ⟨M, hM_norm, hM_tr, _⟩ := exists_orthonormal_row_matrix L
    have hg := hasLaw_inv_smul_stdGaussian_of_pos hσ_pos hindep hlaw
    have hpsd : (Mᵀ * M).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self M
    have hsg := hg.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
      hpsd.isHermitian
    have hint_raw := (hsg.integrable.add (integrable_const (Mᵀ * M).trace)).congr
      (.of_forall fun _ ↦ sub_add_cancel _ _)
    have h0 := hsg.integral_eq_zero
    rw [integral_sub hint_raw (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_eq_zero, hM_tr] at h0
    have hscale : ∀ ω, ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2 =
        σ ^ 2 * ⟪σ⁻¹ • z ω, (Mᵀ * M).toEuclideanLin (σ⁻¹ • z ω)⟫_ℝ := fun ω ↦ by
      rw [inner_transpose_mul_self_toEuclideanLin_eq, hM_norm, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le), mul_pow, ← mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero 2 hσ_pos.ne'), one_mul]
    simp_rw [hscale, integral_const_mul, h0, mul_comm]

/-- Dimension-bounded corollary of `integral_norm_starProjection_sq_gaussianCoord`. -/
theorem integral_norm_starProjection_sq_le_of_finrank_le_gaussianCoord
    {L : Submodule ℝ (EuclideanSpace ℝ ι)} {d : ℕ} (hd : Module.finrank ℝ L ≤ d)
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P ≤ (d : ℝ) * σ ^ 2 := by
  rw [integral_norm_starProjection_sq_gaussianCoord L hσ hindep hlaw]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg σ)

/-- **Sharp Hsu–Kakade–Zhang subspace projection tail bound** in terms of `Module.finrank ℝ L`. -/
theorem measureReal_norm_starProjection_sq_gt_finrank_gaussianCoord_le
    (L : Submodule ℝ (EuclideanSpace ℝ ι)) {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | σ ^ 2 * ((Module.finrank ℝ L : ℝ) +
        2 * √((Module.finrank ℝ L : ℝ) * t) + 2 * t) <
      ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2} ≤ Real.exp (-t) := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hnull : P {ω | (0 : ℝ) ^ 2 * ((Module.finrank ℝ L : ℝ) +
        2 * √((Module.finrank ℝ L : ℝ) * t) + 2 * t) <
        ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_eq_zero_of_gaussianCoord_zero hlaw] with ω hω; simp [hω]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · open scoped Matrix.Norms.L2Operator in
    obtain ⟨M, hM_norm, hM_tr, hMMt⟩ := exists_orthonormal_row_matrix L
    have hg := hasLaw_inv_smul_stdGaussian_of_pos hσ_pos hindep hlaw
    have hM_op2 : ‖M‖ ^ 2 ≤ 1 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose M, ← Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hMMt,
        ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    have htr2 : (Mᵀ * M * (Mᵀ * M)).trace = (Module.finrank ℝ L : ℝ) := by
      rw [show Mᵀ * M * (Mᵀ * M) = Mᵀ * (M * Mᵀ) * M by simp only [Matrix.mul_assoc],
        hMMt, Matrix.mul_one, hM_tr]
    have htail := hg.measureReal_norm_sq_toEuclideanLin_gt_stdGaussian_le M ht
    rw [hM_tr, htr2] at htail
    have hsub : {ω | σ ^ 2 * ((Module.finrank ℝ L : ℝ) +
        2 * √((Module.finrank ℝ L : ℝ) * t) + 2 * t) <
        ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2} ⊆
        {ω | (Module.finrank ℝ L : ℝ) + 2 * √((Module.finrank ℝ L : ℝ) * t) + 2 * ‖M‖ ^ 2 * t <
          ‖M.toEuclideanLin (σ⁻¹ • z ω)‖ ^ 2} := fun ω (hω : _ < _) ↦ by
      change _ < ‖M.toEuclideanLin (σ⁻¹ • z ω)‖ ^ 2
      rw [hM_norm, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le),
        mul_pow, inv_pow]
      have hmul := mul_lt_mul_of_pos_left hω (inv_pos.mpr (pow_pos hσ_pos 2))
      rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hσ_pos.ne')] at hmul; nlinarith
    exact (measureReal_mono hsub).trans htail

/-- **Dimension-majorized subspace projection tail bound** whenever `Module.finrank ℝ L ≤ d`. -/
theorem measureReal_norm_starProjection_sq_gt_gaussianCoord_le
    {L : Submodule ℝ (EuclideanSpace ℝ ι)} {d : ℕ} (hd : Module.finrank ℝ L ≤ d)
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (d : ℝ) * σ ^ 2 * (1 + 2 * √t + 2 * t) <
      ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2} ≤ Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    subst hbot; simp [Measure.real, (Real.exp_pos _).le]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    have hrd : (Module.finrank ℝ L : ℝ) ≤ d := by exact_mod_cast hd
    have hrd2 : (Module.finrank ℝ L : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hsqrt : √((Module.finrank ℝ L : ℝ) * t) ≤ (d : ℝ) * √t :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hrd2 ht)).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq (Nat.cast_nonneg d)])
    have hthresh : σ ^ 2 * ((Module.finrank ℝ L : ℝ) +
        2 * √((Module.finrank ℝ L : ℝ) * t) + 2 * t) ≤
        (d : ℝ) * σ ^ 2 * (1 + 2 * √t + 2 * t) := by
      have hlin : (Module.finrank ℝ L : ℝ) + 2 * √((Module.finrank ℝ L : ℝ) * t) + 2 * t ≤
          (d : ℝ) * (1 + 2 * √t + 2 * t) := by nlinarith
      nlinarith [sq_nonneg σ]
    have hsub : {ω | (d : ℝ) * σ ^ 2 * (1 + 2 * √t + 2 * t) <
        ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2} ⊆
        {ω | σ ^ 2 * ((Module.finrank ℝ L : ℝ) +
          2 * √((Module.finrank ℝ L : ℝ) * t) + 2 * t) <
          ‖(L.starProjection (z ω) : EuclideanSpace ℝ ι)‖ ^ 2} :=
      fun _ (hω : _ < _) ↦ hthresh.trans_lt hω
    exact (measureReal_mono hsub).trans
      (measureReal_norm_starProjection_sq_gt_finrank_gaussianCoord_le L hσ hindep hlaw ht)
end BellecAndSubspace

/-! ### 4. Continuous Euclidean Gaussian Dudley chaining and finite sub-Gaussian tail maxima -/

section ContinuousDudleyAndTailMax
section ContinuousDudley
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

private lemma coveringNumber_ne_top_of_isBounded {F : Set (EuclideanSpace ℝ ι)}
    (hF : Bornology.IsBounded F) {r : ℝ≥0} (hr : r ≠ 0) : Metric.coveringNumber r F ≠ ⊤ := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hsub : F ⊆ Metric.closedBall x₀ (Real.toNNReal (Metric.diam F)) := fun x hx ↦ by
      rw [Metric.mem_closedBall, Real.coe_toNNReal _ Metric.diam_nonneg]
      exact Metric.dist_le_diam_of_mem hF hx hx₀
    have htop : ((1 + 2 * (Real.toNNReal (Metric.diam F) : ℝ≥0∞) / r) ^
        Module.finrank ℝ (EuclideanSpace ℝ ι)) ≠ ⊤ :=
      ENNReal.pow_ne_top (by simp [ENNReal.div_eq_top_iff, ENNReal.mul_eq_top, hr])
    exact ENat.toENNReal_ne_top.mp
      (ne_top_of_le_ne_top htop (TauCeti.coveringNumber_le_of_subset_closedBall hsub))

private lemma antitoneOn_coveringNumber_toNat_of_isBounded {F : Set (EuclideanSpace ℝ ι)}
    (hF : Bornology.IsBounded F) :
    AntitoneOn (fun ε : ℝ ↦ (Metric.coveringNumber (Real.toNNReal ε) F).toNat) (Ioi 0) :=
  fun _ hε₁ _ _ hle ↦ ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hle))
    (coveringNumber_ne_top_of_isBounded hF (Real.toNNReal_pos.mpr hε₁).ne')

private lemma monotone_sqrt_log_nat_local : Monotone (fun n : ℕ ↦ √(Real.log (n : ℝ))) :=
  fun m _ hmn ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Real.sqrt_nonneg]
    · exact Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn))

/-- For every bounded subset `F ⊆ EuclideanSpace ℝ ι`, the Dudley integrand `ε ↦ √(log N(ε, F))` is
Lebesgue-integrable on `Set.Ioc 0 D`. -/
theorem integrableOn_dudleyEntropyIntegrand_of_isBounded {F : Set (EuclideanSpace ℝ ι)}
    (hF : Bornology.IsBounded F) (D : ℝ) :
    IntegrableOn (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ)))
      (Set.Ioc 0 D) := by
  rcases le_or_gt D 0 with hD | hD
  · rw [Set.Ioc_eq_empty (not_lt.mpr hD)]; exact integrableOn_empty
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let g : ℝ → ℝ := fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ))
  have hg_anti : AntitoneOn g (Ioi 0) := fun x hx y hy hxy ↦
    monotone_sqrt_log_nat_local (antitoneOn_coveringNumber_toNat_of_isBounded hF hx hy hxy)
  have hg_aem : AEStronglyMeasurable g (volume.restrict (Ioc 0 D)) := by
    let gk : ℕ → ℝ → ℝ := fun k ε ↦ g (max ε (1 / (k + 1 : ℝ)))
    have hgk_anti : ∀ k : ℕ, Antitone (gk k) := fun k a b hab ↦
      hg_anti (lt_of_lt_of_le (by positivity) (le_max_right a _))
        (lt_of_lt_of_le (by positivity) (le_max_right b _)) (max_le_max_right _ hab)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hgk_anti k).measurable.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ ?_)
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε.1
    exact tendsto_atTop_of_eventually_const (i₀ := K₀) fun k hk ↦ congrArg g (max_eq_left
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans
        hK₀.le))
  set R : ℝ≥0 := Real.toNNReal (Metric.diam F)
  have hsub_ball : F ⊆ Metric.closedBall x₀ R := fun x hx ↦ by
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ Metric.diam_nonneg]
    exact Metric.dist_le_diam_of_mem hF hx hx₀
  set m : ℕ := Module.finrank ℝ (EuclideanSpace ℝ ι); set C : ℝ := √(2 * (m : ℝ) * (R : ℝ))
  have hrpow_int : IntegrableOn (fun ε : ℝ ↦ C * ε ^ (-(1 / 2 : ℝ))) (Ioc 0 D) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul C
  refine Integrable.mono' hrpow_int hg_aem ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hε_pos : 0 < ε := hε.1; have hr_ne := (Real.toNNReal_pos.mpr hε_pos).ne'
  have hcov_enn := TauCeti.coveringNumber_le_of_subset_closedBall (ε := Real.toNNReal ε) hsub_ball
  have hcov_real : ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ) ≤
      (1 + 2 * (R : ℝ) / ε) ^ m := by
    have hB : ENNReal.ofReal ((1 + 2 * (R : ℝ) / (Real.toNNReal ε : ℝ)) ^ m) =
        (1 + 2 * (R : ℝ≥0∞) / Real.toNNReal ε) ^ m := by
      rw [ENNReal.ofReal_pow (by positivity),
        show (1 + 2 * (R : ℝ) / (Real.toNNReal ε : ℝ)) =
          ((1 + 2 * R / Real.toNNReal ε : ℝ≥0) : ℝ) by simp, ENNReal.ofReal_coe_nnreal]
      simp [ENNReal.coe_div hr_ne]
    rw [← hB, ← ENat.natCast_toNat (coveringNumber_ne_top_of_isBounded hF hr_ne)] at hcov_enn
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcov_enn
    rwa [ENNReal.toReal_ofReal (by positivity), ENat.toENNReal_coe, ENNReal.toReal_natCast,
      Real.coe_toNNReal ε hε_pos.le] at h2
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal ε) F).toNat with h0 | hpos
  · change √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ)) ≤ _
    rw [h0, Nat.cast_zero, Real.log_zero, Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε_pos.le _)
  · have hlog1 : Real.log (1 + 2 * (R : ℝ) / ε) ≤ 2 * (R : ℝ) / ε :=
      (Real.log_le_iff_le_exp (by positivity)).mpr
        (by linarith [Real.add_one_le_exp (2 * (R : ℝ) / ε)])
    have hlog_le : Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ) ≤
        2 * (m : ℝ) * (R : ℝ) / ε :=
      (Real.log_le_log (by exact_mod_cast hpos) hcov_real).trans
        ((Real.log_pow _ m).trans_le ((mul_le_mul_of_nonneg_left hlog1
          (Nat.cast_nonneg m)).trans_eq (by ring)))
    exact (Real.sqrt_le_sqrt hlog_le).trans_eq (by
      rw [Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow ε,
        ← Real.rpow_neg hε_pos.le])

private lemma sSup_inner_sub_eq_localizedInnerSup {F : Set (EuclideanSpace ℝ ι)}
    (hF : Bornology.IsBounded F) {θstar : EuclideanSpace ℝ ι} (hθ : θstar ∈ F)
    (w : EuclideanSpace ℝ ι) : sSup ((fun θ ↦ ⟪w, θ - θstar⟫_ℝ) '' F) =
      Optimization.localizedInnerSup F θstar (Metric.diam F) w := by
  rw [Optimization.localizedInnerSup_def, Set.inter_eq_left.mpr fun θ hθ' ↦
    Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hF hθ' hθ)]

/-- Integrability of `ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' F)` for bounded `F`. -/
theorem integrable_sSup_inner_sub_gaussianCoord {F : Set (EuclideanSpace ℝ ι)}
    (hF : Bornology.IsBounded F) {θstar : EuclideanSpace ℝ ι} (hθ : θstar ∈ F)
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Integrable (fun ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' F)) P := by
  simp_rw [sSup_inner_sub_eq_localizedInnerSup hF hθ]
  exact integrable_of_lipschitzWith_gaussianCoord hσ hindep hlaw
    (Optimization.lipschitzWith_localizedInnerSup F θstar Metric.diam_nonneg)

private lemma exists_bounded_dyadic_nets {F : Set (EuclideanSpace ℝ ι)}
    (hF : Bornology.IsBounded F) {θstar : EuclideanSpace ℝ ι} (hθ : θstar ∈ F)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ θ ∈ F, dist θ θstar ≤ D) :
    ∃ (Pnet : ℕ → Finset (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
      (π : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      (∀ θ, π 0 θ = θstar) ∧ (∀ k, ∀ θ ∈ F, dist θ (π k θ) ≤ D / 2 ^ k) ∧
      (∀ k, 1 ≤ k → ∀ θ ∈ F, (π k θ, π (k - 1) θ) ∈ Pnet k) ∧
      (∀ k, 1 ≤ k → ∀ p ∈ Pnet k, dist p.1 p.2 ≤ 3 * (D / 2 ^ k)) ∧
      (∀ k, 1 ≤ k → (Pnet k).Nonempty) ∧ (∀ k, 1 ≤ k → (Pnet k).card ≤
        ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) F).toNat) ^ 2) := by
  classical
  let r : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (D / 2 ^ k)
  have htop : ∀ k : ℕ, Metric.coveringNumber (r k) F ≠ ⊤ := fun k ↦
    coveringNumber_ne_top_of_isBounded hF (Real.toNNReal_pos.mpr (by positivity)).ne'
  let C_pos : ℕ → Finset (EuclideanSpace ℝ ι) := fun m ↦
    (Metric.finite_minimalCover (ε := r (m + 1)) (A := F)).toFinset
  have hC_coe : ∀ m, (C_pos m : Set (EuclideanSpace ℝ ι)) = Metric.minimalCover (r (m + 1)) F :=
    fun _ ↦ Set.Finite.coe_toFinset _
  have hcover : ∀ m, Metric.IsCover (r (m + 1)) F (C_pos m : Set (EuclideanSpace ℝ ι)) :=
    fun m ↦ hC_coe m ▸ Metric.isCover_minimalCover (htop (m + 1))
  have hC_card : ∀ m, (C_pos m).card = (Metric.coveringNumber (r (m + 1)) F).toNat := fun m ↦ by
    have henc := Metric.encard_minimalCover (htop (m + 1))
    rw [← hC_coe m, Set.encard_coe_eq_coe_finsetCard] at henc
    exact (ENat.toNat_natCast _).symm.trans (congrArg ENat.toNat henc)
  have hex : ∀ (m : ℕ) (θ : EuclideanSpace ℝ ι),
      ∃ c : EuclideanSpace ℝ ι, θ ∈ F → c ∈ C_pos m ∧ dist θ c ≤ r (m + 1) := fun m θ ↦ by
    by_cases hmem : θ ∈ F
    · obtain ⟨c, hc_mem, hθc⟩ := Set.mem_iUnion₂.mp ((hcover m).subset_iUnion_closedBall hmem)
      exact ⟨c, fun _ ↦ ⟨Finset.mem_coe.mp hc_mem, Metric.mem_closedBall.mp hθc⟩⟩
    · obtain ⟨c₀, _⟩ := (hcover m).nonempty ⟨θstar, hθ⟩; exact ⟨c₀, fun h ↦ False.elim (hmem h)⟩
  choose π_pos hπ_pos using hex
  let C : ℕ → Finset (EuclideanSpace ℝ ι) := fun k ↦ Nat.casesOn k {θstar} C_pos
  let π : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun k ↦ Nat.casesOn k (fun _ ↦ θstar) π_pos
  have hπ_md : ∀ k : ℕ, ∀ θ ∈ F, π k θ ∈ C k ∧ dist θ (π k θ) ≤ D / 2 ^ k := fun k θ hθF ↦ by
    cases k with
    | zero => simpa [C, π] using hdiam θ hθF
    | succ m =>
      exact ⟨(hπ_pos m θ hθF).1, (hπ_pos m θ hθF).2.trans_eq (Real.coe_toNNReal _ (by positivity))⟩
  let Pnet : ℕ → Finset (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := fun k ↦
    (C k ×ˢ C (k - 1)).filter (fun p ↦ dist p.1 p.2 ≤ 3 * (D / 2 ^ k))
  have hlink_mem : ∀ k, 1 ≤ k → ∀ θ ∈ F, (π k θ, π (k - 1) θ) ∈ Pnet k := fun k hk1 θ hθF ↦ by
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨(hπ_md k θ hθF).1, (hπ_md (k - 1) θ hθF).1⟩, ?_⟩
    have hscale : D / 2 ^ (k - 1) = 2 * (D / 2 ^ k) := by
      conv_rhs => rw [(Nat.sub_add_cancel hk1).symm, pow_succ]
      ring
    linarith [dist_triangle_left (π k θ) (π (k - 1) θ) θ,
      (hπ_md k θ hθF).2, (hπ_md (k - 1) θ hθF).2, hscale]
  refine ⟨Pnet, π, fun _ ↦ rfl, fun k θ hθF ↦ (hπ_md k θ hθF).2, hlink_mem,
    fun k _ p hp ↦ (Finset.mem_filter.mp hp).2,
    fun k hk1 ↦ ⟨(π k θstar, π (k - 1) θstar), hlink_mem k hk1 θstar hθ⟩, fun k hk1 ↦ ?_⟩
  let Nk : ℕ := (Metric.coveringNumber (r k) F).toNat
  have hNk_pos : 1 ≤ Nk := by
    have hpos : 0 < Metric.coveringNumber (r k) F := Metric.coveringNumber_pos_iff.mpr ⟨θstar, hθ⟩
    refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hpos.ne' ?_)
    have hc := ENat.natCast_toNat (htop k)
    change ((Nk : ℕ) : ℕ∞) = Metric.coveringNumber (r k) F at hc
    rw [h0, Nat.cast_zero] at hc; exact hc.symm
  have hCk_eq : (C k).card = Nk := by cases k with | zero => omega | succ m => exact hC_card m
  have hCprev_le : (C (k - 1)).card ≤ Nk := by
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simpa [C] using hNk_pos
      | succ j =>
        rw [show j + 1 + 1 - 1 = j + 1 by omega, hC_card j]
        exact antitoneOn_coveringNumber_toNat_of_isBounded hF
          (show 0 < D / 2 ^ (j + 1 + 1) by positivity) (show 0 < D / 2 ^ (j + 1) by positivity)
          (div_le_div_of_nonneg_left hD.le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ (j + 1))))
  exact (Finset.card_filter_le _ _).trans ((Finset.card_product _ _).trans_le
    (hCk_eq ▸ (Nat.mul_le_mul_left Nk hCprev_le).trans_eq (sq Nk).symm))

private lemma dyadic_sum_le_two_mul_Ioc {D : ℝ} (hD : 0 < D) {K : ℕ} {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g (Ioi 0)) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g (Set.Ioc 0 D)) :
    (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k)) ≤ 2 * ∫ ε in Set.Ioc 0 D, g ε := by
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k)
  have hsub : ∀ k ∈ Finset.Icc 1 K, I k ⊆ Set.Ioc 0 D := fun k hk ε hε ↦ by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp hk).1
    exact ⟨lt_trans (by positivity) hε.1,
      hε.2.trans ((div_le_div_of_nonneg_left hD.le zero_lt_two hpow).trans (by linarith))⟩
  have hterm : ∀ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k) ≤ 2 * ∫ ε in I k, g ε := by
    intro k hk
    have hle_end : D / 2 ^ (k + 1) ≤ D / 2 ^ k := div_le_div_of_nonneg_left hD.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))
    have hconst_le := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hg_int.mono_set (hsub k hk)) measurableSet_Ioc fun ε hε ↦
        hg_anti (lt_trans (by positivity) hε.1) (show 0 < D / 2 ^ k by positivity) hε.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_end, smul_eq_mul] at hconst_le
    rw [show D / 2 ^ k * g (D / 2 ^ k) =
      2 * ((D / 2 ^ k - D / 2 ^ (k + 1)) * g (D / 2 ^ k)) by rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left hconst_le zero_le_two
  have hdisj : ((Finset.Icc 1 K : Set ℕ)).Pairwise (Function.onFun Disjoint I) := by
    intro k₁ _ k₂ _ hne
    have haux : ∀ m n : ℕ, m < n → Disjoint (I m) (I n) := fun m n hmn ↦
      Set.disjoint_left.mpr fun x hxm hxn ↦ by
        have hbd : D / 2 ^ n ≤ D / 2 ^ (m + 1) := div_le_div_of_nonneg_left hD.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hmn))
        linarith [hxm.1, hxn.2]
    exact (lt_or_gt_of_ne hne).elim (haux k₁ k₂) fun hgt ↦ (haux k₂ k₁ hgt).symm
  calc (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k))
      ≤ 2 * ∑ k ∈ Finset.Icc 1 K, ∫ ε in I k, g ε :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ = 2 * ∫ ε in ⋃ k ∈ Finset.Icc 1 K, I k, g ε := by
        rw [integral_biUnion_finset (Finset.Icc 1 K) (fun _ _ ↦ measurableSet_Ioc) hdisj
          (fun k hk ↦ hg_int.mono_set (hsub k hk))]
    _ ≤ 2 * ∫ ε in Set.Ioc 0 D, g ε := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hg_int (.of_forall hg_nonneg)
          (Set.iUnion₂_subset hsub).eventuallySubset) zero_le_two

/-- **Continuous Euclidean Gaussian Dudley entropy integral bound**. -/
theorem integral_sSup_inner_sub_le_dudleyEntropyIntegral {F : Set (EuclideanSpace ℝ ι)}
    (hF : Bornology.IsBounded F) {θstar : EuclideanSpace ℝ ι} (hθ : θstar ∈ F)
    {z : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω ↦ (z ω).ofLp i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' F) ∂P ≤
      12 * σ * dudleyEntropyIntegral (Metric.diam F) F := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set D : ℝ := Metric.diam F; simp_rw [sSup_inner_sub_eq_localizedInnerSup hF hθ]
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := F)) with hD0 | hD_pos
  · have hD_eq : D = 0 := hD0.symm
    have hzero_fn : ∀ w : EuclideanSpace ℝ ι, Optimization.localizedInnerSup F θstar D w = 0 :=
      fun w ↦ le_antisymm ((Optimization.localizedInnerSup_le_mul_norm F θstar (by linarith)
        w).trans_eq (by rw [hD_eq, zero_mul]))
        (Optimization.localizedInnerSup_nonneg hθ (by linarith) w)
    rw [integral_congr_ae (.of_forall fun ω ↦ hzero_fn (z ω)), integral_zero, hD_eq,
      dudleyEntropyIntegral_of_nonpos le_rfl, mul_zero]
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [integral_congr_ae ((ae_eq_zero_of_gaussianCoord_zero hlaw).mono fun ω hω ↦
      show Optimization.localizedInnerSup F θstar D (z ω) = 0 by simp [hω])]; simp
  · obtain ⟨Pnet, π, hπ0, hπ_dist, hπ_mem, hlink, hP_ne, hP_card⟩ :=
      exists_bounded_dyadic_nets hF hθ hD_pos fun θ hθF ↦ Metric.dist_le_diam_of_mem hF hθF hθ
    have hz_subg := isSubgaussianVec_of_gaussianCoord hindep hlaw
    have hz_norm_int := integrable_of_lipschitzWith_gaussianCoord hσ_pos.le hindep hlaw
      lipschitzWith_one_norm_euclidean
    have hsup_int := integrable_of_lipschitzWith_gaussianCoord hσ_pos.le hindep hlaw
      (Optimization.lipschitzWith_localizedInnerSup F θstar hD_pos.le)
    let g : ℝ → ℝ := fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ))
    have hg_anti : AntitoneOn g (Ioi 0) := fun x hx y hy hxy ↦
      monotone_sqrt_log_nat_local (antitoneOn_coveringNumber_toNat_of_isBounded hF hx hy hxy)
    have hg_int := integrableOn_dudleyEntropyIntegrand_of_isBounded hF D
    let supStep : ℕ → Ω → ℝ := fun k ω ↦
      if hk : 1 ≤ k then (Pnet k).sup' (hP_ne k hk) (fun p ↦ ⟪z ω, p.1 - p.2⟫_ℝ) else 0
    have hbound_K : ∀ K : ℕ, 1 ≤ K →
        ∫ ω, Optimization.localizedInnerSup F θstar D (z ω) ∂P ≤
          12 * σ * dudleyEntropyIntegral D F + (D * ∫ ω, ‖z ω‖ ∂P) * (1 / 2 : ℝ) ^ K := by
      intro K _
      have hP_subg : ∀ k ∈ Finset.Icc 1 K, ∀ p ∈ Pnet k,
          HasSubgaussianMGF (fun ω ↦ ⟪z ω, p.1 - p.2⟫_ℝ)
            ((Real.toNNReal σ * Real.toNNReal (3 * (D / 2 ^ k))) ^ 2) P := by
        intro k hk p hp
        have hproj := (hz_subg.hasSubgaussianMGF_inner (p.1 - p.2)).congr
          (.of_forall fun ω ↦ real_inner_comm (z ω) (p.1 - p.2))
        have hdist_le : ‖p.1 - p.2‖ ≤ 3 * (D / 2 ^ k) :=
          dist_eq_norm p.1 p.2 ▸ hlink k (Finset.mem_Icc.mp hk).1 p hp
        refine hproj.mono (NNReal.coe_le_coe.mp ?_)
        change ‖p.1 - p.2‖ ^ 2 * σ ^ 2 ≤
          ((Real.toNNReal σ : ℝ) * (Real.toNNReal (3 * (D / 2 ^ k)) : ℝ)) ^ 2
        rw [Real.coe_toNNReal σ hσ_pos.le, Real.coe_toNNReal _ (by positivity), mul_pow]
        exact mul_comm _ (σ ^ 2) ▸ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hdist_le 2) (sq_nonneg σ)
      have hstep_eq : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 K) (ω : Ω), supStep k ω =
          (Pnet k).sup' (hP_ne k (Finset.mem_Icc.mp hk).1) (fun p ↦ ⟪z ω, p.1 - p.2⟫_ℝ) :=
        fun k hk _ ↦ dite_eq_left (Finset.mem_Icc.mp hk).1
      have hstep_int : ∀ k ∈ Finset.Icc 1 K, Integrable (supStep k) P := fun k hk ↦
        (integrable_sup'_of_hasSubgaussianMGF (hP_ne k (Finset.mem_Icc.mp hk).1)
          (hP_subg k hk)).congr (.of_forall fun ω ↦ (hstep_eq k hk ω).symm)
      have hpt : ∀ ω, Optimization.localizedInnerSup F θstar D (z ω) ≤
          (∑ k ∈ Finset.Icc 1 K, supStep k ω) + (D / 2 ^ K) * ‖z ω‖ := by
        intro ω; rw [← sSup_inner_sub_eq_localizedInnerSup hF hθ]
        refine csSup_le (Set.Nonempty.image _ ⟨θstar, hθ⟩) ?_
        rintro _ ⟨θ, hθF, rfl⟩
        have hsum_eq : (∑ k ∈ Finset.Icc 1 K, ⟪z ω, π k θ - π (k - 1) θ⟫_ℝ) =
            ∑ j ∈ Finset.range K, (⟪z ω, π (j + 1) θ⟫_ℝ - ⟪z ω, π j θ⟫_ℝ) :=
          Finset.sum_bij (fun k _ ↦ k - 1)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
            (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
            (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
              by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
            (fun k hk ↦ by
              rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega, inner_sub_right])
        dsimp only; rw [show ⟪z ω, θ - θstar⟫_ℝ =
          (∑ k ∈ Finset.Icc 1 K, ⟪z ω, π k θ - π (k - 1) θ⟫_ℝ) + ⟪z ω, θ - π K θ⟫_ℝ by
            rw [hsum_eq, Finset.sum_range_sub (fun j ↦ ⟪z ω, π j θ⟫_ℝ) K, hπ0 θ,
              inner_sub_right, inner_sub_right]; ring]
        exact add_le_add (Finset.sum_le_sum fun k hk ↦ by
          rw [hstep_eq k hk ω]
          exact Finset.le_sup' (s := Pnet k) (f := fun p ↦ ⟪z ω, p.1 - p.2⟫_ℝ)
            (hπ_mem k (Finset.mem_Icc.mp hk).1 θ hθF))
          ((real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
            (dist_eq_norm θ (π K θ) ▸ hπ_dist K θ hθF) (norm_nonneg _)).trans_eq (mul_comm _ _)))
      have hstep_le : ∀ k ∈ Finset.Icc 1 K,
          ∫ ω, supStep k ω ∂P ≤ 6 * σ * ((D / 2 ^ k) * g (D / 2 ^ k)) := by
        intro k hk; have hk1 := (Finset.mem_Icc.mp hk).1
        rw [integral_congr_ae (.of_forall (hstep_eq k hk))]
        have hcard_le : ((Pnet k).card : ℝ) ≤
            (((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) F).toNat : ℝ)) ^ 2 := by
          exact_mod_cast hP_card k hk1
        have hlog := (Real.log_le_log (by exact_mod_cast (hP_ne k hk1).card_pos) hcard_le).trans_eq
          (by rw [Real.log_pow, Nat.cast_ofNat])
        refine ((integral_sup'_le_sqrt_of_hasSubgaussianMGF (hP_ne k hk1) (hP_subg k hk)).trans
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog (by positivity)))).trans_eq ?_
        have hrad : 2 * (((Real.toNNReal σ * Real.toNNReal (3 * (D / 2 ^ k))) ^ 2 : ℝ≥0) : ℝ) *
            (2 * Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) F).toNat : ℝ)) =
            (6 * σ * (D / 2 ^ k)) ^ 2 *
              Real.log ((Metric.coveringNumber (Real.toNNReal (D / 2 ^ k)) F).toNat : ℝ) := by
          rw [NNReal.coe_pow, NNReal.coe_mul, Real.coe_toNNReal σ hσ_pos.le,
            Real.coe_toNNReal (3 * (D / 2 ^ k)) (by positivity)]; ring
        rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_assoc]
      have hint_sum := integrable_finsetSum (Finset.Icc 1 K) hstep_int
      have hdy := dyadic_sum_le_two_mul_Ioc hD_pos hg_anti (fun _ ↦ Real.sqrt_nonneg _) hg_int
        (K := K)
      rw [← dudleyEntropyIntegral_def] at hdy
      have hint_rhs : Integrable (fun ω ↦
          (∑ k ∈ Finset.Icc 1 K, supStep k ω) + (D / 2 ^ K) * ‖z ω‖) P :=
        hint_sum.add (hz_norm_int.const_mul _)
      calc ∫ ω, Optimization.localizedInnerSup F θstar D (z ω) ∂P
          ≤ (∑ k ∈ Finset.Icc 1 K, ∫ ω, supStep k ω ∂P) + (D / 2 ^ K) * ∫ ω, ‖z ω‖ ∂P := by
            refine (integral_mono hsup_int hint_rhs hpt).trans_eq ?_
            rw [integral_add hint_sum (hz_norm_int.const_mul _), integral_finsetSum _ hstep_int,
              integral_const_mul]
        _ ≤ 6 * σ * (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k)) +
              (D / 2 ^ K) * ∫ ω, ‖z ω‖ ∂P :=
            add_le_add ((Finset.sum_le_sum hstep_le).trans_eq (Finset.mul_sum _ _ _).symm) le_rfl
        _ ≤ 12 * σ * dudleyEntropyIntegral D F + (D * ∫ ω, ‖z ω‖ ∂P) * (1 / 2 : ℝ) ^ K := by
            have hmul := mul_le_mul_of_nonneg_left hdy (by positivity : 0 ≤ 6 * σ)
            have hrem : (D / 2 ^ K) * ∫ ω, ‖z ω‖ ∂P =
                (D * ∫ ω, ‖z ω‖ ∂P) * (1 / 2 : ℝ) ^ K := by
              rw [one_div, inv_pow, div_eq_mul_inv]; ring
            linarith
    have hp : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact ge_of_tendsto
      (by simpa using tendsto_const_nhds.add (hp.const_mul (D * ∫ ω, ‖z ω‖ ∂P)))
      (.of_forall fun m ↦ hbound_K (m + 1) (Nat.succ_pos m))
end ContinuousDudley

section TailMaxExpectation

private lemma integrable_sup'_of_integrable_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) P := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i ω)) =
      fun ω ↦ max (f a ω) (t.sup' hne (fun i ↦ f i ω)) from funext fun _ ↦ Finset.sup'_cons hne _]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Sharp expectation bound for finite maxima under sub-Gaussian upper tails**. -/
theorem integral_sup'_le_sup'_integral_add_of_tail {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} (hInt : ∀ i ∈ s, Integrable (X i) P) {a : ℝ} (ha : 0 < a)
    (htail : ∀ i ∈ s, ∀ x : ℝ, 0 ≤ x →
      P.real {ω | ∫ ω', X i ω' ∂P + a * x ≤ X i ω} ≤ Real.exp (-x ^ 2 / 2)) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P ≤
      s.sup' hs (fun i ↦ ∫ ω, X i ω ∂P) + a * (√(2 * Real.log s.card) + √(Real.pi / 2)) := by
  set m₀ : ℝ := s.sup' hs (fun i ↦ ∫ ω, X i ω ∂P)
  let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun i ↦ X i ω)
  have hM_int : Integrable M P := integrable_sup'_of_integrable_finset hs hInt
  let W : Ω → ℝ := fun ω ↦ max (M ω - m₀) 0
  have hW_int : Integrable W P := (hM_int.sub (integrable_const m₀)).sup (integrable_const 0)
  have hcard_pos : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  set u₀ : ℝ := a * √(2 * Real.log s.card); have hu₀_nn : 0 ≤ u₀ := mul_nonneg ha.le (by positivity)
  have hW_one : ∀ t : ℝ, P.real {ω | t ≤ W ω} ≤ 1 := fun _ ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hW_exp : ∀ t : ℝ, 0 < t →
      P.real {ω | t ≤ W ω} ≤ (s.card : ℝ) * Real.exp (-t ^ 2 / (2 * a ^ 2)) := by
    intro t ht; let E : ι → Set Ω := fun i ↦ {ω | ∫ ω', X i ω' ∂P + a * (t / a) ≤ X i ω}
    have hset : {ω | t ≤ W ω} ⊆ ⋃ i ∈ s, E i := fun ω hω ↦ by
      have htM : t ≤ M ω - m₀ :=
        (le_max_iff.mp (show t ≤ max (M ω - m₀) 0 from hω)).resolve_right (not_le.mpr ht)
      obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ X i ω)
      refine Set.mem_iUnion₂.mpr ⟨i₀, hi₀, ?_⟩
      have hm_le := Finset.le_sup' (f := fun i ↦ ∫ ω', X i ω' ∂P) hi₀
      have hat : a * (t / a) = t := mul_div_cancel₀ t ha.ne'
      change ∫ ω', X i₀ ω' ∂P + a * (t / a) ≤ X i₀ ω; linarith
    have hunion : P.real {ω | t ≤ W ω} ≤ ∑ i ∈ s, P.real (E i) := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P (E i))
        ((measure_mono hset).trans (measure_biUnion_finset_le s E))).trans_eq
          (ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (E i))
    refine (hunion.trans (Finset.sum_le_sum fun i hi ↦
      htail i hi (t / a) (div_nonneg ht.le ha.le))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; congr 2; field_simp [ha.ne']
  have hb_pos : 0 < 1 / (2 * a ^ 2) := by positivity
  have hg_int_u0 : IntegrableOn
      (fun t : ℝ ↦ (s.card : ℝ) * Real.exp (-t ^ 2 / (2 * a ^ 2))) (Ioi u₀) :=
    (((integrable_exp_neg_mul_sq hb_pos).const_mul (s.card : ℝ)).integrableOn (s := Ioi u₀))
      |>.congr_fun (fun _ _ ↦ by dsimp only; congr 2; ring) measurableSet_Ioi
  have htail_meas : Measurable (fun t : ℝ ↦ P.real {ω | t ≤ W ω}) := Antitone.measurable fun _ _ h ↦
    measureReal_mono (show {ω | _ ≤ W ω} ⊆ {ω | _ ≤ W ω} from fun _ hw ↦ h.trans hw)
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ P.real {ω | t ≤ W ω}) (Ioc 0 u₀) :=
    Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
      htail_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact hW_one t)
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ P.real {ω | t ≤ W ω}) (Ioi u₀) :=
    Integrable.mono' hg_int_u0 htail_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact hW_exp t (hu₀_nn.trans_lt ht))
  have hI1 : ∫ t in Ioc 0 u₀, P.real {ω | t ≤ W ω} ≤ u₀ := by
    refine (setIntegral_mono_on hint_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun t _ ↦ hW_one t).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hu₀_nn, sub_zero, smul_eq_mul, mul_one]
  have hI2 : ∫ t in Ioi u₀, P.real {ω | t ≤ W ω} ≤ a * √(Real.pi / 2) := by
    have h1 := setIntegral_mono_on hint_Ioi hg_int_u0 measurableSet_Ioi fun t ht ↦
      hW_exp t (hu₀_nn.trans_lt ht)
    have hshift : ∫ t in Ioi u₀, (s.card : ℝ) * Real.exp (-t ^ 2 / (2 * a ^ 2)) =
        ∫ y in Ioi (0 : ℝ), (s.card : ℝ) * Real.exp (-(y + u₀) ^ 2 / (2 * a ^ 2)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (μ := volume) (fun t ↦ (Ioi u₀).indicator
          (fun z ↦ (s.card : ℝ) * Real.exp (-z ^ 2 / (2 * a ^ 2))) t) u₀]
      congr 1; ext y; by_cases hy : 0 < y
      · rw [Set.indicator_of_mem (show u₀ < y + u₀ by linarith), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show ¬ u₀ < y + u₀ by linarith), Set.indicator_of_notMem hy]
    have hpt_exp : ∀ y ∈ Ioi (0 : ℝ),
        (s.card : ℝ) * Real.exp (-(y + u₀) ^ 2 / (2 * a ^ 2)) ≤
          Real.exp (-(1 / (2 * a ^ 2)) * y ^ 2) := by
      intro y hy; have hy_pos : 0 < y := hy
      have hu0_sq : u₀ ^ 2 / (2 * a ^ 2) = Real.log s.card := by
        dsimp only [u₀]; rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two
          (Real.log_nonneg hcard_pos))]; field_simp [ha.ne']
      have hexp_le : -(y + u₀) ^ 2 / (2 * a ^ 2) ≤
          -Real.log s.card + -(1 / (2 * a ^ 2)) * y ^ 2 := by
        rw [← hu0_sq]
        have hdiv := div_le_div_of_nonneg_right (show u₀ ^ 2 + y ^ 2 ≤ (y + u₀) ^ 2 by nlinarith)
          (by positivity : (0 : ℝ) ≤ 2 * a ^ 2)
        have hring : u₀ ^ 2 / (2 * a ^ 2) + (1 / (2 * a ^ 2)) * y ^ 2 =
            (u₀ ^ 2 + y ^ 2) / (2 * a ^ 2) := by ring
        linarith [neg_div (2 * a ^ 2) ((y + u₀) ^ 2)]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)).trans_eq ?_
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), ← mul_assoc,
        mul_inv_cancel₀ (by linarith), one_mul]
    have hlhs_int : IntegrableOn
        (fun y : ℝ ↦ (s.card : ℝ) * Real.exp (-(y + u₀) ^ 2 / (2 * a ^ 2))) (Ioi 0) :=
      Integrable.mono' (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hb_pos) (by fun_prop)
        ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hpt_exp y hy)
    refine (h1.trans_eq hshift).trans ((setIntegral_mono_on hlhs_int
      (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hb_pos) measurableSet_Ioi hpt_exp).trans_eq ?_)
    rw [integral_gaussian_Ioi (1 / (2 * a ^ 2)),
      show Real.pi / (1 / (2 * a ^ 2)) = (2 * a) ^ 2 * (Real.pi / 2) by field_simp [ha.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hW_le : ∫ ω, W ω ∂P ≤ u₀ + a * √(Real.pi / 2) := by
    rw [hW_int.integral_eq_integral_meas_le (.of_forall fun _ ↦ le_max_right _ _),
      ← Ioc_union_Ioi_eq_Ioi hu₀_nn,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi]
    exact add_le_add hI1 hI2
  calc ∫ ω, M ω ∂P
      ≤ ∫ ω, (m₀ + W ω) ∂P := integral_mono hM_int ((integrable_const m₀).add hW_int)
          fun ω ↦ by linarith [le_max_left (M ω - m₀) 0]
    _ = m₀ + ∫ ω, W ω ∂P := by rw [integral_add (integrable_const m₀) hW_int, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    _ ≤ m₀ + a * (√(2 * Real.log s.card) + √(Real.pi / 2)) := by dsimp only [u₀] at hW_le; linarith

/-- **`Fin n` specialization of `integral_sup'_le_sup'_integral_add_of_tail`**. -/
theorem integral_sup'_univ_fin_le_add_of_tail {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hInt : ∀ i : Fin n, Integrable (X i) P) {a : ℝ} (ha : 0 < a)
    (htail : ∀ i : Fin n, ∀ x : ℝ, 0 ≤ x →
      P.real {ω | ∫ ω', X i ω' ∂P + a * x ≤ X i ω} ≤ Real.exp (-x ^ 2 / 2)) :
    ∫ ω, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ X i ω) ∂P ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ ∫ ω, X i ω ∂P) +
        2 * a * (√(2 * Real.log n) + √(2 * Real.pi)) := by
  have hsharp := integral_sup'_le_sup'_integral_add_of_tail
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i _ ↦ hInt i) ha (fun i _ ↦ htail i)
  rw [Finset.card_univ, Fintype.card_fin] at hsharp
  have hpi_le : √(Real.pi / 2) ≤ √(2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
  nlinarith [Real.sqrt_nonneg (2 * Real.log n), Real.sqrt_nonneg (Real.pi / 2)]
end TailMaxExpectation
end ContinuousDudleyAndTailMax

/-! ### 5. Non-vacuity witness: isotonic convex cone in `ℝ³` with misspecified signal -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `ℝ³` under product standard Gaussian noise for the isotonic
cone `K = {θ | θ 0 ≤ θ 1 ∧ θ 1 ≤ θ 2}`, its 1D constant-shift subspace `L`, and `θstar ∉ K`. -/
theorem exists_isotonic_projection_oracle_witness :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 3))) (L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (θstar : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ θstar ∉ K ∧
      (∀ x ∈ K, ∀ v ∈ L, x + v ∈ K) ∧ 0 < s ∧
      (∀ z : EuclideanSpace ℝ (Fin 3),
        ‖Optimization.metricProj K (θstar + z) - θstar‖ ^ 2 =
          ‖Optimization.metricProj (K ∩ (Lᗮ : Set (EuclideanSpace ℝ (Fin 3))))
              (Lᗮ.starProjection θstar + z) - Lᗮ.starProjection θstar‖ ^ 2 +
            ‖(L.starProjection z : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ∧
      1 - Real.exp (-1) < (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).real
        {ω : Fin 3 → ℝ | ‖Optimization.metricProj (K ∩ (Lᗮ : Set (EuclideanSpace ℝ (Fin 3))))
              (Lᗮ.starProjection θstar + WithLp.toLp 2 ω) - Lᗮ.starProjection θstar‖ ^ 2 ≤
          ‖Lᗮ.starProjection θstar -
              Optimization.metricProj (K ∩ (Lᗮ : Set (EuclideanSpace ℝ (Fin 3))))
                (Lᗮ.starProjection θstar)‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 4} ∧
      ∫ ω : Fin 3 → ℝ, ‖(L.starProjection (WithLp.toLp 2 ω) : EuclideanSpace ℝ (Fin 3))‖ ^ 2
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 1 := by
  let coord : Fin 3 → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun θ ↦ θ.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {θ | coord 0 θ ≤ coord 1 θ ∧ coord 1 θ ≤ coord 2 θ}
  let ones : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ ones
  let θstar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hK_cl : IsClosed K :=
    (isClosed_le (coord 0).continuous_of_finiteDimensional
      (coord 1).continuous_of_finiteDimensional).inter
      (isClosed_le (coord 1).continuous_of_finiteDimensional
        (coord 2).continuous_of_finiteDimensional)
  have hK_cv : Convex ℝ K := fun _ hx _ hy _ _ ha hb _ ↦ by
    simp only [K, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hθ_notMem : θstar ∉ K := fun h ↦ by
    have h0 : coord 0 θstar = 2 := rfl; have h1 : coord 1 θstar = 0 := rfl; linarith [h.1]
  have hKL : ∀ x ∈ K, ∀ v ∈ L, x + v ∈ K := fun x hx v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hones : ∀ i : Fin 3, coord i ones = 1 := fun _ ↦ rfl
    simp only [K, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul, hones, mul_one] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have h1 : coord 0 ones = 0 := by rw [h0, map_zero]
    have h2 : coord 0 ones = 1 := rfl; linarith
  let P0 := Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1
  let z : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
  have hindep : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ (z ω).ofLp i) P0 :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 3, HasLaw (fun ω : Fin 3 → ℝ ↦ (z ω).ofLp i)
      (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) P0 := fun i ↦ by
    have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    exact hv1 ▸ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  set K' := K ∩ (Lᗮ : Set (EuclideanSpace ℝ (Fin 3)))
  have hK'_ne := Optimization.nonempty_inter_orthogonal_of_add_mem hK_ne L hKL
  have hK'_cl := Optimization.isClosed_inter_orthogonal hK_cl L
  have hK'_cv := Optimization.convex_inter_orthogonal hK_cv L
  set μstar := (Lᗮ.starProjection θstar : EuclideanSpace ℝ (Fin 3))
  set θ₀ := Optimization.metricProj K' μstar; set s : ℝ := 2 * ∫ ω, ‖z ω‖ ∂P0 + 1
  have hz_int := integrable_of_lipschitzWith_gaussianCoord zero_le_one hindep hlaw
    lipschitzWith_one_norm_euclidean
  have hs_pos : 0 < s := by
    have hnn : 0 ≤ ∫ ω, ‖z ω‖ ∂P0 := integral_nonneg fun _ ↦ norm_nonneg _; dsimp only [s]; linarith
  have hloc : ∫ ω, Optimization.localizedInnerSup K' θ₀ s (z ω) ∂P0 ≤ s ^ 2 / 2 := by
    have h1 : ∫ ω, Optimization.localizedInnerSup K' θ₀ s (z ω) ∂P0 ≤ s * ∫ ω, ‖z ω‖ ∂P0 := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_of_lipschitzWith_gaussianCoord zero_le_one hindep hlaw
        (Optimization.lipschitzWith_localizedInnerSup K' θ₀ hs_pos.le))
        (hz_int.const_mul s) fun _ ↦ Optimization.localizedInnerSup_le_mul_norm K' θ₀ hs_pos.le _
    nlinarith [show 2 * ∫ ω, ‖z ω‖ ∂P0 ≤ s from by dsimp only [s]; linarith, hs_pos]
  have hprob := bellec_localized_metricProj_prob_gt hK'_ne hK'_cl hK'_cv μstar zero_le_one
    hindep hlaw hs_pos hloc zero_lt_one
  have hexp_L := integral_norm_starProjection_sq_gaussianCoord L zero_le_one hindep hlaw
  rw [finrank_span_singleton hones_ne, Nat.cast_one, one_pow, one_mul] at hexp_L
  rw [one_pow, mul_one, mul_one] at hprob
  exact ⟨K, L, θstar, s, hK_ne, hK_cl, hK_cv, hθ_notMem, hKL, hs_pos,
    fun w ↦ Optimization.norm_metricProj_add_sub_sq_eq hK_ne hK_cl hK_cv L hKL θstar w,
    hprob, hexp_L⟩
end NonVacuityWitness
end ProbabilityTheory
