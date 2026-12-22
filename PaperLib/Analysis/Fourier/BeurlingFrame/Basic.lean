module

public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Covering Radius, Uniform Discreteness Countability, and $L^2$ Domain Restriction Monotonicity

Reusable metric-measure and harmonic-analysis infrastructure supporting Beurling's
exponential frame theorem on bounded domains in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

1. **Covering radius (`Metric`)**: `Metric.HasCoveringRadiusLe` and `Metric.HasCoveringRadius`,
   avoiding totalized infimum/supremum edge-case degeneracies via explicit existential bounds,
   with nonnegativity, nonemptiness, radius and set monotonicity, translation invariance
   (`hasCoveringRadiusLe_vadd_iff`), and scalar dilation equivariance
   (`hasCoveringRadiusLe_smul_iff`), together with translation and dilation invariance for
   `Metric.IsUniformlyDiscreteWith` and `Metric.IsUniformlyDiscrete`.
2. **Countability of uniformly discrete sets (`Metric`)**: `Metric.IsUniformlyDiscrete.countable` in
   separable (in particular, second-countable) pseudo-metric spaces via disjoint open half-balls.
3. **Closed-ball finiteness and $L^2$ extension-by-zero (`MeasureTheory`)**:
   `MeasureTheory.volume_closedBall_ne_top`, the isometric $L^2$ extension-by-zero operator
   `MeasureTheory.extendByZeroLpLI` preserving exponential inner products, and integer-lattice
   covering-radius / uniform-discreteness witnesses on `EuclideanSpace ℝ (Fin d)`.
4. **Domain-restriction monotonicity (`InnerProductSpace`)**:
   `InnerProductSpace.IsBesselFamily.expBasisLp_mono` and
   `InnerProductSpace.IsHilbertFrame.expBasisLp_mono` transferring Bessel and Hilbert-frame bounds
   downward from $E_2$ to any measurable subset $E_1 \subseteq E_2$ with identical frame constants.

## Main declarations

* `Metric.HasCoveringRadiusLe`, `Metric.hasCoveringRadiusLe_def`, `Metric.hasCoveringRadiusLe_iff`,
  `Metric.HasCoveringRadius`, `Metric.hasCoveringRadius_def`, `Metric.hasCoveringRadius_iff`,
  `Metric.HasCoveringRadiusLe.nonneg`, `Metric.HasCoveringRadiusLe.nonempty`,
  `Metric.HasCoveringRadiusLe.mono`, `Metric.HasCoveringRadiusLe.subset`,
  `Metric.hasCoveringRadiusLe_vadd_iff`, `Metric.hasCoveringRadiusLe_smul_iff`,
  `Metric.hasCoveringRadiusLe_smul_real_iff`, `Metric.isUniformlyDiscreteWith_vadd_iff`,
  `Metric.isUniformlyDiscrete_vadd_iff`, `Metric.isUniformlyDiscreteWith_smul_iff`,
  `Metric.isUniformlyDiscrete_smul_iff`, `Metric.IsUniformlyDiscrete.countable`.
* `MeasureTheory.volume_closedBall_ne_top`, `MeasureTheory.volume_ball_ne_top`,
  `MeasureTheory.extendByZeroLpLI`, `MeasureTheory.coeFn_extendByZeroLpLI`,
  `MeasureTheory.inner_extendByZeroLpLI_right`,
  `MeasureTheory.inner_expBasisLp_extendByZeroLpLI`,
  `MeasureTheory.isUniformlyDiscreteWith_zLattice_range`,
  `MeasureTheory.hasCoveringRadiusLe_zLattice_range`.
* `InnerProductSpace.IsBesselFamily.expBasisLp_mono`,
  `InnerProductSpace.IsHilbertFrame.expBasisLp_mono`.

## References

* Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions via
  Frames*, arXiv:1009.2043 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Metric

/-! ### 1. Covering radius and geometric invariances -/

section CoveringRadius

variable {X : Type*} [PseudoMetricSpace X]

/-- `s` has covering radius at most `ρ` if `0 ≤ ρ` and every point of `X` lies within distance
`ρ` of some point of `s`. -/
@[expose] def HasCoveringRadiusLe (ρ : ℝ) (s : Set X) : Prop :=
  0 ≤ ρ ∧ ∀ ξ : X, ∃ x ∈ s, dist ξ x ≤ ρ

/-- Definitional equation for `Metric.HasCoveringRadiusLe`. -/
lemma hasCoveringRadiusLe_def (ρ : ℝ) (s : Set X) :
    HasCoveringRadiusLe ρ s = (0 ≤ ρ ∧ ∀ ξ : X, ∃ x ∈ s, dist ξ x ≤ ρ) := rfl

/-- Characterization of `Metric.HasCoveringRadiusLe`. -/
@[simp, grind =] lemma hasCoveringRadiusLe_iff {ρ : ℝ} {s : Set X} :
    HasCoveringRadiusLe ρ s ↔ 0 ≤ ρ ∧ ∀ ξ : X, ∃ x ∈ s, dist ξ x ≤ ρ := Iff.rfl

/-- `s` has finite covering radius if `HasCoveringRadiusLe ρ s` holds for some `ρ : ℝ`. -/
@[expose] def HasCoveringRadius (s : Set X) : Prop :=
  ∃ ρ : ℝ, HasCoveringRadiusLe ρ s

/-- Definitional equation for `Metric.HasCoveringRadius`. -/
lemma hasCoveringRadius_def (s : Set X) :
    HasCoveringRadius s = ∃ ρ : ℝ, HasCoveringRadiusLe ρ s := rfl

/-- Characterization of `Metric.HasCoveringRadius`. -/
@[simp, grind =] lemma hasCoveringRadius_iff {s : Set X} :
    HasCoveringRadius s ↔ ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ ξ : X, ∃ x ∈ s, dist ξ x ≤ ρ := by
  simp only [HasCoveringRadius, hasCoveringRadiusLe_iff]

/-- Nonnegativity of any valid covering-radius bound `ρ`. -/
lemma HasCoveringRadiusLe.nonneg {ρ : ℝ} {s : Set X} (hs : HasCoveringRadiusLe ρ s) : 0 ≤ ρ :=
  hs.1

/-- Any set with a finite covering radius bound in a nonempty space is nonempty. -/
lemma HasCoveringRadiusLe.nonempty [Nonempty X] {ρ : ℝ} {s : Set X}
    (hs : HasCoveringRadiusLe ρ s) : s.Nonempty :=
  let ⟨x, hx, _⟩ := hs.2 (Classical.arbitrary X)
  ⟨x, hx⟩

/-- Any set with a finite covering radius in a nonempty space is nonempty. -/
lemma HasCoveringRadius.nonempty [Nonempty X] {s : Set X} (hs : HasCoveringRadius s) :
    s.Nonempty :=
  let ⟨_, hρ⟩ := hs
  hρ.nonempty

/-- `HasCoveringRadiusLe ρ s` implies `HasCoveringRadius s`. -/
lemma HasCoveringRadiusLe.hasCoveringRadius {ρ : ℝ} {s : Set X} (hs : HasCoveringRadiusLe ρ s) :
    HasCoveringRadius s := ⟨ρ, hs⟩

/-- Monotonicity of `HasCoveringRadiusLe` in the covering radius `ρ`. -/
lemma HasCoveringRadiusLe.mono {ρ₁ ρ₂ : ℝ} {s : Set X} (hs : HasCoveringRadiusLe ρ₁ s)
    (hρ : ρ₁ ≤ ρ₂) : HasCoveringRadiusLe ρ₂ s :=
  ⟨hs.1.trans hρ, fun ξ ↦ let ⟨x, hx, hdist⟩ := hs.2 ξ; ⟨x, hx, hdist.trans hρ⟩⟩

/-- Upward monotonicity of `HasCoveringRadiusLe` in the set `s`. -/
lemma HasCoveringRadiusLe.subset {ρ : ℝ} {s t : Set X} (hs : HasCoveringRadiusLe ρ s)
    (hst : s ⊆ t) : HasCoveringRadiusLe ρ t :=
  ⟨hs.1, fun ξ ↦ let ⟨x, hx, hdist⟩ := hs.2 ξ; ⟨x, hst hx, hdist⟩⟩

/-- Upward monotonicity of `HasCoveringRadius` in the set `s`. -/
lemma HasCoveringRadius.subset {s t : Set X} (hs : HasCoveringRadius s) (hst : s ⊆ t) :
    HasCoveringRadius t :=
  let ⟨ρ, hρ⟩ := hs
  ⟨ρ, hρ.subset hst⟩

/-- The empty set never satisfies `HasCoveringRadiusLe ρ ∅` in a nonempty space. -/
lemma not_hasCoveringRadiusLe_empty [Nonempty X] (ρ : ℝ) :
    ¬ HasCoveringRadiusLe ρ (∅ : Set X) :=
  fun h ↦ by simpa using h.nonempty

/-- The empty set never has finite covering radius in a nonempty space. -/
lemma not_hasCoveringRadius_empty [Nonempty X] :
    ¬ HasCoveringRadius (∅ : Set X) :=
  fun h ↦ by simpa using h.nonempty

/-- Every point lies at distance `0 ≤ ρ` from itself, so `Set.univ` has covering radius `≤ ρ`
for all `ρ ≥ 0`. -/
lemma hasCoveringRadiusLe_univ {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasCoveringRadiusLe ρ (Set.univ : Set X) :=
  ⟨hρ, fun ξ ↦ ⟨ξ, mem_univ ξ, by simpa using hρ⟩⟩

end CoveringRadius

section Invariance

/-- Isometric translation invariance of `HasCoveringRadiusLe`. -/
theorem hasCoveringRadiusLe_vadd_iff {G X : Type*} [AddGroup G] [PseudoMetricSpace X]
    [AddAction G X] [IsIsometricVAdd G X] (ρ : ℝ) (a : G) (s : Set X) :
    HasCoveringRadiusLe ρ (a +ᵥ s) ↔ HasCoveringRadiusLe ρ s := by
  simp only [hasCoveringRadiusLe_iff, and_congr_right_iff]
  intro _
  constructor
  · intro h ξ
    obtain ⟨y, hy, hy_dist⟩ := h (a +ᵥ ξ)
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.mp hy
    exact ⟨x, hx, by simpa [dist_vadd_left] using hy_dist⟩
  · intro h ξ
    obtain ⟨x, hx, hxdist⟩ := h ((-a) +ᵥ ξ)
    refine ⟨a +ᵥ x, Set.vadd_mem_vadd_set hx, ?_⟩
    calc
      dist ξ (a +ᵥ x) = dist (a +ᵥ ((-a) +ᵥ ξ)) (a +ᵥ x) := by rw [vadd_neg_vadd]
      _ = dist ((-a) +ᵥ ξ) x := (isometry_vadd X a).dist_eq ((-a) +ᵥ ξ) x
      _ ≤ ρ := hxdist

/-- Isometric translation invariance of `HasCoveringRadius`. -/
theorem hasCoveringRadius_vadd_iff {G X : Type*} [AddGroup G] [PseudoMetricSpace X]
    [AddAction G X] [IsIsometricVAdd G X] (a : G) (s : Set X) :
    HasCoveringRadius (a +ᵥ s) ↔ HasCoveringRadius s := by
  simp only [HasCoveringRadius, hasCoveringRadiusLe_vadd_iff]

/-- Nonzero scalar dilation equivariance of `HasCoveringRadiusLe`. -/
theorem hasCoveringRadiusLe_smul_iff {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {c : 𝕜} (hc : c ≠ 0) (ρ : ℝ) (s : Set E) :
    HasCoveringRadiusLe (‖c‖ * ρ) (c • s) ↔ HasCoveringRadiusLe ρ s := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  simp only [hasCoveringRadiusLe_iff, mul_nonneg_iff_of_pos_left hc_pos]
  refine and_congr_right fun _ ↦ ⟨fun h ξ ↦ ?_, fun h ξ ↦ ?_⟩
  · obtain ⟨y, hy, hy_dist⟩ := h (c • ξ)
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
    rw [dist_smul₀] at hy_dist
    exact ⟨x, hx, (mul_le_mul_iff_right₀ hc_pos).mp hy_dist⟩
  · obtain ⟨x, hx, hxdist⟩ := h (c⁻¹ • ξ)
    refine ⟨c • x, Set.smul_mem_smul_set hx, ?_⟩
    calc
      dist ξ (c • x) = dist (c • (c⁻¹ • ξ)) (c • x) := by rw [smul_inv_smul₀ hc]
      _ = ‖c‖ * dist (c⁻¹ • ξ) x := dist_smul₀ c (c⁻¹ • ξ) x
      _ ≤ ‖c‖ * ρ := mul_le_mul_of_nonneg_left hxdist hc_pos.le

/-- Real scalar dilation equivariance of `HasCoveringRadiusLe` using `|c| * ρ`. -/
theorem hasCoveringRadiusLe_smul_real_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (ρ : ℝ) (s : Set E) :
    HasCoveringRadiusLe (|c| * ρ) (c • s) ↔ HasCoveringRadiusLe ρ s := by
  simpa [Real.norm_eq_abs] using hasCoveringRadiusLe_smul_iff hc ρ s

/-- Nonzero scalar dilation invariance of `HasCoveringRadius`. -/
theorem hasCoveringRadius_smul_iff {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {c : 𝕜} (hc : c ≠ 0) (s : Set E) :
    HasCoveringRadius (c • s) ↔ HasCoveringRadius s := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨fun ⟨ρ, hρ⟩ ↦ ?_, fun ⟨ρ, hρ⟩ ↦ ⟨‖c‖ * ρ, (hasCoveringRadiusLe_smul_iff hc ρ s).mpr hρ⟩⟩
  refine ⟨‖c‖⁻¹ * ρ, (hasCoveringRadiusLe_smul_iff hc (‖c‖⁻¹ * ρ) s).mp ?_⟩
  simpa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne'] using hρ

/-- Isometric translation invariance of `Metric.IsUniformlyDiscreteWith`. -/
theorem isUniformlyDiscreteWith_vadd_iff {G X : Type*} [AddGroup G] [PseudoMetricSpace X]
    [AddAction G X] [IsIsometricVAdd G X] (δ : ℝ) (a : G) (s : Set X) :
    IsUniformlyDiscreteWith δ (a +ᵥ s) ↔ IsUniformlyDiscreteWith δ s := by
  simp only [isUniformlyDiscreteWith_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy hxy ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · have hne : a +ᵥ x ≠ a +ᵥ y := fun heq ↦ hxy (by simpa using congrArg ((-a) +ᵥ ·) heq)
    simpa [dist_vadd_left] using h (a +ᵥ x) (Set.vadd_mem_vadd_set hx)
      (a +ᵥ y) (Set.vadd_mem_vadd_set hy) hne
  · obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.mp hu
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hv
    have hne : x ≠ y := fun heq ↦ huv (congrArg (a +ᵥ ·) heq)
    simpa [dist_vadd_left] using h x hx y hy hne

/-- Isometric translation invariance of `Metric.IsUniformlyDiscrete`. -/
theorem isUniformlyDiscrete_vadd_iff {G X : Type*} [AddGroup G] [PseudoMetricSpace X]
    [AddAction G X] [IsIsometricVAdd G X] (a : G) (s : Set X) :
    IsUniformlyDiscrete (a +ᵥ s) ↔ IsUniformlyDiscrete s := by
  simp only [isUniformlyDiscrete_def, isUniformlyDiscreteWith_vadd_iff]

/-- Nonzero scalar dilation equivariance of `Metric.IsUniformlyDiscreteWith`. -/
theorem isUniformlyDiscreteWith_smul_iff {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {c : 𝕜} (hc : c ≠ 0) (δ : ℝ) (s : Set E) :
    IsUniformlyDiscreteWith (‖c‖ * δ) (c • s) ↔ IsUniformlyDiscreteWith δ s := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  simp only [isUniformlyDiscreteWith_iff, mul_pos_iff_of_pos_left hc_pos]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy hxy ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · have hne : c • x ≠ c • y := fun heq ↦ hxy (smul_right_injective E hc heq)
    have hd := h (c • x) (Set.smul_mem_smul_set hx) (c • y) (Set.smul_mem_smul_set hy) hne
    rw [dist_smul₀] at hd
    exact (mul_le_mul_iff_right₀ hc_pos).mp hd
  · obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hu
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hv
    have hne : x ≠ y := fun heq ↦ huv (congrArg (c • ·) heq)
    rw [dist_smul₀]
    exact mul_le_mul_of_nonneg_left (h x hx y hy hne) hc_pos.le

/-- Nonzero scalar dilation invariance of `Metric.IsUniformlyDiscrete`. -/
theorem isUniformlyDiscrete_smul_iff {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {c : 𝕜} (hc : c ≠ 0) (s : Set E) :
    IsUniformlyDiscrete (c • s) ↔ IsUniformlyDiscrete s := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨fun ⟨δ, hδ⟩ ↦ ?_,
    fun ⟨δ, hδ⟩ ↦ ⟨‖c‖ * δ, (isUniformlyDiscreteWith_smul_iff hc δ s).mpr hδ⟩⟩
  refine ⟨‖c‖⁻¹ * δ, (isUniformlyDiscreteWith_smul_iff hc (‖c‖⁻¹ * δ) s).mp ?_⟩
  simpa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne'] using hδ

end Invariance

/-! ### 2. Countability of uniformly discrete sets -/

section Countable

/-- Every uniformly discrete subset of a separable (in particular, second-countable)
pseudo-metric space is countable, because the open half-balls `Metric.ball x (δ / 2)` for `x ∈ s`
are pairwise disjoint and nonempty. -/
theorem IsUniformlyDiscrete.countable {X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] {s : Set X}
    (hs : IsUniformlyDiscrete s) : s.Countable := by
  obtain ⟨δ, hδ, hpair⟩ := hs
  have hdisj : s.PairwiseDisjoint fun x : X ↦ ball x (δ / 2) := fun x hx y hy hxy ↦
    ball_disjoint_ball (by linarith [hpair hx hy hxy])
  exact hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun _ _ ↦ nonempty_ball.mpr (half_pos hδ))

end Countable

end Metric

/-! ### 3. Closed-ball finiteness, $L^2$ extension-by-zero, and $\mathbb{Z}^d$ witnesses -/

namespace MeasureTheory

section VolumeAndExtension

/-- Every closed Euclidean ball in `EuclideanSpace ℝ (Fin d)` has finite Lebesgue measure. -/
theorem volume_closedBall_ne_top (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    volume (Metric.closedBall x r) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

/-- Every open Euclidean ball in `EuclideanSpace ℝ (Fin d)` has finite Lebesgue measure. -/
theorem volume_ball_ne_top (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    volume (Metric.ball x r) ≠ ⊤ :=
  measure_ball_lt_top.ne

private lemma memLp_indicator_restrict_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E₁ E₂ : Set α} (hsub : E₁ ⊆ E₂) (hE₁ : MeasurableSet E₁) (f : Lp ℂ 2 (μ.restrict E₁)) :
    MemLp (E₁.indicator (f : α → ℂ)) 2 (μ.restrict E₂) := by
  rw [memLp_indicator_iff_restrict hE₁.nullMeasurableSet, Measure.restrict_restrict hE₁,
    Set.inter_eq_left.mpr hsub]
  exact Lp.memLp f

/-- Isometric `ℂ`-linear extension-by-zero embedding `L²(E₁, μ) →ₗᵢ[ℂ] L²(E₂, μ)` for a
measurable subset `E₁ ⊆ E₂`. -/
noncomputable def extendByZeroLpLI {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E₁ E₂ : Set α} (hsub : E₁ ⊆ E₂) (hE₁ : MeasurableSet E₁) :
    Lp ℂ 2 (μ.restrict E₁) →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict E₂) where
  toFun f := (memLp_indicator_restrict_of_subset hsub hE₁ f).toLp (E₁.indicator (f : α → ℂ))
  map_add' f g := Lp.ext <| by
    have hf := memLp_indicator_restrict_of_subset hsub hE₁ f
    have hg := memLp_indicator_restrict_of_subset hsub hE₁ g
    have hfg := memLp_indicator_restrict_of_subset hsub hE₁ (f + g)
    have hsum_ae :
        E₁.indicator ((f + g : Lp ℂ 2 (μ.restrict E₁)) : α → ℂ) =ᵐ[μ.restrict E₂]
          E₁.indicator (f : α → ℂ) + E₁.indicator (g : α → ℂ) := by
      have hres : (f + g : Lp ℂ 2 (μ.restrict E₁)) =ᵐ[μ.restrict E₁] (f : α → ℂ) + g :=
        Lp.coeFn_add f g
      have hres' :
          (f + g : Lp ℂ 2 (μ.restrict E₁)) =ᵐ[(μ.restrict E₂).restrict E₁] (f : α → ℂ) + g := by
        rwa [Measure.restrict_restrict hE₁, Set.inter_eq_left.mpr hsub]
      filter_upwards [(ae_restrict_iff' hE₁).mp hres'] with x hx
      by_cases hx₁ : x ∈ E₁
      · rw [Pi.add_apply, Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₁,
          Set.indicator_of_mem hx₁, hx hx₁, Pi.add_apply]
      · simp [Set.indicator_of_notMem hx₁]
    filter_upwards [MemLp.coeFn_toLp hfg, Lp.coeFn_add (hf.toLp _) (hg.toLp _),
      MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg, hsum_ae] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5]
  map_smul' c f := Lp.ext <| by
    have hf := memLp_indicator_restrict_of_subset hsub hE₁ f
    have hcf := memLp_indicator_restrict_of_subset hsub hE₁ (c • f)
    have hsmul_ae :
        E₁.indicator ((c • f : Lp ℂ 2 (μ.restrict E₁)) : α → ℂ) =ᵐ[μ.restrict E₂]
          c • E₁.indicator (f : α → ℂ) := by
      have hres : (c • f : Lp ℂ 2 (μ.restrict E₁)) =ᵐ[μ.restrict E₁] c • (f : α → ℂ) :=
        Lp.coeFn_smul c f
      have hres' :
          (c • f : Lp ℂ 2 (μ.restrict E₁)) =ᵐ[(μ.restrict E₂).restrict E₁] c • (f : α → ℂ) := by
        rwa [Measure.restrict_restrict hE₁, Set.inter_eq_left.mpr hsub]
      filter_upwards [(ae_restrict_iff' hE₁).mp hres'] with x hx
      by_cases hx₁ : x ∈ E₁
      · rw [Pi.smul_apply, Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₁, hx hx₁,
          Pi.smul_apply]
      · simp [Set.indicator_of_notMem hx₁]
    filter_upwards [MemLp.coeFn_toLp hcf, Lp.coeFn_smul c (hf.toLp _),
      MemLp.coeFn_toLp hf, hsmul_ae] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
    rw [h1, h2, h3, h4]
  norm_map' f := by
    change ‖(memLp_indicator_restrict_of_subset hsub hE₁ f).toLp (E₁.indicator (f : α → ℂ))‖ =
      ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hE₁.nullMeasurableSet,
      Measure.restrict_restrict hE₁, Set.inter_eq_left.mpr hsub]

/-- Almost-everywhere pointwise representative of `extendByZeroLpLI μ hsub hE₁ f` on `E₂`. -/
theorem coeFn_extendByZeroLpLI {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E₁ E₂ : Set α} (hsub : E₁ ⊆ E₂) (hE₁ : MeasurableSet E₁)
    (f : Lp ℂ 2 (μ.restrict E₁)) :
    (extendByZeroLpLI μ hsub hE₁ f : α → ℂ) =ᵐ[μ.restrict E₂] E₁.indicator (f : α → ℂ) :=
  MemLp.coeFn_toLp (memLp_indicator_restrict_of_subset hsub hE₁ f)

/-- Extending `u ∈ L²(E₁, μ)` by zero to `E₂` preserves inner products against any `v₂ ∈ L²(E₂, μ)`
whose restriction to `E₁` agrees a.e. with `v₁ ∈ L²(E₁, μ)`. -/
theorem inner_extendByZeroLpLI_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E₁ E₂ : Set α} (hsub : E₁ ⊆ E₂) (hE₁ : MeasurableSet E₁)
    {v₂ : Lp ℂ 2 (μ.restrict E₂)} {v₁ : Lp ℂ 2 (μ.restrict E₁)}
    (hv : (v₂ : α → ℂ) =ᵐ[μ.restrict E₁] (v₁ : α → ℂ)) (u : Lp ℂ 2 (μ.restrict E₁)) :
    ⟪v₂, extendByZeroLpLI μ hsub hE₁ u⟫_ℂ = ⟪v₁, u⟫_ℂ := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪v₂ x, (extendByZeroLpLI μ hsub hE₁ u) x⟫_ℂ) =ᵐ[μ.restrict E₂]
      E₁.indicator (fun x ↦ ⟪v₂ x, u x⟫_ℂ) := by
    filter_upwards [coeFn_extendByZeroLpLI μ hsub hE₁ u] with x hx
    rw [hx]
    by_cases hx₁ : x ∈ E₁
    · simp [Set.indicator_of_mem hx₁]
    · simp [Set.indicator_of_notMem hx₁]
  rw [integral_congr_ae hcongr, integral_indicator hE₁, Measure.restrict_restrict hE₁,
    Set.inter_eq_left.mpr hsub, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv] with x hx
  rw [hx]

/-- Extending `f ∈ L²(E₁)` by zero to `E₂` preserves inner products with `expBasisLp`. -/
theorem inner_expBasisLp_extendByZeroLpLI {d : ℕ}
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : E₁ ⊆ E₂) (hE₁ : MeasurableSet E₁)
    (hE₁_vol : volume E₁ ≠ ⊤) (hE₂_vol : volume E₂ ≠ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) (f : Lp ℂ 2 (volume.restrict E₁)) :
    ⟪expBasisLp E₂ hE₂_vol ξ, extendByZeroLpLI volume hsub hE₁ f⟫_ℂ =
      ⟪expBasisLp E₁ hE₁_vol ξ, f⟫_ℂ := by
  refine inner_extendByZeroLpLI_right hsub hE₁ ?_ f
  exact Filter.EventuallyEq.trans
    (ae_restrict_of_ae_restrict_of_subset hsub (coeFn_expBasisLp E₂ hE₂_vol ξ))
    (coeFn_expBasisLp E₁ hE₁_vol ξ).symm

end VolumeAndExtension

section ZLatticeGeometry

/-- The integer lattice `Set.range (zLatticeVec (d := d))` in `EuclideanSpace ℝ (Fin d)` is
`1`-uniformly discrete. -/
theorem isUniformlyDiscreteWith_zLattice_range (d : ℕ) :
    Metric.IsUniformlyDiscreteWith 1 (Set.range (zLatticeVec (d := d))) := by
  refine ⟨zero_lt_one, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  have hmn : m ≠ n := fun h ↦ hne (congrArg zLatticeVec h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hmn
  have h1 : (1 : ℝ) ≤ |(m i : ℝ) - (n i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have hsq : (1 : ℝ) ^ 2 ≤ dist (zLatticeVec m) (zLatticeVec n) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    calc
      (1 : ℝ) ^ 2 ≤ |(m i : ℝ) - (n i : ℝ)| ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
      _ = ‖(zLatticeVec m - zLatticeVec n) i‖ ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d, ‖(zLatticeVec m - zLatticeVec n) j‖ ^ 2 := by
        simpa using Finset.single_le_sum
          (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖(zLatticeVec m - zLatticeVec n) j‖)
          (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq dist_nonneg

/-- The integer lattice `Set.range (zLatticeVec (d := d))` in `EuclideanSpace ℝ (Fin d)` has
covering radius at most `√d / 2`. -/
theorem hasCoveringRadiusLe_zLattice_range (d : ℕ) :
    Metric.HasCoveringRadiusLe (Real.sqrt d / 2) (Set.range (zLatticeVec (d := d))) := by
  refine ⟨by positivity, fun ξ ↦ ⟨zLatticeVec (centeredCubeQuotient ξ), ⟨_, rfl⟩, ?_⟩⟩
  rw [dist_eq_norm, ← centeredCubeFract_def]
  exact norm_le_sqrt_div_two_of_mem_centeredCube (centeredCubeFract_mem_centeredCube ξ)

end ZLatticeGeometry

end MeasureTheory

/-! ### 4. Downward domain-restriction monotonicity for Bessel families and Hilbert frames -/

namespace InnerProductSpace

section ExpBasisMono

/-- Downward domain-restriction monotonicity for exponential Bessel families: if
`{expBasisLp E₂ hE₂ (ξ i)}` is a `B`-Bessel family on `E₂`, then its restriction to any
measurable subset `E₁ ⊆ E₂` is also a `B`-Bessel family with the same Bessel bound `B`. -/
theorem IsBesselFamily.expBasisLp_mono {d : ℕ} {ι : Type*}
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))} {hE₂ : volume E₂ ≠ ⊤}
    {ξ : ι → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hv : IsBesselFamily ℂ (fun i ↦ MeasureTheory.expBasisLp E₂ hE₂ (ξ i)) B)
    (hsub : E₁ ⊆ E₂) (hE₁_meas : MeasurableSet E₁) :
    IsBesselFamily ℂ
      (fun i ↦ MeasureTheory.expBasisLp E₁
        (ne_top_of_le_ne_top hE₂ (measure_mono hsub)) (ξ i)) B := by
  have hE₁ : volume E₁ ≠ ⊤ := ne_top_of_le_ne_top hE₂ (measure_mono hsub)
  refine isBesselFamily_iff.mpr ⟨hv.nonneg, fun f ↦ ?_⟩
  let g := MeasureTheory.extendByZeroLpLI volume hsub hE₁_meas f
  have hinner : ∀ i : ι,
      ‖⟪MeasureTheory.expBasisLp E₁ hE₁ (ξ i), f⟫_ℂ‖ ^ 2 =
        ‖⟪MeasureTheory.expBasisLp E₂ hE₂ (ξ i), g⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [MeasureTheory.inner_expBasisLp_extendByZeroLpLI hsub hE₁_meas hE₁ hE₂ (ξ i) f]
  simp_rw [hinner]
  refine ⟨hv.summable g, ?_⟩
  simpa [g, LinearIsometry.norm_map] using hv.tsum_le g

/-- Downward domain-restriction monotonicity for exponential Hilbert frames: if
`{expBasisLp E₂ hE₂ (ξ i)}` is an `(A, B)`-Hilbert frame on `E₂`, then its restriction to any
measurable subset `E₁ ⊆ E₂` is also an `(A, B)`-Hilbert frame with the same bounds `A, B`. -/
theorem IsHilbertFrame.expBasisLp_mono {d : ℕ} {ι : Type*}
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))} {hE₂ : volume E₂ ≠ ⊤}
    {ξ : ι → EuclideanSpace ℝ (Fin d)} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun i ↦ MeasureTheory.expBasisLp E₂ hE₂ (ξ i)) A B)
    (hsub : E₁ ⊆ E₂) (hE₁_meas : MeasurableSet E₁) :
    IsHilbertFrame ℂ
      (fun i ↦ MeasureTheory.expBasisLp E₁
        (ne_top_of_le_ne_top hE₂ (measure_mono hsub)) (ξ i)) A B := by
  have hE₁ : volume E₁ ≠ ⊤ := ne_top_of_le_ne_top hE₂ (measure_mono hsub)
  obtain ⟨hA, hAB, hframe⟩ := isHilbertFrame_iff.mp hf
  refine isHilbertFrame_iff.mpr ⟨hA, hAB, fun f ↦ ?_⟩
  let g := MeasureTheory.extendByZeroLpLI volume hsub hE₁_meas f
  have hinner : ∀ i : ι,
      ‖⟪MeasureTheory.expBasisLp E₁ hE₁ (ξ i), f⟫_ℂ‖ ^ 2 =
        ‖⟪MeasureTheory.expBasisLp E₂ hE₂ (ξ i), g⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [MeasureTheory.inner_expBasisLp_extendByZeroLpLI hsub hE₁_meas hE₁ hE₂ (ξ i) f]
  simp_rw [hinner]
  have hg := hframe g
  have hgnorm : ‖g‖ = ‖f‖ := LinearIsometry.norm_map _ f
  exact ⟨hg.1, hgnorm ▸ hg.2.1, hgnorm ▸ hg.2.2⟩

end ExpBasisMono

end InnerProductSpace
