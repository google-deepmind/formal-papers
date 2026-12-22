module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Exterior Measure Density, Corkscrew Balls, and Lipschitz Boundaries

This module formulates the scale-invariant pointwise and uniform exterior measure density
conditions on metric-measure spaces, establishes parameter and domain monotonicity, density upper
bounds at topological boundary points, and measure-preserving isometric invariance together with
one-dimensional interval, slit-union, and punctured-ball witnesses, and proves that Lipschitz
boundary graph charts carry explicit exterior corkscrew balls and hence uniform exterior measure
density on bounded Lipschitz domains and Euclidean balls.

## Main declarations

* `MeasureTheory.HasExteriorMeasureDensityAt`, `MeasureTheory.HasExteriorMeasureDensity`:
  pointwise and uniform exterior measure density conditions with `@[simp]` unfolding API and
  restricted-complement measure bounds.
* `MeasureTheory.HasExteriorMeasureDensityAt.mono_params`,
  `MeasureTheory.HasExteriorMeasureDensity.mono_params`,
  `MeasureTheory.HasExteriorMeasureDensityAt.anti_set`,
  `MeasureTheory.HasExteriorMeasureDensityAt.lt_one`,
  `MeasureTheory.HasExteriorMeasureDensity.lt_one`:
  monotonicity in parameters and domains, and strict upper bound $\theta_0 < 1$ at boundary points
  of open sets under additive Haar measure.
* `MeasureTheory.hasExteriorMeasureDensityAt_image_iff`,
  `MeasureTheory.hasExteriorMeasureDensity_image_iff`,
  `MeasureTheory.hasExteriorMeasureDensityAt_image_affineIsometryEquiv_iff`,
  `MeasureTheory.hasExteriorMeasureDensity_image_affineIsometryEquiv_iff`:
  invariance under measure-preserving surjective isometries and affine isometries.
* `MeasureTheory.hasExteriorMeasureDensity_Ioo`,
  `MeasureTheory.not_hasExteriorMeasureDensityAt_Ioo_union_one`,
  `MeasureTheory.not_hasExteriorMeasureDensity_Ioo_union`,
  `MeasureTheory.zero_mem_frontier_ball_diff_singleton`,
  `MeasureTheory.not_hasExteriorMeasureDensityAt_puncturedBall`,
  `MeasureTheory.not_hasExteriorMeasureDensity_puncturedBall`:
  positive witness on $(a, b) \subseteq \mathbb{R}$ and negative witnesses on the slit union
  $(0, 1) \cup (1, 2)$ and punctured unit ball $B_1(0) \setminus \{0\}$.
* `MeasureTheory.corkscrew_ball_subset_of_isLipschitzChartWith`,
  `MeasureTheory.hasExteriorMeasureDensityAt_of_isLipschitzChartWith`,
  `MeasureTheory.exists_hasExteriorMeasureDensity_of_isLipschitzDomainWith`,
  `MeasureTheory.exists_hasExteriorMeasureDensity_of_isLipschitzDomain`,
  `MeasureTheory.HasLipschitzBoundary.hasExteriorMeasureDensity`,
  `MeasureTheory.HasLipschitzBoundary.exists_hasExteriorMeasureDensity`,
  `MeasureTheory.IsBoundedLipschitzDomain.exists_hasExteriorMeasureDensity`,
  `MeasureTheory.exists_hasExteriorMeasureDensity_ball`:
  explicit exterior corkscrew balls and uniform exterior measure density for Lipschitz charts,
  bounded Lipschitz domains, uniform Euclidean boundary graph charts, and open Euclidean balls.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Pointwise and Uniform Exterior Measure Density -/

section Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Pointwise exterior measure density of $\Omega \subseteq X$ at $x_0 \in X$ with density
proportion $\theta_0 > 0$ and scale $R_0 > 0$: for every radius $0 < R \le R_0$, the real-valued
measure of $B_R(x_0) \setminus \Omega$ is at least $\theta_0 \, \mu_{\mathbb{R}}(B_R(x_0))$. -/
def HasExteriorMeasureDensityAt (μ : Measure X) (Ω : Set X) (θ₀ R₀ : ℝ) (x₀ : X) : Prop :=
  0 < θ₀ ∧ 0 < R₀ ∧
    ∀ R : ℝ, 0 < R → R ≤ R₀ → θ₀ * μ.real (Metric.ball x₀ R) ≤ μ.real (Metric.ball x₀ R \ Ω)

/-- Characterization of pointwise exterior measure density
`MeasureTheory.HasExteriorMeasureDensityAt`. -/
@[simp, grind =]
theorem hasExteriorMeasureDensityAt_iff {μ : Measure X} {Ω : Set X} {θ₀ R₀ : ℝ} {x₀ : X} :
    HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀ ↔
      0 < θ₀ ∧ 0 < R₀ ∧
        ∀ R : ℝ, 0 < R → R ≤ R₀ →
          θ₀ * μ.real (Metric.ball x₀ R) ≤ μ.real (Metric.ball x₀ R \ Ω) :=
  Iff.rfl

/-- Positivity of the density proportion $\theta_0$ from `HasExteriorMeasureDensityAt`. -/
theorem HasExteriorMeasureDensityAt.theta_pos {μ : Measure X} {Ω : Set X} {θ₀ R₀ : ℝ} {x₀ : X}
    (h : HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀) : 0 < θ₀ :=
  h.1

/-- Positivity of the radius scale $R_0$ from `HasExteriorMeasureDensityAt`. -/
theorem HasExteriorMeasureDensityAt.scale_pos {μ : Measure X} {Ω : Set X} {θ₀ R₀ : ℝ} {x₀ : X}
    (h : HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀) : 0 < R₀ :=
  h.2.1

/-- Exterior ball measure lower bound for radii $0 < R \le R_0$ from
`HasExteriorMeasureDensityAt`. -/
theorem HasExteriorMeasureDensityAt.measureReal_ball_le {μ : Measure X} {Ω : Set X}
    {θ₀ R₀ : ℝ} {x₀ : X} (h : HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀)
    {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ R₀) :
    θ₀ * μ.real (Metric.ball x₀ R) ≤ μ.real (Metric.ball x₀ R \ Ω) :=
  h.2.2 R hR₀ hR

/-- Exterior measure lower bound expressed via the restricted measure
$\mu\llcorner B_R(x_0)$ evaluated on $\Omega^{\mathrm{c}}$ when open sets are measurable. -/
theorem HasExteriorMeasureDensityAt.measureReal_restrict_compl_le [OpensMeasurableSpace X]
    {μ : Measure X} {Ω : Set X} {θ₀ R₀ : ℝ} {x₀ : X}
    (h : HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀) {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ R₀) :
    θ₀ * μ.real (Metric.ball x₀ R) ≤ (μ.restrict (Metric.ball x₀ R)).real Ωᶜ := by
  rw [measureReal_restrict_apply' Metric.isOpen_ball.measurableSet, inter_comm, ← Set.sdiff_eq]
  exact h.measureReal_ball_le hR₀ hR

/-- Uniform exterior measure density of $\Omega \subseteq X$ across all boundary points
$x_0 \in \partial\Omega$ with common density proportion $\theta_0 > 0$ and scale $R_0 > 0$. -/
def HasExteriorMeasureDensity (μ : Measure X) (Ω : Set X) (θ₀ R₀ : ℝ) : Prop :=
  0 < θ₀ ∧ 0 < R₀ ∧ ∀ x₀ ∈ frontier Ω, HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀

/-- Characterization of uniform exterior measure density
`MeasureTheory.HasExteriorMeasureDensity`. -/
@[simp, grind =]
theorem hasExteriorMeasureDensity_iff {μ : Measure X} {Ω : Set X} {θ₀ R₀ : ℝ} :
    HasExteriorMeasureDensity μ Ω θ₀ R₀ ↔
      0 < θ₀ ∧ 0 < R₀ ∧ ∀ x₀ ∈ frontier Ω, HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀ :=
  Iff.rfl

/-- Positivity of the density proportion $\theta_0$ from `HasExteriorMeasureDensity`. -/
theorem HasExteriorMeasureDensity.theta_pos {μ : Measure X} {Ω : Set X} {θ₀ R₀ : ℝ}
    (h : HasExteriorMeasureDensity μ Ω θ₀ R₀) : 0 < θ₀ :=
  h.1

/-- Positivity of the radius scale $R_0$ from `HasExteriorMeasureDensity`. -/
theorem HasExteriorMeasureDensity.scale_pos {μ : Measure X} {Ω : Set X} {θ₀ R₀ : ℝ}
    (h : HasExteriorMeasureDensity μ Ω θ₀ R₀) : 0 < R₀ :=
  h.2.1

/-- Pointwise exterior measure density at any frontier point $x_0 \in \partial\Omega$ from
`HasExteriorMeasureDensity`. -/
theorem HasExteriorMeasureDensity.at_frontier {μ : Measure X} {Ω : Set X} {θ₀ R₀ : ℝ}
    (h : HasExteriorMeasureDensity μ Ω θ₀ R₀) {x₀ : X} (hx₀ : x₀ ∈ frontier Ω) :
    HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀ :=
  h.2.2 x₀ hx₀

/-! ### 2. Monotonicity, Density Upper Bounds, Isometric Invariance, and Witnesses -/

/-- Decreasing the density parameter $\theta_1 \in (0, \theta_0]$ and scale $R_1 \in (0, R_0]$
preserves pointwise exterior measure density. -/
theorem HasExteriorMeasureDensityAt.mono_params {μ : Measure X} {Ω : Set X} {θ₀ R₀ θ₁ R₁ : ℝ}
    {x₀ : X} (h : HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀)
    (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₀) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₀) :
    HasExteriorMeasureDensityAt μ Ω θ₁ R₁ x₀ :=
  ⟨hθ₁, hR₁, fun R hR₀ hR_le ↦
    (mul_le_mul_of_nonneg_right hθ measureReal_nonneg).trans
      (h.measureReal_ball_le (R := R) hR₀ (hR_le.trans hR))⟩

/-- Decreasing the density parameter $\theta_1 \in (0, \theta_0]$ and scale $R_1 \in (0, R_0]$
preserves uniform exterior measure density. -/
theorem HasExteriorMeasureDensity.mono_params {μ : Measure X} {Ω : Set X} {θ₀ R₀ θ₁ R₁ : ℝ}
    (h : HasExteriorMeasureDensity μ Ω θ₀ R₀)
    (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₀) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₀) :
    HasExteriorMeasureDensity μ Ω θ₁ R₁ :=
  ⟨hθ₁, hR₁, fun x₀ hx₀ ↦ (h.at_frontier (x₀ := x₀) hx₀).mono_params hθ₁ hθ hR₁ hR⟩

/-- Shrinking the domain $\Omega' \subseteq \Omega$ enlarges the complement and preserves
pointwise exterior measure density at $x_0$ whenever balls up to radius $R_0$ have finite
$\mu$-measure. -/
theorem HasExteriorMeasureDensityAt.anti_set {μ : Measure X} {Ω Ω' : Set X} {θ₀ R₀ : ℝ} {x₀ : X}
    (h : HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀) (hsub : Ω' ⊆ Ω)
    (hfin : ∀ R : ℝ, 0 < R → R ≤ R₀ → μ (Metric.ball x₀ R) ≠ ⊤) :
    HasExteriorMeasureDensityAt μ Ω' θ₀ R₀ x₀ :=
  ⟨h.theta_pos, h.scale_pos, fun R hR₀ hR ↦
    (h.measureReal_ball_le hR₀ hR).trans <|
      measureReal_mono (sdiff_subset_sdiff_right hsub)
        (measure_ne_top_of_subset sdiff_subset (hfin R hR₀ hR))⟩

end Defs

section UpperBoundAndInvariance

/-- At any boundary point $x_0 \in \partial\Omega$ of an open set $\Omega$ in a finite-dimensional
real normed space equipped with an additive Haar measure $\mu$, the exterior density constant
satisfies strictly $\theta_0 < 1$. -/
theorem HasExteriorMeasureDensityAt.lt_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
    [μ.IsAddHaarMeasure] {Ω : Set F} {θ₀ R₀ : ℝ} {x₀ : F}
    (h : HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀) (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ frontier Ω) :
    θ₀ < 1 := by
  have hR₀ : 0 < R₀ := h.scale_pos
  have hne : (Metric.ball x₀ R₀ ∩ Ω).Nonempty :=
    mem_closure_iff.mp hx₀.1 (Metric.ball x₀ R₀) Metric.isOpen_ball (Metric.mem_ball_self hR₀)
  have hfin : μ (Metric.ball x₀ R₀) ≠ ⊤ := measure_ball_lt_top.ne
  have hint_pos : 0 < μ.real (Metric.ball x₀ R₀ ∩ Ω) :=
    ENNReal.toReal_pos ((Metric.isOpen_ball.inter hΩ).measure_pos μ hne).ne'
      (measure_ne_top_of_subset inter_subset_left hfin)
  have hpart := measureReal_inter_add_sdiff (μ := μ) (s := Metric.ball x₀ R₀) hΩ.measurableSet hfin
  have hle := h.measureReal_ball_le hR₀ le_rfl
  have hnn : 0 ≤ μ.real (Metric.ball x₀ R₀ \ Ω) := measureReal_nonneg
  have hball_pos : 0 < μ.real (Metric.ball x₀ R₀) := by linarith
  have hmul_lt : θ₀ * μ.real (Metric.ball x₀ R₀) < 1 * μ.real (Metric.ball x₀ R₀) := by linarith
  exact lt_of_mul_lt_mul_right hmul_lt hball_pos.le

/-- Uniform exterior measure density on an open set $\Omega$ with nonempty boundary in a
finite-dimensional real normed space forces strictly $\theta_0 < 1$. -/
theorem HasExteriorMeasureDensity.lt_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
    [μ.IsAddHaarMeasure] {Ω : Set F} {θ₀ R₀ : ℝ}
    (h : HasExteriorMeasureDensity μ Ω θ₀ R₀) (hΩ : IsOpen Ω) (hne : (frontier Ω).Nonempty) :
    θ₀ < 1 :=
  let ⟨x₀, hx₀⟩ := hne
  (h.at_frontier (x₀ := x₀) hx₀).lt_one hΩ hx₀

/-- Pointwise exterior measure density is invariant under a measure-preserving surjective isometry
between Borel pseudo-metric spaces. -/
theorem hasExteriorMeasureDensityAt_image_iff {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) {μ : Measure X} {ν : Measure Y} (hmp : MeasurePreserving e μ ν)
    {Ω : Set X} {θ₀ R₀ : ℝ} {x₀ : X} :
    HasExteriorMeasureDensityAt ν (e '' Ω) θ₀ R₀ (e x₀) ↔
      HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀ := by
  let me : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv
  have hν_eq : ∀ s : Set Y, ν.real s = μ.real (e ⁻¹' s) := fun s ↦ by
    simp only [Measure.real, ← hmp.map_eq]
    exact congrArg ENNReal.toReal (me.map_apply s)
  have hball : ∀ R : ℝ, e ⁻¹' Metric.ball (e x₀) R = Metric.ball x₀ R := fun R ↦ by
    ext x; simp
  have hsdiff : ∀ R : ℝ, e ⁻¹' (Metric.ball (e x₀) R \ e '' Ω) = Metric.ball x₀ R \ Ω := fun R ↦ by
    ext x; simp [e.injective.mem_set_image]
  simp only [hasExteriorMeasureDensityAt_iff, hν_eq, hball, hsdiff]

/-- Uniform exterior measure density is invariant under a measure-preserving surjective isometry
between Borel pseudo-metric spaces. -/
theorem hasExteriorMeasureDensity_image_iff {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) {μ : Measure X} {ν : Measure Y} (hmp : MeasurePreserving e μ ν)
    {Ω : Set X} {θ₀ R₀ : ℝ} :
    HasExteriorMeasureDensity ν (e '' Ω) θ₀ R₀ ↔ HasExteriorMeasureDensity μ Ω θ₀ R₀ := by
  have hfr : frontier (e '' Ω) = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
  simp only [hasExteriorMeasureDensity_iff, hfr, forall_mem_image,
    hasExteriorMeasureDensityAt_image_iff e hmp]

/-- Pointwise exterior measure density is invariant under a measure-preserving affine isometry
equivalence between real normed spaces. -/
theorem hasExteriorMeasureDensityAt_image_affineIsometryEquiv_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᵃⁱ[ℝ] F) {μ : Measure E} {ν : Measure F} (hmp : MeasurePreserving e μ ν)
    {Ω : Set E} {θ₀ R₀ : ℝ} {x₀ : E} :
    HasExteriorMeasureDensityAt ν (e '' Ω) θ₀ R₀ (e x₀) ↔
      HasExteriorMeasureDensityAt μ Ω θ₀ R₀ x₀ :=
  hasExteriorMeasureDensityAt_image_iff e.toIsometryEquiv hmp

/-- Uniform exterior measure density is invariant under a measure-preserving affine isometry
equivalence between real normed spaces. -/
theorem hasExteriorMeasureDensity_image_affineIsometryEquiv_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᵃⁱ[ℝ] F) {μ : Measure E} {ν : Measure F} (hmp : MeasurePreserving e μ ν)
    {Ω : Set E} {θ₀ R₀ : ℝ} :
    HasExteriorMeasureDensity ν (e '' Ω) θ₀ R₀ ↔ HasExteriorMeasureDensity μ Ω θ₀ R₀ :=
  hasExteriorMeasureDensity_image_iff e.toIsometryEquiv hmp

end UpperBoundAndInvariance

section Witnesses

/-- Every nonempty bounded open interval $(a, b) \subseteq \mathbb{R}$ ($a < b$) satisfies uniform
exterior measure density with respect to Lebesgue measure with explicit parameters
$\theta_0 = 1 / 2$ and $R_0 = b - a$. -/
theorem hasExteriorMeasureDensity_Ioo {a b : ℝ} (hab : a < b) :
    HasExteriorMeasureDensity volume (Set.Ioo a b) (1 / 2) (b - a) := by
  refine ⟨by norm_num, sub_pos.mpr hab, fun x₀ hx₀ ↦ ⟨by norm_num, sub_pos.mpr hab, ?_⟩⟩
  rw [frontier_Ioo hab] at hx₀
  intro R hR₀ _
  have hball_vol : volume.real (Metric.ball x₀ R) = 2 * R := by
    rw [Real.ball_eq_Ioo, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hfin : volume (Metric.ball x₀ R \ Set.Ioo a b) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  rcases hx₀ with rfl | rfl
  · have hsub : Set.Ioc (x₀ - R) x₀ ⊆ Metric.ball x₀ R \ Set.Ioo x₀ b := fun t ht ↦ by
      rw [Set.mem_sdiff, Real.ball_eq_Ioo, mem_Ioo, mem_Ioo]
      exact ⟨⟨ht.1, by linarith [ht.2]⟩, fun h ↦ ht.2.not_gt h.1⟩
    have hhalf : volume.real (Set.Ioc (x₀ - R) x₀) = R := by
      rw [Measure.real, Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal hR₀.le]
    linarith [measureReal_mono hsub hfin]
  · have hsub : Set.Ico x₀ (x₀ + R) ⊆ Metric.ball x₀ R \ Set.Ioo a x₀ := fun t ht ↦ by
      rw [Set.mem_sdiff, Real.ball_eq_Ioo, mem_Ioo, mem_Ioo]
      exact ⟨⟨by linarith [ht.1], ht.2⟩, fun h ↦ ht.1.not_gt h.2⟩
    have hhalf : volume.real (Set.Ico x₀ (x₀ + R)) = R := by
      rw [Measure.real, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hR₀.le]
    linarith [measureReal_mono hsub hfin]

private lemma one_mem_frontier_Ioo_union :
    (1 : ℝ) ∈ frontier (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2) := by
  refine ⟨closure_mono subset_union_left ?_, ?_⟩
  · rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [(isOpen_Ioo.union isOpen_Ioo).interior_eq]
    simp

/-- Negative witness at an interior slit: the open union $(0, 1) \cup (1, 2) \subseteq \mathbb{R}$
fails pointwise exterior measure density at $1$ for all parameters $\theta_0, R_0$. -/
theorem not_hasExteriorMeasureDensityAt_Ioo_union_one (θ₀ R₀ : ℝ) :
    ¬ HasExteriorMeasureDensityAt volume (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2) θ₀ R₀ 1 := by
  intro h
  let R : ℝ := min R₀ 1
  have hR_pos : 0 < R := lt_min h.scale_pos one_pos
  have hR_le_one : R ≤ 1 := min_le_right _ _
  have hsub : Metric.ball (1 : ℝ) R \ (Set.Ioo 0 1 ∪ Set.Ioo 1 2) ⊆ {1} := fun x hx ↦ by
    rw [Set.mem_sdiff, Real.ball_eq_Ioo, mem_Ioo, mem_union, mem_Ioo, mem_Ioo] at hx
    rcases hx with ⟨⟨h1, h2⟩, hnot⟩
    rw [mem_singleton_iff]
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · exact False.elim (hnot (Or.inl ⟨by linarith, hlt⟩))
    · rfl
    · exact False.elim (hnot (Or.inr ⟨hgt, by linarith⟩))
  have hzero : volume.real (Metric.ball (1 : ℝ) R \ (Set.Ioo 0 1 ∪ Set.Ioo 1 2)) = 0 :=
    le_antisymm ((measureReal_mono hsub (by simp)).trans_eq (by simp [Measure.real]))
      measureReal_nonneg
  have hball : volume.real (Metric.ball (1 : ℝ) R) = 2 * R := by
    rw [Real.ball_eq_Ioo, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hle := h.measureReal_ball_le hR_pos (min_le_left _ _)
  rw [hball, hzero] at hle
  linarith [mul_pos h.theta_pos hR_pos]

/-- Negative witness: the bounded open slit union $(0, 1) \cup (1, 2) \subseteq \mathbb{R}$ fails
uniform exterior measure density for all parameters $\theta_0, R_0$. -/
theorem not_hasExteriorMeasureDensity_Ioo_union (θ₀ R₀ : ℝ) :
    ¬ HasExteriorMeasureDensity volume (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2) θ₀ R₀ :=
  fun h ↦ not_hasExteriorMeasureDensityAt_Ioo_union_one θ₀ R₀
    (h.at_frontier one_mem_frontier_Ioo_union)

/-- In any nontrivial real normed space $F$, the origin $0$ lies on the topological boundary of the
punctured open unit ball $B_1(0) \setminus \{0\}$. -/
theorem zero_mem_frontier_ball_diff_singleton {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] :
    (0 : F) ∈ frontier (Metric.ball (0 : F) 1 \ {0}) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
  · let t : ℝ := min (ε / 2) (1 / 2) / ‖v‖
    have ht_pos : 0 < t := div_pos (lt_min (half_pos hε) (by norm_num)) hv_pos
    have hnorm : ‖t • v‖ = min (ε / 2) (1 / 2) := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hv_pos.ne']
    refine ⟨t • v, ⟨?_, smul_ne_zero ht_pos.ne' hv⟩, ?_⟩
    · rw [mem_ball_zero_iff, hnorm]
      exact (min_le_right _ _).trans_lt (by norm_num)
    · rw [dist_zero_left, hnorm]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · rw [(Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq]
    simp

/-- Negative witness at an isolated puncture: in any nontrivial finite-dimensional real normed
space $F$ equipped with an additive Haar measure $\mu$, the punctured unit ball
$B_1(0) \setminus \{0\}$ fails pointwise exterior measure density at $0$ for all $\theta_0, R_0$. -/
theorem not_hasExteriorMeasureDensityAt_puncturedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] (μ : Measure F) [μ.IsAddHaarMeasure] (θ₀ R₀ : ℝ) :
    ¬ HasExteriorMeasureDensityAt μ (Metric.ball (0 : F) 1 \ {0}) θ₀ R₀ 0 := by
  intro h
  let R : ℝ := min R₀ 1
  have hR_pos : 0 < R := lt_min h.scale_pos one_pos
  have hsub : Metric.ball (0 : F) R \ (Metric.ball (0 : F) 1 \ {0}) ⊆ {0} := fun x hx ↦ by
    rw [Set.mem_sdiff, Set.mem_sdiff, mem_singleton_iff] at hx
    by_contra hx0
    exact hx.2 ⟨Metric.ball_subset_ball (min_le_right R₀ 1) hx.1, hx0⟩
  have hzero : μ.real (Metric.ball (0 : F) R \ (Metric.ball (0 : F) 1 \ {0})) = 0 :=
    le_antisymm ((measureReal_mono hsub (by simp)).trans_eq (by simp [Measure.real]))
      measureReal_nonneg
  have hball_pos : 0 < μ.real (Metric.ball (0 : F) R) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hR_pos)).ne'
      measure_ball_lt_top.ne
  have hle := h.measureReal_ball_le hR_pos (min_le_left _ _)
  rw [hzero] at hle
  linarith [mul_pos h.theta_pos hball_pos]

/-- Negative witness: in any nontrivial finite-dimensional real normed space $F$ equipped with an
additive Haar measure $\mu$, the punctured unit ball $B_1(0) \setminus \{0\}$ fails uniform
exterior measure density for all $\theta_0, R_0$. -/
theorem not_hasExteriorMeasureDensity_puncturedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] (μ : Measure F) [μ.IsAddHaarMeasure] (θ₀ R₀ : ℝ) :
    ¬ HasExteriorMeasureDensity μ (Metric.ball (0 : F) 1 \ {0}) θ₀ R₀ :=
  fun h ↦ not_hasExteriorMeasureDensityAt_puncturedBall μ θ₀ R₀
    (h.at_frontier zero_mem_frontier_ball_diff_singleton)

end Witnesses

/-! ### 3. Exterior Corkscrew Balls and Lipschitz Domains -/

section LipschitzCharts

/-- Given a centered Lipschitz boundary chart `Ω.IsLipschitzChartWith L e φ h r₀` at $x_0 \in F$
($e(x_0) = 0$), for every radius $0 < R \le \min(h, r_0)$ the open corkscrew ball of radius
$R / (2(L + 2))$ centered at $e^{-1}(-R / 2, 0)$ lies inside $B_R(x_0) \setminus \Omega$. -/
theorem corkscrew_ball_subset_of_isLipschitzChartWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set F} {L : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {h r₀ : ℝ}
    {x₀ : F} (hchart : Ω.IsLipschitzChartWith L e φ h r₀) (hx₀ : e x₀ = 0)
    {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ min h r₀) :
    Metric.ball (e.symm (WithLp.toLp 2 (-R / 2, (0 : E)))) (R / (2 * ((L : ℝ) + 2))) ⊆
      Metric.ball x₀ R \ Ω := by
  obtain ⟨_, _, hφ0, hLip, hmem⟩ := (Set.isLipschitzChartWith_iff Ω L e φ h r₀).mp hchart
  let p : WithLp 2 (ℝ × E) := WithLp.toLp 2 (-R / 2, (0 : E))
  let r_R : ℝ := R / (2 * ((L : ℝ) + 2))
  have hL_nn : (0 : ℝ) ≤ L := L.coe_nonneg
  have hden_pos : 0 < 2 * ((L : ℝ) + 2) := by positivity
  have hr_le : r_R ≤ R / 4 := by
    dsimp only [r_R]
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    nlinarith
  have hp_norm : ‖p‖ = R / 2 := by
    have hsq : ‖p‖ ^ 2 = (R / 2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [p, abs_of_pos hR₀]
    nlinarith [norm_nonneg p]
  intro w hw
  have hw_dist : ‖e w - p‖ < r_R := by
    have hd : dist (e w) (e (e.symm p)) = dist w (e.symm p) := e.dist_map w (e.symm p)
    rw [e.apply_symm_apply, dist_eq_norm] at hd
    exact hd.trans_lt (mem_ball.mp hw)
  have hf_diff : |(e w).fst + R / 2| ≤ ‖e w - p‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (e w - p)
    rw [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs] at hsq
    have hfst : (e w).fst - p.fst = (e w).fst + R / 2 := by simp [p]; ring
    rw [hfst] at hsq
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    linarith [sq_nonneg ‖(e w).snd - p.snd‖]
  have hsnd_le : ‖(e w).snd‖ ≤ ‖e w - p‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (e w - p)
    rw [WithLp.sub_snd] at hsq
    have hsnd : (e w).snd - p.snd = (e w).snd := by simp [p]
    rw [hsnd] at hsq
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith [sq_nonneg ‖(e w - p).fst‖]
  have hew_lt : ‖e w‖ < R := by
    calc ‖e w‖ = ‖(e w - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖e w - p‖ + ‖p‖ := norm_add_le _ _
      _ < r_R + R / 2 := by linarith
      _ ≤ R := by linarith
  have hw_ball : w ∈ Metric.ball x₀ R := by
    rw [mem_ball, ← e.dist_map, hx₀, dist_zero_right]
    exact hew_lt
  have hfst_abs : |(e w).fst| ≤ ‖e w‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (e w)
    rw [Real.norm_eq_abs, sq_abs] at hsq
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    linarith [sq_nonneg ‖(e w).snd‖]
  have hew_cyl : e w ∈ TauCeti.normalCylinder h r₀ := by
    rw [TauCeti.mem_normalCylinder]
    have hh_lt : |(e w).fst| < h :=
      (hfst_abs.trans_lt hew_lt).trans_le (hR.trans (min_le_left _ _))
    have hr_lt : ‖(e w).snd‖ < r₀ :=
      (hsnd_le.trans_lt hw_dist).trans_le ((hr_le.trans (by linarith)).trans
        (hR.trans (min_le_right _ _)))
    exact ⟨(abs_lt.mp hh_lt).1, (abs_lt.mp hh_lt).2, hr_lt⟩
  have hφ_le : |φ (e w).snd| ≤ (L : ℝ) * r_R := by
    have hd := hLip.dist_le_mul (e w).snd 0
    rw [hφ0, Real.dist_eq, sub_zero, dist_zero_right] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (hsnd_le.trans hw_dist.le) hL_nn)
  have hlt_graph : (e w).fst < φ (e w).snd := by
    have h1 : (e w).fst < -R / 2 + r_R := by linarith [(abs_lt.mp (hf_diff.trans_lt hw_dist)).2]
    have h2 : -((L : ℝ) * r_R) ≤ φ (e w).snd := (abs_le.mp hφ_le).1
    have hid : -R / 2 + r_R + (L : ℝ) * r_R = -r_R := by
      dsimp only [r_R]; field_simp; ring
    have hr_pos : 0 < r_R := div_pos hR₀ hden_pos
    linarith
  refine ⟨hw_ball, fun hwΩ ↦ hlt_graph.not_gt ?_⟩
  exact (hmem (e w) hew_cyl).mp (by simpa using hwΩ)

/-- Pointwise exterior measure density at $x_0$ from a centered Lipschitz boundary chart
`Ω.IsLipschitzChartWith L e φ h r₀` ($e(x_0) = 0$) with explicit density constant
$(2(L + 2))^{-\dim_{\mathbb{R}} F}$ and scale $\min(h, r_0)$. -/
theorem hasExteriorMeasureDensityAt_of_isLipschitzChartWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Set F} {L : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {h r₀ : ℝ}
    {x₀ : F} (hchart : Ω.IsLipschitzChartWith L e φ h r₀) (hx₀ : e x₀ = 0)
    (μ : Measure F := by volume_tac) [μ.IsAddHaarMeasure] :
    HasExteriorMeasureDensityAt μ Ω
      ((1 / (2 * ((L : ℝ) + 2))) ^ Module.finrank ℝ F) (min h r₀) x₀ := by
  obtain ⟨ha, hb, _, _, _⟩ := (Set.isLipschitzChartWith_iff Ω L e φ h r₀).mp hchart
  let c : ℝ := 1 / (2 * ((L : ℝ) + 2))
  have hc : 0 < c := by positivity
  refine ⟨pow_pos hc _, lt_min ha hb, fun R hR₀ hR ↦ ?_⟩
  let z_R : F := e.symm (WithLp.toLp 2 (-R / 2, (0 : E)))
  have hsub := corkscrew_ball_subset_of_isLipschitzChartWith hchart hx₀ hR₀ hR
  have hr_eq : R / (2 * ((L : ℝ) + 2)) = c * R := by dsimp only [c]; ring
  rw [hr_eq] at hsub
  have hscale : μ.real (Metric.ball z_R (c * R)) =
      c ^ Module.finrank ℝ F * μ.real (Metric.ball x₀ R) := by
    simp only [Measure.real, Measure.addHaar_ball_mul_of_pos μ z_R hc R,
      ← Measure.addHaar_ball_center μ x₀ R, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc.le _)]
  exact hscale ▸ measureReal_mono hsub
    (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)

private lemma exists_scale_hasExteriorMeasureDensity_of_forall_isLipschitzDomainAtWith
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {Ω : Set F} {L : ℝ≥0}
    (hbdd : Bornology.IsBounded Ω)
    (hpt : ∀ x ∈ frontier Ω, Ω.IsLipschitzDomainAtWith (E := E) L x)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ R₀ : ℝ, HasExteriorMeasureDensity μ Ω
      ((1 / (2 * ((L : ℝ) + 2))) ^ Module.finrank ℝ F) R₀ := by
  let θ₀ : ℝ := (1 / (2 * ((L : ℝ) + 2))) ^ Module.finrank ℝ F
  have hθ₀ : 0 < θ₀ := by positivity
  classical
  rcases eq_empty_or_nonempty (frontier Ω) with hfr | hne
  · exact ⟨1, hθ₀, one_pos, fun x₀ hx₀ ↦ False.elim (by simp [hfr] at hx₀)⟩
  have hchart_ex : ∀ x ∈ frontier Ω, ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
      e x = 0 ∧ Ω.IsLipschitzChartWith L e φ a b :=
    fun x hx ↦ (Set.isLipschitzDomainAtWith_iff (E := E) Ω L x).mp (hpt x hx)
  choose e φ a b hex hchart using hchart_ex
  have hab_pos : ∀ x (hx : x ∈ frontier Ω), 0 < a x hx ∧ 0 < b x hx := fun x hx ↦ by
    obtain ⟨ha, hb, _⟩ := (Set.isLipschitzChartWith_iff ..).mp (hchart x hx)
    exact ⟨ha, hb⟩
  let U : F → Set F := fun x ↦
    if hx : x ∈ frontier Ω then e x hx ⁻¹' TauCeti.normalCylinder (a x hx / 2) (b x hx / 2)
    else Set.univ
  have hnhds : ∀ x ∈ frontier Ω, U x ∈ 𝓝 x := fun x hx ↦ by
    simp only [U, hx, ↓reduceDIte]
    obtain ⟨ha, hb⟩ := hab_pos x hx
    have hsub := ((hchart x hx).mono_radii (half_pos ha) (half_pos hb)
      (half_le_self ha.le) (half_le_self hb.le)).toIsLipschitzChart
    exact hsub.preimage_normalCylinder_mem_nhds (hex x hx)
  have hK : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht_sub, hcover⟩ := hK.elim_nhds_subcover U hnhds
  have ht_ne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | ht
    · obtain ⟨x₀, hx₀⟩ := hne
      simpa using hcover hx₀
    · exact ht
  let rad : F → ℝ := fun x ↦ if hx : x ∈ frontier Ω then min (a x hx / 2) (b x hx / 2) else 1
  let R₀ : ℝ := t.inf' ht_ne rad
  have hR₀ : 0 < R₀ := (Finset.lt_inf'_iff ht_ne).mpr fun x hx ↦ by
    simp only [rad, ht_sub x hx, ↓reduceDIte]
    obtain ⟨ha, hb⟩ := hab_pos x (ht_sub x hx)
    exact lt_min (half_pos ha) (half_pos hb)
  refine ⟨R₀, hθ₀, hR₀, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨x, hxt, hx₀_U⟩ := mem_iUnion₂.mp (hcover hx₀)
  have hx_fr : x ∈ frontier Ω := ht_sub x hxt
  simp only [U, hx_fr, ↓reduceDIte] at hx₀_U
  obtain ⟨ha, hb⟩ := hab_pos x hx_fr
  have hc_x := hchart x hx_fr
  have hx₀_mem := TauCeti.mem_normalCylinder.mp hx₀_U
  have hx₀_full : e x hx_fr x₀ ∈ TauCeti.normalCylinder (a x hx_fr) (b x hx_fr) :=
    TauCeti.normalCylinder_mono (half_le_self ha.le) (half_le_self hb.le) hx₀_U
  have hrec := hc_x.toIsLipschitzChart.trans_constVAdd (e x hx_fr x₀) (half_pos ha) (half_pos hb)
    (by linarith [abs_lt.mpr ⟨hx₀_mem.1, hx₀_mem.2.1⟩]) (by linarith [hx₀_mem.2.2])
  have hφ_eq := hc_x.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hx₀ hx₀_full
  have hc_cent : Ω.IsLipschitzChartWith L
      ((e x hx_fr).trans (AffineIsometryEquiv.constVAdd ℝ _ (-(e x hx_fr x₀))))
      (fun y ↦ φ x hx_fr (y + (e x hx_fr x₀).snd) - (e x hx_fr x₀).fst)
      (a x hx_fr / 2) (b x hx_fr / 2) :=
    hrec.isLipschitzChartWith (by simp [hφ_eq])
  have hR₀_le : R₀ ≤ min (a x hx_fr / 2) (b x hx_fr / 2) := by
    have hle := Finset.inf'_le rad hxt
    simpa only [rad, hx_fr, ↓reduceDIte] using hle
  exact (hasExteriorMeasureDensityAt_of_isLipschitzChartWith hc_cent (by simp) μ).mono_params
    hθ₀ le_rfl hR₀ hR₀_le

/-- Every bounded subset $\Omega \subseteq F$ that is a Lipschitz domain modeled on $E$ satisfies
uniform exterior measure density with respect to any additive Haar measure $\mu$ on $F$. -/
theorem exists_hasExteriorMeasureDensity_of_isLipschitzDomain {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Set F} (hbdd : Bornology.IsBounded Ω) (hΩ : Ω.IsLipschitzDomain E)
    (μ : Measure F := by volume_tac) [μ.IsAddHaarMeasure] :
    ∃ θ₀ R₀ : ℝ, HasExteriorMeasureDensity μ Ω θ₀ R₀ := by
  obtain ⟨K, _, e, γ, h, r, hchart, hcover⟩ := hΩ.exists_finite_cover_of_isBounded hbdd
  have hpt : ∀ x ∈ frontier Ω, Ω.IsLipschitzDomainAtWith (E := E) K x := fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨e', γ', a', b', hc', hex⟩ := (hchart i).exists_isLipschitzChart_eq_zero hi
    have heq := hc'.fst_apply_eq_of_mem_frontier hx
      (hex ▸ TauCeti.zero_mem_normalCylinder hc'.height_pos hc'.radius_pos)
    exact (Set.isLipschitzDomainAtWith_iff (E := E) Ω K x).mpr
      ⟨e', γ', a', b', hex, hc'.isLipschitzChartWith (by simpa [hex] using heq.symm)⟩
  obtain ⟨R₀, hdens⟩ :=
    exists_scale_hasExteriorMeasureDensity_of_forall_isLipschitzDomainAtWith hbdd hpt μ
  exact ⟨(1 / (2 * ((K : ℝ) + 2))) ^ Module.finrank ℝ F, R₀, hdens⟩

/-- Every bounded Lipschitz domain `Ω.IsLipschitzDomainWith L` in `WithLp 2 (ℝ × E)` satisfies
uniform exterior measure density with explicit density proportion
$(2(L + 2))^{-\dim_{\mathbb{R}} (\mathbb{R} \times_2 E)}$ at some positive scale $R_0 > 0$. -/
theorem exists_hasExteriorMeasureDensity_of_isLipschitzDomainWith {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (WithLp 2 (ℝ × E))] [BorelSpace (WithLp 2 (ℝ × E))]
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hbdd : Bornology.IsBounded Ω) (hΩ : Ω.IsLipschitzDomainWith L)
    (μ : Measure (WithLp 2 (ℝ × E)) := by volume_tac) [μ.IsAddHaarMeasure] :
    ∃ R₀ : ℝ, HasExteriorMeasureDensity μ Ω
      ((1 / (2 * ((L : ℝ) + 2))) ^ Module.finrank ℝ (WithLp 2 (ℝ × E))) R₀ :=
  exists_scale_hasExteriorMeasureDensity_of_forall_isLipschitzDomainAtWith hbdd
    ((Set.isLipschitzDomainWith_iff Ω L).mp hΩ).2 μ

end LipschitzCharts

section EuclideanBoundaryCharts

private lemma abs_verticalCoord_le_norm_of_pos {n : ℕ} (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) : |verticalCoord y| ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
  have hsq := norm_sq_euclideanSplitJoin hn (tangentialCoord y) (verticalCoord y)
  rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
  linarith [sq_nonneg ‖tangentialCoord y‖]

/-- Every Euclidean open set $\Omega \subseteq \mathbb{R}^n$ satisfying
`HasLipschitzBoundary r₀ M Ω` satisfies uniform exterior measure density with explicit density
proportion $(2(M + 2))^{-n}$ and scale $r_0$. -/
theorem HasLipschitzBoundary.hasExteriorMeasureDensity {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : HasLipschitzBoundary r₀ M Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin n)) := by volume_tac) [μ.IsAddHaarMeasure] :
    HasExteriorMeasureDensity μ Ω ((1 / (2 * (M + 2))) ^ n) r₀ := by
  obtain ⟨hn, hr₀, hM, _, hcharts⟩ := hasLipschitzBoundary_iff.mp h
  let c : ℝ := 1 / (2 * (M + 2))
  have hc : 0 < c := by positivity
  refine ⟨pow_pos hc n, hr₀, fun x₀ hx₀ ↦ ⟨pow_pos hc n, hr₀, fun R hR₀ hR ↦ ?_⟩⟩
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts x₀ hx₀
  let q : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 (-R / 2)
  let z : EuclideanSpace ℝ (Fin n) := C.fromCoord q
  let r_R : ℝ := R / (2 * (M + 2))
  have hden_pos : 0 < 2 * (M + 2) := by positivity
  have hr_le : r_R ≤ R / 4 := by
    dsimp only [r_R]
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    nlinarith
  have hq_norm : ‖q‖ = R / 2 := by
    have hsq : ‖q‖ ^ 2 = (R / 2) ^ 2 := by
      rw [norm_sq_euclideanSplitJoin hn]; simp; ring
    nlinarith [norm_nonneg q]
  have hsub : Metric.ball z r_R ⊆ Metric.ball x₀ R \ Ω := fun w hw ↦ by
    let y : EuclideanSpace ℝ (Fin n) := C.toCoord w
    have hyq : y - q = C.rotation (w - z) := by
      have hcz : C.toCoord z = q := C.toCoord_fromCoord q
      dsimp only [y]
      rw [← hcz, C.toCoord_apply, C.toCoord_apply, ← map_sub]
      congr 1; abel
    have hyq_lt : ‖y - q‖ < r_R := by
      rw [hyq, C.rotation.norm_map, ← dist_eq_norm]
      exact mem_ball.mp hw
    have hy_lt : ‖y‖ < R := by
      calc ‖y‖ = ‖(y - q) + q‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - q‖ + ‖q‖ := norm_add_le _ _
        _ < r_R + R / 2 := by linarith
        _ ≤ R := by linarith
    have hw_ball : w ∈ Metric.ball x₀ R := by
      rw [mem_ball, dist_eq_norm, ← hcent, ← C.rotation.norm_map, ← C.toCoord_apply]
      exact hy_lt
    have htang_eq : tangentialCoord y = tangentialCoord (y - q) := by
      have hadd := tangentialCoord_add (y - q) q
      rw [sub_add_cancel, tangentialCoord_euclideanSplitJoin, add_zero] at hadd
      exact hadd
    have htang_lt : ‖tangentialCoord y‖ < r_R := by
      rw [htang_eq]
      exact (norm_tangentialCoord_le (y - q)).trans_lt hyq_lt
    have hcyl : y ∈ boundaryCylinder n r₀ M := by
      rw [mem_boundaryCylinder]
      refine ⟨htang_lt.trans_le ((hr_le.trans (by linarith)).trans hR), ?_⟩
      exact ((abs_verticalCoord_le_norm_of_pos hn y).trans_lt hy_lt).trans_le
        (hR.trans (by nlinarith))
    have hvert_eq : verticalCoord y = verticalCoord (y - q) + (-R / 2) := by
      have hadd := verticalCoord_add (y - q) q
      rw [sub_add_cancel, verticalCoord_euclideanSplitJoin hn] at hadd
      exact hadd
    have hvert_diff : |verticalCoord (y - q)| < r_R :=
      (abs_verticalCoord_le_norm_of_pos hn (y - q)).trans_lt hyq_lt
    have hprof_le : |C.profile (tangentialCoord y)| ≤ M * r_R := by
      have hd := hlip (tangentialCoord y) 0
      rw [h0, sub_zero, sub_zero] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left htang_lt.le hM.le)
    have hlt_prof : verticalCoord y < C.profile (tangentialCoord y) := by
      have h1 : verticalCoord (y - q) < r_R := (abs_lt.mp hvert_diff).2
      have h2 : -(M * r_R) ≤ C.profile (tangentialCoord y) := (abs_le.mp hprof_le).1
      have hid : r_R + (-R / 2) + M * r_R = -r_R := by
        dsimp only [r_R]; field_simp; ring
      have hr_pos : 0 < r_R := div_pos hR₀ hden_pos
      linarith
    refine ⟨hw_ball, fun hwΩ ↦ hlt_prof.not_gt ?_⟩
    have hym : y ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M :=
      ⟨(C.mem_image_toCoord).mpr (by simpa [y] using hwΩ), hcyl⟩
    rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1] at hym
    exact hym.2
  have hr_eq : r_R = c * R := by dsimp only [r_R, c]; ring
  rw [hr_eq] at hsub
  have hscale : μ.real (Metric.ball z (c * R)) = c ^ n * μ.real (Metric.ball x₀ R) := by
    simp only [Measure.real, Measure.addHaar_ball_mul_of_pos μ z hc R,
      ← Measure.addHaar_ball_center μ x₀ R, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc.le _)]
  exact hscale ▸ measureReal_mono hsub
    (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)

/-- Every open set $\Omega \subseteq \mathbb{R}^n$ with `HasLipschitzBoundary r₀ M Ω` satisfies
uniform exterior measure density for some $\theta_0 > 0$ and $R_0 > 0$. -/
theorem HasLipschitzBoundary.exists_hasExteriorMeasureDensity {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : HasLipschitzBoundary r₀ M Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin n)) := by volume_tac) [μ.IsAddHaarMeasure] :
    ∃ θ₀ R₀ : ℝ, HasExteriorMeasureDensity μ Ω θ₀ R₀ :=
  ⟨(1 / (2 * (M + 2))) ^ n, r₀, h.hasExteriorMeasureDensity μ⟩

/-- Every `IsBoundedLipschitzDomain Ω` in $\mathbb{R}^n$ satisfies uniform exterior measure
density for some $\theta_0 > 0$ and $R_0 > 0$. -/
theorem IsBoundedLipschitzDomain.exists_hasExteriorMeasureDensity {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsBoundedLipschitzDomain Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin n)) := by volume_tac) [μ.IsAddHaarMeasure] :
    ∃ θ₀ R₀ : ℝ, HasExteriorMeasureDensity μ Ω θ₀ R₀ := by
  obtain ⟨_, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp h
  exact hL.exists_hasExteriorMeasureDensity μ

/-- Every open Euclidean ball $B_r(c)$ ($r > 0$) in a nonempty finite-dimensional coordinate
Euclidean space `EuclideanSpace ℝ ι` satisfies uniform exterior measure density for some
$\theta_0 > 0$ and $R_0 > 0$. -/
theorem exists_hasExteriorMeasureDensity_ball {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r)
    (μ : Measure (EuclideanSpace ℝ ι) := by volume_tac) [μ.IsAddHaarMeasure] :
    ∃ θ₀ R₀ : ℝ, HasExteriorMeasureDensity μ (Metric.ball c r) θ₀ R₀ := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let E := EuclideanSpace ℝ {j : ι // j ≠ i₀}
  let g : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x i₀, WithLp.toLp 2 fun j : {j : ι // j ≠ i₀} ↦ x j.val)
      invFun := fun z ↦ WithLp.toLp 2 fun j : ι ↦ if h : j = i₀ then z.fst else z.snd ⟨j, h⟩
      left_inv := fun x ↦ by ext j; dsimp; split_ifs with h <;> simp [h]
      right_inv := fun z ↦ by
        apply WithLp.ofLp_injective
        refine Prod.ext (by simp) ?_
        ext j; simp [j.property]
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective
        refine Prod.ext (by simp) ?_
        ext j; rfl
      map_smul' := fun s x ↦ by
        apply WithLp.ofLp_injective
        refine Prod.ext (by simp) ?_
        ext j; rfl
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        dsimp
        simp only [sq_abs]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (x.ofLp j) ^ 2) (Finset.mem_univ i₀)]
        congr 1
        exact (Finset.sum_subtype (Finset.univ.erase i₀)
          (fun j ↦ by simp [and_comm] : ∀ j, j ∈ Finset.univ.erase i₀ ↔ j ≠ i₀)
          (fun j ↦ (x.ofLp j) ^ 2)).symm }
  have himg : g '' Metric.ball c r = Metric.ball (g c) r := g.toIsometryEquiv.image_ball c r
  have hlip_img : (g '' Metric.ball c r).IsLipschitzDomain E := by
    rw [himg]
    exact (TauCeti.isLipschitzDomainWith_ball (g c) hr one_pos).isLipschitzDomain
  have hlip : (Metric.ball c r).IsLipschitzDomain E :=
    (Set.isLipschitzDomain_image_iff g.toAffineIsometryEquiv).mp hlip_img
  exact exists_hasExteriorMeasureDensity_of_isLipschitzDomain Metric.isBounded_ball hlip μ

end EuclideanBoundaryCharts

end MeasureTheory

end
