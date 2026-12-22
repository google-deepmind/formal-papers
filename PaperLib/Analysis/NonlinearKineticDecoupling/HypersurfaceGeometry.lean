module

public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Curved Hypersurface Geometry, Cube Tilings, and Curvature Predicates

Under standard Lean axioms, geometric, measure-theoretic, and differential-calculus infrastructure
for
Bourgain–Demeter decoupling on curved hypersurface graphs $\{(x, \varphi(x)) : x \in [-1, 1]^m\}$:
closed axis-parallel cubes and their Lebesgue volumes, vertical $\delta$-neighborhoods, finite
cube tilings of `unitFreqCube` with unconditional grid constructions and cardinality bounds,
aperture-$A$ Fourier support localization, within-domain unit-cube Hessian matrices with symmetry
and ambient-derivative agreement, quantitative $C^3$ regularity, Gaussian curvature, Hessian
definiteness, nonvanishing $C^2$ univariate curves, separable phases, and elliptic/hyperbolic
paraboloid and degenerate model hypersurfaces.

## Main declarations

* Cubes, neighborhoods, tilings, and Fourier localization:
  `MeasureTheory.mem_unitFreqCube_iff_abs_le`,
  `MeasureTheory.hypersurfaceCube`, `MeasureTheory.isClosed_hypersurfaceCube`,
  `MeasureTheory.isClosed_unitFreqCube`, `MeasureTheory.convex_unitFreqCube`,
  `MeasureTheory.interior_hypersurfaceCube_eq`, `MeasureTheory.interior_unitFreqCube_eq`,
  `MeasureTheory.uniqueDiffOn_unitFreqCube`, `MeasureTheory.hypersurfaceHorizProj`,
  `MeasureTheory.hypersurfaceVerticalNbhd`, `MeasureTheory.volume_hypersurfaceCube`,
  `MeasureTheory.volume_interior_hypersurfaceCube`, `MeasureTheory.IsHypersurfaceCubeTiling`,
  `MeasureTheory.IsHypersurfaceCubeTiling.nonempty`,
  `MeasureTheory.IsHypersurfaceCubeTiling.two_div_pow_le_card`,
  `MeasureTheory.IsHypersurfaceCubeTiling.card_le_four_div_pow`,
  `MeasureTheory.hypersurfaceGridCenter`, `MeasureTheory.hypersurfaceGridTiling`,
  `MeasureTheory.isHypersurfaceCubeTiling_hypersurfaceGridTiling`,
  `MeasureTheory.exists_isHypersurfaceCubeTiling`,
  `MeasureTheory.exists_isHypersurfaceCubeTiling_fin2`,
  `MeasureTheory.exists_not_isHypersurfaceCubeTiling_fin2`,
  `MeasureTheory.IsHypersurfaceDecouplingSupported`,
  `MeasureTheory.IsHypersurfaceDecouplingSupported.mono_aperture`,
  `MeasureTheory.exists_isHypersurfaceDecouplingSupported_fin2`,
  `MeasureTheory.exists_not_isHypersurfaceDecouplingSupported_fin2`.
* Unit-cube Hessian, curvature predicates, and separable phases:
  `MeasureTheory.hypersurfaceHessianMatrix`, `MeasureTheory.hypersurfaceHessianMatrix_congr`,
  `MeasureTheory.hypersurfaceHessianMatrix_eq_of_contDiffAt`,
  `MeasureTheory.isSymm_hypersurfaceHessianMatrix_of_contDiffAt`,
  `MeasureTheory.isSymm_hypersurfaceHessianMatrix_of_contDiffOn`,
  `MeasureTheory.HasBoundedC3NormOnUnitCube`,
  `MeasureTheory.hasBoundedC3NormOnUnitCube_congr`,
  `MeasureTheory.hasBoundedC3NormOnUnitCube_iff_of_contDiffOn_isOpen`,
  `MeasureTheory.hasBoundedC3NormOnUnitCube_iff_of_contDiff`,
  `MeasureTheory.HasNonzeroGaussianCurvatureOnUnitCube`,
  `MeasureTheory.hasNonzeroGaussianCurvatureOnUnitCube_congr`,
  `MeasureTheory.hasNonzeroGaussianCurvatureOnUnitCube_fin0`,
  `MeasureTheory.HasDefiniteHessianOnUnitCube`,
  `MeasureTheory.hasDefiniteHessianOnUnitCube_congr`,
  `MeasureTheory.IsNonvanishingC2CurveOnUnitInterval`,
  `MeasureTheory.isNonvanishingC2CurveOnUnitInterval_congr`,
  `MeasureTheory.isNonvanishingC2CurveOnUnitInterval_iff_of_contDiffOn_isOpen`,
  `MeasureTheory.isNonvanishingC2CurveOnUnitInterval_iff_of_contDiff`,
  `MeasureTheory.hypersurfaceTailProj`, `MeasureTheory.hypersurfaceSeparableGraph`,
  `MeasureTheory.hypersurfaceSeparableGraph_congr`.
* Model hypersurfaces and sharpness witnesses: `MeasureTheory.hypersurfaceStdParaboloid`,
  `MeasureTheory.hypersurfaceStdParaboloid_eq_sum`,
  `MeasureTheory.hypersurfaceHessianMatrix_stdParaboloid`,
  `MeasureTheory.hasBoundedC3NormOnUnitCube_stdParaboloid`,
  `MeasureTheory.hasNonzeroGaussianCurvatureOnUnitCube_stdParaboloid`,
  `MeasureTheory.hasDefiniteHessianOnUnitCube_stdParaboloid`,
  `MeasureTheory.hypersurfaceHyperbolicParaboloid`,
  `MeasureTheory.hypersurfaceHyperbolicParaboloidFDeriv`,
  `MeasureTheory.hasBoundedC3NormOnUnitCube_hyperbolicParaboloid`,
  `MeasureTheory.hasNonzeroGaussianCurvatureOnUnitCube_hyperbolicParaboloid`,
  `MeasureTheory.not_hasDefiniteHessianOnUnitCube_hyperbolicParaboloid`,
  `MeasureTheory.exists_not_hasBoundedC3NormOnUnitCube_fin2`,
  `MeasureTheory.not_hasNonzeroGaussianCurvatureOnUnitCube_zero`,
  `MeasureTheory.exists_isNonvanishingC2CurveOnUnitInterval`,
  `MeasureTheory.exists_not_isNonvanishingC2CurveOnUnitInterval`.
-/

@[expose] public section

namespace MeasureTheory

section HypersurfaceGeometry

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap

/-- A vector $x \in \mathbb{R}^m$ belongs to the closed unit cube $[-1, 1]^m$ if and only if
$\lvert x_i \rvert \le 1$ for every coordinate $i$. -/
theorem mem_unitFreqCube_iff_abs_le {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ unitFreqCube m ↔ ∀ i : Fin m, |x i| ≤ 1 := by
  simp only [mem_unitFreqCube_iff, Set.mem_Icc, ← abs_le]

/-- Closed axis-parallel cube $Q(c, r) = \{x \in \mathbb{R}^m : \forall i,\, \lvert x_i - c_i
\rvert \le r / 2\}$ in $\mathbb{R}^m$ with center $c$ and side length $r$. -/
def hypersurfaceCube {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i - c i| ≤ r / 2}

/-- Definitional unfolding of `hypersurfaceCube`. -/
lemma hypersurfaceCube_def {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    hypersurfaceCube c r = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i - c i| ≤ r / 2} :=
  rfl

/-- Coordinatewise membership characterization for `hypersurfaceCube c r`. -/
@[simp, grind =]
lemma mem_hypersurfaceCube_iff {m : ℕ} {c x : EuclideanSpace ℝ (Fin m)} {r : ℝ} :
    x ∈ hypersurfaceCube c r ↔ ∀ i : Fin m, |x i - c i| ≤ r / 2 := Iff.rfl

/-- The closed unit cube $[-1, 1]^m$ coincides with `hypersurfaceCube 0 2`. -/
lemma unitFreqCube_eq_hypersurfaceCube (m : ℕ) : unitFreqCube m = hypersurfaceCube 0 2 := by
  ext x; rw [mem_unitFreqCube_iff_abs_le]; simp

/-- Every closed axis-parallel cube $Q(c, r)$ is closed in $\mathbb{R}^m$. -/
lemma isClosed_hypersurfaceCube {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    IsClosed (hypersurfaceCube c r) := by
  rw [show hypersurfaceCube c r = ⋂ i : Fin m,
      (fun x : EuclideanSpace ℝ (Fin m) ↦ |x i - c i|) ⁻¹' Set.Iic (r / 2) by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage
    (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const))

/-- The closed unit cube $[-1, 1]^m$ is a closed subset of $\mathbb{R}^m$. -/
theorem isClosed_unitFreqCube (m : ℕ) : IsClosed (unitFreqCube m) := by
  rw [unitFreqCube_eq_hypersurfaceCube]; exact isClosed_hypersurfaceCube 0 2

/-- The closed unit cube $[-1, 1]^m$ is a convex subset of $\mathbb{R}^m$. -/
theorem convex_unitFreqCube (m : ℕ) : Convex ℝ (unitFreqCube m) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitFreqCube_iff_abs_le] at hx hy ⊢; intro i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x i) (b * y i)
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 1 := by linarith

/-- Characterization of the Euclidean interior of `hypersurfaceCube c r`. -/
lemma interior_hypersurfaceCube_eq {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    interior (hypersurfaceCube c r) =
      {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i - c i| < r / 2} := by
  apply Set.Subset.antisymm
  · intro x hx i
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hε, hball⟩
    let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
    have he_norm : ‖(ε / 2) • e‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), PiLp.norm_single, norm_one]
      linarith
    have hpos : x + (ε / 2) • e ∈ hypersurfaceCube c r :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using he_norm)
    have hneg : x - (ε / 2) • e ∈ hypersurfaceCube c r :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using he_norm)
    have h1 := mem_hypersurfaceCube_iff.mp hpos i
    have h2 := mem_hypersurfaceCube_iff.mp hneg i
    simp only [e, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, PiLp.single_apply, ↓reduceIte, mul_one, smul_eq_mul, abs_le] at h1 h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · refine interior_maximal (fun x hx i ↦ (hx i).le) ?_
    rw [show {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i - c i| < r / 2} =
        ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ |x i - c i|) ⁻¹' Set.Iio (r / 2) by
      ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage
      (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const))

/-- Characterization of the Euclidean interior of `unitFreqCube m`. -/
lemma interior_unitFreqCube_eq (m : ℕ) :
    interior (unitFreqCube m) = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i| < 1} := by
  rw [unitFreqCube_eq_hypersurfaceCube, interior_hypersurfaceCube_eq]; ext x; simp

/-- The origin belongs to the interior of $[-1, 1]^m$. -/
lemma zero_mem_interior_unitFreqCube (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (unitFreqCube m) := by
  rw [interior_unitFreqCube_eq]; intro i; simp

/-- The closed unit cube $[-1, 1]^m$ has unique differentiability in $\mathbb{R}^m$. -/
theorem uniqueDiffOn_unitFreqCube (m : ℕ) : UniqueDiffOn ℝ (unitFreqCube m) :=
  uniqueDiffOn_convex (convex_unitFreqCube m) ⟨0, zero_mem_interior_unitFreqCube m⟩

/-- The unit cube $[-1, 1]^m$ is contained in the closure of its interior. -/
lemma subset_closure_interior_unitFreqCube (m : ℕ) :
    unitFreqCube m ⊆ closure (interior (unitFreqCube m)) := by
  rw [(convex_unitFreqCube m).closure_interior_eq_closure_of_nonempty_interior
    ⟨0, zero_mem_interior_unitFreqCube m⟩]
  exact subset_closure

/-- Continuous linear projection $\pi_{\mathrm{hor}} : \mathbb{R}^{m + 1} \to \mathbb{R}^m$
extracting the first $m$ horizontal coordinates $(\xi_0, \dots, \xi_{m - 1})$. -/
noncomputable def hypersurfaceHorizProj {m : ℕ} :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 fun i : Fin m ↦ ξ i.castSucc,
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }

/-- Coordinate formula for the horizontal projection `hypersurfaceHorizProj`. -/
@[simp, grind =]
lemma hypersurfaceHorizProj_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    hypersurfaceHorizProj ξ i = ξ i.castSucc := rfl

/-- Vertical $\delta$-neighborhood $N_\delta^\varphi(\Omega) = \{\xi \in \mathbb{R}^{m + 1} :
\pi_{\mathrm{hor}}(\xi) \in \Omega \text{ and } \lvert \xi_{m} - \varphi(\pi_{\mathrm{hor}}(\xi))
\rvert \le \delta\}$ of the graph of $\varphi$ over $\Omega \subseteq \mathbb{R}^m$. -/
def hypersurfaceVerticalNbhd {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {ξ : EuclideanSpace ℝ (Fin (m + 1)) |
    hypersurfaceHorizProj ξ ∈ Ω ∧ |ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)| ≤ δ}

/-- Definitional unfolding of `hypersurfaceVerticalNbhd`. -/
lemma hypersurfaceVerticalNbhd_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    hypersurfaceVerticalNbhd φ δ Ω = {ξ : EuclideanSpace ℝ (Fin (m + 1)) |
      hypersurfaceHorizProj ξ ∈ Ω ∧ |ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)| ≤ δ} := rfl

/-- Membership characterization for `hypersurfaceVerticalNbhd`. -/
@[simp, grind =]
lemma mem_hypersurfaceVerticalNbhd_iff {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} {δ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {ξ : EuclideanSpace ℝ (Fin (m + 1))} :
    ξ ∈ hypersurfaceVerticalNbhd φ δ Ω ↔
      hypersurfaceHorizProj ξ ∈ Ω ∧ |ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)| ≤ δ := Iff.rfl

/-- Monotonicity of `hypersurfaceVerticalNbhd` in both thickness and base domain. -/
lemma hypersurfaceVerticalNbhd_mono {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} {δ₁ δ₂ : ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin m))} (hδ : δ₁ ≤ δ₂) (hΩ : Ω₁ ⊆ Ω₂) :
    hypersurfaceVerticalNbhd φ δ₁ Ω₁ ⊆ hypersurfaceVerticalNbhd φ δ₂ Ω₂ :=
  fun _ hξ ↦ ⟨hΩ hξ.1, hξ.2.trans hδ⟩

/-- The Lebesgue volume of a closed cube $Q(c, r) \subset \mathbb{R}^m$ with $r \ge 0$ equals
$r^m$. -/
theorem volume_hypersurfaceCube {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 ≤ r) :
    volume (hypersurfaceCube c r) = ENNReal.ofReal (r ^ m) := by
  rw [← (PiLp.volume_preserving_toLp (Fin m)).measure_preimage
    (isClosed_hypersurfaceCube c r).measurableSet.nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin m → ℝ)) ⁻¹' hypersurfaceCube c r =
      Set.univ.pi fun i : Fin m ↦ Set.Icc (c i - r / 2) (c i + r / 2) := by
    ext x; simp only [Set.mem_preimage, mem_hypersurfaceCube_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc, abs_le]
    exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre, volume_pi_pi]
  simp [show ∀ i : Fin m, c i + r / 2 - (c i - r / 2) = r from fun _ ↦ by ring,
    ENNReal.ofReal_pow hr]

/-- The Lebesgue volume of the open interior $\mathrm{int}\,Q(c, r) \subset \mathbb{R}^m$ with
$r \ge 0$ equals $r^m$. -/
theorem volume_interior_hypersurfaceCube {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (interior (hypersurfaceCube c r)) = ENNReal.ofReal (r ^ m) := by
  rw [← (PiLp.volume_preserving_toLp (Fin m)).measure_preimage
    isOpen_interior.measurableSet.nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin m → ℝ)) ⁻¹' interior (hypersurfaceCube c r) =
      Set.univ.pi fun i : Fin m ↦ Set.Ioo (c i - r / 2) (c i + r / 2) := by
    ext x; rw [Set.mem_preimage, interior_hypersurfaceCube_eq]
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo, abs_lt]
    exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre, volume_pi_pi]
  simp [show ∀ i : Fin m, c i + r / 2 - (c i - r / 2) = r from fun _ ↦ by ring,
    ENNReal.ofReal_pow hr]

/-- Finite tiling of $[-1, 1]^m$ by closed axis-parallel cubes $Q(c, r)$ of side length $r > 0$
contained in $[-2, 2]^m$ with pairwise disjoint interiors. -/
def IsHypersurfaceCubeTiling (m : ℕ) (r : ℝ) (𝓣 : Finset (EuclideanSpace ℝ (Fin m))) : Prop :=
  0 < r ∧ unitFreqCube m ⊆ ⋃ c ∈ 𝓣, hypersurfaceCube c r ∧
    (∀ c ∈ 𝓣, hypersurfaceCube c r ⊆ {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| ≤ 2}) ∧
    ∀ c₁ ∈ 𝓣, ∀ c₂ ∈ 𝓣, c₁ ≠ c₂ →
      Disjoint (interior (hypersurfaceCube c₁ r)) (interior (hypersurfaceCube c₂ r))

/-- Definitional characterization of `IsHypersurfaceCubeTiling`. -/
@[grind =]
lemma isHypersurfaceCubeTiling_iff {m : ℕ} {r : ℝ} {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} :
    IsHypersurfaceCubeTiling m r 𝓣 ↔ 0 < r ∧ unitFreqCube m ⊆ ⋃ c ∈ 𝓣, hypersurfaceCube c r ∧
      (∀ c ∈ 𝓣, hypersurfaceCube c r ⊆ {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| ≤ 2}) ∧
      ∀ c₁ ∈ 𝓣, ∀ c₂ ∈ 𝓣, c₁ ≠ c₂ →
        Disjoint (interior (hypersurfaceCube c₁ r)) (interior (hypersurfaceCube c₂ r)) := Iff.rfl

/-- Every cube tiling of $[-1, 1]^m$ is nonempty. -/
theorem IsHypersurfaceCubeTiling.nonempty {m : ℕ} {r : ℝ}
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsHypersurfaceCubeTiling m r 𝓣) :
    𝓣.Nonempty := by
  rcases Set.mem_iUnion₂.mp (h𝓣.2.1 (interior_subset (zero_mem_interior_unitFreqCube m))) with
    ⟨c, hc, _⟩
  exact ⟨c, hc⟩

/-- Volume lower bound $(2 / r)^m \le \#\mathcal{T}$ for any cube tiling of $[-1, 1]^m$ at side
length $r$. -/
theorem IsHypersurfaceCubeTiling.two_div_pow_le_card {m : ℕ} {r : ℝ}
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsHypersurfaceCubeTiling m r 𝓣) :
    (2 / r) ^ m ≤ (𝓣.card : ℝ) := by
  have hr : 0 < r := h𝓣.1; have hrm : 0 < r ^ m := pow_pos hr m
  have hvol : ENNReal.ofReal ((2 : ℝ) ^ m) ≤ (𝓣.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) := by
    calc ENNReal.ofReal ((2 : ℝ) ^ m) = volume (unitFreqCube m) := by
          rw [unitFreqCube_eq_hypersurfaceCube, volume_hypersurfaceCube 0 (by positivity)]
      _ ≤ volume (⋃ c ∈ 𝓣, hypersurfaceCube c r) := measure_mono h𝓣.2.1
      _ ≤ ∑ c ∈ 𝓣, volume (hypersurfaceCube c r) := measure_biUnion_finset_le 𝓣 _
      _ = (𝓣.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) := by simp [volume_hypersurfaceCube _ hr.le]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
  exact (div_pow 2 r m).trans_le ((div_le_iff₀ hrm).mpr
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hrm.le)).mp hvol))

/-- Volume upper bound $\#\mathcal{T} \le (4 / r)^m$ for any cube tiling of $[-1, 1]^m$ at side
length $r$. -/
theorem IsHypersurfaceCubeTiling.card_le_four_div_pow {m : ℕ} {r : ℝ}
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsHypersurfaceCubeTiling m r 𝓣) :
    (𝓣.card : ℝ) ≤ (4 / r) ^ m := by
  have hr : 0 < r := h𝓣.1; have hrm : 0 < r ^ m := pow_pos hr m
  have hsub : (⋃ c ∈ 𝓣, interior (hypersurfaceCube c r)) ⊆
      hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4 :=
    Set.iUnion₂_subset fun c hc _ hx i ↦ by
      simpa [show (4 : ℝ) / 2 = 2 by norm_num] using h𝓣.2.2.1 c hc (interior_subset hx) i
  have hvol : (𝓣.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) ≤ ENNReal.ofReal ((4 : ℝ) ^ m) := by
    calc (𝓣.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) =
          ∑ c ∈ 𝓣, volume (interior (hypersurfaceCube c r)) := by
          simp [volume_interior_hypersurfaceCube _ hr.le]
      _ = volume (⋃ c ∈ 𝓣, interior (hypersurfaceCube c r)) :=
          (measure_biUnion_finset h𝓣.2.2.2 fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4) := measure_mono hsub
      _ = ENNReal.ofReal ((4 : ℝ) ^ m) := volume_hypersurfaceCube 0 (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
  rw [div_pow, le_div_iff₀ hrm]; exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol

/-- Center $-1 + (k + 1 / 2) r \in \mathbb{R}^m$ of the $k$-th grid cube of side length $r$. -/
noncomputable def hypersurfaceGridCenter {m : ℕ} (r : ℝ)
    (k : Fin m → Fin ⌈2 / r⌉₊) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ -1 + ((k i : ℝ) + 1 / 2) * r

/-- Definitional unfolding of `hypersurfaceGridCenter`. -/
lemma hypersurfaceGridCenter_def {m : ℕ} (r : ℝ) (k : Fin m → Fin ⌈2 / r⌉₊) :
    hypersurfaceGridCenter r k = WithLp.toLp 2 fun i : Fin m ↦ -1 + ((k i : ℝ) + 1 / 2) * r := rfl

/-- Coordinate formula for the grid center `hypersurfaceGridCenter`. -/
@[simp, grind =]
lemma hypersurfaceGridCenter_apply {m : ℕ} (r : ℝ) (k : Fin m → Fin ⌈2 / r⌉₊) (i : Fin m) :
    hypersurfaceGridCenter r k i = -1 + ((k i : ℝ) + 1 / 2) * r := rfl

/-- Canonical grid cube tiling of $[-1, 1]^m$ at side length $r \in (0, 1]$ with
$\lceil 2 / r \rceil^m$ centers. -/
noncomputable def hypersurfaceGridTiling (m : ℕ) (r : ℝ) :
    Finset (EuclideanSpace ℝ (Fin m)) := by
  classical exact Finset.univ.image (hypersurfaceGridCenter (m := m) r)

/-- Membership characterization for `hypersurfaceGridTiling`. -/
@[grind =]
lemma mem_hypersurfaceGridTiling_iff {m : ℕ} {r : ℝ} {c : EuclideanSpace ℝ (Fin m)} :
    c ∈ hypersurfaceGridTiling m r ↔
      ∃ k : Fin m → Fin ⌈2 / r⌉₊, hypersurfaceGridCenter r k = c := by
  classical simp [hypersurfaceGridTiling]

/-- For every dimension $m \in \mathbb{N}$ and scale $0 < r \le 1$, the grid
`hypersurfaceGridTiling` at $(m, r)$ is a valid cube tiling of $[-1, 1]^m$. -/
theorem isHypersurfaceCubeTiling_hypersurfaceGridTiling (m : ℕ) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    IsHypersurfaceCubeTiling m r (hypersurfaceGridTiling m r) := by
  let N : ℕ := ⌈2 / r⌉₊; have h2r_pos : 0 < 2 / r := by positivity
  have hN_pos : 0 < N := Nat.ceil_pos.mpr h2r_pos
  have hNr_ge : 2 ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp (Nat.le_ceil (2 / r))
  have hNr_lt : (N : ℝ) * r < 2 + r := by
    simpa [add_mul, div_mul_cancel₀ 2 hr.ne'] using
      mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one h2r_pos.le) hr
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x hx
    let k : Fin m → Fin N := fun i ↦ ⟨min (N - 1) ⌊(x i + 1) / r⌋₊, by omega⟩
    refine Set.mem_iUnion₂.mpr ⟨hypersurfaceGridCenter r k,
      mem_hypersurfaceGridTiling_iff.mpr ⟨k, rfl⟩, fun i ↦ ?_⟩
    have hxi : -1 ≤ x i ∧ x i ≤ 1 := mem_unitFreqCube_iff.mp hx i
    have hnn : 0 ≤ (x i + 1) / r := div_nonneg (by linarith) hr.le
    have hup : (x i + 1) / r ≤ (N : ℝ) := (div_le_iff₀ hr).mpr (by linarith)
    simp only [hypersurfaceGridCenter_apply, k]
    rcases lt_or_ge ⌊(x i + 1) / r⌋₊ N with hlt | hge
    · rw [min_eq_right (by omega), abs_le]
      exact ⟨by linarith [(le_div_iff₀ hr).mp (Nat.floor_le hnn)],
        by linarith [(div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((x i + 1) / r))]⟩
    · have hfl_eq : ⌊(x i + 1) / r⌋₊ = N := le_antisymm (Nat.floor_le_of_le hup) hge
      have hx_top : x i + 1 = (N : ℝ) * r :=
        (div_eq_iff hr.ne').mp (le_antisymm hup (hfl_eq ▸ Nat.floor_le hnn))
      rw [min_eq_left (by omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, abs_le]
      exact ⟨by linarith, by linarith⟩
  · intro c hc x hx i
    rcases mem_hypersurfaceGridTiling_iff.mp hc with ⟨k, rfl⟩
    have hxi := abs_le.mp (mem_hypersurfaceCube_iff.mp hx i)
    simp only [hypersurfaceGridCenter_apply] at hxi
    have hk_mul_nn : 0 ≤ (k i : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr.le
    have hk_mul_le : ((k i : ℝ) + 1) * r ≤ (N : ℝ) * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (k i).isLt) hr.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases mem_hypersurfaceGridTiling_iff.mp hc₁ with ⟨k₁, rfl⟩
    rcases mem_hypersurfaceGridTiling_iff.mp hc₂ with ⟨k₂, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hne (congr_arg _ h) : k₁ ≠ k₂)
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rw [interior_hypersurfaceCube_eq] at hx₁ hx₂
    have h1 := abs_lt.mp (hx₁ i); have h2 := abs_lt.mp (hx₂ i)
    simp only [hypersurfaceGridCenter_apply] at h1 h2
    have hdiff : 1 ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
      rcases (Fin.val_ne_of_ne hi).lt_or_gt with hlt | hgt
      · have hle : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have habs : |((k₁ i : ℝ) - (k₂ i : ℝ)) * r| < r := by
      rw [show ((k₁ i : ℝ) - (k₂ i : ℝ)) * r =
        (-1 + ((k₁ i : ℝ) + 1 / 2) * r) - (-1 + ((k₂ i : ℝ) + 1 / 2) * r) by ring, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hr] at habs
    linarith [mul_le_mul_of_nonneg_right hdiff hr.le]

/-- For every dimension $m \in \mathbb{N}$ and scale $0 < r \le 1$, there exists a finite cube
tiling of $[-1, 1]^m$ at side length $r$. -/
theorem exists_isHypersurfaceCubeTiling (m : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ 𝓣 : Finset (EuclideanSpace ℝ (Fin m)), IsHypersurfaceCubeTiling m r 𝓣 :=
  ⟨hypersurfaceGridTiling m r, isHypersurfaceCubeTiling_hypersurfaceGridTiling m hr hr1⟩

/-- Positive witness for `IsHypersurfaceCubeTiling` in dimension $2$ at scale $1 / 2$. -/
theorem exists_isHypersurfaceCubeTiling_fin2 :
    ∃ 𝓣 : Finset (EuclideanSpace ℝ (Fin 2)), IsHypersurfaceCubeTiling 2 (1 / 2) 𝓣 :=
  exists_isHypersurfaceCubeTiling 2 (by positivity) (by norm_num)

/-- Negative witness showing the empty set is not a cube tiling of $[-1, 1]^2$. -/
theorem exists_not_isHypersurfaceCubeTiling_fin2 :
    ∃ 𝓣 : Finset (EuclideanSpace ℝ (Fin 2)), ¬ IsHypersurfaceCubeTiling 2 (1 / 2) 𝓣 :=
  ⟨∅, fun h ↦ Finset.not_nonempty_empty h.nonempty⟩

/-- Aperture-$A$ Fourier support localization for a family of Schwartz pieces $\{f_c\}_{c \in
\mathcal{T}} \subset \mathcal{S}(\mathbb{R}^{m + 1}; \mathbb{C})$ over a cube tiling
$\mathcal{T}$: for every $c \in \mathcal{T}$, $\mathrm{supp}\,\widehat{f_c} \subseteq
N_{A \delta}^\varphi\bigl([-1, 1]^m \cap Q(c, A \delta^{1 / 2})\bigr)$. -/
def IsHypersurfaceDecouplingSupported {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (δ A : ℝ)
    (𝓣 : Finset (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : Prop :=
  ∀ c ∈ 𝓣, tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
    hypersurfaceVerticalNbhd φ (A * δ)
      (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ))

/-- Definitional characterization of `IsHypersurfaceDecouplingSupported`. -/
@[grind =]
lemma isHypersurfaceDecouplingSupported_iff {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {δ A : ℝ} {𝓣 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)} :
    IsHypersurfaceDecouplingSupported φ δ A 𝓣 f ↔
      ∀ c ∈ 𝓣, tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd φ (A * δ)
          (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)) := Iff.rfl

/-- Aperture monotonicity for `IsHypersurfaceDecouplingSupported` when $\delta \ge 0$ and
$A_1 \le A_2$. -/
theorem IsHypersurfaceDecouplingSupported.mono_aperture {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {δ A₁ A₂ : ℝ} {𝓣 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hδ : 0 ≤ δ) (hA : A₁ ≤ A₂) (hf : IsHypersurfaceDecouplingSupported φ δ A₁ 𝓣 f) :
    IsHypersurfaceDecouplingSupported φ δ A₂ 𝓣 f := fun c hc ↦
  (hf c hc).trans <| hypersurfaceVerticalNbhd_mono (mul_le_mul_of_nonneg_right hA hδ) <|
    Set.inter_subset_inter_right _ fun _ hx i ↦ (hx i).trans <|
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg δ)) zero_le_two

private lemma exists_hypersurfaceWitnessWavePacket (ζ : EuclideanSpace ℝ (Fin 3)) :
    ∃ W : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (𝓕 (W : EuclideanSpace ℝ (Fin 3) → ℂ)) ζ = 1 ∧
      tsupport (𝓕 (W : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆ Metric.ball ζ (1 / 8) := by
  let χ := bourgainDemeterRadialBump 3 (by positivity : (0 : ℝ) < 1 / 8)
  let Φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun w ↦ (χ w : ℂ)
  have hΦ_supp : HasCompactSupport Φ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hΦ_sm : ContDiff ℝ ∞ Φ :=
    Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞)))
  let W := bourgainDemeterWavePacket hΦ_supp hΦ_sm zero_lt_one ζ
  refine ⟨W, ?_, ?_⟩
  · rw [← SchwartzMap.fourier_coe]
    change ((𝓕 W : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ζ) = 1
    rw [bourgainDemeterWavePacket_fourier_apply hΦ_supp hΦ_sm zero_lt_one ζ ζ]
    simp [Φ, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
  · have hΦ_ts : tsupport Φ ⊆ Metric.ball 0 (1 / 8) := by
      refine (closure_minimal (fun w hw ↦ subset_tsupport _ (Complex.ofReal_ne_zero.mp hw))
        (isClosed_tsupport _)).trans ?_
      rw [χ.tsupport_eq]
      exact Metric.closedBall_subset_ball (by simp [χ])
    have hts := bourgainDemeterWavePacket_tsupport_fourier_subset hΦ_supp hΦ_sm hΦ_ts zero_lt_one ζ
    simpa [SchwartzMap.fourier_coe] using hts

/-- Nonzero Schwartz wave-packet witness satisfying `IsHypersurfaceDecouplingSupported` over
the two-dimensional paraboloid. -/
theorem exists_isHypersurfaceDecouplingSupported_fin2 :
    ∃ f : {f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) // f 0 ≠ 0},
      IsHypersurfaceDecouplingSupported (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (1 / 4) 1
        {0} f.val := by
  obtain ⟨W, hW0, hWts⟩ := exists_hypersurfaceWitnessWavePacket 0
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    have h2 : 𝓕 (W : EuclideanSpace ℝ (Fin 3) → ℂ) 0 = 0 := by simp [h0, Real.fourier_eq]
    exact one_ne_zero (hW0.symm.trans h2)
  refine ⟨⟨fun _ ↦ W, hW_ne⟩, fun c hc ξ hξ ↦ ?_⟩; rcases Finset.mem_singleton.mp hc with rfl
  have hcoord : ∀ j : Fin 3, |ξ j| ≤ 1 / 8 := fun j ↦
    (by simpa using PiLp.norm_apply_le ξ j : |ξ j| ≤ ‖ξ‖).trans
      (le_of_lt (by simpa [Metric.mem_ball] using hWts hξ))
  have hsq : ‖hypersurfaceHorizProj ξ‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 + (1 / 8 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hypersurfaceHorizProj_apply, Real.norm_eq_abs]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hcoord (Fin.castSucc 0)) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (hcoord (Fin.castSucc 1)) 2)
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  refine ⟨⟨mem_unitFreqCube_iff_abs_le.mpr fun i ↦ (hcoord i.castSucc).trans (by norm_num),
    fun i ↦ ?_⟩, ?_⟩
  · rw [one_mul, hsqrt]; simpa using (hcoord i.castSucc).trans (by norm_num)
  · have h2 := abs_le.mp (hcoord (Fin.last 2))
    rw [one_mul, abs_le]; constructor <;> linarith [sq_nonneg ‖hypersurfaceHorizProj ξ‖]

/-- Negative witness refuting `IsHypersurfaceDecouplingSupported` for an off-shell frequency
bump. -/
theorem exists_not_isHypersurfaceDecouplingSupported_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)),
      ¬ IsHypersurfaceDecouplingSupported (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (1 / 4) 1 {0} f := by
  let ζ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) 10
  obtain ⟨W, hWζ, _⟩ := exists_hypersurfaceWitnessWavePacket ζ
  refine ⟨fun _ ↦ W, fun h ↦ ?_⟩
  have hmem : ζ ∈ tsupport (𝓕 (W : EuclideanSpace ℝ (Fin 3) → ℂ)) :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hWζ]; exact one_ne_zero))
  have hnbhd := (h 0 (Finset.mem_singleton_self 0) hmem).2
  have hproj : hypersurfaceHorizProj ζ = 0 := by
    ext i; fin_cases i <;> simp [hypersurfaceHorizProj_apply, ζ]
  have hlast : ζ (Fin.last 2) = 10 := by simp [ζ]
  rw [hproj, hlast] at hnbhd; norm_num at hnbhd

end HypersurfaceGeometry

section HypersurfaceCurvature

open scoped ContDiff

/-- Hessian matrix $(D^2_{[-1, 1]^m} \varphi(x))_{i, j} = D^2_{[-1, 1]^m} \varphi(x)(e_i, e_j)$
of $\varphi : \mathbb{R}^m \to \mathbb{R}$ relative to $[-1, 1]^m$ at $x \in \mathbb{R}^m$. -/
noncomputable def hypersurfaceHessianMatrix {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- Definitional unfolding of `hypersurfaceHessianMatrix`. -/
lemma hypersurfaceHessianMatrix_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hypersurfaceHessianMatrix φ x = Matrix.of fun i j ↦
      iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := rfl

/-- Entrywise formula for the unit-cube Hessian matrix `hypersurfaceHessianMatrix`. -/
@[simp, grind =]
lemma hypersurfaceHessianMatrix_apply {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    hypersurfaceHessianMatrix φ x i j = iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := rfl

/-- Expression of `hypersurfaceHessianMatrix` via nested `fderivWithin` on $[-1, 1]^m$. -/
lemma hypersurfaceHessianMatrix_apply_eq_fderivWithin {m : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitFreqCube m) (i j : Fin m) :
    hypersurfaceHessianMatrix φ x i j =
      fderivWithin ℝ (fderivWithin ℝ φ (unitFreqCube m)) (unitFreqCube m) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  iteratedFDerivWithin_two_apply' φ (uniqueDiffOn_unitFreqCube m) hx _ _

/-- The unit-cube Hessian matrix at $x \in [-1, 1]^m$ depends only on $\varphi|_{[-1, 1]^m}$. -/
theorem hypersurfaceHessianMatrix_congr {m : ℕ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : Set.EqOn φ₁ φ₂ (unitFreqCube m)) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitFreqCube m) :
    hypersurfaceHessianMatrix φ₁ x = hypersurfaceHessianMatrix φ₂ x := by
  ext i j; simp only [hypersurfaceHessianMatrix_apply, iteratedFDerivWithin_congr h hx 2]

/-- If $\varphi$ is $C^2$ at $x \in [-1, 1]^m$, the unit-cube Hessian agrees with the ambient
second Fréchet derivative matrix. -/
theorem hypersurfaceHessianMatrix_eq_of_contDiffAt {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hφ : ContDiffAt ℝ 2 φ x) (hx : x ∈ unitFreqCube m) :
    hypersurfaceHessianMatrix φ x = Matrix.of fun i j ↦
      iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  ext i j; simp only [hypersurfaceHessianMatrix_apply, Matrix.of_apply,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_unitFreqCube m) hφ hx]

private lemma isSymm_hypersurfaceHessianMatrix_of_contDiffWithinAt {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiffWithinAt ℝ 2 φ (unitFreqCube m) x) (hx : x ∈ unitFreqCube m) :
    (hypersurfaceHessianMatrix φ x).IsSymm := by
  have hsymm := hφ.isSymmSndFDerivWithinAt (by simp) (uniqueDiffOn_unitFreqCube m)
    (subset_closure_interior_unitFreqCube m hx) hx
  ext i j; rw [Matrix.transpose_apply, hypersurfaceHessianMatrix_apply_eq_fderivWithin φ hx,
    hypersurfaceHessianMatrix_apply_eq_fderivWithin φ hx]; exact hsymm.eq _ _

/-- If $\varphi$ is $C^2$ at $x \in [-1, 1]^m$, then $D^2_{[-1, 1]^m} \varphi(x)$ is symmetric. -/
theorem isSymm_hypersurfaceHessianMatrix_of_contDiffAt {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hφ : ContDiffAt ℝ 2 φ x) (hx : x ∈ unitFreqCube m) :
    (hypersurfaceHessianMatrix φ x).IsSymm :=
  isSymm_hypersurfaceHessianMatrix_of_contDiffWithinAt hφ.contDiffWithinAt hx

/-- If $\varphi \in C^2([-1, 1]^m)$, then $D^2_{[-1, 1]^m} \varphi(x)$ is symmetric on
$[-1, 1]^m$. -/
theorem isSymm_hypersurfaceHessianMatrix_of_contDiffOn {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (unitFreqCube m)) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitFreqCube m) : (hypersurfaceHessianMatrix φ x).IsSymm :=
  isSymm_hypersurfaceHessianMatrix_of_contDiffWithinAt (hφ x hx) hx

/-- Quantitative $C^3([-1, 1]^m)$ bound of norm at most $M \ge 0$ relative to $[-1, 1]^m$. -/
def HasBoundedC3NormOnUnitCube (m : ℕ) (φ : EuclideanSpace ℝ (Fin m) → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ContDiffOn ℝ 3 φ (unitFreqCube m) ∧ ∀ x ∈ unitFreqCube m, |φ x| ≤ M ∧
    ‖fderivWithin ℝ φ (unitFreqCube m) x‖ ≤ M ∧
    ‖iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x‖ ≤ M ∧
    ‖iteratedFDerivWithin ℝ 3 φ (unitFreqCube m) x‖ ≤ M

/-- Definitional characterization of `HasBoundedC3NormOnUnitCube`. -/
@[grind =]
lemma hasBoundedC3NormOnUnitCube_iff {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M : ℝ} :
    HasBoundedC3NormOnUnitCube m φ M ↔ 0 ≤ M ∧ ContDiffOn ℝ 3 φ (unitFreqCube m) ∧
      ∀ x ∈ unitFreqCube m, |φ x| ≤ M ∧ ‖fderivWithin ℝ φ (unitFreqCube m) x‖ ≤ M ∧
        ‖iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x‖ ≤ M ∧
        ‖iteratedFDerivWithin ℝ 3 φ (unitFreqCube m) x‖ ≤ M := Iff.rfl

/-- `HasBoundedC3NormOnUnitCube` depends only on $\varphi|_{[-1, 1]^m}$. -/
theorem hasBoundedC3NormOnUnitCube_congr {m : ℕ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : Set.EqOn φ₁ φ₂ (unitFreqCube m)) {M : ℝ} :
    HasBoundedC3NormOnUnitCube m φ₁ M ↔ HasBoundedC3NormOnUnitCube m φ₂ M := by
  suffices aux : ∀ {g₁ g₂}, Set.EqOn g₁ g₂ (unitFreqCube m) →
      HasBoundedC3NormOnUnitCube m g₁ M → HasBoundedC3NormOnUnitCube m g₂ M from ⟨aux h, aux h.symm⟩
  intro g₁ g₂ heq h1; refine ⟨h1.1, h1.2.1.congr heq.symm, fun x hx ↦ ?_⟩
  rw [← heq hx, ← fderivWithin_congr heq (heq hx),
    ← iteratedFDerivWithin_congr heq hx 2, ← iteratedFDerivWithin_congr heq hx 3]
  exact h1.2.2 x hx

/-- When $\varphi \in C^3(U)$ on an open set $U \supseteq [-1, 1]^m$, `HasBoundedC3NormOnUnitCube`
reduces to ambient Fréchet derivative bounds on $[-1, 1]^m$. -/
theorem hasBoundedC3NormOnUnitCube_iff_of_contDiffOn_isOpen {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hsub : unitFreqCube m ⊆ U)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiffOn ℝ 3 φ U) {M : ℝ} :
    HasBoundedC3NormOnUnitCube m φ M ↔ 0 ≤ M ∧ ∀ x ∈ unitFreqCube m,
      |φ x| ≤ M ∧ ‖fderiv ℝ φ x‖ ≤ M ∧
        ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M := by
  have hs := uniqueDiffOn_unitFreqCube m
  rw [hasBoundedC3NormOnUnitCube_iff, and_iff_right (hφ.mono hsub)]
  refine and_congr_right' (forall₂_congr fun x hx ↦ ?_)
  have hc3 : ContDiffAt ℝ 3 φ x := hφ.contDiffAt (hU.mem_nhds (hsub hx))
  rw [(hc3.differentiableAt (by norm_num)).fderivWithin (hs x hx),
    iteratedFDerivWithin_eq_iteratedFDeriv hs (hc3.of_le (by norm_num)) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hs hc3 hx]

/-- When $\varphi \in C^3(\mathbb{R}^m)$, `HasBoundedC3NormOnUnitCube` reduces to ambient Fréchet
derivative bounds on $[-1, 1]^m$. -/
theorem hasBoundedC3NormOnUnitCube_iff_of_contDiff {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiff ℝ 3 φ) {M : ℝ} :
    HasBoundedC3NormOnUnitCube m φ M ↔ 0 ≤ M ∧ ∀ x ∈ unitFreqCube m,
      |φ x| ≤ M ∧ ‖fderiv ℝ φ x‖ ≤ M ∧
        ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M :=
  hasBoundedC3NormOnUnitCube_iff_of_contDiffOn_isOpen isOpen_univ (Set.subset_univ _) hφ.contDiffOn

/-- Quantitative Gaussian curvature bound $\lvert \det D^2_{[-1, 1]^m} \varphi(x) \rvert \ge K^{-1}$
for $K \ge 1$ across $[-1, 1]^m$. -/
def HasNonzeroGaussianCurvatureOnUnitCube (m : ℕ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ x ∈ unitFreqCube m, K⁻¹ ≤ |(hypersurfaceHessianMatrix φ x).det|

/-- Definitional characterization of `HasNonzeroGaussianCurvatureOnUnitCube`. -/
@[grind =]
lemma hasNonzeroGaussianCurvatureOnUnitCube_iff {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {K : ℝ} : HasNonzeroGaussianCurvatureOnUnitCube m φ K ↔
      1 ≤ K ∧ ∀ x ∈ unitFreqCube m, K⁻¹ ≤ |(hypersurfaceHessianMatrix φ x).det| := Iff.rfl

/-- `HasNonzeroGaussianCurvatureOnUnitCube` depends only on $\varphi|_{[-1, 1]^m}$. -/
theorem hasNonzeroGaussianCurvatureOnUnitCube_congr {m : ℕ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ} (h : Set.EqOn φ₁ φ₂ (unitFreqCube m)) {K : ℝ} :
    HasNonzeroGaussianCurvatureOnUnitCube m φ₁ K ↔
      HasNonzeroGaussianCurvatureOnUnitCube m φ₂ K :=
  and_congr_right' (forall₂_congr fun _ hx ↦ by rw [hypersurfaceHessianMatrix_congr h hx])

/-- Vacuous zero-dimensional Gaussian curvature bound $\lvert \det D^2_{[-1, 1]^0} \varphi(x)
\rvert = 1 \ge K^{-1}$ for $K \ge 1$. -/
theorem hasNonzeroGaussianCurvatureOnUnitCube_fin0 (φ : EuclideanSpace ℝ (Fin 0) → ℝ) {K : ℝ}
    (hK : 1 ≤ K) : HasNonzeroGaussianCurvatureOnUnitCube 0 φ K :=
  ⟨hK, fun _ _ ↦ by simpa using inv_le_one_of_one_le₀ hK⟩

/-- Uniform positive or negative semidefiniteness of the unit-cube Hessian matrix
$D^2_{[-1, 1]^m} \varphi(x)$ across $[-1, 1]^m$. -/
def HasDefiniteHessianOnUnitCube (m : ℕ) (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ x).PosSemidef) ∨
    ∀ x ∈ unitFreqCube m, (-hypersurfaceHessianMatrix φ x).PosSemidef

/-- Definitional characterization of `HasDefiniteHessianOnUnitCube`. -/
@[grind =]
lemma hasDefiniteHessianOnUnitCube_iff {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} :
    HasDefiniteHessianOnUnitCube m φ ↔
      (∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ x).PosSemidef) ∨
        ∀ x ∈ unitFreqCube m, (-hypersurfaceHessianMatrix φ x).PosSemidef := Iff.rfl

/-- `HasDefiniteHessianOnUnitCube` depends only on $\varphi|_{[-1, 1]^m}$. -/
theorem hasDefiniteHessianOnUnitCube_congr {m : ℕ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : Set.EqOn φ₁ φ₂ (unitFreqCube m)) :
    HasDefiniteHessianOnUnitCube m φ₁ ↔ HasDefiniteHessianOnUnitCube m φ₂ :=
  or_congr (forall₂_congr fun _ hx ↦ by rw [hypersurfaceHessianMatrix_congr h hx])
    (forall₂_congr fun _ hx ↦ by rw [hypersurfaceHessianMatrix_congr h hx])

/-- Quantitative $C^2([-1, 1])$ regularity and curvature bound $c_\eta \le \lvert \eta'' \rvert
\le M$ relative to $[-1, 1]$. -/
def IsNonvanishingC2CurveOnUnitInterval (η : ℝ → ℝ) (M c_eta : ℝ) : Prop :=
  0 ≤ M ∧ 0 < c_eta ∧ ContDiffOn ℝ 2 η (Set.Icc (-1) 1) ∧ ∀ t ∈ Set.Icc (-1) 1,
    |η t| ≤ M ∧ |derivWithin η (Set.Icc (-1) 1) t| ≤ M ∧
      c_eta ≤ |iteratedDerivWithin 2 η (Set.Icc (-1) 1) t| ∧
      |iteratedDerivWithin 2 η (Set.Icc (-1) 1) t| ≤ M

/-- Definitional characterization of `IsNonvanishingC2CurveOnUnitInterval`. -/
@[grind =]
lemma isNonvanishingC2CurveOnUnitInterval_iff {η : ℝ → ℝ} {M c_eta : ℝ} :
    IsNonvanishingC2CurveOnUnitInterval η M c_eta ↔
      0 ≤ M ∧ 0 < c_eta ∧ ContDiffOn ℝ 2 η (Set.Icc (-1) 1) ∧ ∀ t ∈ Set.Icc (-1) 1,
        |η t| ≤ M ∧ |derivWithin η (Set.Icc (-1) 1) t| ≤ M ∧
          c_eta ≤ |iteratedDerivWithin 2 η (Set.Icc (-1) 1) t| ∧
          |iteratedDerivWithin 2 η (Set.Icc (-1) 1) t| ≤ M := Iff.rfl

/-- `IsNonvanishingC2CurveOnUnitInterval` depends only on $\eta|_{[-1, 1]}$. -/
theorem isNonvanishingC2CurveOnUnitInterval_congr {η₁ η₂ : ℝ → ℝ}
    (h : Set.EqOn η₁ η₂ (Set.Icc (-1) 1)) {M c_eta : ℝ} :
    IsNonvanishingC2CurveOnUnitInterval η₁ M c_eta ↔
      IsNonvanishingC2CurveOnUnitInterval η₂ M c_eta := by
  suffices aux : ∀ {g₁ g₂}, Set.EqOn g₁ g₂ (Set.Icc (-1) 1) →
      IsNonvanishingC2CurveOnUnitInterval g₁ M c_eta →
      IsNonvanishingC2CurveOnUnitInterval g₂ M c_eta from ⟨aux h, aux h.symm⟩
  intro g₁ g₂ heq h1; refine ⟨h1.1, h1.2.1, h1.2.2.1.congr heq.symm, fun t ht ↦ ?_⟩
  rw [← heq ht, ← derivWithin_congr heq (heq ht), ← iteratedDerivWithin_congr heq ht]
  exact h1.2.2.2 t ht

/-- When $\eta \in C^2(U)$ on an open set $U \supseteq [-1, 1]$,
`IsNonvanishingC2CurveOnUnitInterval` reduces to ambient scalar derivatives on $[-1, 1]$. -/
theorem isNonvanishingC2CurveOnUnitInterval_iff_of_contDiffOn_isOpen {U : Set ℝ} (hU : IsOpen U)
    (hsub : Set.Icc (-1) 1 ⊆ U) {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η U) {M c_eta : ℝ} :
    IsNonvanishingC2CurveOnUnitInterval η M c_eta ↔ 0 ≤ M ∧ 0 < c_eta ∧ ∀ t ∈ Set.Icc (-1) 1,
      |η t| ≤ M ∧ |deriv η t| ≤ M ∧ c_eta ≤ |iteratedDeriv 2 η t| ∧ |iteratedDeriv 2 η t| ≤ M := by
  have hs : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  rw [isNonvanishingC2CurveOnUnitInterval_iff]
  refine and_congr_right' (and_congr_right' ?_)
  rw [and_iff_right (hη.mono hsub)]; refine forall₂_congr fun t ht ↦ ?_
  have hc2 : ContDiffAt ℝ 2 η t := hη.contDiffAt (hU.mem_nhds (hsub ht))
  rw [(hc2.differentiableAt (by norm_num)).derivWithin (hs t ht),
    iteratedDerivWithin_eq_iteratedDeriv hs hc2 ht]

/-- When $\eta \in C^2(\mathbb{R})$, `IsNonvanishingC2CurveOnUnitInterval` reduces to ambient
scalar derivatives on $[-1, 1]$. -/
theorem isNonvanishingC2CurveOnUnitInterval_iff_of_contDiff {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    {M c_eta : ℝ} :
    IsNonvanishingC2CurveOnUnitInterval η M c_eta ↔ 0 ≤ M ∧ 0 < c_eta ∧ ∀ t ∈ Set.Icc (-1) 1,
      |η t| ≤ M ∧ |deriv η t| ≤ M ∧ c_eta ≤ |iteratedDeriv 2 η t| ∧ |iteratedDeriv 2 η t| ≤ M :=
  isNonvanishingC2CurveOnUnitInterval_iff_of_contDiffOn_isOpen isOpen_univ (Set.subset_univ _)
    hη.contDiffOn

/-- Continuous linear tail projection $\mathbb{R}^{k + 1} \to \mathbb{R}^k$ extracting the last
$k$ coordinates $(x_1, \dots, x_k)$. -/
noncomputable def hypersurfaceTailProj {k : ℕ} :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin k ↦ x i.succ,
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }

/-- Coordinate formula for the tail projection `hypersurfaceTailProj`. -/
@[simp, grind =]
lemma hypersurfaceTailProj_apply {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin k) :
    hypersurfaceTailProj x i = x i.succ := rfl

/-- Separable hypersurface phase $\varphi(x_0, x') = \eta(x_0) + \psi(x')$ on
$\mathbb{R}^{k + 1}$. -/
noncomputable def hypersurfaceSeparableGraph {k : ℕ} (η : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (x : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  η (x 0) + ψ (hypersurfaceTailProj x)

/-- Definitional unfolding of `hypersurfaceSeparableGraph`. -/
lemma hypersurfaceSeparableGraph_def {k : ℕ} (η : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    hypersurfaceSeparableGraph η ψ x = η (x 0) + ψ (hypersurfaceTailProj x) := rfl

/-- Pointwise evaluation formula for `hypersurfaceSeparableGraph`. -/
@[simp, grind =]
lemma hypersurfaceSeparableGraph_apply {k : ℕ} (η : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    hypersurfaceSeparableGraph η ψ x = η (x 0) + ψ (hypersurfaceTailProj x) := rfl

/-- `hypersurfaceTailProj` maps $[-1, 1]^{k + 1}$ into $[-1, 1]^k$. -/
lemma hypersurfaceTailProj_mem_unitFreqCube {k : ℕ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hx : x ∈ unitFreqCube (k + 1)) : hypersurfaceTailProj x ∈ unitFreqCube k :=
  mem_unitFreqCube_iff.mpr fun i ↦ mem_unitFreqCube_iff.mp hx i.succ

/-- `hypersurfaceSeparableGraph` on $[-1, 1]^{k + 1}$ depends only on $\eta|_{[-1, 1]}$ and
$\psi|_{[-1, 1]^k}$. -/
theorem hypersurfaceSeparableGraph_congr {k : ℕ} {η₁ η₂ : ℝ → ℝ}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin k) → ℝ} (hη : Set.EqOn η₁ η₂ (Set.Icc (-1) 1))
    (hψ : Set.EqOn ψ₁ ψ₂ (unitFreqCube k)) :
    Set.EqOn (hypersurfaceSeparableGraph η₁ ψ₁) (hypersurfaceSeparableGraph η₂ ψ₂)
      (unitFreqCube (k + 1)) := fun x hx ↦ by
  simp [hη (mem_unitFreqCube_iff.mp hx 0), hψ (hypersurfaceTailProj_mem_unitFreqCube hx)]

/-- Hessian matrix formula when the first derivative is a continuous linear map `G`. -/
lemma hypersurfaceHessianMatrix_of_hasFDerivAt_clm {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hG : ∀ y, HasFDerivAt φ (G y) y) (hφ : ContDiffAt ℝ 2 φ x)
    (hx : x ∈ unitFreqCube m) : hypersurfaceHessianMatrix φ x =
      Matrix.of fun i j ↦ G (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hfd : fderiv ℝ φ = G := by ext y v; exact DFunLike.congr_fun (hG y).fderiv v
  rw [hypersurfaceHessianMatrix_eq_of_contDiffAt hφ hx]; ext i j
  rw [Matrix.of_apply, Matrix.of_apply, ← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_two_apply' φ uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, fderivWithin_univ, hfd, G.fderiv]

private lemma norm_iteratedFDeriv_two_of_hasFDerivAt_clm {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hG : ∀ y, HasFDerivAt φ (G y) y) (x : EuclideanSpace ℝ (Fin m)) :
    ‖iteratedFDeriv ℝ 2 φ x‖ = ‖G‖ := by
  have hfd : fderiv ℝ φ = G := by ext y v; exact DFunLike.congr_fun (hG y).fderiv v
  rw [← iteratedFDerivWithin_univ,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x), fderivWithin_univ,
    hfd, ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, norm_iteratedFDerivWithin_zero, G.fderiv]

private lemma norm_iteratedFDeriv_three_of_hasFDerivAt_clm {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hG : ∀ y, HasFDerivAt φ (G y) y) (x : EuclideanSpace ℝ (Fin m)) :
    ‖iteratedFDeriv ℝ 3 φ x‖ = 0 := by
  have hfd : fderiv ℝ φ = G := by ext y v; exact DFunLike.congr_fun (hG y).fderiv v
  have hfd2 : fderiv ℝ (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) =
      fun _ ↦ G := by ext y v w; exact DFunLike.congr_fun (DFunLike.congr_fun G.fderiv v) w
  rw [← iteratedFDerivWithin_univ,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x), fderivWithin_univ,
    hfd, ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x),
    fderivWithin_univ, hfd2,
    ← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_univ (Set.mem_univ x), fderivWithin_univ,
    norm_iteratedFDerivWithin_zero, fderiv_const_apply, norm_zero]

/-- Standard elliptic paraboloid phase $\varphi_{\mathrm{std}}(x) = \frac{1}{2} \lVert x \rVert^2$
on $\mathbb{R}^m$. -/
noncomputable def hypersurfaceStdParaboloid (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `hypersurfaceStdParaboloid`. -/
lemma hypersurfaceStdParaboloid_def (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hypersurfaceStdParaboloid m x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `hypersurfaceStdParaboloid`. -/
@[simp, grind =]
lemma hypersurfaceStdParaboloid_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hypersurfaceStdParaboloid m x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- Coordinate expansion $\varphi_{\mathrm{std}}(x) = \frac{1}{2} \sum_{i = 1}^m x_i^2$ of the
standard elliptic paraboloid. -/
theorem hypersurfaceStdParaboloid_eq_sum (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hypersurfaceStdParaboloid m x = (1 / 2 : ℝ) * ∑ i : Fin m, (x i) ^ 2 := by
  rw [hypersurfaceStdParaboloid_apply, EuclideanSpace.norm_sq_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Fréchet derivative of `hypersurfaceStdParaboloid` at $x$ is `innerSL ℝ x`. -/
lemma hasFDerivAt_hypersurfaceStdParaboloid (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (hypersurfaceStdParaboloid m) (innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  rwa [two_smul, smul_add, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul] at h

/-- The unit-cube Hessian matrix of $\varphi_{\mathrm{std}}(x) = \frac{1}{2} \lVert x \rVert^2$ is
the $m \times m$ identity matrix at every point $x \in [-1, 1]^m$. -/
theorem hypersurfaceHessianMatrix_stdParaboloid (m : ℕ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitFreqCube m) :
    hypersurfaceHessianMatrix (hypersurfaceStdParaboloid m) x = 1 := by
  have hsm : ContDiff ℝ ∞ (hypersurfaceStdParaboloid m) := contDiff_const.mul (contDiff_norm_sq ℝ)
  rw [hypersurfaceHessianMatrix_of_hasFDerivAt_clm (hasFDerivAt_hypersurfaceStdParaboloid m)
    ((hsm.of_le (by simp)).contDiffAt) hx]
  ext i j; rw [Matrix.of_apply, Matrix.one_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right]; simp [PiLp.single_apply, eq_comm]

/-- The standard elliptic paraboloid $\varphi_{\mathrm{std}}$ satisfies bounded $C^3$ norm on
$[-1, 1]^m$ with bound $m + 1$. -/
theorem hasBoundedC3NormOnUnitCube_stdParaboloid (m : ℕ) :
    HasBoundedC3NormOnUnitCube m (hypersurfaceStdParaboloid m) ((m : ℝ) + 1) := by
  have hsm : ContDiff ℝ ∞ (hypersurfaceStdParaboloid m) := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hG_le : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm u v
  rw [hasBoundedC3NormOnUnitCube_iff_of_contDiff (hsm.of_le (by simp))]
  refine ⟨by positivity, fun x hx ↦ ?_⟩
  have hx' := mem_unitFreqCube_iff_abs_le.mp hx
  have hnorm_sq : ‖x‖ ^ 2 ≤ (m : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
      rw [Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (hx' i)).trans_eq (by simp)
  have hnorm : ‖x‖ ≤ (m : ℝ) + 1 := nonneg_le_nonneg_of_sq_le_sq (by positivity)
    (by simpa [sq] using
      (by nlinarith [Nat.cast_nonneg (α := ℝ) m] : ‖x‖ ^ 2 ≤ ((m : ℝ) + 1) ^ 2))
  refine ⟨by rw [hypersurfaceStdParaboloid_apply, abs_of_nonneg (by positivity)]; linarith, ?_,
    by rw [norm_iteratedFDeriv_two_of_hasFDerivAt_clm (hasFDerivAt_hypersurfaceStdParaboloid m) x]
       linarith [Nat.cast_nonneg (α := ℝ) m],
    by rw [norm_iteratedFDeriv_three_of_hasFDerivAt_clm
         (hasFDerivAt_hypersurfaceStdParaboloid m) x]; positivity⟩
  rw [(hasFDerivAt_hypersurfaceStdParaboloid m x).fderiv]
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (by simpa using mul_le_mul hG_le hnorm (norm_nonneg x) zero_le_one)

/-- The standard elliptic paraboloid $\varphi_{\mathrm{std}}$ has Gaussian curvature $1 \ge 1^{-1}$
throughout $[-1, 1]^m$. -/
theorem hasNonzeroGaussianCurvatureOnUnitCube_stdParaboloid (m : ℕ) :
    HasNonzeroGaussianCurvatureOnUnitCube m (hypersurfaceStdParaboloid m) 1 :=
  ⟨le_rfl, fun _ hx ↦ by simp [hypersurfaceHessianMatrix_stdParaboloid m hx]⟩

/-- The standard elliptic paraboloid $\varphi_{\mathrm{std}}$ has positive semidefinite Hessian
throughout $[-1, 1]^m$. -/
theorem hasDefiniteHessianOnUnitCube_stdParaboloid (m : ℕ) :
    HasDefiniteHessianOnUnitCube m (hypersurfaceStdParaboloid m) :=
  Or.inl fun _ hx ↦ by
    rw [hypersurfaceHessianMatrix_stdParaboloid m hx]
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun v ↦ by
      simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Hyperbolic paraboloid phase $\varphi_{\mathrm{hyp}}(x_0, x_1) = x_0 x_1$ on $\mathbb{R}^2$. -/
noncomputable def hypersurfaceHyperbolicParaboloid (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * x 1

/-- Definitional unfolding of `hypersurfaceHyperbolicParaboloid`. -/
lemma hypersurfaceHyperbolicParaboloid_def (x : EuclideanSpace ℝ (Fin 2)) :
    hypersurfaceHyperbolicParaboloid x = x 0 * x 1 := rfl

/-- Pointwise evaluation formula for `hypersurfaceHyperbolicParaboloid`. -/
@[simp, grind =]
lemma hypersurfaceHyperbolicParaboloid_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hypersurfaceHyperbolicParaboloid x = x 0 * x 1 := rfl

/-- Continuous linear derivative operator $x \mapsto (v \mapsto x_1 v_0 + x_0 v_1)$ of the
hyperbolic paraboloid $\varphi_{\mathrm{hyp}}(x_0, x_1) = x_0 x_1$ on $\mathbb{R}^2$. -/
noncomputable def hypersurfaceHyperbolicParaboloidFDeriv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single 1 1)).smulRight (innerSL ℝ (EuclideanSpace.single 0 1)) +
    (innerSL ℝ (EuclideanSpace.single 0 1)).smulRight (innerSL ℝ (EuclideanSpace.single 1 1))

/-- Pointwise evaluation formula for `hypersurfaceHyperbolicParaboloidFDeriv`. -/
@[simp, grind =]
lemma hypersurfaceHyperbolicParaboloidFDeriv_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    hypersurfaceHyperbolicParaboloidFDeriv x v = x 1 * v 0 + x 0 * v 1 := by
  simp [hypersurfaceHyperbolicParaboloidFDeriv, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.inner_single_left]

/-- Fréchet derivative of `hypersurfaceHyperbolicParaboloid`. -/
lemma hasFDerivAt_hypersurfaceHyperbolicParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt hypersurfaceHyperbolicParaboloid
      (hypersurfaceHyperbolicParaboloidFDeriv x) x := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 1)
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 1 1)
  rw [show hypersurfaceHyperbolicParaboloid = fun y ↦ L0 y * L1 y by
    ext y; simp [L0, L1, EuclideanSpace.inner_single_left]]
  convert (L0.hasFDerivAt (x := x)).mul (L1.hasFDerivAt (x := x)) using 1
  ext v; simp [L0, L1, EuclideanSpace.inner_single_left, add_comm]

/-- Smoothness of `hypersurfaceHyperbolicParaboloid` on $\mathbb{R}^2$. -/
lemma contDiff_hypersurfaceHyperbolicParaboloid :
    ContDiff ℝ ∞ hypersurfaceHyperbolicParaboloid := by
  rw [show hypersurfaceHyperbolicParaboloid = fun y ↦
      innerSL ℝ (EuclideanSpace.single 0 1) y * innerSL ℝ (EuclideanSpace.single 1 1) y by
    ext y; simp [EuclideanSpace.inner_single_left]]
  exact (innerSL ℝ _).contDiff.mul (innerSL ℝ _).contDiff

/-- Unit-cube Hessian matrix of `hypersurfaceHyperbolicParaboloid`. -/
lemma hypersurfaceHessianMatrix_hyperbolicParaboloid {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitFreqCube 2) :
    hypersurfaceHessianMatrix hypersurfaceHyperbolicParaboloid x =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := by
  rw [hypersurfaceHessianMatrix_of_hasFDerivAt_clm hasFDerivAt_hypersurfaceHyperbolicParaboloid
    ((contDiff_hypersurfaceHyperbolicParaboloid.of_le (by simp)).contDiffAt) hx]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PiLp.single_apply]

/-- The hyperbolic paraboloid $\varphi_{\mathrm{hyp}}(x_0, x_1) = x_0 x_1$ satisfies bounded $C^3$
norm on $[-1, 1]^2$ with bound $2$. -/
theorem hasBoundedC3NormOnUnitCube_hyperbolicParaboloid :
    HasBoundedC3NormOnUnitCube 2 hypersurfaceHyperbolicParaboloid 2 := by
  have hcoord : ∀ (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |w i| ≤ ‖w‖ := fun w i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  have hG_le : ‖hypersurfaceHyperbolicParaboloidFDeriv‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (norm_nonneg u)) fun v ↦ by
        rw [hypersurfaceHyperbolicParaboloidFDeriv_apply, Real.norm_eq_abs]
        calc |u 1 * v 0 + u 0 * v 1| ≤ |u 1| * |v 0| + |u 0| * |v 1| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add
              (mul_le_mul (hcoord u 1) (hcoord v 0) (abs_nonneg _) (norm_nonneg u))
              (mul_le_mul (hcoord u 0) (hcoord v 1) (abs_nonneg _) (norm_nonneg u))
          _ = 2 * ‖u‖ * ‖v‖ := by ring
  rw [hasBoundedC3NormOnUnitCube_iff_of_contDiff
    (contDiff_hypersurfaceHyperbolicParaboloid.of_le (by simp))]
  refine ⟨zero_le_two, fun x hx ↦ ?_⟩
  have hx' := mem_unitFreqCube_iff_abs_le.mp hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hypersurfaceHyperbolicParaboloid_apply, abs_mul]
    exact (mul_le_mul (hx' 0) (hx' 1) (abs_nonneg _) zero_le_one).trans (by norm_num)
  · rw [(hasFDerivAt_hypersurfaceHyperbolicParaboloid x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
    rw [hypersurfaceHyperbolicParaboloidFDeriv_apply, Real.norm_eq_abs]
    calc |x 1 * v 0 + x 0 * v 1| ≤ |x 1| * |v 0| + |x 0| * |v 1| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := add_le_add
          (mul_le_mul (hx' 1) (hcoord v 0) (abs_nonneg _) zero_le_one)
          (mul_le_mul (hx' 0) (hcoord v 1) (abs_nonneg _) zero_le_one)
      _ = 2 * ‖v‖ := by ring
  · rw [norm_iteratedFDeriv_two_of_hasFDerivAt_clm hasFDerivAt_hypersurfaceHyperbolicParaboloid x]
    exact hG_le
  · rw [norm_iteratedFDeriv_three_of_hasFDerivAt_clm
      hasFDerivAt_hypersurfaceHyperbolicParaboloid x]; norm_num

/-- The hyperbolic paraboloid $\varphi_{\mathrm{hyp}}(x_0, x_1) = x_0 x_1$ has nonvanishing
Gaussian curvature $\lvert \det D^2_{[-1, 1]^2} \varphi_{\mathrm{hyp}}(x) \rvert = 1$ on
$[-1, 1]^2$. -/
theorem hasNonzeroGaussianCurvatureOnUnitCube_hyperbolicParaboloid :
    HasNonzeroGaussianCurvatureOnUnitCube 2 hypersurfaceHyperbolicParaboloid 1 := by
  refine ⟨le_rfl, fun x hx ↦ ?_⟩
  rw [hypersurfaceHessianMatrix_hyperbolicParaboloid hx, Matrix.det_fin_two]; norm_num

/-- The hyperbolic paraboloid $\varphi_{\mathrm{hyp}}(x_0, x_1) = x_0 x_1$ has indefinite Hessian
on $[-1, 1]^2$. -/
theorem not_hasDefiniteHessianOnUnitCube_hyperbolicParaboloid :
    ¬ HasDefiniteHessianOnUnitCube 2 hypersurfaceHyperbolicParaboloid := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitFreqCube 2 :=
    interior_subset (zero_mem_interior_unitFreqCube 2)
  rintro (hpos | hneg)
  · have hq := (hpos 0 h0).dotProduct_mulVec_nonneg ![1, -1]
    rw [hypersurfaceHessianMatrix_hyperbolicParaboloid h0] at hq
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec] at hq; linarith
  · have hq := (hneg 0 h0).dotProduct_mulVec_nonneg ![1, 1]
    rw [hypersurfaceHessianMatrix_hyperbolicParaboloid h0] at hq
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec] at hq; linarith

/-- Negative witness refuting `HasBoundedC3NormOnUnitCube` when the uniform norm exceeds $M$. -/
theorem exists_not_hasBoundedC3NormOnUnitCube_fin2 :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ¬ HasBoundedC3NormOnUnitCube 2 φ 1 := by
  refine ⟨fun _ ↦ 2, fun h ↦ ?_⟩
  have hval := (h.2.2 0 (interior_subset (zero_mem_interior_unitFreqCube 2))).1
  norm_num at hval

/-- Flat-phase refutation: for $m \ge 1$, the identically zero phase fails nonvanishing
Gaussian curvature for every $K$. -/
theorem not_hasNonzeroGaussianCurvatureOnUnitCube_zero {m : ℕ} (hm : 1 ≤ m) (K : ℝ) :
    ¬ HasNonzeroGaussianCurvatureOnUnitCube m 0 K := by
  rcases m with _ | k
  · omega
  · rintro ⟨hK, hdet⟩
    have hd := hdet 0 (interior_subset (zero_mem_interior_unitFreqCube (k + 1)))
    have hmat : hypersurfaceHessianMatrix (0 : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) 0 = 0 := by
      ext i j; simp
    rw [hmat, Matrix.det_zero, abs_zero] at hd; linarith [inv_pos.mpr (zero_lt_one.trans_le hK)]

/-- Nonzero quadratic curve $\eta(t) = \frac{1}{2} t^2$ witnessing
`IsNonvanishingC2CurveOnUnitInterval` on $[-1, 1]$. -/
theorem exists_isNonvanishingC2CurveOnUnitInterval :
    ∃ η : {η : ℝ → ℝ // η ≠ 0}, IsNonvanishingC2CurveOnUnitInterval η.val 1 1 := by
  let η : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
  have hne : η ≠ 0 := fun h0 ↦ by have h1 := congr_fun h0 1; norm_num [η] at h1
  have hsm : ContDiff ℝ 2 η := contDiff_const.mul (contDiff_fun_id.pow 2)
  have hd1 : deriv η = id := by ext t; simp [η]
  have hd2 : iteratedDeriv 2 η = fun _ ↦ 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext t; exact deriv_id t
  refine ⟨⟨η, hne⟩, (isNonvanishingC2CurveOnUnitInterval_iff_of_contDiff hsm).mpr
    ⟨zero_le_one, zero_lt_one, fun t ht ↦ ?_⟩⟩
  have habs : |t| ≤ 1 := abs_le.mpr ht
  refine ⟨by simp only [η, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow,
    sq_abs]; linarith [show t ^ 2 ≤ 1 by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg t) habs],
    by rwa [hd1], by rw [hd2, abs_one], by rw [hd2, abs_one]⟩

/-- Inflection curve $\eta(t) = t^3$ refuting `IsNonvanishingC2CurveOnUnitInterval` at $t =
0$. -/
theorem exists_not_isNonvanishingC2CurveOnUnitInterval :
    ∃ η : ℝ → ℝ, ¬ IsNonvanishingC2CurveOnUnitInterval η 3 1 := by
  let η : ℝ → ℝ := fun t ↦ t ^ 3
  have hsm : ContDiff ℝ 2 η := contDiff_fun_id.pow 3
  refine ⟨η, fun h ↦ ?_⟩
  rw [isNonvanishingC2CurveOnUnitInterval_iff_of_contDiff hsm] at h
  have hc := (h.2.2 0 ⟨by norm_num, by norm_num⟩).2.2.1
  have hd1 : deriv η = fun t ↦ 3 * t ^ 2 := by ext t; simp [η]
  have hd2 : iteratedDeriv 2 η 0 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp
  rw [hd2, abs_zero] at hc; linarith

end HypersurfaceCurvature

end MeasureTheory
