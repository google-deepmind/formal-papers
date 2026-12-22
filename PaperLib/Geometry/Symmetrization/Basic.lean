module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Euclidean.DirectionalCone
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Convex.ConvexJoin
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Moment

/-!
# Orthogonal Hyperplane Reflections, Minkowski Symmetrization, and Steiner Symmetrization

Foundations of orthogonal hyperplane reflections, geometric functionals (`meanRadius`,
`centeredSupportFun`, `circumradius`, `volumeRadius`, `momentOfInertia`), Minkowski symmetrization,
closed convex Steiner symmetrization, and iterated symmetrization on real inner product spaces and
Mathlib's `ConvexBody E`.

## Main declarations

- `EuclideanGeometry.orthReflection`: orthogonal reflection across `(ℝ ∙ u)ᗮ` as `E ≃ₗᵢ[ℝ] E`
  (requiring no `[CompleteSpace E]`), with explicit formula, involution, orthogonality,
  inner-product symmetry, and volume preservation.
- `ConvexBody.meanRadius`, `ConvexBody.centeredSupportFun`, `ConvexBody.circumradius`,
  `ConvexBody.volumeRadius`, `ConvexBody.momentOfInertia`: mean radius against
  `TauCeti.Probability.uniformSphereMeasure`, centered support function, circumradius, volume
  radius, and second moment of inertia for convex bodies.
- `Set.minkowskiSymmetral`, `ConvexBody.minkowskiSymmetral`: Minkowski (Blaschke) symmetrization
  `(1 / 2) • (K + orthReflection u '' K)`, support-function averaging, mean-radius invariance,
  circumradius contraction, and Brunn–Minkowski volume increase.
- `Set.steinerLineSection`, `Set.steinerSymmetral`, `ConvexBody.steinerSymmetral`: closed convex
  Steiner symmetrization, midpoint characterization (`Set.mem_steinerSymmetral_iff_midpoint`),
  comparison with Minkowski symmetrization (`ConvexBody.steinerSymmetral_le_minkowskiSymmetral`),
  hyperplane collapse (`ConvexBody.steinerSymmetral_eq_orthComplProj_of_subset_orthogonal`),
  a.e. bridge to `TauCeti.steinerSymmetrization`, volume invariance, moment-of-inertia decrease,
  and a 2D strict mean-radius decrease witness
  (`ConvexBody.exists_convexBody_meanRadius_steinerSymmetral_lt`).
- `ConvexBody.iteratedSteinerSymmetral`, `ConvexBody.iteratedMinkowskiSymmetral`: iterated
  Steiner and Minkowski symmetrization sequences with comparison, volume, and mean-radius laws.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise symmDiff

/-! ### Orthogonal hyperplane reflection -/

namespace EuclideanGeometry

section OrthReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal reflection across the hyperplane `(ℝ ∙ u)ᗮ` in a real inner product space `E`,
defined without completeness as the composite of reflection across `ℝ ∙ u` with negation. -/
noncomputable def orthReflection (u : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.reflection (ℝ ∙ u)).trans (LinearIsometryEquiv.neg ℝ)

theorem orthReflection_def (u : E) :
    orthReflection u = (Submodule.reflection (ℝ ∙ u)).trans (LinearIsometryEquiv.neg ℝ) := rfl

@[grind =]
theorem orthReflection_apply (u x : E) :
    orthReflection u x = x - (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u := by
  rw [orthReflection_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
    Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq]
  dsimp only
  rw [neg_sub, show (2 : ℕ) • ((⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u) = (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u by
    rw [two_nsmul, ← add_smul, ← two_mul, mul_div_assoc]]

/-- Reflection across `(ℝ ∙ u)ᗮ` for a unit vector `u` (`‖u‖ = 1`). -/
theorem orthReflection_apply_of_norm_eq_one {u : E} (hu : ‖u‖ = 1) (x : E) :
    orthReflection u x = x - (2 * ⟪u, x⟫_ℝ) • u := by
  rw [orthReflection_apply, hu, one_pow, div_one]

@[simp, grind =]
theorem orthReflection_zero : orthReflection (0 : E) = LinearIsometryEquiv.refl ℝ E := by
  ext x; simp [orthReflection_apply]

@[simp, grind =]
theorem orthReflection_neg (u : E) : orthReflection (-u) = orthReflection u := by
  ext x
  simp only [orthReflection_apply, inner_neg_left, norm_neg, mul_neg, neg_div, neg_smul,
    smul_neg, neg_neg]

/-- Rescaling the normal vector by a nonzero scalar leaves `orthReflection` unchanged. -/
theorem orthReflection_smul_left {c : ℝ} (hc : c ≠ 0) (u : E) :
    orthReflection (c • u) = orthReflection u := by
  ext x
  rw [orthReflection_apply, orthReflection_apply, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 2
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  calc 2 * (c * ⟪u, x⟫_ℝ) / (c ^ 2 * ‖u‖ ^ 2) * c
      = (c ^ 2 * (2 * ⟪u, x⟫_ℝ)) / (c ^ 2 * ‖u‖ ^ 2) := by ring
    _ = 2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2 := mul_div_mul_left _ _ hc2

@[simp, grind =]
theorem orthReflection_self (u : E) : orthReflection u u = -u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [orthReflection_apply, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), two_smul]
    abel

@[simp, grind =]
theorem orthReflection_symm (u : E) : (orthReflection u).symm = orthReflection u := by
  ext x
  rw [orthReflection_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_neg, Submodule.reflection_symm,
    LinearIsometryEquiv.coe_neg]
  dsimp only
  rw [map_neg]

/-- `orthReflection u` is an involution on `E`. -/
theorem orthReflection_involutive (u : E) : Function.Involutive (orthReflection u) := fun x ↦ by
  calc orthReflection u (orthReflection u x) = (orthReflection u).symm (orthReflection u x) := by
        rw [orthReflection_symm]
    _ = x := (orthReflection u).symm_apply_apply x

@[simp, grind =]
theorem orthReflection_orthReflection (u x : E) : orthReflection u (orthReflection u x) = x :=
  orthReflection_involutive u x

@[simp, grind =]
theorem orthComplProj_orthReflection (u x : E) :
    orthComplProj u (orthReflection u x) = orthComplProj u x := by
  rw [orthReflection_apply, map_sub, orthComplProj_smul_self, sub_zero]

/-- Self-adjointness of `orthReflection u` on the left slot of the real inner product. -/
theorem inner_orthReflection_left (u x y : E) :
    ⟪orthReflection u x, y⟫_ℝ = ⟪x, orthReflection u y⟫_ℝ := by
  simpa only [orthReflection_symm] using (orthReflection u).inner_map_eq_flip x y

/-- Self-adjointness of `orthReflection u` on the right slot of the real inner product. -/
theorem inner_orthReflection_right (u x y : E) :
    ⟪x, orthReflection u y⟫_ℝ = ⟪orthReflection u x, y⟫_ℝ :=
  (inner_orthReflection_left u x y).symm

@[simp, grind =]
theorem inner_orthReflection_self_right (u x : E) : ⟪u, orthReflection u x⟫_ℝ = -⟪u, x⟫_ℝ := by
  rw [inner_orthReflection_right, orthReflection_self, inner_neg_left]

@[simp, grind =]
theorem inner_orthReflection_self_left (u x : E) : ⟪orthReflection u x, u⟫_ℝ = -⟪x, u⟫_ℝ := by
  rw [inner_orthReflection_left, orthReflection_self, inner_neg_right]

/-- `orthReflection u` fixes every vector orthogonal to `u`. -/
theorem orthReflection_eq_self_of_inner_eq_zero {u x : E} (hx : ⟪u, x⟫_ℝ = 0) :
    orthReflection u x = x := by simp [orthReflection_apply, hx]

/-- `orthReflection u` preserves Lebesgue volume on any finite-dimensional real inner product
space. -/
theorem measurePreserving_orthReflection [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (u : E) : MeasurePreserving (orthReflection u) volume volume :=
  (orthReflection u).measurePreserving

end OrthReflection

end EuclideanGeometry

/-! ### Mean radius, centered support function, circumradius, volume radius, moment of inertia -/

namespace ConvexBody

section SupportFunctionAndCircumradius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Circumradius $R(K) = \sup \{ \|x\| \mid x \in K \}$ of a convex body $K$ about the origin. -/
noncomputable def circumradius (K : ConvexBody E) : ℝ := sSup ((‖·‖) '' (K : Set E))

theorem circumradius_def (K : ConvexBody E) : K.circumradius = sSup ((‖·‖) '' (K : Set E)) := rfl

/-- The circumradius of every convex body is nonnegative. -/
theorem circumradius_nonneg (K : ConvexBody E) : 0 ≤ K.circumradius := K.sSup_norm_image_nonneg

private lemma bddAbove_norm_image (K : ConvexBody E) : BddAbove ((‖·‖) '' (K : Set E)) :=
  (K.isCompact.image continuous_norm).bddAbove

/-- Every point of a convex body `K` has norm at most `K.circumradius`. -/
theorem norm_le_circumradius {K : ConvexBody E} {x : E} (hx : x ∈ K) : ‖x‖ ≤ K.circumradius :=
  le_csSup K.bddAbove_norm_image ⟨x, hx, rfl⟩

/-- `K.circumradius ≤ R` if and only if every point of `K` has norm at most `R`. -/
theorem circumradius_le_iff {K : ConvexBody E} {R : ℝ} :
    K.circumradius ≤ R ↔ ∀ x ∈ K, ‖x‖ ≤ R :=
  ⟨fun hR _ hx ↦ (K.norm_le_circumradius hx).trans hR,
    fun hR ↦ csSup_le (K.nonempty.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ hR x hx⟩

/-- Monotonicity of `ConvexBody.circumradius` under inclusion. -/
theorem circumradius_mono {K L : ConvexBody E} (hKL : K ≤ L) :
    K.circumradius ≤ L.circumradius :=
  K.circumradius_le_iff.mpr fun _ hx ↦ L.norm_le_circumradius (hKL hx)

/-- Lipschitz bound `|H_K(u) - H_K(v)| ≤ K.circumradius * ‖u - v‖` for `innerSupportFun`. -/
theorem abs_innerSupportFun_sub_le_circumradius_mul_norm (K : ConvexBody E) (u v : E) :
    |K.innerSupportFun u - K.innerSupportFun v| ≤ K.circumradius * ‖u - v‖ := by
  have hstep : ∀ a b : E,
      K.innerSupportFun a - K.innerSupportFun b ≤ K.circumradius * ‖a - b‖ := by
    intro a b
    rw [sub_le_iff_le_add']
    refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    rw [show ⟪x, a⟫_ℝ = ⟪x, b⟫_ℝ + ⟪x, a - b⟫_ℝ by rw [inner_sub_right, add_sub_cancel]]
    refine add_le_add (K.inner_le_innerSupportFun b hx) ?_
    exact (real_inner_le_norm x (a - b)).trans
      (mul_le_mul_of_nonneg_right (K.norm_le_circumradius hx) (norm_nonneg _))
  rw [abs_sub_le_iff]
  exact ⟨hstep u v, by simpa [norm_sub_rev] using hstep v u⟩

/-- Continuity of `K.innerSupportFun : E → ℝ`. -/
theorem continuous_innerSupportFun (K : ConvexBody E) : Continuous K.innerSupportFun :=
  (LipschitzWith.of_dist_le_mul (K := ⟨K.circumradius, K.circumradius_nonneg⟩) fun u v ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact K.abs_innerSupportFun_sub_le_circumradius_mul_norm u v).continuous

/-- Continuity of `K.innerSupportFun` restricted to the unit sphere `Metric.sphere 0 1`. -/
theorem continuous_innerSupportFun_on_sphere (K : ConvexBody E) :
    Continuous fun θ : sphere (0 : E) 1 ↦ K.innerSupportFun θ.val :=
  K.continuous_innerSupportFun.comp continuous_subtypeVal

/-- Monotonicity of `ConvexBody.innerSupportFun` under convex-body inclusion. -/
theorem innerSupportFun_mono {K L : ConvexBody E} (hKL : K ≤ L) (u : E) :
    K.innerSupportFun u ≤ L.innerSupportFun u :=
  K.innerSupportFun_le_iff.mpr fun _ hx ↦ L.inner_le_innerSupportFun u (hKL hx)

/-- Nonnegative scalar dilation of `ConvexBody.innerSupportFun`. -/
theorem innerSupportFun_smul_left_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) (u : E) :
    (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  rw [innerSupportFun_smul_left, K.innerSupportFun_smul_of_nonneg u hc]

@[simp, grind =]
theorem innerSupportFun_map_isometryEquiv (f : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) (u : E) :
    (K.map f.toLinearIsometry.toContinuousLinearMap).innerSupportFun u =
      K.innerSupportFun (f.symm u) := by
  rw [innerSupportFun_def, innerSupportFun_def, coe_map]
  congr 1; ext r
  simp only [mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by simpa [f.inner_map_eq_flip] using hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, by simpa [f.inner_map_eq_flip] using hr⟩⟩

end SupportFunctionAndCircumradius

section FiniteDimensionalCircumradius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every convex body `K` is contained in the closed ball of radius `K.circumradius`. -/
theorem le_closedBall_circumradius (K : ConvexBody E) :
    K ≤ closedBall (0 : E) _ K.circumradius_nonneg :=
  fun _ hx ↦ mem_closedBall.mpr (by rw [dist_zero_right]; exact K.norm_le_circumradius hx)

@[simp, grind =]
theorem circumradius_closedBall [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    (closedBall (0 : E) _ hr).circumradius = r := by
  refine le_antisymm (circumradius_le_iff.mpr fun x hx ↦ ?_) ?_
  · simpa [mem_closedBall, dist_zero_right] using hx
  · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have hre : r • e ∈ closedBall (0 : E) _ hr := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr, he, mul_one]
    have hle := (closedBall (0 : E) _ hr).norm_le_circumradius hre
    rwa [norm_smul, Real.norm_of_nonneg hr, he, mul_one] at hle

/-- Variational characterization of `circumradius`: `K.circumradius` equals the infimum of radii
`R ≥ 0` such that `K ≤ closedBall 0 hR`. -/
theorem circumradius_eq_sInf_le_closedBall (K : ConvexBody E) :
    K.circumradius = sInf {R : ℝ | ∃ hR : 0 ≤ R, K ≤ closedBall (0 : E) _ hR} := by
  have hle : ∀ R, (∃ hR : 0 ≤ R, K ≤ closedBall (0 : E) _ hR) → K.circumradius ≤ R := by
    rintro R ⟨_, hKR⟩
    exact K.circumradius_le_iff.mpr fun x hx ↦ by
      simpa [mem_closedBall, dist_zero_right] using hKR hx
  exact le_antisymm
    (le_csInf ⟨K.circumradius, K.circumradius_nonneg, K.le_closedBall_circumradius⟩ hle)
    (csInf_le ⟨K.circumradius, hle⟩ ⟨K.circumradius_nonneg, K.le_closedBall_circumradius⟩)

@[simp, grind =]
theorem innerSupportFun_closedBall {r : ℝ} (hr : 0 ≤ r) (u : E) :
    (closedBall (0 : E) _ hr).innerSupportFun u = r * ‖u‖ := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall, map_zero, zero_add,
    LinearIsometryEquiv.norm_map]

end FiniteDimensionalCircumradius

section MeanRadiusAndMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mean radius $L(K) = \int_{\mathbb{S}^{d-1}} H_K(\theta)\,d\sigma(\theta)$ of a convex
body $K$, integrated against `TauCeti.Probability.uniformSphereMeasure E`. -/
noncomputable def meanRadius (K : ConvexBody E) : ℝ :=
  ∫ θ : sphere (0 : E) 1, K.innerSupportFun θ.val ∂TauCeti.Probability.uniformSphereMeasure E

theorem meanRadius_def (K : ConvexBody E) :
    K.meanRadius =
      ∫ θ : sphere (0 : E) 1, K.innerSupportFun θ.val
        ∂TauCeti.Probability.uniformSphereMeasure E := rfl

/-- Integrability of `K.innerSupportFun` on the unit sphere against `uniformSphereMeasure E`. -/
theorem integrable_innerSupportFun_uniformSphereMeasure (K : ConvexBody E) :
    Integrable (fun θ : sphere (0 : E) 1 ↦ K.innerSupportFun θ.val)
      (TauCeti.Probability.uniformSphereMeasure E) :=
  K.continuous_innerSupportFun_on_sphere.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

@[simp, grind =]
theorem meanRadius_closedBall [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    (closedBall (0 : E) _ hr).meanRadius = r := by
  rw [meanRadius_def]
  have hfn : (fun θ : sphere (0 : E) 1 ↦ (closedBall (0 : E) _ hr).innerSupportFun θ.val) =
      fun _ ↦ r := funext fun θ ↦ by
    rw [innerSupportFun_closedBall hr, norm_eq_of_mem_sphere θ, mul_one]
  rw [hfn, integral_const, probReal_univ, one_smul]

/-- Nonnegative homogeneity of `ConvexBody.meanRadius`. -/
theorem meanRadius_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    (c • K).meanRadius = c * K.meanRadius := by
  simp only [meanRadius_def, innerSupportFun_smul_left_of_nonneg hc, integral_const_mul]

/-- Monotonicity of `ConvexBody.meanRadius` under convex-body inclusion. -/
theorem meanRadius_le_of_le {K L : ConvexBody E} (hKL : K ≤ L) :
    K.meanRadius ≤ L.meanRadius :=
  integral_mono K.integrable_innerSupportFun_uniformSphereMeasure
    L.integrable_innerSupportFun_uniformSphereMeasure fun θ ↦ K.innerSupportFun_mono hKL θ.val

@[simp, grind =]
theorem meanRadius_add (K L : ConvexBody E) :
    (K + L).meanRadius = K.meanRadius + L.meanRadius := by
  simp only [meanRadius_def, innerSupportFun_add]
  exact integral_add K.integrable_innerSupportFun_uniformSphereMeasure
    L.integrable_innerSupportFun_uniformSphereMeasure

@[simp, grind =]
theorem meanRadius_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    (K.map f.toLinearIsometry.toContinuousLinearMap).meanRadius = K.meanRadius := by
  rw [meanRadius_def, meanRadius_def]
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map f.symm fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.symm.continuous.measurable.subtype_map _
  have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
    (φ := g) hg.aemeasurable
    K.continuous_innerSupportFun_on_sphere.aestronglyMeasurable
  rw [f.symm.map_uniformSphereMeasure] at hmap
  rw [hmap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by simp [g])

/-- The mean radius of a convex body never exceeds its circumradius. -/
theorem meanRadius_le_circumradius [Nontrivial E] (K : ConvexBody E) :
    K.meanRadius ≤ K.circumradius :=
  (meanRadius_le_of_le K.le_closedBall_circumradius).trans_eq
    (meanRadius_closedBall K.circumradius_nonneg)

/-- The centered support function $h_K(u) = H_K(u) - L(K)$ of a convex body $K$. -/
noncomputable def centeredSupportFun (K : ConvexBody E) (u : E) : ℝ :=
  K.innerSupportFun u - K.meanRadius

theorem centeredSupportFun_def (K : ConvexBody E) (u : E) :
    K.centeredSupportFun u = K.innerSupportFun u - K.meanRadius := rfl

@[simp, grind =]
theorem centeredSupportFun_apply (K : ConvexBody E) (u : E) :
    K.centeredSupportFun u = K.innerSupportFun u - K.meanRadius := rfl

/-- The centered support function has zero integral over the unit sphere under
`TauCeti.Probability.uniformSphereMeasure E` in positive dimension. -/
theorem integral_centeredSupportFun_uniformSphereMeasure [Nontrivial E] (K : ConvexBody E) :
    ∫ θ : sphere (0 : E) 1, K.centeredSupportFun θ.val
      ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
  simp only [centeredSupportFun_apply]
  rw [integral_sub K.integrable_innerSupportFun_uniformSphereMeasure (integrable_const _),
    integral_const, probReal_univ, one_smul, ← meanRadius_def, sub_self]

/-- The volume radius $r(K) = (\mathrm{vol}(K) / \mathrm{vol}(B(0, 1)))^{1/d}$ of a convex body
$K$ in a finite-dimensional real inner product space $E$ of dimension $d$. -/
noncomputable def volumeRadius (K : ConvexBody E) : ℝ :=
  (volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1)) ^
    ((Module.finrank ℝ E : ℝ)⁻¹)

theorem volumeRadius_def (K : ConvexBody E) :
    K.volumeRadius =
      (volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1)) ^
        ((Module.finrank ℝ E : ℝ)⁻¹) := rfl

/-- The volume radius of every convex body is nonnegative. -/
theorem volumeRadius_nonneg (K : ConvexBody E) : 0 ≤ K.volumeRadius :=
  Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _

private lemma volume_real_closedBall_one_pos :
    0 < volume.real (Metric.closedBall (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
    Metric.isBounded_closedBall.measure_lt_top.ne

@[simp, grind =]
theorem volumeRadius_closedBall [Nontrivial E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ _ hr).volumeRadius = r := by
  have hd : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  rw [volumeRadius_def, coe_closedBall, Measure.addHaar_real_closedBall' volume x₀ hr,
    mul_div_cancel_right₀ _ volume_real_closedBall_one_pos.ne', Real.pow_rpow_inv_natCast hr hd]

/-- Nonnegative homogeneity of `ConvexBody.volumeRadius` in positive dimension. -/
theorem volumeRadius_smul_of_nonneg [Nontrivial E] {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    (c • K).volumeRadius = c * K.volumeRadius := by
  have hd : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hsmul : volume.real ((c • K : ConvexBody E) : Set E) =
      c ^ Module.finrank ℝ E * volume.real (K : Set E) := by
    rw [coe_smul, measureReal_def, Measure.addHaar_smul_of_nonneg volume hc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc _), ← measureReal_def]
  rw [volumeRadius_def, volumeRadius_def, hsmul, mul_div_assoc,
    Real.mul_rpow (pow_nonneg hc _) (div_nonneg measureReal_nonneg measureReal_nonneg),
    Real.pow_rpow_inv_natCast hc hd]

/-- Monotonicity of `ConvexBody.volumeRadius` under convex-body inclusion. -/
theorem volumeRadius_mono {K L : ConvexBody E} (hKL : K ≤ L) :
    K.volumeRadius ≤ L.volumeRadius :=
  Real.rpow_le_rpow (div_nonneg measureReal_nonneg measureReal_nonneg)
    (div_le_div_of_nonneg_right (measureReal_mono hKL L.isCompact.measure_lt_top.ne)
      measureReal_nonneg) (by positivity)

/-- In positive dimension, `K.volumeRadius = 0` iff `volume.real (K : Set E) = 0`. -/
theorem volumeRadius_eq_zero_iff_volume_eq_zero [Nontrivial E] (K : ConvexBody E) :
    K.volumeRadius = 0 ↔ volume.real (K : Set E) = 0 := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ)⁻¹ := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos
    positivity
  rw [volumeRadius_def,
    Real.rpow_eq_zero (div_nonneg measureReal_nonneg measureReal_nonneg) hd_pos.ne',
    div_eq_zero_iff]
  exact or_iff_left volume_real_closedBall_one_pos.ne'

/-- The second moment of inertia $I(K) = \int_K \|x\|^2 \, d\lambda(x)$ of a convex body $K$. -/
noncomputable def momentOfInertia (K : ConvexBody E) : ℝ := ∫ x in (K : Set E), ‖x‖ ^ 2

theorem momentOfInertia_def (K : ConvexBody E) :
    K.momentOfInertia = ∫ x in (K : Set E), ‖x‖ ^ 2 := rfl

/-- The moment of inertia of every convex body is nonnegative. -/
theorem momentOfInertia_nonneg (K : ConvexBody E) : 0 ≤ K.momentOfInertia :=
  setIntegral_nonneg K.isClosed.measurableSet fun _ _ ↦ sq_nonneg _

end MeanRadiusAndMeasure

end ConvexBody

/-! ### Minkowski symmetrization -/

namespace Set

section MinkowskiSymmetral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minkowski (Blaschke) symmetral `(1 / 2) • (A + orthReflection u '' A)` of `A ⊆ E`. -/
noncomputable def minkowskiSymmetral (u : E) (A : Set E) : Set E :=
  (1 / 2 : ℝ) • (A + EuclideanGeometry.orthReflection u '' A)

theorem minkowskiSymmetral_def (u : E) (A : Set E) :
    minkowskiSymmetral u A = (1 / 2 : ℝ) • (A + EuclideanGeometry.orthReflection u '' A) := rfl

@[simp, grind =]
theorem mem_minkowskiSymmetral_iff {u : E} {A : Set E} {x : E} :
    x ∈ minkowskiSymmetral u A ↔
      ∃ x₁ ∈ A, ∃ x₂ ∈ A, x = (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection u x₂) := by
  rw [minkowskiSymmetral_def, mem_smul_set]
  exact ⟨fun ⟨_, ⟨x₁, hx₁, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, h⟩ ↦ ⟨x₁, hx₁, x₂, hx₂, h.symm⟩,
    fun ⟨x₁, hx₁, x₂, hx₂, h⟩ ↦ ⟨x₁ + EuclideanGeometry.orthReflection u x₂,
      ⟨x₁, hx₁, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, h.symm⟩⟩

@[simp, grind =]
theorem minkowskiSymmetral_neg (u : E) (A : Set E) :
    minkowskiSymmetral (-u) A = minkowskiSymmetral u A := by simp [minkowskiSymmetral_def]

/-- Rescaling the direction by a nonzero scalar leaves `Set.minkowskiSymmetral` unchanged. -/
theorem minkowskiSymmetral_smul_left {c : ℝ} (hc : c ≠ 0) (u : E) (A : Set E) :
    minkowskiSymmetral (c • u) A = minkowskiSymmetral u A := by
  rw [minkowskiSymmetral_def, minkowskiSymmetral_def, EuclideanGeometry.orthReflection_smul_left hc]

/-- Monotonicity of `Set.minkowskiSymmetral` under set inclusion. -/
theorem minkowskiSymmetral_mono (u : E) {A B : Set E} (hAB : A ⊆ B) :
    minkowskiSymmetral u A ⊆ minkowskiSymmetral u B := fun _ hx ↦ by
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_minkowskiSymmetral_iff.mp hx
  exact mem_minkowskiSymmetral_iff.mpr ⟨x₁, hAB hx₁, x₂, hAB hx₂, rfl⟩

@[simp, grind =]
theorem orthReflection_image_minkowskiSymmetral (u : E) (A : Set E) :
    EuclideanGeometry.orthReflection u '' minkowskiSymmetral u A = minkowskiSymmetral u A := by
  have hmem : ∀ y ∈ minkowskiSymmetral u A,
      EuclideanGeometry.orthReflection u y ∈ minkowskiSymmetral u A := by
    intro y hy
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_minkowskiSymmetral_iff.mp hy
    refine mem_minkowskiSymmetral_iff.mpr ⟨x₂, hx₂, x₁, hx₁, ?_⟩
    rw [map_smul, map_add, EuclideanGeometry.orthReflection_orthReflection, add_comm]
  ext y
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hmem x hx,
    fun hy ↦ ⟨EuclideanGeometry.orthReflection u y, hmem y hy,
      EuclideanGeometry.orthReflection_orthReflection u y⟩⟩

/-- Iterated Minkowski symmetrization of an arbitrary set `A ⊆ E` along directions `u : ℕ → E`. -/
noncomputable def iteratedMinkowskiSymmetral (u : ℕ → E) (A : Set E) : ℕ → Set E
  | 0 => A
  | n + 1 => minkowskiSymmetral (u n) (iteratedMinkowskiSymmetral u A n)

@[simp, grind =]
theorem iteratedMinkowskiSymmetral_zero (u : ℕ → E) (A : Set E) :
    iteratedMinkowskiSymmetral u A 0 = A := rfl

@[simp, grind =]
theorem iteratedMinkowskiSymmetral_succ (u : ℕ → E) (A : Set E) (n : ℕ) :
    iteratedMinkowskiSymmetral u A (n + 1) =
      minkowskiSymmetral (u n) (iteratedMinkowskiSymmetral u A n) := rfl

end MinkowskiSymmetral

end Set

namespace ConvexBody

section MinkowskiSymmetral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minkowski (Blaschke) symmetral of a convex body `K` with respect to direction `u : E`. -/
noncomputable def minkowskiSymmetral (u : E) (K : ConvexBody E) : ConvexBody E :=
  (1 / 2 : ℝ) •
    (K + K.map (EuclideanGeometry.orthReflection u).toLinearIsometry.toContinuousLinearMap)

theorem minkowskiSymmetral_def (u : E) (K : ConvexBody E) :
    K.minkowskiSymmetral u =
      (1 / 2 : ℝ) •
        (K + K.map (EuclideanGeometry.orthReflection u).toLinearIsometry.toContinuousLinearMap) :=
  rfl

@[simp, grind =]
theorem coe_minkowskiSymmetral (u : E) (K : ConvexBody E) :
    (K.minkowskiSymmetral u : Set E) = Set.minkowskiSymmetral u (K : Set E) := by
  rw [minkowskiSymmetral_def, coe_smul, coe_add, coe_map, Set.minkowskiSymmetral_def]
  rfl

@[simp, grind =]
theorem minkowskiSymmetral_zero (K : ConvexBody E) : K.minkowskiSymmetral 0 = K := by
  ext x
  rw [coe_minkowskiSymmetral, Set.mem_minkowskiSymmetral_iff]
  simp only [EuclideanGeometry.orthReflection_zero, LinearIsometryEquiv.coe_refl, id_eq]
  refine ⟨fun ⟨x₁, hx₁, x₂, hx₂, h⟩ ↦ ?_, fun hx ↦ ⟨x, hx, x, hx, by module⟩⟩
  rw [h, smul_add]
  exact K.convex hx₁ hx₂ (by positivity) (by positivity) (by norm_num)

@[simp, grind =]
theorem minkowskiSymmetral_neg (u : E) (K : ConvexBody E) :
    K.minkowskiSymmetral (-u) = K.minkowskiSymmetral u :=
  ConvexBody.ext <| by simp [Set.minkowskiSymmetral_neg]

/-- Rescaling the direction by a nonzero scalar leaves `ConvexBody.minkowskiSymmetral` unchanged. -/
theorem minkowskiSymmetral_smul_left {c : ℝ} (hc : c ≠ 0) (u : E) (K : ConvexBody E) :
    K.minkowskiSymmetral (c • u) = K.minkowskiSymmetral u :=
  ConvexBody.ext <| by
    rw [coe_minkowskiSymmetral, coe_minkowskiSymmetral, Set.minkowskiSymmetral_smul_left hc]

/-- Monotonicity of `ConvexBody.minkowskiSymmetral` under convex-body inclusion. -/
theorem minkowskiSymmetral_mono (u : E) {K L : ConvexBody E} (hKL : K ≤ L) :
    K.minkowskiSymmetral u ≤ L.minkowskiSymmetral u := by
  change (K.minkowskiSymmetral u : Set E) ⊆ (L.minkowskiSymmetral u : Set E)
  rw [coe_minkowskiSymmetral, coe_minkowskiSymmetral]
  exact Set.minkowskiSymmetral_mono u hKL

@[simp, grind =]
theorem minkowskiSymmetral_closedBall [FiniteDimensional ℝ E] (u : E) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall (0 : E) _ hr).minkowskiSymmetral u = closedBall (0 : E) _ hr := by
  ext x
  rw [coe_minkowskiSymmetral, Set.mem_minkowskiSymmetral_iff, coe_closedBall]
  refine ⟨fun ⟨x₁, hx₁, x₂, hx₂, h⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [h, smul_add]
    have hx₂' : EuclideanGeometry.orthReflection u x₂ ∈ Metric.closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hx₂
    exact (convex_closedBall (0 : E) r) hx₁ hx₂' (by positivity) (by positivity) (by norm_num)
  · have hx' : EuclideanGeometry.orthReflection u x ∈ Metric.closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hx
    exact ⟨x, hx, EuclideanGeometry.orthReflection u x, hx',
      by rw [EuclideanGeometry.orthReflection_orthReflection]; module⟩

@[simp, grind =]
theorem innerSupportFun_minkowskiSymmetral (u : E) (K : ConvexBody E) (v : E) :
    (K.minkowskiSymmetral u).innerSupportFun v =
      (K.innerSupportFun v + K.innerSupportFun (EuclideanGeometry.orthReflection u v)) / 2 := by
  rw [minkowskiSymmetral_def, innerSupportFun_smul_left_of_nonneg (by positivity),
    innerSupportFun_add, innerSupportFun_map_isometryEquiv,
    EuclideanGeometry.orthReflection_symm]
  ring

/-- Minkowski symmetrization does not increase circumradius. -/
theorem circumradius_minkowskiSymmetral_le (u : E) (K : ConvexBody E) :
    (K.minkowskiSymmetral u).circumradius ≤ K.circumradius := by
  refine circumradius_le_iff.mpr fun x hx ↦ ?_
  rw [← SetLike.mem_coe, coe_minkowskiSymmetral] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_minkowskiSymmetral_iff.mp hx
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖x₁ + EuclideanGeometry.orthReflection u x₂‖ ≤ K.circumradius + K.circumradius :=
    (norm_add_le _ _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact add_le_add (K.norm_le_circumradius hx₁) (K.norm_le_circumradius hx₂)
  linarith

section FiniteDimensional

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

@[simp, grind =]
theorem meanRadius_minkowskiSymmetral (u : E) (K : ConvexBody E) :
    (K.minkowskiSymmetral u).meanRadius = K.meanRadius := by
  rw [minkowskiSymmetral_def, meanRadius_smul_of_nonneg (by positivity), meanRadius_add,
    meanRadius_map_linearIsometryEquiv]
  ring

@[grind =]
theorem centeredSupportFun_minkowskiSymmetral (u : E) (K : ConvexBody E) (v : E) :
    (K.minkowskiSymmetral u).centeredSupportFun v =
      (K.centeredSupportFun v +
        K.centeredSupportFun (EuclideanGeometry.orthReflection u v)) / 2 := by
  rw [centeredSupportFun_apply, centeredSupportFun_apply, centeredSupportFun_apply,
    innerSupportFun_minkowskiSymmetral, meanRadius_minkowskiSymmetral]
  ring

/-- By the multiplicative Brunn–Minkowski inequality, Minkowski symmetrization never decreases
volume. -/
theorem volume_le_minkowskiSymmetral (u : E) (K : ConvexBody E) :
    volume.real (K : Set E) ≤ volume.real (K.minkowskiSymmetral u : Set E) := by
  have hK : NullMeasurableSet (K : Set E) volume := K.isClosed.measurableSet.nullMeasurableSet
  have hR_set : EuclideanGeometry.orthReflection u '' (K : Set E) =
      (EuclideanGeometry.orthReflection u) ⁻¹' (K : Set E) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, EuclideanGeometry.orthReflection_orthReflection]
      exact hy
    · intro hx
      exact ⟨EuclideanGeometry.orthReflection u x, hx,
        EuclideanGeometry.orthReflection_orthReflection u x⟩
  have hRK : NullMeasurableSet (EuclideanGeometry.orthReflection u '' (K : Set E)) volume := by
    rw [hR_set]
    exact hK.preimage (EuclideanGeometry.measurePreserving_orthReflection u).quasiMeasurePreserving
  have hvolR : volume (EuclideanGeometry.orthReflection u '' (K : Set E)) = volume (K : Set E) := by
    rw [hR_set]
    exact (EuclideanGeometry.measurePreserving_orthReflection u).measure_preimage hK
  have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := (K : Set E)) hRK
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hset : (1 / 2 : ℝ) • (K : Set E) + (1 / 2 : ℝ) • (EuclideanGeometry.orthReflection u '' K) =
      (K.minkowskiSymmetral u : Set E) := by
    rw [coe_minkowskiSymmetral, Set.minkowskiSymmetral_def, smul_add]
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hvolR,
    ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one, hset] at hBM
  exact ENNReal.toReal_mono (K.minkowskiSymmetral u).isCompact.measure_lt_top.ne hBM

/-- Minkowski symmetrization never decreases the volume radius. -/
theorem volumeRadius_le_volumeRadius_minkowskiSymmetral (u : E) (K : ConvexBody E) :
    K.volumeRadius ≤ (K.minkowskiSymmetral u).volumeRadius :=
  Real.rpow_le_rpow (div_nonneg measureReal_nonneg measureReal_nonneg)
    (div_le_div_of_nonneg_right (K.volume_le_minkowskiSymmetral u) measureReal_nonneg)
    (by positivity)

end FiniteDimensional

end MinkowskiSymmetral

end ConvexBody

/-! ### Closed convex Steiner symmetrization -/

namespace Set

section SteinerSymmetral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real fiber `{t : ℝ | orthComplProj u x + t • (‖u‖⁻¹ • u) ∈ A}` of `A ⊆ E` along the line
through `x` parallel to `u`. -/
noncomputable def steinerLineSection (u : E) (A : Set E) (x : E) : Set ℝ :=
  {t : ℝ | EuclideanGeometry.orthComplProj u x + t • (‖u‖⁻¹ • u) ∈ A}

theorem steinerLineSection_def (u : E) (A : Set E) (x : E) :
    steinerLineSection u A x =
      {t : ℝ | EuclideanGeometry.orthComplProj u x + t • (‖u‖⁻¹ • u) ∈ A} := rfl

@[simp, grind =]
theorem mem_steinerLineSection_iff {u : E} {A : Set E} {x : E} {t : ℝ} :
    t ∈ steinerLineSection u A x ↔
      EuclideanGeometry.orthComplProj u x + t • (‖u‖⁻¹ • u) ∈ A := Iff.rfl

/-- Closed Steiner symmetral of `A ⊆ E` along direction `u : E`: equals `A` when `u = 0`, and
otherwise collects points `x` whose parallel fiber is nonempty with
`|⟪‖u‖⁻¹ • u, x⟫_ℝ| ≤ (sSup fiber - sInf fiber) / 2`. -/
noncomputable def steinerSymmetral (u : E) (A : Set E) : Set E :=
  @ite _ (u = 0) (Classical.propDecidable _) A
    {x : E | (steinerLineSection u A x).Nonempty ∧
      |⟪‖u‖⁻¹ • u, x⟫_ℝ| ≤
        (sSup (steinerLineSection u A x) - sInf (steinerLineSection u A x)) / 2}

theorem steinerSymmetral_def (u : E) (A : Set E) :
    steinerSymmetral u A =
      @ite _ (u = 0) (Classical.propDecidable _) A
        {x : E | (steinerLineSection u A x).Nonempty ∧
          |⟪‖u‖⁻¹ • u, x⟫_ℝ| ≤
            (sSup (steinerLineSection u A x) - sInf (steinerLineSection u A x)) / 2} := rfl

@[simp, grind =]
theorem steinerSymmetral_zero (A : Set E) : steinerSymmetral (0 : E) A = A := by
  simp [steinerSymmetral_def]

/-- Membership characterization of `Set.steinerSymmetral` for a nonzero direction `u ≠ 0`. -/
theorem mem_steinerSymmetral_iff_of_ne_zero {u : E} (hu : u ≠ 0) {A : Set E} {x : E} :
    x ∈ steinerSymmetral u A ↔
      (steinerLineSection u A x).Nonempty ∧
        |⟪‖u‖⁻¹ • u, x⟫_ℝ| ≤
          (sSup (steinerLineSection u A x) - sInf (steinerLineSection u A x)) / 2 := by
  simp [steinerSymmetral_def, hu]

private lemma norm_unitDir {u : E} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma orthComplProj_add_inner_smul_unitDir {u : E} (hu : u ≠ 0) (x : E) :
    EuclideanGeometry.orthComplProj u x + ⟪‖u‖⁻¹ • u, x⟫_ℝ • (‖u‖⁻¹ • u) = x := by
  have hproj : EuclideanGeometry.orthComplProj (‖u‖⁻¹ • u) x =
      EuclideanGeometry.orthComplProj u x := by
    rw [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u]
  rw [← hproj, add_comm,
    EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one (norm_unitDir hu) x]

private lemma isCompact_steinerLineSection {u : E} (hu : u ≠ 0) {A : Set E}
    (hA_cpt : IsCompact A) (x : E) : IsCompact (steinerLineSection u A x) := by
  have hunit := norm_unitDir hu
  let e : E := ‖u‖⁻¹ • u
  let y : E := EuclideanGeometry.orthComplProj u x
  have hclosed : IsClosed (steinerLineSection u A x) := hA_cpt.isClosed.preimage (by fun_prop)
  obtain ⟨R, hR⟩ := hA_cpt.isBounded.subset_closedBall (0 : E)
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨R + ‖y‖, fun t ht ↦ ?_⟩)
  have hnorm : ‖y + t • e‖ ≤ R := mem_closedBall_zero_iff.mp (hR ht)
  have hte : ‖t • e‖ ≤ ‖y + t • e‖ + ‖y‖ := by
    calc ‖t • e‖ = ‖(y + t • e) - y‖ := by congr 1; abel
      _ ≤ ‖y + t • e‖ + ‖y‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, hunit, mul_one] at hte
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  linarith

private lemma steinerLineSection_eq_Icc_of_isCompact_convex {u : E} (hu : u ≠ 0) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) {x : E}
    (hne : (steinerLineSection u A x).Nonempty) :
    steinerLineSection u A x =
      Icc (sInf (steinerLineSection u A x)) (sSup (steinerLineSection u A x)) := by
  have hsect_cpt := isCompact_steinerLineSection hu hA_cpt x
  have hsect_conv : Convex ℝ (steinerLineSection u A x) := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    rw [mem_steinerLineSection_iff] at ht₁ ht₂ ⊢
    convert hA_conv ht₁ ht₂ ha hb hab using 1
    calc EuclideanGeometry.orthComplProj u x + (a * t₁ + b * t₂) • (‖u‖⁻¹ • u)
        = (a + b) • EuclideanGeometry.orthComplProj u x +
            (a * t₁ + b * t₂) • (‖u‖⁻¹ • u) := by rw [hab, one_smul]
      _ = a • (EuclideanGeometry.orthComplProj u x + t₁ • (‖u‖⁻¹ • u)) +
            b • (EuclideanGeometry.orthComplProj u x + t₂ • (‖u‖⁻¹ • u)) := by module
  exact Subset.antisymm
    (fun _ ht ↦ ⟨csInf_le hsect_cpt.bddBelow ht, le_csSup hsect_cpt.bddAbove ht⟩)
    (fun _ ht ↦ hsect_conv.ordConnected.out
      (hsect_cpt.isClosed.csInf_mem hne hsect_cpt.bddBelow)
      (hsect_cpt.isClosed.csSup_mem hne hsect_cpt.bddAbove) ht)

/-- **Midpoint characterization of closed convex Steiner symmetrization**: for a compact convex
set `A ⊆ E` and `u ≠ 0`, `x ∈ Set.steinerSymmetral u A` iff `x` is the midpoint
`(1 / 2) • (x₁ + orthReflection u x₂)` of two points `x₁, x₂ ∈ A` with
`orthComplProj u x₁ = orthComplProj u x₂`. -/
theorem mem_steinerSymmetral_iff_midpoint {u : E} (hu : u ≠ 0) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) {x : E} :
    x ∈ steinerSymmetral u A ↔
      ∃ x₁ ∈ A, ∃ x₂ ∈ A,
        EuclideanGeometry.orthComplProj u x₁ = EuclideanGeometry.orthComplProj u x₂ ∧
          x = (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection u x₂) := by
  let e : E := ‖u‖⁻¹ • u
  have hrefl_e : EuclideanGeometry.orthReflection u = EuclideanGeometry.orthReflection e :=
    (EuclideanGeometry.orthReflection_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u).symm
  have hproj_e : EuclideanGeometry.orthComplProj u = EuclideanGeometry.orthComplProj e :=
    (EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hu)) u).symm
  rw [mem_steinerSymmetral_iff_of_ne_zero hu]
  constructor
  · rintro ⟨hne, hle⟩
    set a := sInf (steinerLineSection u A x)
    set b := sSup (steinerLineSection u A x)
    set t := ⟪e, x⟫_ℝ
    have hsect_Icc : steinerLineSection u A x = Icc a b :=
      steinerLineSection_eq_Icc_of_isCompact_convex hu hA_cpt hA_conv hne
    have htb := abs_le.mp hle
    let t₁ : ℝ := (a + b) / 2 + t
    let t₂ : ℝ := (a + b) / 2 - t
    have ht₁_mem : t₁ ∈ steinerLineSection u A x := by
      rw [hsect_Icc]; exact ⟨by dsimp [t₁]; linarith [htb.1], by dsimp [t₁]; linarith [htb.2]⟩
    have ht₂_mem : t₂ ∈ steinerLineSection u A x := by
      rw [hsect_Icc]; exact ⟨by dsimp [t₂]; linarith [htb.2], by dsimp [t₂]; linarith [htb.1]⟩
    let y : E := EuclideanGeometry.orthComplProj u x
    have hy_refl : EuclideanGeometry.orthReflection u y = y := by
      rw [hrefl_e]
      exact EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero
        (by rw [show y = EuclideanGeometry.orthComplProj e x by rw [← hproj_e]]; simp)
    have hp : ∀ s : ℝ, EuclideanGeometry.orthComplProj u (y + s • e) = y := fun s ↦ by
      rw [map_add, EuclideanGeometry.orthComplProj_orthComplProj, map_smul, map_smul,
        EuclideanGeometry.orthComplProj_self, smul_zero, smul_zero, add_zero]
    refine ⟨y + t₁ • e, ht₁_mem, y + t₂ • e, ht₂_mem, by rw [hp t₁, hp t₂], ?_⟩
    have hx₂_refl : EuclideanGeometry.orthReflection u (y + t₂ • e) = y - t₂ • e := by
      rw [map_add, hy_refl, map_smul, hrefl_e, EuclideanGeometry.orthReflection_self, smul_neg,
        sub_eq_add_neg]
    rw [hx₂_refl, ← orthComplProj_add_inner_smul_unitDir hu x]
    have hts : (1 / 2 : ℝ) * (t₁ - t₂) = t := by dsimp [t₁, t₂]; ring
    calc y + t • e = y + ((1 / 2 : ℝ) * (t₁ - t₂)) • e := by rw [hts]
      _ = (1 / 2 : ℝ) • ((y + t₁ • e) + (y - t₂ • e)) := by module
  · rintro ⟨x₁, hx₁, x₂, hx₂, hproj_eq, rfl⟩
    have hproj_x : EuclideanGeometry.orthComplProj u
        ((1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection u x₂)) =
        EuclideanGeometry.orthComplProj u x₁ := by
      rw [map_smul, map_add, EuclideanGeometry.orthComplProj_orthReflection, ← hproj_eq]; module
    have hsect_eq : steinerLineSection u A
        ((1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection u x₂)) =
        steinerLineSection u A x₁ := by
      ext s; simp only [mem_steinerLineSection_iff, hproj_x]
    have ht₁_mem : ⟪e, x₁⟫_ℝ ∈ steinerLineSection u A x₁ := by
      rw [mem_steinerLineSection_iff]
      simpa [e] using (orthComplProj_add_inner_smul_unitDir hu x₁).symm ▸ hx₁
    have ht₂_mem : ⟪e, x₂⟫_ℝ ∈ steinerLineSection u A x₁ := by
      rw [mem_steinerLineSection_iff, hproj_eq]
      simpa [e] using (orthComplProj_add_inner_smul_unitDir hu x₂).symm ▸ hx₂
    have hsect_cpt := isCompact_steinerLineSection hu hA_cpt x₁
    rw [hsect_eq]
    refine ⟨⟨⟪e, x₁⟫_ℝ, ht₁_mem⟩, ?_⟩
    have hinner :
        ⟪e, (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection u x₂)⟫_ℝ =
          (⟪e, x₁⟫_ℝ - ⟪e, x₂⟫_ℝ) / 2 := by
      rw [real_inner_smul_right, inner_add_right, hrefl_e,
        EuclideanGeometry.inner_orthReflection_self_right]; ring
    rw [hinner, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine div_le_div_of_nonneg_right (abs_le.mpr ?_) (by positivity)
    have h1_lo := csInf_le hsect_cpt.bddBelow ht₁_mem
    have h1_hi := le_csSup hsect_cpt.bddAbove ht₁_mem
    have h2_lo := csInf_le hsect_cpt.bddBelow ht₂_mem
    have h2_hi := le_csSup hsect_cpt.bddAbove ht₂_mem
    exact ⟨by linarith, by linarith⟩

/-- Compactness of `Set.steinerSymmetral u A` for every compact convex set `A ⊆ E`. -/
theorem isCompact_steinerSymmetral (u : E) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) : IsCompact (steinerSymmetral u A) := by
  by_cases hu : u = 0
  · simpa [hu] using hA_cpt
  · let P : Set (E × E) := {p ∈ A ×ˢ A |
      EuclideanGeometry.orthComplProj u p.1 = EuclideanGeometry.orthComplProj u p.2}
    have hP_cpt : IsCompact P := (hA_cpt.prod hA_cpt).inter_right
      (isClosed_eq ((EuclideanGeometry.orthComplProj u).continuous.comp continuous_fst)
        ((EuclideanGeometry.orthComplProj u).continuous.comp continuous_snd))
    let φ : E × E → E := fun p ↦ (1 / 2 : ℝ) • (p.1 + EuclideanGeometry.orthReflection u p.2)
    have himg : steinerSymmetral u A = φ '' P := by
      ext x
      rw [mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv]
      exact ⟨fun ⟨x₁, hx₁, x₂, hx₂, hp, h⟩ ↦ ⟨(x₁, x₂), ⟨⟨hx₁, hx₂⟩, hp⟩, h.symm⟩,
        fun ⟨⟨x₁, x₂⟩, ⟨⟨hx₁, hx₂⟩, hp⟩, h⟩ ↦ ⟨x₁, hx₁, x₂, hx₂, hp, h.symm⟩⟩
    rw [himg]
    exact hP_cpt.image (by dsimp [φ]; fun_prop)

/-- Convexity of `Set.steinerSymmetral u A` for every compact convex set `A ⊆ E`. -/
theorem convex_steinerSymmetral (u : E) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) : Convex ℝ (steinerSymmetral u A) := by
  by_cases hu : u = 0
  · simpa [hu] using hA_conv
  · intro x hx y hy a b ha hb hab
    obtain ⟨x₁, hx₁, x₂, hx₂, hpx, rfl⟩ :=
      (mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv).mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, hpy, rfl⟩ :=
      (mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv).mp hy
    exact (mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv).mpr
      ⟨a • x₁ + b • y₁, hA_conv hx₁ hy₁ ha hb hab,
       a • x₂ + b • y₂, hA_conv hx₂ hy₂ ha hb hab,
       by simp only [map_add, map_smul, hpx, hpy], by simp only [map_add, map_smul]; module⟩

/-- Nonemptiness of `Set.steinerSymmetral u A` for every nonempty compact convex set `A ⊆ E`. -/
theorem nonempty_steinerSymmetral (u : E) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) (hA_ne : A.Nonempty) :
    (steinerSymmetral u A).Nonempty := by
  by_cases hu : u = 0
  · simpa [hu] using hA_ne
  · obtain ⟨x₀, hx₀⟩ := hA_ne
    exact ⟨_, (mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv).mpr
      ⟨x₀, hx₀, x₀, hx₀, rfl, rfl⟩⟩

/-- Closed Steiner symmetrization of a compact convex set is contained in its Minkowski
symmetral: `Set.steinerSymmetral u A ⊆ Set.minkowskiSymmetral u A`. -/
theorem steinerSymmetral_subset_minkowskiSymmetral (u : E) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) :
    steinerSymmetral u A ⊆ minkowskiSymmetral u A := by
  by_cases hu : u = 0
  · intro x hx
    rw [hu, steinerSymmetral_zero] at hx
    exact mem_minkowskiSymmetral_iff.mpr ⟨x, hx, x, hx, by simp [hu]; module⟩
  · intro x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, _, rfl⟩ :=
      (mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv).mp hx
    exact mem_minkowskiSymmetral_iff.mpr ⟨x₁, hx₁, x₂, hx₂, rfl⟩

/-- Negating the direction does not change `Set.steinerSymmetral` on compact convex sets. -/
theorem steinerSymmetral_neg (u : E) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) :
    steinerSymmetral (-u) A = steinerSymmetral u A := by
  by_cases hu : u = 0
  · simp [hu]
  · ext x
    rw [mem_steinerSymmetral_iff_midpoint (neg_ne_zero.mpr hu) hA_cpt hA_conv,
      mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv]
    simp only [EuclideanGeometry.orthComplProj_neg, EuclideanGeometry.orthReflection_neg]

/-- Rescaling the direction by a nonzero scalar leaves `Set.steinerSymmetral` unchanged on
compact convex sets. -/
theorem steinerSymmetral_smul_left {c : ℝ} (hc : c ≠ 0) (u : E) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) :
    steinerSymmetral (c • u) A = steinerSymmetral u A := by
  by_cases hu : u = 0
  · simp [hu]
  · ext x
    rw [mem_steinerSymmetral_iff_midpoint (smul_ne_zero hc hu) hA_cpt hA_conv,
      mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv]
    simp only [EuclideanGeometry.orthComplProj_smul_left hc,
      EuclideanGeometry.orthReflection_smul_left hc]

/-- Monotonicity of `Set.steinerSymmetral` on compact convex sets. -/
theorem steinerSymmetral_mono (u : E) {A B : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A)
    (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B) (hAB : A ⊆ B) :
    steinerSymmetral u A ⊆ steinerSymmetral u B := by
  by_cases hu : u = 0
  · simpa [hu] using hAB
  · intro x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, hp, rfl⟩ :=
      (mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv).mp hx
    exact (mem_steinerSymmetral_iff_midpoint hu hB_cpt hB_conv).mpr
      ⟨x₁, hAB hx₁, x₂, hAB hx₂, hp, rfl⟩

/-- `Set.steinerSymmetral u A` is invariant under reflection across `(ℝ ∙ u)ᗮ`. -/
theorem orthReflection_image_steinerSymmetral (u : E) {A : Set E}
    (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) :
    EuclideanGeometry.orthReflection u '' steinerSymmetral u A = steinerSymmetral u A := by
  by_cases hu : u = 0
  · simp [hu]
  · have hmem : ∀ y ∈ steinerSymmetral u A,
        EuclideanGeometry.orthReflection u y ∈ steinerSymmetral u A := by
      intro y hy
      obtain ⟨x₁, hx₁, x₂, hx₂, hp, rfl⟩ :=
        (mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv).mp hy
      refine (mem_steinerSymmetral_iff_midpoint hu hA_cpt hA_conv).mpr
        ⟨x₂, hx₂, x₁, hx₁, hp.symm, ?_⟩
      rw [map_smul, map_add, EuclideanGeometry.orthReflection_orthReflection, add_comm]
    ext y
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hmem x hx,
      fun hy ↦ ⟨EuclideanGeometry.orthReflection u y, hmem y hy,
        EuclideanGeometry.orthReflection_orthReflection u y⟩⟩

/-- Almost-everywhere bridge between closed convex Steiner symmetrization `Set.steinerSymmetral`
and `TauCeti.steinerSymmetrization` along any unit vector `e`. -/
theorem steinerSymmetral_ae_eq_tauCeti [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) {A : Set E} (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) :
    steinerSymmetral e A =ᵐ[volume] TauCeti.steinerSymmetrization e he A := by
  have he_ne : e ≠ 0 := by intro h; simp [h] at he
  have hS_null : NullMeasurableSet (steinerSymmetral e A) volume :=
    (isCompact_steinerSymmetral e hA_cpt hA_conv).isClosed.measurableSet.nullMeasurableSet
  have hT_null : NullMeasurableSet (TauCeti.steinerSymmetrization e he A) volume :=
    TauCeti.nullMeasurableSet_steinerSymmetrization e he
      hA_cpt.isClosed.measurableSet.nullMeasurableSet
  rw [← measure_symmDiff_eq_zero_iff,
    TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero e he (hS_null.symmDiff hT_null)]
  refine Filter.Eventually.of_forall fun y ↦ ?_
  have hproj_y : ∀ t : ℝ,
      EuclideanGeometry.orthComplProj e ((y : E) + t • e) = (y : E) := fun t ↦ by
    rw [map_add, (EuclideanGeometry.orthComplProj_eq_self_iff e (y : E)).mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property),
      EuclideanGeometry.orthComplProj_smul_self, add_zero]
  let I : Set ℝ := {s : ℝ | (y : E) + s • e ∈ A}
  have hsect_y : ∀ t : ℝ, steinerLineSection e A ((y : E) + t • e) = I := fun t ↦ by
    ext s
    simp only [mem_steinerLineSection_iff, hproj_y t, he, inv_one, one_smul, mem_ofPred_eq, I]
  have hI_eq : I = steinerLineSection e A (y : E) := by simpa [I] using (hsect_y 0).symm
  have hdiff_eq :
      {t : ℝ | (y : E) + t • e ∈ steinerSymmetral e A ∆ TauCeti.steinerSymmetrization e he A} =
        {t : ℝ | (y : E) + t • e ∈ steinerSymmetral e A} ∆
          {t : ℝ | (y : E) + t • e ∈ TauCeti.steinerSymmetrization e he A} := by
    ext t; simp [Set.mem_symmDiff]
  rw [hdiff_eq, measure_symmDiff_eq_zero_iff, TauCeti.lineSection_steinerSymmetrization]
  by_cases hIne : I.Nonempty
  · have hI_Icc : I = Icc (sInf I) (sSup I) :=
      hI_eq ▸ steinerLineSection_eq_Icc_of_isCompact_convex he_ne hA_cpt hA_conv (hI_eq ▸ hIne)
    set r : ℝ := (sSup I - sInf I) / 2
    have heball : Metric.eball (0 : ℝ) (volume I / 2) = Ioo (-r) r := by
      rw [hI_Icc, Real.volume_Icc, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), Metric.eball_ofReal,
        Real.ball_eq_Ioo, zero_sub, zero_add]
    have hclosed_sect : {t : ℝ | (y : E) + t • e ∈ steinerSymmetral e A} = Icc (-r) r := by
      ext t
      rw [mem_ofPred_eq, mem_steinerSymmetral_iff_of_ne_zero he_ne, hsect_y t, he, inv_one,
        one_smul, TauCeti.inner_add_smul e he y t]
      simp only [hIne, true_and, abs_le, mem_Icc, r]
    rw [hclosed_sect, heball]
    exact Ioo_ae_eq_Icc.symm
  · have hI_empty : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hIne
    have hS_empty : {t : ℝ | (y : E) + t • e ∈ steinerSymmetral e A} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_steinerSymmetral_iff_of_ne_zero he_ne, hsect_y t,
        mem_empty_iff_false, iff_false, not_and]
      exact fun h ↦ (hIne h).elim
    rw [hS_empty, show {t : ℝ | (y : E) + t • e ∈ A} = I from rfl, hI_empty, measure_empty,
      ENNReal.zero_div, Metric.eball_zero]

end SteinerSymmetral

end Set

namespace ConvexBody

section SteinerSymmetral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed Steiner symmetral of a convex body `K : ConvexBody E` with respect to direction
`u : E`. -/
noncomputable def steinerSymmetral (u : E) (K : ConvexBody E) : ConvexBody E where
  carrier := Set.steinerSymmetral u (K : Set E)
  convex' := Set.convex_steinerSymmetral u K.isCompact K.convex
  isCompact' := Set.isCompact_steinerSymmetral u K.isCompact K.convex
  nonempty' := Set.nonempty_steinerSymmetral u K.isCompact K.convex K.nonempty

theorem steinerSymmetral_def (u : E) (K : ConvexBody E) :
    K.steinerSymmetral u =
      ⟨Set.steinerSymmetral u (K : Set E),
        Set.convex_steinerSymmetral u K.isCompact K.convex,
        Set.isCompact_steinerSymmetral u K.isCompact K.convex,
        Set.nonempty_steinerSymmetral u K.isCompact K.convex K.nonempty⟩ := rfl

@[simp, grind =]
theorem coe_steinerSymmetral (u : E) (K : ConvexBody E) :
    (K.steinerSymmetral u : Set E) = Set.steinerSymmetral u (K : Set E) := rfl

@[simp, grind =]
theorem steinerSymmetral_zero (K : ConvexBody E) : K.steinerSymmetral 0 = K :=
  ConvexBody.ext (Set.steinerSymmetral_zero (K : Set E))

@[simp, grind =]
theorem steinerSymmetral_neg (u : E) (K : ConvexBody E) :
    K.steinerSymmetral (-u) = K.steinerSymmetral u :=
  ConvexBody.ext (Set.steinerSymmetral_neg u K.isCompact K.convex)

/-- Rescaling the direction by a nonzero scalar leaves `ConvexBody.steinerSymmetral` unchanged. -/
theorem steinerSymmetral_smul_left {c : ℝ} (hc : c ≠ 0) (u : E) (K : ConvexBody E) :
    K.steinerSymmetral (c • u) = K.steinerSymmetral u :=
  ConvexBody.ext (Set.steinerSymmetral_smul_left hc u K.isCompact K.convex)

/-- The Steiner symmetral is contained in the Minkowski symmetral:
`K.steinerSymmetral u ≤ K.minkowskiSymmetral u`. -/
theorem steinerSymmetral_le_minkowskiSymmetral (u : E) (K : ConvexBody E) :
    K.steinerSymmetral u ≤ K.minkowskiSymmetral u := by
  change (K.steinerSymmetral u : Set E) ⊆ (K.minkowskiSymmetral u : Set E)
  rw [coe_steinerSymmetral, coe_minkowskiSymmetral]
  exact Set.steinerSymmetral_subset_minkowskiSymmetral u K.isCompact K.convex

@[grind =]
theorem orthReflection_image_steinerSymmetral (u : E) (K : ConvexBody E) :
    EuclideanGeometry.orthReflection u '' (K.steinerSymmetral u : Set E) =
      (K.steinerSymmetral u : Set E) :=
  Set.orthReflection_image_steinerSymmetral u K.isCompact K.convex

/-- Monotonicity of `ConvexBody.steinerSymmetral` under convex-body inclusion. -/
theorem steinerSymmetral_mono (u : E) {K L : ConvexBody E} (hKL : K ≤ L) :
    K.steinerSymmetral u ≤ L.steinerSymmetral u :=
  Set.steinerSymmetral_mono u K.isCompact K.convex L.isCompact L.convex hKL

/-- Steiner symmetrization does not increase circumradius. -/
theorem circumradius_steinerSymmetral_le (u : E) (K : ConvexBody E) :
    (K.steinerSymmetral u).circumradius ≤ K.circumradius :=
  (circumradius_mono (K.steinerSymmetral_le_minkowskiSymmetral u)).trans
    (K.circumradius_minkowskiSymmetral_le u)

@[simp, grind =]
theorem steinerSymmetral_closedBall [FiniteDimensional ℝ E] (u : E) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall (0 : E) _ hr).steinerSymmetral u = closedBall (0 : E) _ hr := by
  by_cases hu : u = 0
  · simp [hu]
  · refine le_antisymm
      ((steinerSymmetral_le_minkowskiSymmetral u _).trans_eq (minkowskiSymmetral_closedBall u hr))
      fun x hx ↦ ?_
    rw [← SetLike.mem_coe, coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint hu
      (closedBall (0 : E) _ hr).isCompact (closedBall (0 : E) _ hr).convex]
    have hrx : EuclideanGeometry.orthReflection u x ∈ closedBall (0 : E) _ hr :=
      mem_closedBall.mpr (by
        rw [dist_zero_right, LinearIsometryEquiv.norm_map]
        exact dist_zero_right x ▸ mem_closedBall.mp hx)
    exact ⟨x, hx, EuclideanGeometry.orthReflection u x, hrx, by simp,
      by rw [EuclideanGeometry.orthReflection_orthReflection]; module⟩

/-- **Hyperplane collapse**: if `K ⊆ (ℝ ∙ v)ᗮ` and `⟪u, v⟫_ℝ ≠ 0`, then the Steiner symmetral of
`K` along `u` equals its orthogonal projection onto `(ℝ ∙ u)ᗮ`. -/
theorem steinerSymmetral_eq_orthComplProj_of_subset_orthogonal {u v : E}
    (huv : ⟪u, v⟫_ℝ ≠ 0) {K : ConvexBody E} (hK : (K : Set E) ⊆ (ℝ ∙ v)ᗮ) :
    (K.steinerSymmetral u : Set E) = EuclideanGeometry.orthComplProj u '' (K : Set E) := by
  have hu : u ≠ 0 := by intro h; simp [h] at huv
  have hmid : ∀ y : E,
      (1 / 2 : ℝ) • (y + EuclideanGeometry.orthReflection u y) =
        EuclideanGeometry.orthComplProj u y := fun y ↦ by
    rw [EuclideanGeometry.orthComplProj_apply, EuclideanGeometry.orthReflection_apply]
    have hsmul : (1 / 2 : ℝ) • (y + (y - (2 * ⟪u, y⟫_ℝ / ‖u‖ ^ 2) • u)) =
        y - ((1 / 2 : ℝ) * (2 * ⟪u, y⟫_ℝ / ‖u‖ ^ 2)) • u := by module
    rw [hsmul]; congr 2; ring
  ext x
  rw [coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint hu K.isCompact K.convex,
    mem_image]
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, hp, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp <|
      (EuclideanGeometry.orthComplProj_eq_zero_iff u (x₁ - x₂)).mp (by rw [map_sub, hp, sub_self])
    have hinner_diff : ⟪x₁ - x₂, v⟫_ℝ = 0 := by
      rw [inner_sub_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hK hx₁),
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hK hx₂), sub_self]
    rw [← hc, real_inner_smul_left] at hinner_diff
    have hx12 : x₁ = x₂ := sub_eq_zero.mp <| by
      rw [← hc, (mul_eq_zero.mp hinner_diff).resolve_right huv, zero_smul]
    subst hx12
    exact ⟨x₁, hx₁, (hmid x₁).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, y, hy, rfl, (hmid y).symm⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Steiner symmetrization does not increase the mean radius: `L(S_u(K)) ≤ L(K)`. -/
theorem meanRadius_steinerSymmetral_le (u : E) (K : ConvexBody E) :
    (K.steinerSymmetral u).meanRadius ≤ K.meanRadius :=
  (meanRadius_le_of_le (K.steinerSymmetral_le_minkowskiSymmetral u)).trans_eq
    (K.meanRadius_minkowskiSymmetral u)

@[grind =]
theorem volume_steinerSymmetral (u : E) (K : ConvexBody E) :
    volume.real (K.steinerSymmetral u : Set E) = volume.real (K : Set E) := by
  by_cases hu : u = 0
  · simp [hu]
  · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    rw [← K.steinerSymmetral_smul_left (inv_ne_zero hnorm.ne') u, measureReal_def, measureReal_def,
      coe_steinerSymmetral,
      measure_congr (Set.steinerSymmetral_ae_eq_tauCeti he K.isCompact K.convex),
      TauCeti.volume_steinerSymmetrization e he K.isClosed.measurableSet.nullMeasurableSet]

@[simp, grind =]
theorem volumeRadius_steinerSymmetral (u : E) (K : ConvexBody E) :
    (K.steinerSymmetral u).volumeRadius = K.volumeRadius := by
  rw [volumeRadius_def, volumeRadius_def, K.volume_steinerSymmetral u]

/-- Steiner symmetrization does not increase the second moment of inertia: `I(S_u(K)) ≤ I(K)`. -/
theorem momentOfInertia_steinerSymmetral_le (u : E) (K : ConvexBody E) :
    (K.steinerSymmetral u).momentOfInertia ≤ K.momentOfInertia := by
  by_cases hu : u = 0
  · simp [hu]
  · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    rw [← K.steinerSymmetral_smul_left (inv_ne_zero hnorm.ne') u, momentOfInertia_def,
      momentOfInertia_def, coe_steinerSymmetral,
      setIntegral_congr_set (Set.steinerSymmetral_ae_eq_tauCeti he K.isCompact K.convex)]
    exact TauCeti.integral_norm_sq_steinerSymmetrization_le e he
      K.isClosed.measurableSet.nullMeasurableSet
      ((continuous_norm.pow 2).continuousOn.integrableOn_compact K.isCompact)

end FiniteDimensional

section StrictMeanRadiusWitness

private lemma isOpenPosMeasure_uniformSphereMeasure_finTwo :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).IsOpenPosMeasure where
  open_pos U hU := fun ⟨x, hx⟩ ↦
    ((Measure.mem_support_iff_forall x).mp (by simp) U (hU.mem_nhds hx)).ne'

/-- **Strict mean-radius decrease witness**: in `EuclideanSpace ℝ (Fin 2)`, there exist a convex
body `K` (the segment `[0, e₀ + e₁]`) and a unit vector `u` (`e₀`) with
`(K.steinerSymmetral u).meanRadius < K.meanRadius`, refuting `L(S_u A) = L(A)` in `steiner3.tex`
Eq. (4). -/
theorem exists_convexBody_meanRadius_steinerSymmetral_lt :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)),
      ‖u‖ = 1 ∧ (K.steinerSymmetral u).meanRadius < K.meanRadius := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let w : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let v : EuclideanSpace ℝ (Fin 2) := e₀ - e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₀₁
  have he₀v : ⟪e₀, v⟫_ℝ ≠ 0 := by
    rw [show v = e₀ - e₁ from rfl, inner_sub_right, real_inner_self_eq_norm_sq, he₀_norm, he₀₁]
    norm_num
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ t • w) '' Icc 0 1
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨S, (convex_Icc (0 : ℝ) 1).linear_image (LinearMap.toSpanSingleton ℝ _ w),
      isCompact_Icc.image (by fun_prop), ⟨0, 0, ⟨le_rfl, zero_le_one⟩, zero_smul _ _⟩⟩
  have hK_sub : (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (ℝ ∙ v)ᗮ := by
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left,
      show w = e₀ + e₁ from rfl, show v = e₀ - e₁ from rfl, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      he₀_norm, he₁_norm, he₀₁, he₁₀]
    ring
  have hproj_w : EuclideanGeometry.orthComplProj e₀ w = e₁ := by
    rw [show w = e₀ + e₁ from rfl, map_add, EuclideanGeometry.orthComplProj_self, zero_add,
      (EuclideanGeometry.orthComplProj_eq_self_iff e₀ e₁).mpr he₀₁]
  have hSK_seg : (K.steinerSymmetral e₀ : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun t : ℝ ↦ t • e₁) '' Icc 0 1 := by
    rw [K.steinerSymmetral_eq_orthComplProj_of_subset_orthogonal he₀v hK_sub]
    ext y
    simp only [mem_image, K, S]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hy⟩ ↦ ⟨t, ht, by rwa [map_smul, hproj_w] at hy⟩,
      fun ⟨t, ht, hy⟩ ↦ ⟨t • w, ⟨t, ht, rfl⟩, by rwa [map_smul, hproj_w]⟩⟩
  have hsup_SK_e₀ : (K.steinerSymmetral e₀).innerSupportFun e₀ = 0 :=
    le_antisymm ((K.steinerSymmetral e₀).innerSupportFun_le_iff.mpr fun x hx ↦ by
      rw [← SetLike.mem_coe, hSK_seg] at hx
      obtain ⟨t, _, rfl⟩ := hx; rw [real_inner_smul_left, he₁₀, mul_zero])
      (by
        have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K.steinerSymmetral e₀ := by
          rw [← SetLike.mem_coe, hSK_seg]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul _ _⟩
        simpa using (K.steinerSymmetral e₀).inner_le_innerSupportFun e₀ h0)
  have hsup_K_e₀ : K.innerSupportFun e₀ = 1 :=
    le_antisymm (K.innerSupportFun_le_iff.mpr fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := hx
      rw [real_inner_smul_left, show w = e₀ + e₁ from rfl, inner_add_left,
        real_inner_self_eq_norm_sq, he₀_norm, he₁₀]; linarith [ht.2])
      (by
        have h := K.inner_le_innerSupportFun e₀ (x := w) ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩
        rw [show w = e₀ + e₁ from rfl, inner_add_left, real_inner_self_eq_norm_sq,
          he₀_norm, he₁₀] at h; linarith)
  have hsup_K_neg_e₀ : K.innerSupportFun (-e₀) = 0 :=
    le_antisymm (K.innerSupportFun_le_iff.mpr fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := hx
      rw [inner_neg_right, real_inner_smul_left, show w = e₀ + e₁ from rfl, inner_add_left,
        real_inner_self_eq_norm_sq, he₀_norm, he₁₀]; linarith [ht.1])
      (by
        have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K :=
          ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul _ _⟩
        simpa using K.inner_le_innerSupportFun (-e₀) h0)
  have hsup_BK_e₀ : (K.minkowskiSymmetral e₀).innerSupportFun e₀ = 1 / 2 := by
    rw [innerSupportFun_minkowskiSymmetral, EuclideanGeometry.orthReflection_self,
      hsup_K_e₀, hsup_K_neg_e₀]; norm_num
  refine ⟨K, e₀, he₀_norm, ?_⟩
  rw [← K.meanRadius_minkowskiSymmetral e₀, meanRadius_def, meanRadius_def]
  let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun θ ↦ (K.minkowskiSymmetral e₀).innerSupportFun θ.val -
      (K.steinerSymmetral e₀).innerSupportFun θ.val
  have hopenPos := isOpenPosMeasure_uniformSphereMeasure_finTwo
  have hint_pos :
      0 < ∫ θ, f θ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) :=
    integral_pos_of_integrable_nonneg_ne_zero
      ((K.minkowskiSymmetral e₀).continuous_innerSupportFun_on_sphere.sub
        (K.steinerSymmetral e₀).continuous_innerSupportFun_on_sphere)
      ((K.minkowskiSymmetral e₀).integrable_innerSupportFun_uniformSphereMeasure.sub
        (K.steinerSymmetral e₀).integrable_innerSupportFun_uniformSphereMeasure)
      (fun θ ↦ sub_nonneg.mpr
        ((K.steinerSymmetral e₀).innerSupportFun_mono
          (K.steinerSymmetral_le_minkowskiSymmetral e₀) θ.val))
      (x := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩)
      (by dsimp [f]; rw [hsup_BK_e₀, hsup_SK_e₀]; norm_num)
  rw [show (∫ θ, f θ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (K.minkowskiSymmetral e₀).innerSupportFun θ.val
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) -
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (K.steinerSymmetral e₀).innerSupportFun θ.val
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) from
    integral_sub
      (K.minkowskiSymmetral e₀).integrable_innerSupportFun_uniformSphereMeasure
      (K.steinerSymmetral e₀).integrable_innerSupportFun_uniformSphereMeasure] at hint_pos
  linarith

end StrictMeanRadiusWitness

end SteinerSymmetral

/-! ### Iterated Steiner and Minkowski symmetrizations -/

section IteratedSymmetral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Iterated Steiner symmetrization along a sequence of directions `u : ℕ → E`. -/
noncomputable def iteratedSteinerSymmetral (u : ℕ → E) (K : ConvexBody E) : ℕ → ConvexBody E
  | 0 => K
  | n + 1 => (iteratedSteinerSymmetral u K n).steinerSymmetral (u n)

@[simp, grind =]
theorem iteratedSteinerSymmetral_zero (u : ℕ → E) (K : ConvexBody E) :
    K.iteratedSteinerSymmetral u 0 = K := rfl

@[simp, grind =]
theorem iteratedSteinerSymmetral_succ (u : ℕ → E) (K : ConvexBody E) (n : ℕ) :
    K.iteratedSteinerSymmetral u (n + 1) =
      (K.iteratedSteinerSymmetral u n).steinerSymmetral (u n) := rfl

/-- Composition law for `ConvexBody.iteratedSteinerSymmetral` across a split `m + n`. -/
theorem iteratedSteinerSymmetral_add (u : ℕ → E) (K : ConvexBody E) (m n : ℕ) :
    K.iteratedSteinerSymmetral u (m + n) =
      (K.iteratedSteinerSymmetral u m).iteratedSteinerSymmetral (fun k ↦ u (m + k)) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, iteratedSteinerSymmetral_succ, ih, iteratedSteinerSymmetral_succ]

/-- Monotonicity of `ConvexBody.iteratedSteinerSymmetral` in the initial convex body. -/
theorem iteratedSteinerSymmetral_mono (u : ℕ → E) {K L : ConvexBody E} (hKL : K ≤ L) (n : ℕ) :
    K.iteratedSteinerSymmetral u n ≤ L.iteratedSteinerSymmetral u n := by
  induction n with
  | zero => exact hKL
  | succ k ih => exact steinerSymmetral_mono (u k) ih

@[simp, grind =]
theorem iteratedSteinerSymmetral_closedBall [FiniteDimensional ℝ E] (u : ℕ → E) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) :
    (closedBall (0 : E) _ hr).iteratedSteinerSymmetral u n = closedBall (0 : E) _ hr := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iteratedSteinerSymmetral_succ, ih, steinerSymmetral_closedBall]

/-- Iterated Minkowski symmetrization along a sequence of directions `u : ℕ → E`. -/
noncomputable def iteratedMinkowskiSymmetral (u : ℕ → E) (K : ConvexBody E) : ℕ → ConvexBody E
  | 0 => K
  | n + 1 => (iteratedMinkowskiSymmetral u K n).minkowskiSymmetral (u n)

@[simp, grind =]
theorem iteratedMinkowskiSymmetral_zero (u : ℕ → E) (K : ConvexBody E) :
    K.iteratedMinkowskiSymmetral u 0 = K := rfl

@[simp, grind =]
theorem iteratedMinkowskiSymmetral_succ (u : ℕ → E) (K : ConvexBody E) (n : ℕ) :
    K.iteratedMinkowskiSymmetral u (n + 1) =
      (K.iteratedMinkowskiSymmetral u n).minkowskiSymmetral (u n) := rfl

/-- Composition law for `ConvexBody.iteratedMinkowskiSymmetral` across a split `m + n`. -/
theorem iteratedMinkowskiSymmetral_add (u : ℕ → E) (K : ConvexBody E) (m n : ℕ) :
    K.iteratedMinkowskiSymmetral u (m + n) =
      (K.iteratedMinkowskiSymmetral u m).iteratedMinkowskiSymmetral (fun k ↦ u (m + k)) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, iteratedMinkowskiSymmetral_succ, ih, iteratedMinkowskiSymmetral_succ]

/-- Monotonicity of `ConvexBody.iteratedMinkowskiSymmetral` in the initial convex body. -/
theorem iteratedMinkowskiSymmetral_mono (u : ℕ → E) {K L : ConvexBody E} (hKL : K ≤ L) (n : ℕ) :
    K.iteratedMinkowskiSymmetral u n ≤ L.iteratedMinkowskiSymmetral u n := by
  induction n with
  | zero => exact hKL
  | succ k ih => exact minkowskiSymmetral_mono (u k) ih

@[simp, grind =]
theorem iteratedMinkowskiSymmetral_closedBall [FiniteDimensional ℝ E] (u : ℕ → E) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) :
    (closedBall (0 : E) _ hr).iteratedMinkowskiSymmetral u n = closedBall (0 : E) _ hr := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iteratedMinkowskiSymmetral_succ, ih, minkowskiSymmetral_closedBall]

/-- At every step `n`, the iterated Steiner symmetral is contained in the iterated Minkowski
symmetral. -/
theorem iteratedSteinerSymmetral_le_iteratedMinkowskiSymmetral (u : ℕ → E) (K : ConvexBody E)
    (n : ℕ) :
    K.iteratedSteinerSymmetral u n ≤ K.iteratedMinkowskiSymmetral u n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact (steinerSymmetral_mono (u k) ih).trans
      ((K.iteratedMinkowskiSymmetral u k).steinerSymmetral_le_minkowskiSymmetral (u k))

/-- Positive homogeneous scaling equivariance of Steiner symmetrization. -/
theorem steinerSymmetral_smul_of_pos {c : ℝ} (hc : 0 < c) (u : E) (K : ConvexBody E) :
    (c • K).steinerSymmetral u = c • K.steinerSymmetral u := by
  by_cases hu : u = 0
  · simp [hu]
  ext x
  change x ∈ ((c • K).steinerSymmetral u : Set E) ↔ x ∈ (c • K.steinerSymmetral u : Set E)
  rw [coe_steinerSymmetral, coe_smul, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne',
    coe_steinerSymmetral,
    Set.mem_steinerSymmetral_iff_midpoint hu (K.isCompact.smul c) (K.convex.smul c),
    Set.mem_steinerSymmetral_iff_midpoint hu K.isCompact K.convex]
  constructor
  · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, hproj, hx⟩
    refine ⟨y₁, hy₁, y₂, hy₂,
      smul_right_injective E hc.ne' (by simpa [map_smul] using hproj), ?_⟩
    rw [hx, map_smul, ← smul_add, smul_comm (1 / 2 : ℝ) c, inv_smul_smul₀ hc.ne']
  · rintro ⟨y₁, hy₁, y₂, hy₂, hproj, hx⟩
    refine ⟨c • y₁, smul_mem_smul_set hy₁, c • y₂, smul_mem_smul_set hy₂,
      by rw [map_smul, map_smul, hproj], ?_⟩
    rw [show x = c • ((1 / 2 : ℝ) • (y₁ + EuclideanGeometry.orthReflection u y₂)) by
        rw [← hx, smul_inv_smul₀ hc.ne'], map_smul, ← smul_add, smul_comm c (1 / 2 : ℝ)]

/-- Positive homogeneous scaling equivariance of iterated Steiner symmetrization. -/
theorem iteratedSteinerSymmetral_smul_of_pos {c : ℝ} (hc : 0 < c) (u : ℕ → E)
    (K : ConvexBody E) (n : ℕ) :
    (c • K).iteratedSteinerSymmetral u n = c • K.iteratedSteinerSymmetral u n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iteratedSteinerSymmetral_succ, ih, steinerSymmetral_smul_of_pos hc]; rfl

section FiniteDimensional

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

@[simp, grind =]
theorem volume_iteratedSteinerSymmetral (u : ℕ → E) (K : ConvexBody E) (n : ℕ) :
    volume.real (K.iteratedSteinerSymmetral u n : Set E) = volume.real (K : Set E) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iteratedSteinerSymmetral_succ, volume_steinerSymmetral, ih]

@[simp, grind =]
theorem meanRadius_iteratedMinkowskiSymmetral (u : ℕ → E) (K : ConvexBody E) (n : ℕ) :
    (K.iteratedMinkowskiSymmetral u n).meanRadius = K.meanRadius := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iteratedMinkowskiSymmetral_succ, meanRadius_minkowskiSymmetral, ih]

/-- The mean radius along an iterated Steiner symmetrization sequence is antitone. -/
theorem meanRadius_iteratedSteinerSymmetral_antitone (u : ℕ → E) (K : ConvexBody E) :
    Antitone fun n ↦ (K.iteratedSteinerSymmetral u n).meanRadius :=
  antitone_nat_of_succ_le fun n ↦
    (K.iteratedSteinerSymmetral u n).meanRadius_steinerSymmetral_le (u n)

end FiniteDimensional

end IteratedSymmetral

end ConvexBody
