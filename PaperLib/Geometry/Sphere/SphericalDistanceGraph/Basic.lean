module

public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.CompactTheta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Spherical Distance Graphs on Unit Spheres

On the unit sphere `Metric.sphere (0 : E) 1` of a real inner product space `E`, the spherical
distance graph `PaperLib.SimpleGraph.sphericalDistanceGraph E t` connects distinct unit vectors
`x ≠ y` with inner product `⟪(x : E), (y : E)⟫_ℝ = t`.

## Main declarations

* `PaperLib.SimpleGraph.sphericalDistanceGraph`, `PaperLib.SimpleGraph.sphericalDistanceGraph_def`,
  `PaperLib.SimpleGraph.sphericalDistanceGraph_adj`.
* `PaperLib.SimpleGraph.sphericalDistanceGraphIso`,
  `PaperLib.SimpleGraph.sphericalDistanceGraphIso_def`,
  `PaperLib.SimpleGraph.sphericalDistanceGraphIso_apply`,
  `PaperLib.SimpleGraph.sphericalDistanceGraphIso_symm`,
  `PaperLib.SimpleGraph.sphericalDistanceGraphIso_symm_apply`,
  `PaperLib.SimpleGraph.sphericalDistanceGraphIso_refl`,
  `PaperLib.SimpleGraph.sphericalDistanceGraphIso_trans`.
* `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_congr`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure_congr`.
* `PaperLib.SimpleGraph.sphericalDistanceGraph_adj_iff_of_lt_one`,
  `PaperLib.SimpleGraph.isClosed_edgeSet_sphericalDistanceGraph`,
  `PaperLib.SimpleGraph.sphericalDistanceGraph_eq_bot_of_one_lt_abs`,
  `PaperLib.SimpleGraph.sphericalDistanceGraph_one`,
  `PaperLib.SimpleGraph.sphericalDistanceGraph_neg_one_adj_iff`.

## References

* C. Bachoc, G. Nebe, F. M. de Oliveira Filho, and F. Vallentin, *Lower bounds for measurable
  chromatic numbers*, Geom. Funct. Anal. **19** (2009), no. 3, 645–661,
  `doi:10.1007/s00039-009-0013-7`.
* A. M. Raigorodskii, *On the chromatic numbers of spheres in `ℝⁿ`*, Combinatorica **32** (2012),
  no. 1, 111–123, `doi:10.1007/s00493-012-2709-9`.
* K. Castillo, *A proof of the Szegő conjecture on Jacobi extrema*, arXiv:2608.01404 (2026)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti.Probability
open scoped InnerProductSpace

namespace PaperLib

namespace SimpleGraph

section SphericalDistanceGraph

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable (E) in
/-- The **spherical distance graph** on `Metric.sphere (0 : E) 1` with parameter `t : ℝ`: distinct
unit vectors `x` and `y` are adjacent iff `⟪(x : E), (y : E)⟫_ℝ = t`. -/
def sphericalDistanceGraph (t : ℝ) : SimpleGraph (sphere (0 : E) 1) where
  Adj x y := x ≠ y ∧ ⟪(x : E), (y : E)⟫_ℝ = t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [real_inner_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (E) in
/-- Definitional unfolding of `PaperLib.SimpleGraph.sphericalDistanceGraph`. -/
theorem sphericalDistanceGraph_def (t : ℝ) : sphericalDistanceGraph E t =
    { Adj := fun x y ↦ x ≠ y ∧ ⟪(x : E), (y : E)⟫_ℝ = t
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [real_inner_comm, h.2]⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp, grind =] theorem sphericalDistanceGraph_adj {t : ℝ} (x y : sphere (0 : E) 1) :
    (sphericalDistanceGraph E t).Adj x y ↔ x ≠ y ∧ ⟪(x : E), (y : E)⟫_ℝ = t := Iff.rfl

/-- Every `U : E ≃ₗᵢ[ℝ] F` induces a graph isomorphism `sphericalDistanceGraph E t ≃g
sphericalDistanceGraph F t` via `U.sphereEquiv 1`. -/
def sphericalDistanceGraphIso (U : E ≃ₗᵢ[ℝ] F) (t : ℝ) :
    sphericalDistanceGraph E t ≃g sphericalDistanceGraph F t where
  toEquiv := U.sphereEquiv 1
  map_rel_iff' := by simp [sphericalDistanceGraph_adj, U.inner_map_map]

/-- Definitional unfolding of `PaperLib.SimpleGraph.sphericalDistanceGraphIso`. -/
theorem sphericalDistanceGraphIso_def (U : E ≃ₗᵢ[ℝ] F) (t : ℝ) : sphericalDistanceGraphIso U t =
    { toEquiv := U.sphereEquiv 1
      map_rel_iff' := by simp [sphericalDistanceGraph_adj, U.inner_map_map] } := (rfl)

@[simp, grind =] theorem sphericalDistanceGraphIso_apply (U : E ≃ₗᵢ[ℝ] F) (t : ℝ)
    (x : sphere (0 : E) 1) : sphericalDistanceGraphIso U t x = U.sphereEquiv 1 x := (rfl)

@[simp, grind =] theorem sphericalDistanceGraphIso_symm (U : E ≃ₗᵢ[ℝ] F) (t : ℝ) :
    (sphericalDistanceGraphIso U t).symm = sphericalDistanceGraphIso U.symm t :=
  RelIso.ext fun _ ↦ (sphericalDistanceGraphIso U t).injective (Subtype.ext (by simp))

/-- Evaluating `(sphericalDistanceGraphIso U t).symm` agrees with `U.symm.sphereEquiv 1`. -/
theorem sphericalDistanceGraphIso_symm_apply (U : E ≃ₗᵢ[ℝ] F) (t : ℝ) (y : sphere (0 : F) 1) :
    (sphericalDistanceGraphIso U t).symm y = U.symm.sphereEquiv 1 y := by simp

@[simp, grind =] theorem sphericalDistanceGraphIso_refl (t : ℝ) :
    sphericalDistanceGraphIso (LinearIsometryEquiv.refl ℝ E) t = _root_.SimpleGraph.Iso.refl :=
  RelIso.ext fun _ ↦ Subtype.ext (by simp)

@[simp, grind =] theorem sphericalDistanceGraphIso_trans (U : E ≃ₗᵢ[ℝ] F) (U' : F ≃ₗᵢ[ℝ] G)
    (t : ℝ) : sphericalDistanceGraphIso (U.trans U') t =
      (sphericalDistanceGraphIso U t).trans (sphericalDistanceGraphIso U' t) :=
  RelIso.ext fun _ ↦ Subtype.ext (by simp)

/-- **Orthogonal invariance of `compactLovaszTheta` on spherical distance graphs** under any
measure-preserving `U.sphereHomeomorph 1`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_congr [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure (sphere (0 : E) 1)}
    {ν : Measure (sphere (0 : F) 1)} (U : E ≃ₗᵢ[ℝ] F) (t : ℝ)
    (hU : MeasurePreserving (U.sphereHomeomorph 1) μ ν) :
    compactLovaszTheta (sphericalDistanceGraph E t) μ =
      compactLovaszTheta (sphericalDistanceGraph F t) ν :=
  compactLovaszTheta_congr (U.sphereHomeomorph 1) hU fun x y ↦ by
    simp [sphericalDistanceGraph_adj, (U.sphereHomeomorph 1).injective.eq_iff, U.inner_map_map]

/-- **Invariance of `compactLovaszTheta` on `uniformSphereMeasure`** under any `U : E ≃ₗᵢ[ℝ] F`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure_congr
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (U : E ≃ₗᵢ[ℝ] F) (t : ℝ) :
    compactLovaszTheta (sphericalDistanceGraph E t) (uniformSphereMeasure E) =
      compactLovaszTheta (sphericalDistanceGraph F t) (uniformSphereMeasure F) := by
  refine compactLovaszTheta_sphericalDistanceGraph_congr U t ⟨(U.sphereHomeomorph 1).measurable, ?_⟩
  rw [show (U.sphereHomeomorph 1 : sphere (0 : E) 1 → sphere (0 : F) 1) =
    Subtype.map U fun x hx ↦ by simpa using hx by ext x; simp]
  exact U.map_uniformSphereMeasure

/-- When `t < 1`, distinctness `x ≠ y` in `sphericalDistanceGraph E t` is automatic. -/
theorem sphericalDistanceGraph_adj_iff_of_lt_one {t : ℝ} (ht : t < 1) (x y : sphere (0 : E) 1) :
    (sphericalDistanceGraph E t).Adj x y ↔ ⟪(x : E), (y : E)⟫_ℝ = t := by
  rw [sphericalDistanceGraph_adj, and_iff_right_iff_imp]; rintro hinner rfl
  linarith [show ⟪(x : E), (x : E)⟫_ℝ = 1 by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]]

/-- For `t < 1`, the edge set of `sphericalDistanceGraph E t` is closed in `S(E) × S(E)`. -/
theorem isClosed_edgeSet_sphericalDistanceGraph {t : ℝ} (ht : t < 1) :
    IsClosed {p : sphere (0 : E) 1 × sphere (0 : E) 1 |
      (sphericalDistanceGraph E t).Adj p.1 p.2} := by
  rw [show {p : sphere (0 : E) 1 × sphere (0 : E) 1 | (sphericalDistanceGraph E t).Adj p.1 p.2} =
    {p : sphere (0 : E) 1 × sphere (0 : E) 1 | ⟪(p.1 : E), (p.2 : E)⟫_ℝ = t} by
      ext p; exact sphericalDistanceGraph_adj_iff_of_lt_one ht p.1 p.2]
  exact isClosed_eq (continuous_inner.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd))) continuous_const

/-- Whenever `1 < |t|`, `sphericalDistanceGraph E t` is the edgeless graph `⊥`. -/
theorem sphericalDistanceGraph_eq_bot_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) :
    sphericalDistanceGraph E t = ⊥ := by
  ext x y
  simp only [sphericalDistanceGraph_adj, _root_.SimpleGraph.bot_adj, iff_false, not_and]
  intro _ hinner
  have hcs := abs_real_inner_le_norm (x : E) (y : E)
  rw [hinner, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at hcs; linarith

/-- At `t = 1`, `sphericalDistanceGraph E 1` is the edgeless graph `⊥`. -/
@[simp] theorem sphericalDistanceGraph_one : sphericalDistanceGraph E 1 = ⊥ := by
  ext x y
  simp only [sphericalDistanceGraph_adj, _root_.SimpleGraph.bot_adj, iff_false, not_and]
  intro hne hinner
  refine hne (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp ?_)))
  have hsq : ‖(x : E) - (y : E)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, hinner]; ring
  nlinarith [norm_nonneg ((x : E) - (y : E))]

/-- At `t = -1`, `x` and `y` are adjacent in `sphericalDistanceGraph E (-1)` iff `y = -x`. -/
theorem sphericalDistanceGraph_neg_one_adj_iff (x y : sphere (0 : E) 1) :
    (sphericalDistanceGraph E (-1)).Adj x y ↔ y = -x := by
  rw [sphericalDistanceGraph_adj_iff_of_lt_one (by norm_num : (-1 : ℝ) < 1)]
  refine ⟨fun hinner ↦ Subtype.ext (coe_neg_sphere x ▸
    eq_neg_of_add_eq_zero_right (norm_eq_zero.mp ?_)), fun h ↦ ?_⟩
  · have hsq : ‖(x : E) + (y : E)‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, hinner]; ring
    nlinarith [norm_nonneg ((x : E) + (y : E))]
  · rw [h, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
    norm_num

/-- Positive benchmark on `S² ⊂ ℝ³`: `e₀` and `e₁` are adjacent in
`sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) 0`. -/
theorem sphericalDistanceGraph_fin_three_zero_adj :
    (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) 0).Adj
      ⟨EuclideanSpace.single 0 1, by simp⟩ ⟨EuclideanSpace.single 1 1, by simp⟩ := by
  rw [sphericalDistanceGraph_adj_iff_of_lt_one zero_lt_one, EuclideanSpace.inner_single_left]; simp

/-- Negative benchmark on `S² ⊂ ℝ³`: `e₀` and `e₁` are not adjacent in
`sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem not_sphericalDistanceGraph_fin_three_one_adj :
    ¬ (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) 1).Adj
      ⟨EuclideanSpace.single 0 1, by simp⟩ ⟨EuclideanSpace.single 1 1, by simp⟩ := by simp

end SphericalDistanceGraph

end SimpleGraph

end PaperLib
