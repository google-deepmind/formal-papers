module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Squared Distance Gradients, Normal-Cone Projections, and Polar-Cone Duality

Moreau-envelope differentiability of squared point-to-set distances, metric-projection
characterizations of convex normal cones, and conic polarity/conjugacy/proximal duality in real
inner product and Hilbert spaces (Bauschke and Combettes, *Convex Analysis and Monotone Operator
Theory in Hilbert Spaces*, Chapters 6 and 12; Rockafellar and Wets, *Variational Analysis*,
Chapters 6 and 11), building on `Optimization.metricProj`, `Optimization.normalCone`,
`Optimization.polarCone`, `Optimization.erealIndicator`, and `TauCeti.fenchelConjugate`:

1. **Squared distance identities, Fréchet gradient, and `C¹` regularity**: for a nonempty closed
   convex subset `C` of a real Hilbert space `H`, `dist x (metricProj C x) = Metric.infDist x C`,
   `y ↦ y - metricProj C y` is globally `1`-Lipschitz, and both `(1 / 2) * Metric.infDist · C ^ 2`
   and `Metric.infDist · C ^ 2` are `C¹` with Riesz gradients `x - metricProj C x` and
   `2 • (x - metricProj C x)`.
2. **Metric-projection characterizations of the convex normal cone**: equivalence of
   `u ∈ normalCone C z`, `∀ α > 0, z = metricProj C (z + α • u)`, and
   `∃ α > 0, z = metricProj C (z + α • u)`, together with normal-cone membership of the
   projection residual `w - metricProj C w` and its nonnegative multiples.
3. **Conic normal-cone reciprocity, polar Fenchel conjugate, and proximal polar maximization**:
   complementarity characterization `y ∈ normalCone K z ↔ z ∈ K ∧ y ∈ polarCone K ∧ ⟪y, z⟫_ℝ = 0`,
   symmetry `z ∈ normalCone (polarCone K) y ↔ y ∈ normalCone K z` for nonempty closed convex
   cones, Fenchel conjugacy `ι_K^* = ι_{K°}`, and closed-form proximal quadratic maximization over
   `polarCone K` with exact quadratic growth gap.
4. **Concrete nonnegative-orthant witnesses in `ℝ²`**: explicit squared-distance gradient and
   proximal polar-cone maximization witnesses on `ProperCone.nonnegOrthant (Fin 2)`.

## Main declarations

- **Squared distance gradient & `C¹` smoothness**:
  `Optimization.dist_metricProj_eq_infDist`, `Optimization.norm_sub_metricProj_eq_infDist`,
  `Optimization.norm_sub_metricProj_sq_eq_infDist_sq`, `Optimization.hasFDerivAt_half_infDist_sq`,
  `Optimization.hasGradientAt_half_infDist_sq`, `Optimization.hasFDerivAt_infDist_sq`,
  `Optimization.hasGradientAt_infDist_sq`, `Optimization.gradient_half_infDist_sq`,
  `Optimization.gradient_infDist_sq`, `Optimization.lipschitzWith_one_sub_metricProj`,
  `Optimization.contDiff_half_infDist_sq`, `Optimization.contDiff_infDist_sq`.
- **Normal-cone projection characterizations**:
  `Optimization.mem_normalCone_iff_forall_metricProj`,
  `Optimization.mem_normalCone_iff_exists_metricProj`, `Optimization.mem_normalCone_tfae`,
  `Optimization.sub_metricProj_mem_normalCone`, `Optimization.smul_sub_metricProj_mem_normalCone`.
- **Conic normal-cone reciprocity, polar conjugate, and proximal maximization**:
  `Optimization.mem_normalCone_cone_iff`, `Optimization.mem_normalCone_polarCone_iff`,
  `Optimization.fenchelConjugate_erealIndicator_cone_apply`,
  `Optimization.fenchelConjugate_erealIndicator_cone`,
  `Optimization.polarCone_proximal_maximizer_mem`, `Optimization.polarCone_proximal_quad_le`,
  `Optimization.polarCone_proximal_quad_eq`, `Optimization.polarCone_proximal_le_maximizer`.
- **Concrete `ℝ²` nonnegative-orthant witnesses**:
  `Optimization.nonnegOrthant_half_infDist_sq_witness`,
  `Optimization.nonnegOrthant_polar_proximal_witness`.

## References

* Alberto De Marchi, *Affordable mixed-integer Lagrangian methods: optimality conditions and
  convergence analysis*, arXiv:2406.12436 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Gradient InnerProductSpace NNReal Topology

namespace Optimization

/-! ### Squared distance identity, Fréchet gradient, and `C¹` regularity -/

section SquaredDistanceGradient
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a nonempty closed convex set `C ⊆ H`, the metric projection attains the metric distance
`Metric.infDist x C`. -/
theorem dist_metricProj_eq_infDist {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    dist x (metricProj C x) = Metric.infDist x C := by
  rw [dist_eq_norm, metricProj_eq_hilbertProjection hne hclosed hconv,
    GameTheory.norm_sub_hilbertProjection_eq_iInf C hne hclosed.isComplete hconv x,
    Metric.infDist_eq_iInf]
  exact iInf_congr fun y ↦ (dist_eq_norm x y.val).symm

/-- Norm form of the point-to-set distance attainment `‖x - metricProj C x‖ = Metric.infDist x C`
for a nonempty closed convex set `C ⊆ H`. -/
theorem norm_sub_metricProj_eq_infDist {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    ‖x - metricProj C x‖ = Metric.infDist x C := by
  rw [← dist_eq_norm, dist_metricProj_eq_infDist hne hclosed hconv x]

/-- Squared-norm form of the point-to-set distance identity
`‖x - metricProj C x‖ ^ 2 = Metric.infDist x C ^ 2` for a nonempty closed convex set `C ⊆ H`. -/
theorem norm_sub_metricProj_sq_eq_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    ‖x - metricProj C x‖ ^ 2 = Metric.infDist x C ^ 2 := by
  rw [norm_sub_metricProj_eq_infDist hne hclosed hconv x]

private lemma abs_half_infDist_sq_sub_le {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x h : H) :
    |(1 / 2 : ℝ) * Metric.infDist (x + h) C ^ 2 - (1 / 2 : ℝ) * Metric.infDist x C ^ 2 -
        ⟪x - metricProj C x, h⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
  set px := metricProj C x
  set pxh := metricProj C (x + h)
  have hdx : Metric.infDist x C ^ 2 = ‖x - px‖ ^ 2 :=
    (norm_sub_metricProj_sq_eq_infDist_sq hne hclosed hconv x).symm
  have hdxh : Metric.infDist (x + h) C ^ 2 = ‖x + h - pxh‖ ^ 2 :=
    (norm_sub_metricProj_sq_eq_infDist_sq hne hclosed hconv (x + h)).symm
  have hup_dist : Metric.infDist (x + h) C ≤ ‖(x - px) + h‖ := by
    have hm := Metric.infDist_le_dist_of_mem (x := x + h) (metricProj_mem hne hclosed hconv x)
    rwa [dist_eq_norm, show x + h - px = (x - px) + h by abel] at hm
  have hup_sq : Metric.infDist (x + h) C ^ 2 ≤ ‖x - px‖ ^ 2 + 2 * ⟪x - px, h⟫_ℝ + ‖h‖ ^ 2 := by
    have hnn : 0 ≤ Metric.infDist (x + h) C := Metric.infDist_nonneg
    have hsq : Metric.infDist (x + h) C ^ 2 ≤ ‖(x - px) + h‖ ^ 2 := by
      nlinarith [norm_nonneg ((x - px) + h)]
    rwa [norm_add_sq_real] at hsq
  have hlo_dist : Metric.infDist x C ≤ ‖x - pxh‖ := by
    have hm := Metric.infDist_le_dist_of_mem (x := x) (metricProj_mem hne hclosed hconv (x + h))
    rwa [dist_eq_norm] at hm
  have hlo_sq : Metric.infDist x C ^ 2 ≤ ‖x - pxh‖ ^ 2 := by
    have hnn : 0 ≤ Metric.infDist x C := Metric.infDist_nonneg
    nlinarith [norm_nonneg (x - pxh)]
  have hexp_xh : ‖x + h - pxh‖ ^ 2 = ‖x - pxh‖ ^ 2 + 2 * ⟪x - pxh, h⟫_ℝ + ‖h‖ ^ 2 := by
    rw [show x + h - pxh = (x - pxh) + h by abel, norm_add_sq_real]
  have hsplit : ⟪x - pxh, h⟫_ℝ = ⟪x - px, h⟫_ℝ + ⟪px - pxh, h⟫_ℝ := by
    rw [show x - pxh = (x - px) + (px - pxh) by abel, inner_add_left]
  have hlip : ‖px - pxh‖ ≤ ‖h‖ := by
    have hl := (lipschitzWith_one_metricProj C).dist_le_mul x (x + h)
    simpa [px, pxh, dist_eq_norm] using hl
  have hcs : -‖h‖ ^ 2 ≤ ⟪px - pxh, h⟫_ℝ := by
    have habs : |⟪px - pxh, h⟫_ℝ| ≤ ‖px - pxh‖ * ‖h‖ := abs_real_inner_le_norm (px - pxh) h
    have hmul : ‖px - pxh‖ * ‖h‖ ≤ ‖h‖ ^ 2 := by nlinarith [norm_nonneg h]
    linarith [neg_le_of_abs_le habs]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [hdxh, hlo_sq, hexp_xh, hsplit, hcs]
  · linarith [hdx, hup_sq]

/-- For a nonempty closed convex set `C ⊆ H`, the Moreau-envelope functional
`y ↦ (1 / 2) * Metric.infDist y C ^ 2` has Fréchet derivative
`InnerProductSpace.toDual ℝ H (x - metricProj C x)` at every `x : H`. -/
theorem hasFDerivAt_half_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y C ^ 2)
      (InnerProductSpace.toDual ℝ H (x - metricProj C x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : H) (mul_pos zero_lt_two hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
  have hquad := abs_half_infDist_sq_sub_le hne hclosed hconv x h
  nlinarith [norm_nonneg h]

/-- For a nonempty closed convex set `C ⊆ H`, the functional
`y ↦ (1 / 2) * Metric.infDist y C ^ 2` has Riesz gradient `x - metricProj C x` at every
`x : H`. -/
theorem hasGradientAt_half_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y C ^ 2) (x - metricProj C x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_half_infDist_sq hne hclosed hconv x)

/-- For a nonempty closed convex set `C ⊆ H`, the squared distance functional
`y ↦ Metric.infDist y C ^ 2` has Fréchet derivative
`InnerProductSpace.toDual ℝ H ((2 : ℝ) • (x - metricProj C x))` at every `x : H`. -/
theorem hasFDerivAt_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    HasFDerivAt (fun y ↦ Metric.infDist y C ^ 2)
      (InnerProductSpace.toDual ℝ H ((2 : ℝ) • (x - metricProj C x))) x := by
  have h2 := (hasFDerivAt_half_infDist_sq hne hclosed hconv x).const_smul (2 : ℝ)
  have hfn : ((2 : ℝ) • fun y : H ↦ (1 / 2 : ℝ) * Metric.infDist y C ^ 2) =
      (fun y : H ↦ Metric.infDist y C ^ 2) := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rwa [hfn, ← map_smul] at h2

/-- For a nonempty closed convex set `C ⊆ H`, the squared distance functional
`y ↦ Metric.infDist y C ^ 2` has Riesz gradient `(2 : ℝ) • (x - metricProj C x)` at every
`x : H`. -/
theorem hasGradientAt_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    HasGradientAt (fun y ↦ Metric.infDist y C ^ 2) ((2 : ℝ) • (x - metricProj C x)) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_infDist_sq hne hclosed hconv x)

/-- Riesz gradient formula `∇ (fun y ↦ (1 / 2) * Metric.infDist y C ^ 2) x = x - metricProj C x`
for a nonempty closed convex set `C ⊆ H`. -/
theorem gradient_half_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    ∇ (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y C ^ 2) x = x - metricProj C x :=
  (hasGradientAt_half_infDist_sq hne hclosed hconv x).gradient

/-- Riesz gradient formula `∇ (fun y ↦ Metric.infDist y C ^ 2) x = (2 : ℝ) • (x - metricProj C x)`
for a nonempty closed convex set `C ⊆ H`. -/
theorem gradient_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) :
    ∇ (fun y ↦ Metric.infDist y C ^ 2) x = (2 : ℝ) • (x - metricProj C x) :=
  (hasGradientAt_infDist_sq hne hclosed hconv x).gradient

/-- The projection residual operator `y ↦ y - metricProj C y` is globally `1`-Lipschitz
(non-expansive) on `H` for any subset `C : Set H`. -/
theorem lipschitzWith_one_sub_metricProj (C : Set H) :
    LipschitzWith 1 (fun y : H ↦ y - metricProj C y) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set d := x - y
  set q := metricProj C x - metricProj C y
  have hfirm : ‖q‖ ^ 2 ≤ ⟪d, q⟫_ℝ := norm_metricProj_sub_sq_le_inner C x y
  have hsub : (x - metricProj C x) - (y - metricProj C y) = d - q := by dsimp [d, q]; abel
  rw [hsub]
  have hsq : ‖d - q‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg ‖q‖]
  nlinarith [norm_nonneg (d - q), norm_nonneg d]

/-- For a nonempty closed convex set `C ⊆ H`, the half-squared distance functional
`y ↦ (1 / 2) * Metric.infDist y C ^ 2` belongs to `C¹(H, ℝ)`. -/
theorem contDiff_half_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) :
    ContDiff ℝ 1 (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y C ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_half_infDist_sq hne hclosed hconv x).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y C ^ 2) =
      fun x ↦ InnerProductSpace.toDual ℝ H (x - metricProj C x) :=
    funext fun x ↦ (hasFDerivAt_half_infDist_sq hne hclosed hconv x).fderiv
  rw [hfd]
  exact (InnerProductSpace.toDual ℝ H).continuous.comp
    (lipschitzWith_one_sub_metricProj C).continuous

/-- For a nonempty closed convex set `C ⊆ H`, the squared distance functional
`y ↦ Metric.infDist y C ^ 2` belongs to `C¹(H, ℝ)`. -/
theorem contDiff_infDist_sq {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) :
    ContDiff ℝ 1 (fun y ↦ Metric.infDist y C ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_infDist_sq hne hclosed hconv x).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (fun y ↦ Metric.infDist y C ^ 2) =
      fun x ↦ InnerProductSpace.toDual ℝ H ((2 : ℝ) • (x - metricProj C x)) :=
    funext fun x ↦ (hasFDerivAt_infDist_sq hne hclosed hconv x).fderiv
  rw [hfd]
  exact (InnerProductSpace.toDual ℝ H).continuous.comp
    (continuous_const.smul (lipschitzWith_one_sub_metricProj C).continuous)

end SquaredDistanceGradient

/-! ### Metric-projection characterizations of the convex normal cone -/

section NormalConeProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Universal step-size projection characterization of the convex normal cone: for a nonempty
closed convex set `C ⊆ H`, `u ∈ normalCone C z` holds if and only if
`z = metricProj C (z + α • u)` for every `α > 0`. -/
theorem mem_normalCone_iff_forall_metricProj {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {z u : H} :
    u ∈ normalCone C z ↔ ∀ α : ℝ, 0 < α → z = metricProj C (z + α • u) := by
  rw [mem_normalCone_iff]
  refine ⟨fun ⟨hz, hvi⟩ α hα ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_metricProj_iff hne hclosed hconv]
    refine ⟨hz, fun y hy ↦ ?_⟩
    rw [add_sub_cancel_left, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hα.le (hvi y hy)
  · have h1 := (eq_metricProj_iff hne hclosed hconv).mp (h 1 one_pos)
    refine ⟨h1.1, fun y hy ↦ ?_⟩
    have hy' := h1.2 y hy
    rwa [one_smul, add_sub_cancel_left] at hy'

/-- Existential step-size projection characterization of the convex normal cone: for a nonempty
closed convex set `C ⊆ H`, `u ∈ normalCone C z` holds if and only if there exists `α > 0` with
`z = metricProj C (z + α • u)`. -/
theorem mem_normalCone_iff_exists_metricProj {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {z u : H} :
    u ∈ normalCone C z ↔ ∃ α : ℝ, 0 < α ∧ z = metricProj C (z + α • u) := by
  refine ⟨fun hu ↦ ⟨1, one_pos,
    (mem_normalCone_iff_forall_metricProj hne hclosed hconv).mp hu 1 one_pos⟩, ?_⟩
  rintro ⟨α, hα, hz⟩
  obtain ⟨hzC, hvi⟩ := (eq_metricProj_iff hne hclosed hconv).mp hz
  refine mem_normalCone_iff.mpr ⟨hzC, fun y hy ↦ ?_⟩
  have hy' := hvi y hy
  rw [add_sub_cancel_left, real_inner_smul_left] at hy'
  nlinarith

/-- Three-way equivalence (`List.TFAE`) between normal-cone membership `u ∈ normalCone C z`,
ray-projection invariance for all `α > 0`, and single-step projection invariance for some
`α > 0`. -/
theorem mem_normalCone_tfae {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (z u : H) :
    List.TFAE
      [ u ∈ normalCone C z,
        ∀ α : ℝ, 0 < α → z = metricProj C (z + α • u),
        ∃ α : ℝ, 0 < α ∧ z = metricProj C (z + α • u) ] := by
  tfae_have 1 ↔ 2 := mem_normalCone_iff_forall_metricProj hne hclosed hconv
  tfae_have 1 ↔ 3 := mem_normalCone_iff_exists_metricProj hne hclosed hconv
  tfae_finish

/-- For any nonempty closed convex set `C ⊆ H` and `w : H`, the projection residual
`w - metricProj C w` belongs to `normalCone C (metricProj C w)`. -/
theorem sub_metricProj_mem_normalCone {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (w : H) :
    w - metricProj C w ∈ normalCone C (metricProj C w) :=
  mem_normalCone_iff.mpr ⟨metricProj_mem hne hclosed hconv w,
    fun _ hy ↦ inner_sub_metricProj_le_zero hne hclosed hconv w hy⟩

/-- Nonnegative multiples `c • (w - metricProj C w)` (`0 ≤ c`) belong to
`normalCone C (metricProj C w)`. -/
theorem smul_sub_metricProj_mem_normalCone {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (w : H) {c : ℝ} (hc : 0 ≤ c) :
    c • (w - metricProj C w) ∈ normalCone C (metricProj C w) :=
  smul_mem_normalCone hc (sub_metricProj_mem_normalCone hne hclosed hconv w)

end NormalConeProjection

/-! ### Conic normal-cone reciprocity, polar conjugate, and proximal polar maximization -/

section ConicPolarDuality

section InnerProductCones
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conic complementarity characterization of the normal cone: for a subset `K ⊆ E` containing `0`
and closed under nonnegative scaling, `y ∈ normalCone K z` holds if and only if `z ∈ K`,
`y ∈ polarCone K`, and `⟪y, z⟫_ℝ = 0`. -/
theorem mem_normalCone_cone_iff {K : Set E} (h0 : (0 : E) ∈ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ w ∈ K, c • w ∈ K) {z y : E} :
    y ∈ normalCone K z ↔ z ∈ K ∧ y ∈ polarCone K ∧ ⟪y, z⟫_ℝ = 0 := by
  rw [mem_normalCone_iff, mem_polarCone_iff]
  refine ⟨fun ⟨hz, hvi⟩ ↦ ?_, fun ⟨hz, hyp, horth⟩ ↦ ⟨hz, fun u hu ↦ ?_⟩⟩
  · have h_zero : ⟪y, (0 : E) - z⟫_ℝ ≤ 0 := hvi 0 h0
    rw [zero_sub, inner_neg_right, neg_nonpos] at h_zero
    have h_two : ⟪y, (2 : ℝ) • z - z⟫_ℝ ≤ 0 := hvi ((2 : ℝ) • z) (hcone 2 (by norm_num) z hz)
    rw [show (2 : ℝ) • z - z = z by module] at h_two
    have horth : ⟪y, z⟫_ℝ = 0 := le_antisymm h_two h_zero
    refine ⟨hz, fun u hu ↦ ?_, horth⟩
    have hu' := hvi u hu
    rwa [inner_sub_right, horth, sub_zero] at hu'
  · rw [inner_sub_right, horth, sub_zero]
    exact hyp u hu

/-- Pointwise Legendre–Fenchel conjugate of the extended-real indicator of a cone `K ⊆ E` (`0 ∈ K`
and closed under positive scaling) with respect to `innerₗ E`: equals
`erealIndicator (polarCone K)` at every `y : E`. -/
theorem fenchelConjugate_erealIndicator_cone_apply {K : Set E} (h0 : (0 : E) ∈ K)
    (hcone : ∀ c : ℝ, 0 < c → ∀ w ∈ K, c • w ∈ K) (y : E) :
    TauCeti.fenchelConjugate (innerₗ E) (erealIndicator K) y =
      erealIndicator (polarCone K) y := by
  by_cases hy : y ∈ polarCone K
  · rw [erealIndicator_of_mem hy]
    refine le_antisymm ((TauCeti.fenchelConjugate_le_iff (innerₗ E)).mpr fun x ↦ ?_) ?_
    · by_cases hx : x ∈ K
      · rw [erealIndicator_of_mem hx, sub_zero]
        have hxy : innerₗ E x y ≤ 0 := by
          change ⟪x, y⟫_ℝ ≤ 0
          rw [real_inner_comm]
          exact hy x hx
        exact EReal.coe_le_coe_iff.mpr hxy
      · rw [erealIndicator_of_notMem hx]
        simp
    · have hlow := TauCeti.sub_le_fenchelConjugate (B := innerₗ E) (erealIndicator K) 0 y
      simpa [erealIndicator_of_mem h0] using hlow
  · rw [erealIndicator_of_notMem hy, EReal.eq_top_iff_forall_lt]
    rw [mem_polarCone_iff] at hy
    push Not at hy
    obtain ⟨x₀, hx₀, hpos⟩ := hy
    intro M
    set δ := ⟪y, x₀⟫_ℝ
    set t := max 1 ((M + 1) / δ)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htx₀ : t • x₀ ∈ K := hcone t ht_pos x₀ hx₀
    have hlow := TauCeti.sub_le_fenchelConjugate (B := innerₗ E) (erealIndicator K) (t • x₀) y
    rw [erealIndicator_of_mem htx₀, sub_zero] at hlow
    have hval : innerₗ E (t • x₀) y = t * δ := by
      change ⟪t • x₀, y⟫_ℝ = t * δ
      rw [real_inner_smul_left, real_inner_comm]
    rw [hval] at hlow
    have hge : (M + 1) / δ ≤ t := le_max_right _ _
    have htδ : M < t * δ := by linarith [(div_le_iff₀ hpos).mp hge]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr htδ) hlow

/-- Function-level Legendre–Fenchel conjugate identity `ι_K^* = ι_{K°}` for a cone `K ⊆ E`
containing `0` and closed under positive scaling. -/
theorem fenchelConjugate_erealIndicator_cone {K : Set E} (h0 : (0 : E) ∈ K)
    (hcone : ∀ c : ℝ, 0 < c → ∀ w ∈ K, c • w ∈ K) :
    TauCeti.fenchelConjugate (innerₗ E) (erealIndicator K) = erealIndicator (polarCone K) :=
  funext (fenchelConjugate_erealIndicator_cone_apply h0 hcone)

end InnerProductCones

section HilbertCones
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Normal-cone reciprocity under polarity: for a nonempty closed convex cone `K ⊆ H`,
`z ∈ normalCone (polarCone K) y` holds if and only if `y ∈ normalCone K z`. -/
theorem mem_normalCone_polarCone_iff {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ w ∈ K, c • w ∈ K) {z y : H} :
    z ∈ normalCone (polarCone K) y ↔ y ∈ normalCone K z := by
  have ⟨w₀, hw₀⟩ := hne
  have h0K : (0 : H) ∈ K := by simpa using hcone 0 le_rfl w₀ hw₀
  rw [mem_normalCone_cone_iff (zero_mem_polarCone K) (fun c hc _ hw ↦ smul_mem_polarCone hc hw),
    mem_normalCone_cone_iff h0K hcone, polarCone_polarCone hne hclosed hconv hcone,
    real_inner_comm z y]
  tauto

private lemma smul_proximal_maximizer_eq_polar_proj {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (hcone : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ K, t • u ∈ K)
    (c w : H) {μ : ℝ} (hμ : 0 < μ) :
    μ • (w + μ⁻¹ • (c - metricProj K (c + μ • w))) = metricProj (polarCone K) (c + μ • w) := by
  have hdecomp := add_polarCone_metricProj_eq_self hne hclosed hconv hcone (c + μ • w)
  have hsub : metricProj (polarCone K) (c + μ • w) =
      (c + μ • w) - metricProj K (c + μ • w) := eq_sub_of_add_eq' hdecomp
  rw [hsub, smul_add, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  abel

/-- For a nonempty closed convex cone `K ⊆ H` and `μ > 0`, the closed-form proximal vector
`w + μ⁻¹ • (c - metricProj K (c + μ • w))` belongs to `polarCone K`. -/
theorem polarCone_proximal_maximizer_mem {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ K, t • u ∈ K) (c w : H) {μ : ℝ}
    (hμ : 0 < μ) :
    w + μ⁻¹ • (c - metricProj K (c + μ • w)) ∈ polarCone K := by
  have hmem : metricProj (polarCone K) (c + μ • w) ∈ polarCone K :=
    metricProj_mem ⟨0, zero_mem_polarCone K⟩ (isClosed_polarCone K) (convex_polarCone K)
      (c + μ • w)
  have hsmul := smul_mem_polarCone (inv_nonneg.mpr hμ.le) hmem
  rwa [← smul_proximal_maximizer_eq_polar_proj hne hclosed hconv hcone c w hμ,
    inv_smul_smul₀ hμ.ne'] at hsmul

private lemma polarCone_proximal_quad_identity {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (c w : H) {μ : ℝ} (hμ : 0 < μ) (y : H) :
    let s := metricProj K (c + μ • w)
    let yBar := w + μ⁻¹ • (c - s)
    ⟪y, c⟫_ℝ - (μ / 2) * ‖y - w‖ ^ 2 =
      ⟪y, s⟫_ℝ + (1 / (2 * μ)) * Metric.infDist (c + μ • w) K ^ 2 -
        (μ / 2) * ‖w‖ ^ 2 - (μ / 2) * ‖y - yBar‖ ^ 2 := by
  intro s yBar
  have hμy : μ • yBar = (c + μ • w) - s := by
    dsimp [yBar]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
    abel
  have hdist_sq : Metric.infDist (c + μ • w) K ^ 2 = μ ^ 2 * ‖yBar‖ ^ 2 := by
    rw [← norm_sub_metricProj_sq_eq_infDist_sq hne hclosed hconv (c + μ • w), ← hμy,
      norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
  have hc_eq : c = s + μ • (yBar - w) := by
    dsimp [yBar]
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul, add_sub_cancel]
  have hexp_yw : ‖y - w‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real y w
  have hexp_yyBar : ‖y - yBar‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, yBar⟫_ℝ + ‖yBar‖ ^ 2 :=
    norm_sub_sq_real y yBar
  have hin_c : ⟪y, c⟫_ℝ = ⟪y, s⟫_ℝ + μ * ⟪y, yBar⟫_ℝ - μ * ⟪y, w⟫_ℝ := by
    conv_lhs => rw [hc_eq]
    rw [inner_add_right, real_inner_smul_right, inner_sub_right]
    ring
  have hhalf : (1 / (2 * μ)) * Metric.infDist (c + μ • w) K ^ 2 = (μ / 2) * ‖yBar‖ ^ 2 := by
    rw [hdist_sq]
    field_simp [hμ.ne']
  rw [hin_c, hexp_yw, hexp_yyBar, hhalf]
  ring

/-- Quadratic growth upper bound for proximal maximization over `polarCone K`: for any nonempty
closed convex subset `K ⊆ H`, `μ > 0`, and `y ∈ polarCone K`, the augmented-Lagrangian dual
objective at `y` is bounded above by `(1 / (2 * μ)) * Metric.infDist (c + μ • w) K ^ 2 -
(μ / 2) * ‖w‖ ^ 2 - (μ / 2) * ‖y - yBar‖ ^ 2`. -/
theorem polarCone_proximal_quad_le {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (c w : H) {μ : ℝ} (hμ : 0 < μ) {y : H} (hy : y ∈ polarCone K) :
    let yBar := w + μ⁻¹ • (c - metricProj K (c + μ • w))
    ⟪y, c⟫_ℝ - (μ / 2) * ‖y - w‖ ^ 2 ≤
      (1 / (2 * μ)) * Metric.infDist (c + μ • w) K ^ 2 -
        (μ / 2) * ‖w‖ ^ 2 - (μ / 2) * ‖y - yBar‖ ^ 2 := by
  intro yBar
  have hid := polarCone_proximal_quad_identity hne hclosed hconv c w hμ y
  have hs_mem : metricProj K (c + μ • w) ∈ K :=
    metricProj_mem hne hclosed hconv (c + μ • w)
  have hys : ⟪y, metricProj K (c + μ • w)⟫_ℝ ≤ 0 := hy _ hs_mem
  dsimp only at hid
  linarith

/-- Exact optimal value of the proximal quadratic objective at
`yBar = w + μ⁻¹ • (c - metricProj K (c + μ • w))` on `polarCone K`. -/
theorem polarCone_proximal_quad_eq {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ K, t • u ∈ K) (c w : H) {μ : ℝ}
    (hμ : 0 < μ) :
    let yBar := w + μ⁻¹ • (c - metricProj K (c + μ • w))
    ⟪yBar, c⟫_ℝ - (μ / 2) * ‖yBar - w‖ ^ 2 =
      (1 / (2 * μ)) * Metric.infDist (c + μ • w) K ^ 2 - (μ / 2) * ‖w‖ ^ 2 := by
  intro yBar
  have hid := polarCone_proximal_quad_identity hne hclosed hconv c w hμ yBar
  have hyBar_eq : yBar = μ⁻¹ • metricProj (polarCone K) (c + μ • w) := by
    rw [← smul_proximal_maximizer_eq_polar_proj hne hclosed hconv hcone c w hμ,
      inv_smul_smul₀ hμ.ne']
  have horth : ⟪yBar, metricProj K (c + μ • w)⟫_ℝ = 0 := by
    rw [hyBar_eq, real_inner_smul_left, real_inner_comm,
      inner_metricProj_polarCone_metricProj hne hclosed hconv hcone (c + μ • w), mul_zero]
  dsimp only at hid
  rw [hid, horth, sub_self, norm_zero]
  ring

/-- Global optimality of `yBar = w + μ⁻¹ • (c - metricProj K (c + μ • w))` for
`y ↦ ⟪y, c⟫_ℝ - (μ / 2) * ‖y - w‖ ^ 2` over `polarCone K`. -/
theorem polarCone_proximal_le_maximizer {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ K, t • u ∈ K) (c w : H) {μ : ℝ}
    (hμ : 0 < μ) {y : H} (hy : y ∈ polarCone K) :
    let yBar := w + μ⁻¹ • (c - metricProj K (c + μ • w))
    ⟪y, c⟫_ℝ - (μ / 2) * ‖y - w‖ ^ 2 ≤ ⟪yBar, c⟫_ℝ - (μ / 2) * ‖yBar - w‖ ^ 2 := by
  intro yBar
  have hle := polarCone_proximal_quad_le hne hclosed hconv c w hμ hy
  have heq := polarCone_proximal_quad_eq hne hclosed hconv hcone c w hμ
  dsimp only at hle heq
  have hgap : 0 ≤ (μ / 2) * ‖y - yBar‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg ‖y - yBar‖)
  linarith

end HilbertCones

end ConicPolarDuality

/-! ### Concrete nonnegative-orthant witnesses in `ℝ²` -/

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma metricProj_nonnegOrthant_fin2_neg3_pos (b : ℝ) (hb : 0 ≤ b) :
    metricProj (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![(-3 : ℝ), b]) = WithLp.toLp 2 ![(0 : ℝ), b] := by
  let P := ProperCone.nonnegOrthant (Fin 2)
  symm
  rw [eq_metricProj_iff P.nonempty P.isClosed P.convex]
  refine ⟨fun i ↦ by fin_cases i <;> simp [hb], fun u hu ↦ ?_⟩
  rw [inner_fin2]
  have hu0 : 0 ≤ u 0 := hu 0
  change (-3 - 0) * (u 0 - 0) + (b - b) * (u 1 - b) ≤ 0
  linarith

/-- Concrete witness on the nonnegative orthant `ℝ₊² ⊆ ℝ²` at `x = (-3, 4) ∉ ℝ₊²`:
`metricProj ℝ₊² x = (0, 4)`, `Metric.infDist x ℝ₊² = 3`, and the half-squared distance gradient
equals `(-3, 0) ≠ 0`. -/
theorem nonnegOrthant_half_infDist_sq_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := ProperCone.nonnegOrthant (Fin 2)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-3 : ℝ), 4]
    x ∉ K ∧
      metricProj K x = WithLp.toLp 2 ![(0 : ℝ), 4] ∧
      Metric.infDist x K = 3 ∧
      ∇ (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y K ^ 2) x = WithLp.toLp 2 ![(-3 : ℝ), 0] ∧
      ∇ (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y K ^ 2) x ≠ 0 := by
  intro K x
  let P := ProperCone.nonnegOrthant (Fin 2)
  have hx_not : x ∉ K := fun hx ↦ by
    have h0 : (0 : ℝ) ≤ -3 := hx 0
    norm_num at h0
  have hproj : metricProj K x = WithLp.toLp 2 ![(0 : ℝ), 4] :=
    metricProj_nonnegOrthant_fin2_neg3_pos 4 (by norm_num)
  have hsub : x - metricProj K x = WithLp.toLp 2 ![(-3 : ℝ), 0] := by
    rw [hproj]
    ext i; fin_cases i <;> norm_num [x]
  have hdist : Metric.infDist x K = 3 := by
    rw [← norm_sub_metricProj_eq_infDist P.nonempty P.isClosed P.convex x, hsub]
    have hsq : ‖(WithLp.toLp 2 ![(-3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 3 ^ 2 := by
      rw [norm_sq_fin2]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(-3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  have hgrad : ∇ (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y K ^ 2) x =
      WithLp.toLp 2 ![(-3 : ℝ), 0] := by
    rw [gradient_half_infDist_sq P.nonempty P.isClosed P.convex x, hsub]
  have hne0 : ∇ (fun y ↦ (1 / 2 : ℝ) * Metric.infDist y K ^ 2) x ≠ 0 := by
    rw [hgrad]
    intro h0
    have hc : (WithLp.toLp 2 ![(-3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
      rw [h0]; simp
    norm_num at hc
  exact ⟨hx_not, hproj, hdist, hgrad, hne0⟩

/-- Concrete witness on `ℝ₊² ⊆ ℝ²` for normal-cone polarity and proximal maximization over
`(ℝ₊²)°`: for `z = (0, 2)` and `yBar = (-3, 0)`, both `yBar ∈ normalCone ℝ₊² z` and
`z ∈ normalCone (polarCone ℝ₊²) yBar` hold, and for `c = (-3, 1)`, `w = (0, 1)`, `μ = 1`, `yBar`
is the proximal polar maximizer achieving optimal value `4` against `-1 / 2` at `0` with exact
quadratic gap `9 / 2`. -/
theorem nonnegOrthant_polar_proximal_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := ProperCone.nonnegOrthant (Fin 2)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 2]
    let yBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-3 : ℝ), 0]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-3 : ℝ), 1]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    yBar ∈ normalCone K z ∧
      z ∈ normalCone (polarCone K) yBar ∧
      w + (1 : ℝ)⁻¹ • (c - metricProj K (c + (1 : ℝ) • w)) = yBar ∧
      yBar ∈ polarCone K ∧
      ⟪yBar, c⟫_ℝ - ((1 : ℝ) / 2) * ‖yBar - w‖ ^ 2 = 4 ∧
      ⟪(0 : EuclideanSpace ℝ (Fin 2)), c⟫_ℝ -
        ((1 : ℝ) / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - w‖ ^ 2 = -(1 / 2 : ℝ) ∧
      ((1 : ℝ) / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - yBar‖ ^ 2 = 9 / 2 := by
  intro K z yBar c w
  let P := ProperCone.nonnegOrthant (Fin 2)
  have hcone : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ K, t • u ∈ K := fun t ht _ hu ↦ P.smul_mem hu ht
  have hzK : z ∈ K := fun i ↦ by fin_cases i <;> simp [z]
  have hyBar_pol : yBar ∈ polarCone K := fun u hu ↦ by
    rw [inner_fin2]
    have hu0 : 0 ≤ u 0 := hu 0
    change (-3 : ℝ) * u 0 + 0 * u 1 ≤ 0
    linarith
  have horth_zy : ⟪yBar, z⟫_ℝ = 0 := by
    rw [inner_fin2]
    change (-3 : ℝ) * 0 + 0 * 2 = 0
    norm_num
  have hy_norm : yBar ∈ normalCone K z :=
    (mem_normalCone_cone_iff P.zero_mem hcone).mpr ⟨hzK, hyBar_pol, horth_zy⟩
  have hz_norm : z ∈ normalCone (polarCone K) yBar :=
    (mem_normalCone_polarCone_iff P.nonempty P.isClosed P.convex hcone).mpr hy_norm
  have hcw : c + (1 : ℝ) • w = WithLp.toLp 2 ![(-3 : ℝ), 2] := by
    ext i; fin_cases i <;> norm_num [c, w]
  have hproj_cw : metricProj K (c + (1 : ℝ) • w) = z := by
    rw [hcw]
    exact metricProj_nonnegOrthant_fin2_neg3_pos 2 (by norm_num)
  have hyBar_eq : w + (1 : ℝ)⁻¹ • (c - metricProj K (c + (1 : ℝ) • w)) = yBar := by
    rw [hproj_cw]
    ext i; fin_cases i <;> norm_num [w, c, z, yBar]
  have hopt_val : ⟪yBar, c⟫_ℝ - ((1 : ℝ) / 2) * ‖yBar - w‖ ^ 2 = 4 := by
    have hin : ⟪yBar, c⟫_ℝ = 9 := by
      rw [inner_fin2]; change (-3 : ℝ) * (-3) + 0 * 1 = 9; norm_num
    have hnorm : ‖yBar - w‖ ^ 2 = 10 := by
      rw [norm_sq_fin2]; change ((-3 : ℝ) - 0) ^ 2 + (0 - 1) ^ 2 = 10; norm_num
    rw [hin, hnorm]; norm_num
  have hzero_val : ⟪(0 : EuclideanSpace ℝ (Fin 2)), c⟫_ℝ -
      ((1 : ℝ) / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - w‖ ^ 2 = -(1 / 2 : ℝ) := by
    simp only [inner_zero_left, zero_sub, norm_neg, norm_sq_fin2]
    change -((1 : ℝ) / 2 * (0 ^ 2 + 1 ^ 2)) = -(1 / 2 : ℝ)
    norm_num
  have hgap_val : ((1 : ℝ) / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - yBar‖ ^ 2 = 9 / 2 := by
    rw [zero_sub, norm_neg, norm_sq_fin2]
    change ((1 : ℝ) / 2) * ((-3) ^ 2 + 0 ^ 2) = 9 / 2
    norm_num
  exact ⟨hy_norm, hz_norm, hyBar_eq, hyBar_pol, hopt_val, hzero_val, hgap_val⟩

end Witnesses

end Optimization
