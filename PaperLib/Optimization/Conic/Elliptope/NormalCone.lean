module

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import PaperLib.Optimization.Conic.SymmFrobenius
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Linear Support Maximization, Geometric Vertices, and Normal Cones of the Elliptope

This module develops the support-maximizer multifunction, geometric vertices, and regular (smooth)
extreme points on real inner product spaces, together with the Frobenius symmetric matrix elliptope,
its hollow affine-hull direction subspace, the Laurent–Poljak normal-cone theorem via primal Slater
semidefinite duality, kernel outer-product decompositions, and concrete benchmark witnesses:

1. **Support maximization, geometric vertices, and regular extreme points (`Optimization`)**:
   `Optimization.linOptSet`, duality with `VariationalAnalysis.convexNormalCone`, positive scalar
   invariance, closedness, convexity, compactness, nonemptiness on nonempty compact domains,
   `Optimization.IsConvexVertex` (characterized via open balls of unique support maximizers and
   shown to imply extremality), and `Optimization.IsRegularExtremePt`.
2. **Symmetric matrix elliptope and hollow direction subspace (`Matrix.SymmFrobenius`)**:
   `Matrix.SymmFrobenius.elliptope`, `Matrix.SymmFrobenius.one`, convexity, closedness,
   compactness, entrywise `[-1, 1]` bounds, Euclidean unit-vector Gram representation, extreme-point
   transfer, `Matrix.SymmFrobenius.hollowSubmodule`, and
   `Matrix.SymmFrobenius.direction_affineSpan_elliptope`.
3. **Laurent–Poljak normal-cone characterization and kernel outer products**:
   `Matrix.SymmFrobenius.mem_convexNormalCone_elliptope_iff` proving `Y ∈ N(L_d, X)` iff
   `Y = diag(g) - M` for `M` positive semidefinite with `⟪X, M⟫ = 0`, and
   `Matrix.SymmFrobenius.posSemidef_and_inner_eq_zero_iff_exists_outerSelf_ker` decomposing such `M`
   into outer products of vectors in `ker X`.
4. **Low-dimensional normal-cone and vertex witnesses**:
   `Matrix.SymmFrobenius.convexNormalCone_elliptope_one`,
   `Matrix.SymmFrobenius.not_isConvexVertex_elliptope_one`,
   `Matrix.SymmFrobenius.not_isConvexVertex_elliptope_one_two`,
   `Matrix.SymmFrobenius.not_isConvexVertex_elliptope_one_three`, and `Matrix.SymmFrobenius.allOnes`
   with `Matrix.SymmFrobenius.isConvexVertex_elliptope_allOnes_two` and
   `Matrix.SymmFrobenius.isConvexVertex_elliptope_allOnes_three`.

## Main declarations

* `Optimization.linOptSet`, `Optimization.mem_linOptSet_iff_mem_convexNormalCone`,
  `Optimization.nonempty_linOptSet_of_isCompact`.
* `Optimization.IsConvexVertex`,
  `Optimization.isConvexVertex_iff_exists_ball_linOptSet_eq_singleton`,
  `Optimization.IsConvexVertex.mem_extremePoints`, `Optimization.IsRegularExtremePt`.
* `Matrix.SymmFrobenius.elliptope`, `Matrix.SymmFrobenius.one`,
  `Matrix.SymmFrobenius.mem_elliptope_iff_exists_unit_gram`,
  `Matrix.SymmFrobenius.mem_extremePoints_elliptope_iff`,
  `Matrix.SymmFrobenius.hollowSubmodule`, `Matrix.SymmFrobenius.direction_affineSpan_elliptope`.
* `Matrix.SymmFrobenius.mem_convexNormalCone_elliptope_iff`,
  `Matrix.SymmFrobenius.posSemidef_and_inner_eq_zero_iff_exists_outerSelf_ker`.
* `Matrix.SymmFrobenius.convexNormalCone_elliptope_one`, `Matrix.SymmFrobenius.allOnes`,
  `Matrix.SymmFrobenius.isConvexVertex_elliptope_allOnes`.

## References

* Pedro Felzenszwalb, Caroline Klivans, Alice Paul, *Iterated Linear Optimization*,
  arXiv:2012.02213 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Pointwise

namespace Optimization

/-! ### 1. Support maximization, geometric vertices, and regular extreme points -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of maximizers of the linear functional `z ↦ ⟪x, z⟫_ℝ` over `Δ : Set E`. -/
def linOptSet (Δ : Set E) (x : E) : Set E :=
  {y ∈ Δ | ∀ z ∈ Δ, ⟪x, z⟫_ℝ ≤ ⟪x, y⟫_ℝ}

/-- Definitional unfolding of `Optimization.linOptSet`. -/
theorem linOptSet_def (Δ : Set E) (x : E) :
    linOptSet Δ x = {y ∈ Δ | ∀ z ∈ Δ, ⟪x, z⟫_ℝ ≤ ⟪x, y⟫_ℝ} :=
  rfl

/-- Membership characterization for `Optimization.linOptSet`. -/
@[simp, grind =]
theorem mem_linOptSet_iff {Δ : Set E} {x y : E} :
    y ∈ linOptSet Δ x ↔ y ∈ Δ ∧ ∀ z ∈ Δ, ⟪x, z⟫_ℝ ≤ ⟪x, y⟫_ℝ :=
  Iff.rfl

/-- Every linear support maximizer over `Δ` belongs to `Δ`. -/
theorem linOptSet_subset {Δ : Set E} {x : E} : linOptSet Δ x ⊆ Δ :=
  fun _ hy ↦ hy.1

/-- Duality between linear support maximization and the convex normal cone:
`y ∈ linOptSet Δ x` holds if and only if `x ∈ VariationalAnalysis.convexNormalCone Δ y`. -/
theorem mem_linOptSet_iff_mem_convexNormalCone {Δ : Set E} {x y : E} :
    y ∈ linOptSet Δ x ↔ x ∈ VariationalAnalysis.convexNormalCone Δ y := by
  rw [mem_linOptSet_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ by
    rw [inner_sub_right, sub_nonpos]

/-- In direction `0`, every point of `Δ` maximizes `z ↦ ⟪0, z⟫_ℝ`. -/
@[simp]
theorem linOptSet_zero (Δ : Set E) : linOptSet Δ 0 = Δ := by
  ext y
  simp

/-- Scaling the objective direction by a strictly positive scalar leaves `linOptSet` unchanged. -/
theorem linOptSet_smul_pos {Δ : Set E} {x : E} {c : ℝ} (hc : 0 < c) :
    linOptSet Δ (c • x) = linOptSet Δ x := by
  ext y
  simp only [mem_linOptSet_iff, real_inner_smul_left]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hc

/-- If `Δ` is closed, then `linOptSet Δ x` is closed for every `x : E`. -/
theorem isClosed_linOptSet {Δ : Set E} (hΔ : IsClosed Δ) (x : E) :
    IsClosed (linOptSet Δ x) := by
  have heq : linOptSet Δ x = Δ ∩ ⋂ z ∈ Δ, {y : E | ⟪x, z⟫_ℝ ≤ ⟪x, y⟫_ℝ} := by
    ext y
    simp
  rw [heq]
  exact hΔ.inter <| isClosed_biInter fun _ _ ↦
    isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- If `Δ` is convex, then `linOptSet Δ x` is convex for every `x : E`. -/
theorem convex_linOptSet {Δ : Set E} (hΔ : Convex ℝ Δ) (x : E) :
    Convex ℝ (linOptSet Δ x) := by
  rintro y₁ ⟨hy₁, hmax₁⟩ y₂ ⟨hy₂, hmax₂⟩ a b ha hb hab
  refine ⟨hΔ hy₁ hy₂ ha hb hab, fun z hz ↦ ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc ⟪x, z⟫_ℝ = (a + b) * ⟪x, z⟫_ℝ := by rw [hab, one_mul]
    _ = a * ⟪x, z⟫_ℝ + b * ⟪x, z⟫_ℝ := add_mul a b _
    _ ≤ a * ⟪x, y₁⟫_ℝ + b * ⟪x, y₂⟫_ℝ :=
        add_le_add (mul_le_mul_of_nonneg_left (hmax₁ z hz) ha)
          (mul_le_mul_of_nonneg_left (hmax₂ z hz) hb)

/-- If `Δ` is compact, then `linOptSet Δ x` is compact for every `x : E`. -/
theorem isCompact_linOptSet {Δ : Set E} (hΔ : IsCompact Δ) (x : E) :
    IsCompact (linOptSet Δ x) :=
  hΔ.of_isClosed_subset (isClosed_linOptSet hΔ.isClosed x) linOptSet_subset

/-- Over a nonempty compact set `Δ`, the linear support-maximizer set `linOptSet Δ x` is nonempty
for every `x : E`. -/
theorem nonempty_linOptSet_of_isCompact {Δ : Set E} (hΔ : IsCompact Δ) (hne : Δ.Nonempty)
    (x : E) : (linOptSet Δ x).Nonempty := by
  obtain ⟨y, hyΔ, hmax⟩ :=
    hΔ.exists_isMaxOn hne (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
  exact ⟨y, hyΔ, fun z hz ↦ hmax hz⟩

/-- A point `x : E` is a geometric vertex of `Δ` if `x ∈ Δ` and the convex normal cone of `Δ` at
`x` has nonempty topological interior in `E`. -/
def IsConvexVertex (Δ : Set E) (x : E) : Prop :=
  x ∈ Δ ∧ (interior (VariationalAnalysis.convexNormalCone Δ x)).Nonempty

/-- Definitional unfolding of `Optimization.IsConvexVertex`. -/
theorem isConvexVertex_def (Δ : Set E) (x : E) :
    IsConvexVertex Δ x ↔
      x ∈ Δ ∧ (interior (VariationalAnalysis.convexNormalCone Δ x)).Nonempty :=
  Iff.rfl

/-- Logical characterization of `Optimization.IsConvexVertex`. -/
@[simp, grind =]
theorem isConvexVertex_iff {Δ : Set E} {x : E} :
    IsConvexVertex Δ x ↔
      x ∈ Δ ∧ (interior (VariationalAnalysis.convexNormalCone Δ x)).Nonempty :=
  Iff.rfl

/-- Every geometric vertex of `Δ` belongs to `Δ`. -/
theorem IsConvexVertex.mem {Δ : Set E} {x : E} (hx : IsConvexVertex Δ x) : x ∈ Δ :=
  hx.1

/-- Unpacks nonemptiness of `interior (convexNormalCone Δ x)` from `IsConvexVertex Δ x`. -/
theorem IsConvexVertex.interior_nonempty {Δ : Set E} {x : E} (hx : IsConvexVertex Δ x) :
    (interior (VariationalAnalysis.convexNormalCone Δ x)).Nonempty :=
  hx.2

/-- A point `x` is a geometric vertex of `Δ` if and only if `x ∈ Δ` and there exists a nonempty
open metric ball `Metric.ball c r` (`r > 0`) on which `x` is the unique linear support maximizer
over `Δ`. -/
theorem isConvexVertex_iff_exists_ball_linOptSet_eq_singleton {Δ : Set E} {x : E} :
    IsConvexVertex Δ x ↔
      x ∈ Δ ∧ ∃ c : E, ∃ r > 0, ∀ u ∈ Metric.ball c r, linOptSet Δ u = {x} := by
  refine ⟨fun ⟨hx, c, hc⟩ ↦ ?_, fun ⟨hx, c, r, hr, hball⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    refine ⟨hx, c, r, hr, fun u hu ↦ Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy ↦ ?_⟩⟩
    · exact mem_linOptSet_iff_mem_convexNormalCone.mpr (hball hu)
    · by_contra hyx
      obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hu)
      have hnorm : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
      let ε : ℝ := (δ / 2) / ‖y - x‖
      have hε : 0 < ε := div_pos (half_pos hδ) hnorm
      let u' : E := u + ε • (y - x)
      have hu' : u' ∈ Metric.ball c r := hδball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε.le, div_mul_cancel₀ _ hnorm.ne']
        exact half_lt_self hδ
      have hle : ⟪u', y - x⟫_ℝ ≤ 0 := (hball hu').2 y hy.1
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
      have hge : 0 ≤ ⟪u, y - x⟫_ℝ := by
        rw [inner_sub_right, sub_nonneg]
        exact hy.2 x hx
      have hpos : 0 < ε * ‖y - x‖ ^ 2 := mul_pos hε (sq_pos_of_pos hnorm)
      linarith
  · refine ⟨hx, c, mem_interior.mpr ⟨Metric.ball c r, fun u hu ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩
    have hmem : x ∈ linOptSet Δ u := by
      rw [hball u hu]
      exact Set.mem_singleton x
    exact mem_linOptSet_iff_mem_convexNormalCone.mp hmem

/-- Every geometric vertex of `Δ` is an extreme point of `Δ`. -/
theorem IsConvexVertex.mem_extremePoints {Δ : Set E} {x : E} (hx : IsConvexVertex Δ x) :
    x ∈ Δ.extremePoints ℝ := by
  obtain ⟨hxΔ, c, hc⟩ := hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  rw [_root_.mem_extremePoints]
  refine ⟨hxΔ, fun y hy z hz hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have horth : ∀ u ∈ Metric.ball c r, ⟪u, y - x⟫_ℝ = 0 ∧ ⟪u, z - x⟫_ℝ = 0 := fun u hu ↦ by
    have huN := hball hu
    have hy_le := huN.2 y hy
    have hz_le := huN.2 z hz
    have hsum : a * ⟪u, y - x⟫_ℝ + b * ⟪u, z - x⟫_ℝ = 0 := by
      calc a * ⟪u, y - x⟫_ℝ + b * ⟪u, z - x⟫_ℝ
          = ⟪u, a • (y - x) + b • (z - x)⟫_ℝ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = ⟪u, (a • y + b • z) - (a + b) • x⟫_ℝ := by
              congr 1; rw [smul_sub, smul_sub, add_smul]; abel
        _ = 0 := by rw [hcomb, hab, one_smul, sub_self, inner_zero_right]
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hlt : ⟪u, y - x⟫_ℝ < 0 := lt_of_le_of_ne hy_le hne
      linarith [mul_neg_of_pos_of_neg ha hlt, mul_nonpos_of_nonneg_of_nonpos hb.le hz_le]
    · by_contra hne
      have hlt : ⟪u, z - x⟫_ℝ < 0 := lt_of_le_of_ne hz_le hne
      linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hy_le, mul_neg_of_pos_of_neg hb hlt]
  have heq_of_orth : ∀ w : E, (∀ u ∈ Metric.ball c r, ⟪u, w - x⟫_ℝ = 0) → w = x := by
    intro w hw
    let t : ℝ := (r / 2) / (‖w - x‖ + 1)
    have ht : 0 < t := div_pos (half_pos hr) (by positivity)
    have hmem : c + t • (w - x) ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      have hle : t * ‖w - x‖ ≤ r / 2 := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (w - x), half_pos hr]
      exact lt_of_le_of_lt hle (half_lt_self hr)
    have h0 : ⟪c + t • (w - x), w - x⟫_ℝ = 0 := hw _ hmem
    rw [inner_add_left, hw c (Metric.mem_ball_self hr), zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0.resolve_left ht.ne'
  exact ⟨heq_of_orth y fun u hu ↦ (horth u hu).1, heq_of_orth z fun u hu ↦ (horth u hu).2⟩

/-- A point `x : E` is a regular (or smooth) extreme point of `Δ` if `x` is an extreme point of
`Δ` whose intrinsic normal cone `convexNormalCone Δ x ∩ (affineSpan ℝ Δ).direction` spans a
`1`-dimensional real subspace. -/
def IsRegularExtremePt (Δ : Set E) (x : E) : Prop :=
  x ∈ Δ.extremePoints ℝ ∧
    Module.finrank ℝ
      (Submodule.span ℝ
        (VariationalAnalysis.convexNormalCone Δ x ∩ ((affineSpan ℝ Δ).direction : Set E))) = 1

/-- Definitional unfolding of `Optimization.IsRegularExtremePt`. -/
theorem isRegularExtremePt_def (Δ : Set E) (x : E) :
    IsRegularExtremePt Δ x ↔
      x ∈ Δ.extremePoints ℝ ∧
        Module.finrank ℝ
          (Submodule.span ℝ
            (VariationalAnalysis.convexNormalCone Δ x ∩ ((affineSpan ℝ Δ).direction : Set E))) =
          1 :=
  Iff.rfl

/-- Logical characterization of `Optimization.IsRegularExtremePt`. -/
@[simp, grind =]
theorem isRegularExtremePt_iff {Δ : Set E} {x : E} :
    IsRegularExtremePt Δ x ↔
      x ∈ Δ.extremePoints ℝ ∧
        Module.finrank ℝ
          (Submodule.span ℝ
            (VariationalAnalysis.convexNormalCone Δ x ∩ ((affineSpan ℝ Δ).direction : Set E))) =
          1 :=
  Iff.rfl

/-- Every regular extreme point of `Δ` is an extreme point of `Δ`. -/
theorem IsRegularExtremePt.mem_extremePoints {Δ : Set E} {x : E}
    (hx : IsRegularExtremePt Δ x) : x ∈ Δ.extremePoints ℝ :=
  hx.1

/-- Every regular extreme point of `Δ` belongs to `Δ`. -/
theorem IsRegularExtremePt.mem {Δ : Set E} {x : E} (hx : IsRegularExtremePt Δ x) : x ∈ Δ :=
  extremePoints_subset hx.1

end InnerProductSpace

end Optimization

namespace Matrix.SymmFrobenius

/-! ### 2. Symmetric matrix elliptope, unit-Gram representation, and hollow direction subspace -/

/-- The `d`-dimensional symmetric matrix elliptope in `Matrix.SymmFrobenius (Fin d)`: all positive
semidefinite symmetric `d × d` real matrices with unit diagonal entries. -/
def elliptope (d : ℕ) : Set (Matrix.SymmFrobenius (Fin d)) :=
  Matrix.SymmFrobenius.toMatrix ⁻¹' Matrix.elliptope d

/-- Definitional unfolding of `Matrix.SymmFrobenius.elliptope`. -/
theorem elliptope_def (d : ℕ) :
    elliptope d = Matrix.SymmFrobenius.toMatrix ⁻¹' Matrix.elliptope d :=
  rfl

/-- Membership characterization for `Matrix.SymmFrobenius.elliptope` via `toMatrix`. -/
@[simp, grind =]
theorem mem_elliptope_iff {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)} :
    X ∈ elliptope d ↔ X.toMatrix ∈ Matrix.elliptope d :=
  Iff.rfl

/-- Explicit positive-semidefiniteness and unit-diagonal characterization of
`Matrix.SymmFrobenius.elliptope`. -/
theorem mem_elliptope_iff_posSemidef_and_isStandardized {d : ℕ}
    {X : Matrix.SymmFrobenius (Fin d)} :
    X ∈ elliptope d ↔ X.toMatrix.PosSemidef ∧ X.toMatrix.IsStandardized :=
  Matrix.mem_elliptope_iff

/-- The `d × d` identity matrix bundled in `Matrix.SymmFrobenius (Fin d)`. -/
def one (d : ℕ) : Matrix.SymmFrobenius (Fin d) :=
  ofIsSymm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one

/-- Definitional unfolding of `Matrix.SymmFrobenius.one`. -/
theorem one_def (d : ℕ) :
    one d = ofIsSymm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one :=
  rfl

/-- Unbundling `Matrix.SymmFrobenius.one d` recovers `(1 : Matrix (Fin d) (Fin d) ℝ)`. -/
@[simp, grind =]
theorem toMatrix_one (d : ℕ) : (one d).toMatrix = 1 :=
  rfl

/-- The `d × d` identity matrix belongs to `Matrix.SymmFrobenius.elliptope d`. -/
theorem one_mem_elliptope (d : ℕ) : one d ∈ elliptope d :=
  Matrix.one_mem_elliptope d

/-- The symmetric matrix elliptope `elliptope d` is nonempty for every `d : ℕ`. -/
theorem elliptope_nonempty (d : ℕ) : (elliptope d).Nonempty :=
  ⟨one d, one_mem_elliptope d⟩

/-- The symmetric matrix elliptope `elliptope d` is convex in `Matrix.SymmFrobenius (Fin d)`. -/
theorem convex_elliptope (d : ℕ) : Convex ℝ (elliptope d) :=
  (Matrix.convex_elliptope d).linear_preimage toMatrix

/-- The symmetric matrix elliptope `elliptope d` is closed in `Matrix.SymmFrobenius (Fin d)`. -/
theorem isClosed_elliptope (d : ℕ) : IsClosed (elliptope d) :=
  (Matrix.isClosed_elliptope d).preimage continuous_toMatrix

/-- Entrywise Cauchy–Schwarz bound: every entry of `X ∈ elliptope d` has absolute value at most `1`.
-/
theorem abs_toMatrix_apply_le_one_of_mem_elliptope {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)}
    (hX : X ∈ elliptope d) (i j : Fin d) : |X.toMatrix i j| ≤ 1 :=
  Matrix.abs_apply_le_one_of_mem_elliptope hX i j

/-- The symmetric matrix elliptope `elliptope d` is compact in `Matrix.SymmFrobenius (Fin d)`. -/
theorem isCompact_elliptope (d : ℕ) : IsCompact (elliptope d) := by
  refine (isCompact_closedBall (0 : SymmFrobenius (Fin d)) d).of_isClosed_subset
    (isClosed_elliptope d) fun X hX ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖X‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [X.norm_sq_eq_sum_sq]
    calc ∑ i : Fin d, ∑ j : Fin d, X.toMatrix i j ^ 2
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            have hle := abs_toMatrix_apply_le_one_of_mem_elliptope hX i j
            nlinarith [abs_nonneg (X.toMatrix i j)]
      _ = (d : ℝ) ^ 2 := by simp [sq]
  exact (sq_le_sq₀ (norm_nonneg X) (Nat.cast_nonneg d)).mp hsq

/-- Euclidean unit-vector Gram representation of `Matrix.SymmFrobenius.elliptope d`: a symmetric
matrix `X` belongs to `elliptope d` if and only if its entries are the inner products of `d` unit
vectors in `EuclideanSpace ℝ (Fin d)`. -/
theorem mem_elliptope_iff_exists_unit_gram {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)} :
    X ∈ elliptope d ↔
      ∃ v : Fin d → EuclideanSpace ℝ (Fin d),
        (∀ i, ‖v i‖ = 1) ∧ ∀ i j, X.toMatrix i j = ⟪v i, v j⟫_ℝ := by
  refine ⟨fun hX ↦ ?_, fun ⟨v, hunit, hgram⟩ ↦ ?_⟩
  · have hkd : X.toMatrix.rank ≤ d := by simpa using X.toMatrix.rank_le_card_width
    obtain ⟨A, hA_unit, hA_dec⟩ := Matrix.exists_isRankDecomposition_of_mem_elliptope hX rfl
    let B : Matrix (Fin d) (Fin d) ℝ := Matrix.padCols d A
    have hB_unit : B ∈ Matrix.unitRowMatrices d d :=
      Matrix.padCols_mem_unitRowMatrices hA_unit hkd
    have hBB : B * Bᵀ = X.toMatrix :=
      (Matrix.padCols_mul_transpose_self A hkd).trans hA_dec.1.symm
    refine ⟨fun i ↦ WithLp.toLp 2 (B i), fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hsq : ‖(WithLp.toLp 2 (B i) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using hB_unit i
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    · rw [← hBB, Matrix.mul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by
        simp [Matrix.transpose_apply, RCLike.inner_apply, mul_comm]
  · let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i s ↦ (v i).ofLp s
    have hB_unit : B ∈ Matrix.unitRowMatrices d d := fun i ↦ by
      have hsq : ‖v i‖ ^ 2 = 1 := by rw [hunit i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [B, Real.norm_eq_abs, sq_abs] using hsq
    have hX_eq : X.toMatrix = B * Bᵀ := by
      ext i j
      rw [hgram i j, Matrix.mul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by
        simp [B, Matrix.transpose_apply, RCLike.inner_apply, mul_comm]
    rw [mem_elliptope_iff, hX_eq]
    exact Matrix.mul_transpose_self_mem_elliptope hB_unit

/-- Under `toMatrix`, the extreme points of `Matrix.SymmFrobenius.elliptope d` correspond exactly
to `Matrix.elliptopeExtremePoints d`. -/
theorem mem_extremePoints_elliptope_iff {d : ℕ} {X : Matrix.SymmFrobenius (Fin d)} :
    X ∈ (elliptope d).extremePoints ℝ ↔ X.toMatrix ∈ Matrix.elliptopeExtremePoints d := by
  rw [Matrix.mem_elliptopeExtremePoints_iff, mem_extremePoints, mem_extremePoints]
  refine ⟨fun ⟨hX, hext⟩ ↦ ⟨hX, fun R₁ hR₁ R₂ hR₂ hseg ↦ ?_⟩,
    fun ⟨hX, hext⟩ ↦ ⟨hX, fun Y₁ hY₁ Y₂ hY₂ hseg ↦ ?_⟩⟩
  · let Y₁ : SymmFrobenius (Fin d) := ofIsSymm R₁ (Matrix.isSymm_of_mem_elliptope hR₁)
    let Y₂ : SymmFrobenius (Fin d) := ofIsSymm R₂ (Matrix.isSymm_of_mem_elliptope hR₂)
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hseg' : X ∈ openSegment ℝ Y₁ Y₂ :=
      ⟨a, b, ha, hb, hab, toMatrix_injective (by simpa [Y₁, Y₂, map_add, map_smul] using hcomb)⟩
    obtain ⟨h₁, h₂⟩ := hext Y₁ hR₁ Y₂ hR₂ hseg'
    exact ⟨congrArg toMatrix h₁, congrArg toMatrix h₂⟩
  · rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hseg' : X.toMatrix ∈ openSegment ℝ Y₁.toMatrix Y₂.toMatrix :=
      ⟨a, b, ha, hb, hab, by simpa [map_add, map_smul] using congrArg toMatrix hcomb⟩
    obtain ⟨h₁, h₂⟩ := hext Y₁.toMatrix hY₁ Y₂.toMatrix hY₂ hseg'
    exact ⟨toMatrix_injective h₁, toMatrix_injective h₂⟩

/-- The hollow symmetric subspace `{Z ∈ SymmFrobenius (Fin d) | ∀ i, Z.toMatrix i i = 0}` of
symmetric matrices with zero diagonal. -/
def hollowSubmodule (d : ℕ) : Submodule ℝ (Matrix.SymmFrobenius (Fin d)) where
  carrier := {Z | ∀ i, Z.toMatrix i i = 0}
  add_mem' {Z₁ Z₂} h₁ h₂ i := by simp [h₁ i, h₂ i]
  zero_mem' _ := rfl
  smul_mem' c {Z} hZ i := by simp [hZ i]

/-- Definitional carrier equality for `Matrix.SymmFrobenius.hollowSubmodule`. -/
theorem hollowSubmodule_def (d : ℕ) :
    (hollowSubmodule d : Set (Matrix.SymmFrobenius (Fin d))) =
      {Z | ∀ i, Z.toMatrix i i = 0} :=
  rfl

/-- Membership characterization for `Matrix.SymmFrobenius.hollowSubmodule`. -/
@[simp, grind =]
theorem mem_hollowSubmodule_iff {d : ℕ} {Z : Matrix.SymmFrobenius (Fin d)} :
    Z ∈ hollowSubmodule d ↔ ∀ i, Z.toMatrix i i = 0 :=
  Iff.rfl

/-- The direction subspace of the affine hull of `elliptope d` in `Matrix.SymmFrobenius (Fin d)`
is `hollowSubmodule d` for every `d : ℕ`. -/
theorem direction_affineSpan_elliptope (d : ℕ) :
    (affineSpan ℝ (elliptope d)).direction = hollowSubmodule d := by
  refine le_antisymm ?_ fun Z hZ ↦ ?_
  · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨U, hU, V, hV, rfl⟩ i
    change (U - V).toMatrix i i = 0
    rw [map_sub, Matrix.sub_apply, hU.2 i, hV.2 i, sub_self]
  · have hone_int : one d ∈ interior (ProperCone.psdCone (Fin d) : Set _) :=
      ProperCone.mem_interior_psdCone_iff.mpr Matrix.PosDef.one
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hone_int)
    let ε : ℝ := (r / 2) / (‖Z‖ + 1)
    have hε : 0 < ε := div_pos (half_pos hr) (by positivity)
    have hball_mem : one d + ε • Z ∈ Metric.ball (one d) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε.le]
      have hle : ε * ‖Z‖ ≤ r / 2 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg Z, half_pos hr]
      exact lt_of_le_of_lt hle (half_lt_self hr)
    have hpsd : (one d + ε • Z).toMatrix.PosSemidef :=
      ProperCone.mem_psdCone_iff.mp (interior_subset (hball hball_mem))
    have hmem : one d + ε • Z ∈ elliptope d := by
      refine ⟨hpsd, fun i ↦ ?_⟩
      rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, toMatrix_one,
        Matrix.one_apply_eq, mem_hollowSubmodule_iff.mp hZ i, smul_zero, add_zero]
    have hvsub : ε • Z ∈ (affineSpan ℝ (elliptope d)).direction := by
      have h := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ (elliptope d) hmem)
        (subset_affineSpan ℝ (elliptope d) (one_mem_elliptope d))
      rwa [vsub_eq_sub, add_sub_cancel_left] at h
    simpa [inv_smul_smul₀ hε.ne'] using
      (affineSpan ℝ (elliptope d)).direction.smul_mem ε⁻¹ hvsub

/-! ### 3. Laurent–Poljak normal-cone theorem and kernel outer-product decomposition -/

/-- Continuous linear map extracting the diagonal of `Z : Matrix.SymmFrobenius (Fin d)` as a vector
in `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def diagExtractCLM (d : ℕ) :
    Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun Z := WithLp.toLp 2 fun i ↦ Z.toMatrix i i
      map_add' Z₁ Z₂ := by ext i; simp
      map_smul' c Z := by ext i; simp }

private theorem diagExtractCLM_ofLp_apply {d : ℕ} (Z : Matrix.SymmFrobenius (Fin d)) (i : Fin d) :
    (diagExtractCLM d Z).ofLp i = Z.toMatrix i i :=
  rfl

private theorem toMatrix_adjoint_diagExtractCLM {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ((diagExtractCLM d).adjoint y).toMatrix = Matrix.diagonal y.ofLp := by
  let D : SymmFrobenius (Fin d) := ofIsSymm (Matrix.diagonal y.ofLp) (Matrix.isSymm_diagonal _)
  suffices hEq : (diagExtractCLM d).adjoint y = D by rw [hEq, toMatrix_ofIsSymm]
  apply ext_inner_left ℝ fun Z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_eq_sum]
  simp only [D, toMatrix_ofIsSymm, diagExtractCLM_ofLp_apply, RCLike.inner_apply, conj_trivial,
    Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- **Laurent–Poljak normal-cone characterization** (Laurent & Poljak 1995, Proposition 2.3): for
`X, Y : Matrix.SymmFrobenius (Fin d)`, `Y` belongs to the convex normal cone of `elliptope d` at `X`
if and only if `X ∈ elliptope d` and `Y = diag(g) - M` for some `g : Fin d → ℝ` and positive
semidefinite `M : Matrix.SymmFrobenius (Fin d)` with `⟪X, M⟫_ℝ = 0`. -/
theorem mem_convexNormalCone_elliptope_iff {d : ℕ} {X Y : Matrix.SymmFrobenius (Fin d)} :
    Y ∈ VariationalAnalysis.convexNormalCone (elliptope d) X ↔
      X ∈ elliptope d ∧
        ∃ (g : Fin d → ℝ) (M : Matrix.SymmFrobenius (Fin d)),
          M.toMatrix.PosSemidef ∧ ⟪X, M⟫_ℝ = 0 ∧
            Y.toMatrix = Matrix.diagonal g - M.toMatrix := by
  refine ⟨fun ⟨hX, hnorm⟩ ↦ ⟨hX, ?_⟩, fun ⟨hX, g, M, hM_psd, hXM, hY_eq⟩ ↦ ⟨hX, fun Z hZ ↦ ?_⟩⟩
  · let K : ProperCone ℝ (SymmFrobenius (Fin d)) := ProperCone.psdCone (Fin d)
    let A : SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := diagExtractCLM d
    let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let c : SymmFrobenius (Fin d) := -Y
    have hfeas_eq : K.primalFeasible A b = elliptope d := by
      ext Z
      simp only [ProperCone.mem_primalFeasible_iff, K, ProperCone.mem_psdCone_iff,
        mem_elliptope_iff_posSemidef_and_isStandardized, Matrix.isStandardized_iff]
      exact and_congr_right fun _ ↦ ⟨fun h i ↦ congrFun (congrArg WithLp.ofLp h) i,
        fun h ↦ by ext i; exact h i⟩
    have hxOpt : K.IsPrimalOptimal A b c X := by
      rw [ProperCone.isPrimalOptimal_iff, hfeas_eq]
      refine ⟨hX, fun Z hZ ↦ ?_⟩
      have hle := hnorm Z hZ
      rw [inner_sub_right, sub_nonpos] at hle
      simpa [c, inner_neg_left] using hle
    have hval_primal : K.primalOptVal A b c = (⟪c, X⟫_ℝ : EReal) :=
      (ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt).2
    have hbot : ⊥ < K.primalOptVal A b c := by
      rw [hval_primal]
      exact EReal.bot_lt_coe _
    have hSlater : K.HasPrimalSlater A b :=
      ⟨one d, ProperCone.mem_interior_psdCone_iff.mpr Matrix.PosDef.one, by
        ext i; simp [A, b, diagExtractCLM_ofLp_apply]⟩
    obtain ⟨y, hyOpt, hyVal⟩ := hSlater.exists_isDualOptimal_of_bot_lt_primalOptVal hbot
    have heq_opt : K.primalOptVal A b c = K.dualOptVal A b c :=
      hyVal.symm.trans (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2.symm
    obtain ⟨_, hyFeas, hcompl⟩ :=
      ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff.mp ⟨hxOpt, hyOpt, heq_opt⟩
    let M : SymmFrobenius (Fin d) := c - A.adjoint y
    have hM_psd : M.toMatrix.PosSemidef := by
      rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
        ProperCone.mem_psdCone_iff] at hyFeas
      exact hyFeas
    refine ⟨-y.ofLp, M, hM_psd, hcompl, ?_⟩
    have hYM : Y = -A.adjoint y - M := by
      dsimp [M, c]
      abel
    rw [congrArg toMatrix hYM, map_sub, map_neg, toMatrix_adjoint_diagExtractCLM,
      Matrix.diagonal_neg]
    rfl
  · let D : SymmFrobenius (Fin d) := ofIsSymm (Matrix.diagonal g) (Matrix.isSymm_diagonal g)
    have hY_symm : Y = D - M :=
      toMatrix_injective (hY_eq.trans (by simp [D, map_sub]))
    have hD_orth : ⟪D, Z - X⟫_ℝ = 0 := by
      rw [inner_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [D, map_sub, hZ.2 i, hX.2 i]
      · simp [D, Matrix.diagonal_apply_ne _ hij]
    have hMZ_nonneg : 0 ≤ ⟪M, Z⟫_ℝ :=
      ProperCone.inner_nonneg_of_mem_psdCone hM_psd hZ.1
    rw [hY_symm, inner_sub_left, hD_orth, zero_sub, inner_sub_right, real_inner_comm X M, hXM,
      sub_zero]
    linarith

/-- **Kernel outer-product decomposition**: for `X : Matrix.SymmFrobenius (Fin d)` with
`X.toMatrix.PosSemidef` and any `M : Matrix.SymmFrobenius (Fin d)`, `M` is positive semidefinite
with `⟪X, M⟫_ℝ = 0` if and only if `M` is a finite sum of symmetric rank-one outer products
`outerSelf (w j)` of vectors `w j` in `ker X.toMatrix`. -/
theorem posSemidef_and_inner_eq_zero_iff_exists_outerSelf_ker {d : ℕ}
    {X M : Matrix.SymmFrobenius (Fin d)} (hX : X.toMatrix.PosSemidef) :
    (M.toMatrix.PosSemidef ∧ ⟪X, M⟫_ℝ = 0) ↔
      ∃ (p : ℕ) (w : Fin p → EuclideanSpace ℝ (Fin d)),
        (∀ j, X.toMatrix *ᵥ (w j).ofLp = 0) ∧ M = ∑ j, outerSelf (w j) := by
  refine ⟨fun ⟨hM, hXM⟩ ↦ ?_, fun ⟨p, w, hker, hsum⟩ ↦ ?_⟩
  · classical
    open scoped MatrixOrder in
    have hprod : X.toMatrix * M.toMatrix = 0 :=
      (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hM).mp hXM
    let R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt M.toMatrix
    have hR : R.IsHermitian :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M.toMatrix)).isHermitian
    have hRsymm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR
    have hRR : R * R = M.toMatrix := CFC.sqrt_mul_sqrt_self M.toMatrix hM.nonneg
    have hXR_zero : X.toMatrix * R = 0 := by
      have hsq : (X.toMatrix * R) * (X.toMatrix * R)ᴴ = 0 := by
        rw [Matrix.conjTranspose_mul, hR.eq, X.conjTranspose_toMatrix, ← Matrix.mul_assoc,
          Matrix.mul_assoc X.toMatrix R R, hRR, hprod, Matrix.zero_mul]
      have htr : ((X.toMatrix * R)ᴴᴴ * (X.toMatrix * R)ᴴ).trace = 0 := by
        rw [Matrix.conjTranspose_conjTranspose, hsq, Matrix.trace_zero]
      exact Matrix.conjTranspose_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr)
    let w : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 fun i ↦ R i j
    refine ⟨d, w, fun j ↦ ?_, ?_⟩
    · ext i
      simpa [w, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun₂ hXR_zero i j
    · ext i k
      rw [map_sum, Matrix.sum_apply, ← hRR, Matrix.mul_apply]
      exact (Finset.sum_congr rfl fun j _ ↦ by
        simp [w, hRsymm.apply k j]).symm
  · subst hsum
    refine ⟨?_, ?_⟩
    · exact ProperCone.mem_psdCone_iff.mp
        (Submodule.sum_mem (ProperCone.psdCone (Fin d)).toSubmodule fun j _ ↦
          ProperCone.outerSelf_mem_psdCone (w j))
    · rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_outerSelf_right, hker j, dotProduct_zero]

/-! ### 4. Concrete normal-cone and vertex benchmark witnesses -/

/-- At `one d ∈ elliptope d`, the convex normal cone consists precisely of the diagonal symmetric
matrices. -/
theorem convexNormalCone_elliptope_one (d : ℕ) :
    VariationalAnalysis.convexNormalCone (elliptope d) (one d) =
      {Y | ∃ g : Fin d → ℝ, Y.toMatrix = Matrix.diagonal g} := by
  ext Y
  rw [mem_convexNormalCone_elliptope_iff]
  refine ⟨fun ⟨_, g, M, hM_psd, hM_tr, hY⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hY⟩ ↦ ⟨one_mem_elliptope d, ?_⟩⟩
  · rw [inner_eq_trace_mul, toMatrix_one, Matrix.one_mul] at hM_tr
    have hM0 : M.toMatrix = 0 := hM_psd.trace_eq_zero_iff.mp hM_tr
    simpa [hM0] using hY
  · exact ⟨g, 0, Matrix.PosSemidef.zero, by simp, by simpa using hY⟩

/-- For every dimension `d ≥ 2`, the identity matrix `one d` is not a geometric vertex of
`elliptope d`. -/
theorem not_isConvexVertex_elliptope_one {d : ℕ} (hd : 2 ≤ d) :
    ¬ Optimization.IsConvexVertex (elliptope d) (one d) := by
  rintro ⟨_, Y, hY⟩
  rw [convexNormalCone_elliptope_one] at hY
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hY)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let E₀₁ : SymmFrobenius (Fin d) := symmSingle i₀ i₁
  let ε : ℝ := (r / 2) / (‖E₀₁‖ + 1)
  have hε : 0 < ε := div_pos (half_pos hr) (by positivity)
  have hY_diag : ∃ g : Fin d → ℝ, Y.toMatrix = Matrix.diagonal g :=
    hball (Metric.mem_ball_self hr)
  obtain ⟨g₀, hg₀⟩ := hY_diag
  have hmem : Y + ε • E₀₁ ∈ Metric.ball Y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε.le]
    have hle : ε * ‖E₀₁‖ ≤ r / 2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg E₀₁, half_pos hr]
    exact lt_of_le_of_lt hle (half_lt_self hr)
  obtain ⟨g₁, hg₁⟩ := hball hmem
  have h01 := congrFun₂ hg₁ i₀ i₁
  rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, hg₀,
    Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hne, zero_add,
    toMatrix_symmSingle_apply_left, smul_eq_mul, mul_one] at h01
  exact hε.ne' h01

/-- In dimension `2`, the identity matrix `one 2` is not a geometric vertex of `elliptope 2`. -/
theorem not_isConvexVertex_elliptope_one_two :
    ¬ Optimization.IsConvexVertex (elliptope 2) (one 2) :=
  not_isConvexVertex_elliptope_one (by decide)

/-- In dimension `3`, the identity matrix `one 3` is not a geometric vertex of `elliptope 3`. -/
theorem not_isConvexVertex_elliptope_one_three :
    ¬ Optimization.IsConvexVertex (elliptope 3) (one 3) :=
  not_isConvexVertex_elliptope_one (by decide)

/-- The `d × d` all-ones symmetric matrix in `Matrix.SymmFrobenius (Fin d)`. -/
def allOnes (d : ℕ) : Matrix.SymmFrobenius (Fin d) :=
  outerSelf (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ))

/-- Definitional unfolding of `Matrix.SymmFrobenius.allOnes`. -/
theorem allOnes_def (d : ℕ) :
    allOnes d = outerSelf (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) :=
  rfl

/-- Every entry of `(allOnes d).toMatrix` equals `1`. -/
@[simp, grind =]
theorem toMatrix_allOnes_apply (d : ℕ) (i j : Fin d) :
    (allOnes d).toMatrix i j = 1 := by
  simp [allOnes]

/-- The all-ones matrix `allOnes d` belongs to `elliptope d` for every `d : ℕ`. -/
theorem allOnes_mem_elliptope (d : ℕ) : allOnes d ∈ elliptope d :=
  ⟨posSemidef_toMatrix_outerSelf _, fun i ↦ toMatrix_allOnes_apply d i i⟩

/-- The open Frobenius ball of radius `1` centered at `allOnes d` is contained in the convex normal
cone `convexNormalCone (elliptope d) (allOnes d)`. -/
theorem ball_subset_convexNormalCone_elliptope_allOnes (d : ℕ) :
    Metric.ball (allOnes d) 1 ⊆
      VariationalAnalysis.convexNormalCone (elliptope d) (allOnes d) := by
  intro U hU
  rw [Metric.mem_ball, dist_eq_norm] at hU
  refine ⟨allOnes_mem_elliptope d, fun Z hZ ↦ ?_⟩
  have hpos : ∀ i j : Fin d, 0 < U.toMatrix i j := fun i j ↦ by
    have hsq : (U.toMatrix i j - 1) ^ 2 < 1 := by
      have hle : (U.toMatrix i j - 1) ^ 2 ≤ ‖U - allOnes d‖ ^ 2 := by
        rw [(U - allOnes d).norm_sq_eq_sum_sq]
        have hrow : (U.toMatrix i j - 1) ^ 2 ≤ ∑ l : Fin d, (U - allOnes d).toMatrix i l ^ 2 := by
          simpa [map_sub] using Finset.single_le_sum (f := fun l : Fin d ↦
            (U - allOnes d).toMatrix i l ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        exact hrow.trans <| Finset.single_le_sum
          (f := fun k : Fin d ↦ ∑ l : Fin d, (U - allOnes d).toMatrix k l ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hlt1 : ‖U - allOnes d‖ ^ 2 < 1 := by nlinarith [norm_nonneg (U - allOnes d)]
      exact lt_of_le_of_lt hle hlt1
    nlinarith
  rw [inner_eq_sum]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  have hle1 : Z.toMatrix i j - (allOnes d).toMatrix i j ≤ 0 := by
    rw [toMatrix_allOnes_apply, sub_nonpos]
    exact (le_abs_self _).trans (abs_toMatrix_apply_le_one_of_mem_elliptope hZ i j)
  simpa [map_sub] using mul_nonpos_of_nonneg_of_nonpos (hpos i j).le hle1

/-- For every `d : ℕ`, the all-ones matrix `allOnes d` is a geometric vertex of `elliptope d`. -/
theorem isConvexVertex_elliptope_allOnes (d : ℕ) :
    Optimization.IsConvexVertex (elliptope d) (allOnes d) :=
  ⟨allOnes_mem_elliptope d, allOnes d,
    mem_interior.mpr ⟨Metric.ball (allOnes d) 1, ball_subset_convexNormalCone_elliptope_allOnes d,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩

/-- In dimension `2`, the all-ones matrix `allOnes 2` is a geometric vertex of `elliptope 2`. -/
theorem isConvexVertex_elliptope_allOnes_two :
    Optimization.IsConvexVertex (elliptope 2) (allOnes 2) :=
  isConvexVertex_elliptope_allOnes 2

/-- In dimension `3`, the all-ones matrix `allOnes 3` is a geometric vertex of `elliptope 3`. -/
theorem isConvexVertex_elliptope_allOnes_three :
    Optimization.IsConvexVertex (elliptope 3) (allOnes 3) :=
  isConvexVertex_elliptope_allOnes 3

end Matrix.SymmFrobenius
