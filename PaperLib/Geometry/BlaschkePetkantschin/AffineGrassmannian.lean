module

public import PaperLib.Geometry.BlaschkePetkantschin.RelativeGrassmannian
public import PaperLib.Geometry.BlaschkePetkantschin.SpecialFunctions
public import PaperLib.Geometry.Euclidean.AffineGrassmannian.Basic
public import Mathlib.Topology.Algebra.AffineSubspace

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection

/-!
# Euclidean Affine Grassmannians and Motion-Invariant Measures

This module develops the Euclidean affine Grassmannian `EuclideanSpace.AffineGrassmannian n q`
($A(n, q)$, an alias for `EuclideanGeometry.AffineGrassmannian n q`) of nonempty $q$-dimensional
affine subspaces of `EuclideanSpace ℝ (Fin n)`, its Polish/locally compact Borel topology via the
closed embedding `(directionGrassmannian, orthBasepoint)`, rigid-motion actions of $\mathrm{O}(n)$,
$\mathrm{SO}(n)$, and Euclidean translations, and its canonical Euclidean motion-invariant
$\sigma$-finite Borel measure $\mu_q$ with orthogonal-complement slice disintegration.

## Main declarations

- `EuclideanSpace.AffineGrassmannian`, `EuclideanSpace.AffineGrassmannian.directionGrassmannian`,
  `EuclideanSpace.AffineGrassmannian.orthBasepoint`, `EuclideanSpace.AffineGrassmannian.mkOfPoint`,
  `EuclideanSpace.AffineGrassmannian.infDist_zero_eq_norm_orthBasepoint`
- `EuclideanSpace.AffineGrassmannian.mapLinearIsometryEquiv`,
  `EuclideanSpace.AffineGrassmannian.orthAct`, `EuclideanSpace.AffineGrassmannian.rotAct`,
  `EuclideanSpace.AffineGrassmannian.vadd`
- `EuclideanSpace.AffineGrassmannian.measure`,
  `EuclideanSpace.AffineGrassmannian.measurable_lintegral_orthBasepoint`,
  `EuclideanSpace.AffineGrassmannian.lintegral_measure`,
  `EuclideanSpace.AffineGrassmannian.integral_measure`,
  `EuclideanSpace.AffineGrassmannian.measurePreserving_orthAct`,
  `EuclideanSpace.AffineGrassmannian.measurePreserving_rotAct`,
  `EuclideanSpace.AffineGrassmannian.measurePreserving_mapLinearIsometryEquiv`,
  `EuclideanSpace.AffineGrassmannian.measurePreserving_vadd`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Topology MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal Matrix Pointwise ProbabilityTheory

namespace EuclideanSpace

open scoped MeasureTheory

/-- The Euclidean affine Grassmannian $A(n, q)$ of nonempty $q$-dimensional affine subspaces of
`EuclideanSpace ℝ (Fin n)`. -/
abbrev AffineGrassmannian (n q : ℕ) := EuclideanGeometry.AffineGrassmannian n q

namespace AffineGrassmannian

/-! ### 1. Carrier, Orthogonal Basepoint, Origin Distance, and Borel Topology -/

section Carrier

private lemma starProjection_apply_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (x : V) : W.starProjection x ∈ W :=
  (Submodule.range_starProjection W).le (LinearMap.mem_range_self W.starProjection.toLinearMap x)

private lemma starProjection_eq_zero_iff_mem_orth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Submodule ℝ V} {x : V} :
    W.starProjection x = 0 ↔ x ∈ Wᗮ := by
  refine ⟨fun h ↦ by simpa [h] using Submodule.sub_starProjection_mem_orthogonal (K := W) x,
    fun hx ↦ ?_⟩
  have h := Submodule.starProjection_eq_self_iff.mpr hx
  rwa [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_apply,
    sub_eq_self] at h

private lemma starProjection_orth_eq_zero_of_mem {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Submodule ℝ V} {v : V} (hv : v ∈ W) :
    Wᗮ.starProjection v = 0 := by
  rw [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_apply,
    Submodule.starProjection_eq_self_iff.mpr hv, sub_self]

private lemma finrank_orth_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ Wᗮ = n - Module.finrank ℝ W := by
  have h := Submodule.finrank_add_finrank_orthogonal W; rw [finrank_euclideanSpace_fin] at h; omega

variable {n q : ℕ}

/-- `AffineGrassmannian.toAffineSubspace` is injective. -/
theorem toAffineSubspace_injective (n q : ℕ) :
    Function.Injective
      (EuclideanGeometry.AffineGrassmannian.toAffineSubspace :
        AffineGrassmannian n q → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :=
  fun _ _ ↦ EuclideanGeometry.AffineGrassmannian.ext

/-- Coercion of `E : AffineGrassmannian n q` to a subtype is nonempty. -/
scoped instance instNonemptyElem (E : AffineGrassmannian n q) : Nonempty E := E.nonempty.to_subtype

/-- Every $E \in A(n, q)$ satisfies $q \le n$. -/
theorem le_dim (E : AffineGrassmannian n q) : q ≤ n := by
  have h := Submodule.finrank_le E.toAffineSubspace.direction
  rwa [E.finrank_direction, finrank_euclideanSpace_fin] at h

/-- Every affine subspace $E \in A(n, q)$ is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_coe (E : AffineGrassmannian n q) :
    IsClosed (E : Set (EuclideanSpace ℝ (Fin n))) :=
  (AffineSubspace.isClosed_direction_iff E.toAffineSubspace).mp
    E.toAffineSubspace.direction.isClosed_of_finiteDimensional

/-- Direction linear subspace $\mathrm{lin}(E) \in G(n, q)$ of $E \in A(n, q)$. -/
def directionGrassmannian (E : AffineGrassmannian n q) : Grassmannian n q :=
  ⟨E.toAffineSubspace.direction, E.finrank_direction⟩

/-- Definitional unfolding of `AffineGrassmannian.directionGrassmannian`. -/
theorem directionGrassmannian_def (E : AffineGrassmannian n q) :
    E.directionGrassmannian = ⟨E.toAffineSubspace.direction, E.finrank_direction⟩ := rfl.symm

@[simp, grind =] theorem toSubmodule_directionGrassmannian (E : AffineGrassmannian n q) :
    E.directionGrassmannian.toSubmodule = E.toAffineSubspace.direction := rfl.symm

/-- Canonical orthogonal basepoint $x_E \in E \cap \mathrm{lin}(E)^\perp$. -/
def orthBasepoint (E : AffineGrassmannian n q) : EuclideanSpace ℝ (Fin n) :=
  E.toAffineSubspace.directionᗮ.starProjection E.nonempty.some

/-- Definitional unfolding of `AffineGrassmannian.orthBasepoint`. -/
theorem orthBasepoint_def (E : AffineGrassmannian n q) :
    E.orthBasepoint = E.toAffineSubspace.directionᗮ.starProjection E.nonempty.some := rfl.symm

/-- Independence of representative: for $x \in E$, `E.orthBasepoint` equals
`E.toAffineSubspace.directionᗮ.starProjection x`. -/
theorem orthBasepoint_eq_starProjection_of_mem {E : AffineGrassmannian n q}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E) :
    E.orthBasepoint = E.toAffineSubspace.directionᗮ.starProjection x := by
  rw [orthBasepoint_def, ← sub_eq_zero, ← map_sub]
  exact starProjection_orth_eq_zero_of_mem
    (AffineSubspace.vsub_mem_direction E.nonempty.some_mem hx)

/-- The canonical orthogonal basepoint $x_E$ belongs to $E$. -/
theorem orthBasepoint_mem (E : AffineGrassmannian n q) : E.orthBasepoint ∈ E := by
  let x₀ := E.nonempty.some
  have hv : -E.toAffineSubspace.direction.starProjection x₀ ∈ E.toAffineSubspace.direction :=
    Submodule.neg_mem _ (starProjection_apply_mem _ x₀)
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hv E.nonempty.some_mem
  rw [vadd_eq_add, neg_add_eq_sub, ← ContinuousLinearMap.orthCompl_apply,
    ContinuousLinearMap.starProjection_orthCompl] at hmem
  exact orthBasepoint_def E ▸ hmem

/-- The canonical orthogonal basepoint $x_E$ lies in `E.toAffineSubspace.directionᗮ`. -/
theorem orthBasepoint_mem_orthogonal (E : AffineGrassmannian n q) :
    E.orthBasepoint ∈ E.toAffineSubspace.directionᗮ :=
  orthBasepoint_def E ▸ starProjection_apply_mem E.toAffineSubspace.directionᗮ E.nonempty.some

/-- Uniqueness characterization of `E.orthBasepoint` in $E \cap \mathrm{lin}(E)^\perp$. -/
theorem eq_orthBasepoint_iff {E : AffineGrassmannian n q} {z : EuclideanSpace ℝ (Fin n)} :
    z = E.orthBasepoint ↔ z ∈ E ∧ z ∈ E.toAffineSubspace.directionᗮ := by
  refine ⟨fun h ↦ h ▸ ⟨E.orthBasepoint_mem, E.orthBasepoint_mem_orthogonal⟩, ?_⟩
  rintro ⟨hzE, hzO⟩
  rw [orthBasepoint_eq_starProjection_of_mem hzE, Submodule.starProjection_eq_self_iff.mpr hzO]

/-- Affine subspace $L + x \in A(n, q)$ with direction $L \in G(n, q)$ passing through $x$. -/
def mkOfPoint (L : Grassmannian n q) (x : EuclideanSpace ℝ (Fin n)) : AffineGrassmannian n q where
  toAffineSubspace := AffineSubspace.mk' x L.toSubmodule
  nonempty := ⟨x, AffineSubspace.self_mem_mk' x L.toSubmodule⟩
  finrank_direction := by rw [AffineSubspace.direction_mk']; exact L.finrank_eq

/-- Definitional unfolding of `AffineGrassmannian.mkOfPoint`. -/
theorem mkOfPoint_def (L : Grassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    (mkOfPoint L x).toAffineSubspace = AffineSubspace.mk' x L.toSubmodule := rfl.symm

@[simp, grind =] theorem directionGrassmannian_mkOfPoint (L : Grassmannian n q)
    (x : EuclideanSpace ℝ (Fin n)) : (mkOfPoint L x).directionGrassmannian = L :=
  Grassmannian.ext (by rw [toSubmodule_directionGrassmannian, mkOfPoint_def,
    AffineSubspace.direction_mk'])

@[simp, grind =] theorem mem_mkOfPoint_iff {L : Grassmannian n q}
    {x y : EuclideanSpace ℝ (Fin n)} : y ∈ mkOfPoint L x ↔ y - x ∈ L := by
  rw [← EuclideanGeometry.AffineGrassmannian.mem_toAffineSubspace, mkOfPoint_def,
    AffineSubspace.mem_mk', vsub_eq_sub, Grassmannian.mem_toSubmodule]

/-- Every point $x$ belongs to `mkOfPoint L x`. -/
theorem self_mem_mkOfPoint (L : Grassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ mkOfPoint L x := by
  rw [mem_mkOfPoint_iff, sub_self, ← Grassmannian.mem_toSubmodule]; exact L.toSubmodule.zero_mem

@[simp, grind =] theorem orthBasepoint_mkOfPoint (L : Grassmannian n q)
    (x : EuclideanSpace ℝ (Fin n)) :
    (mkOfPoint L x).orthBasepoint = L.toSubmoduleᗮ.starProjection x := by
  rw [orthBasepoint_eq_starProjection_of_mem (self_mem_mkOfPoint L x), mkOfPoint_def,
    AffineSubspace.direction_mk']

@[simp] theorem mkOfPoint_directionGrassmannian_orthBasepoint (E : AffineGrassmannian n q) :
    mkOfPoint E.directionGrassmannian E.orthBasepoint = E :=
  SetLike.ext fun y ↦ by
    rw [mem_mkOfPoint_iff, ← Grassmannian.mem_toSubmodule, toSubmodule_directionGrassmannian]
    refine ⟨fun hy ↦ ?_, fun hy ↦ AffineSubspace.vsub_mem_direction hy E.orthBasepoint_mem⟩
    have h := AffineSubspace.vadd_mem_of_mem_direction hy E.orthBasepoint_mem
    rwa [vadd_eq_add, sub_add_cancel,
      EuclideanGeometry.AffineGrassmannian.mem_toAffineSubspace] at h

@[simp] theorem mkOfPoint_eq_iff {L₁ L₂ : Grassmannian n q}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    mkOfPoint L₁ x₁ = mkOfPoint L₂ x₂ ↔
      L₁ = L₂ ∧ L₁.toSubmoduleᗮ.starProjection x₁ = L₂.toSubmoduleᗮ.starProjection x₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg directionGrassmannian h,
      by simpa using congrArg orthBasepoint h⟩, ?_⟩
  rintro ⟨rfl, hx⟩
  have hsub : x₁ - x₂ ∈ L₁.toSubmodule := by
    have h0 : L₁.toSubmoduleᗮ.starProjection (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    rw [← Submodule.orthogonal_orthogonal L₁.toSubmodule]
    exact starProjection_eq_zero_iff_mem_orth.mp h0
  exact SetLike.ext fun y ↦ by
    simp only [mem_mkOfPoint_iff, ← Grassmannian.mem_toSubmodule]
    exact ⟨fun hy ↦ by simpa only [sub_add_sub_cancel] using L₁.toSubmodule.add_mem hy hsub,
      fun hy ↦ by simpa only [sub_sub_sub_cancel_right] using L₁.toSubmodule.sub_mem hy hsub⟩

/-- `AffineGrassmannian n q` is nonempty if and only if `q ≤ n`. -/
@[simp] theorem nonempty_iff : Nonempty (AffineGrassmannian n q) ↔ q ≤ n :=
  ⟨fun ⟨E⟩ ↦ E.le_dim, fun hq ↦ ⟨mkOfPoint (Grassmannian.stdCoord n q hq) 0⟩⟩

/-- Origin distance bridge: `Metric.infDist 0 (E : Set _) = ‖E.orthBasepoint‖`. -/
@[simp] theorem infDist_zero_eq_norm_orthBasepoint (E : AffineGrassmannian n q) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) =
      ‖E.orthBasepoint‖ := by
  refine le_antisymm ?_ ?_
  · have h := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n)))
      E.orthBasepoint_mem
    rwa [dist_zero_left] at h
  · refine (Metric.le_infDist E.nonempty).mpr fun y hy ↦ ?_
    rw [dist_zero_left]
    have hw : y - E.orthBasepoint ∈ E.toAffineSubspace.direction :=
      AffineSubspace.vsub_mem_direction hy E.orthBasepoint_mem
    have horth : ⟪E.orthBasepoint, y - E.orthBasepoint⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp E.orthBasepoint_mem_orthogonal _ hw
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [add_sub_cancel] at hpyth
    nlinarith [norm_nonneg E.orthBasepoint, norm_nonneg y, mul_self_nonneg ‖y - E.orthBasepoint‖]

end Carrier

section Topology

variable (n q : ℕ)

/-- Injectivity of `E ↦ (E.directionGrassmannian, E.orthBasepoint)`. -/
theorem directionGrassmannian_prod_orthBasepoint_injective :
    Function.Injective
      (fun E : AffineGrassmannian n q ↦ (E.directionGrassmannian, E.orthBasepoint)) :=
  fun E₁ E₂ h ↦ by
    rw [← mkOfPoint_directionGrassmannian_orthBasepoint E₁,
      ← mkOfPoint_directionGrassmannian_orthBasepoint E₂]
    exact congrArg₂ mkOfPoint (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Continuity of `directionGrassmannian`. -/
@[continuity, fun_prop] theorem continuous_directionGrassmannian :
    Continuous (directionGrassmannian : AffineGrassmannian n q → Grassmannian n q) := by
  have hlip : LipschitzWith 1
      (directionGrassmannian : AffineGrassmannian n q → Grassmannian n q) :=
    lipschitzWith_iff_dist_le_mul.mpr fun E₁ E₂ ↦ by
      rw [NNReal.coe_one, one_mul, Grassmannian.dist_eq]
      calc ‖E₁.directionGrassmannian.starProjection - E₂.directionGrassmannian.starProjection‖
          = ‖E₁.directionProj - E₂.directionProj‖ := rfl
        _ ≤ ‖E₁.directionProj - E₂.directionProj‖ + ‖E₁.basePoint - E₂.basePoint‖ :=
            le_add_of_nonneg_right (norm_nonneg _)
        _ = dist E₁ E₂ := (EuclideanGeometry.AffineGrassmannian.dist_eq E₁ E₂).symm
  exact hlip.continuous

/-- Continuity of `orthBasepoint`. -/
@[continuity, fun_prop] theorem continuous_orthBasepoint :
    Continuous (orthBasepoint : AffineGrassmannian n q → EuclideanSpace ℝ (Fin n)) :=
  have hlip : LipschitzWith 1
      (orthBasepoint : AffineGrassmannian n q → EuclideanSpace ℝ (Fin n)) :=
    lipschitzWith_iff_dist_le_mul.mpr fun E₁ E₂ ↦ by
      rw [NNReal.coe_one, one_mul]
      exact EuclideanGeometry.AffineGrassmannian.dist_basePoint_le E₁ E₂
  hlip.continuous

/-- Joint continuity of `(L, x) ↦ mkOfPoint L x`. -/
@[continuity, fun_prop] theorem continuous_mkOfPoint :
    Continuous fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦ mkOfPoint p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff']
  have hdir_cont : Continuous fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1.starProjection - p₀.1.starProjection‖ :=
    (((Grassmannian.continuous_starProjection n q).comp continuous_fst).sub continuous_const).norm
  have hdir_tend : Filter.Tendsto (fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦
      ‖p.1.starProjection - p₀.1.starProjection‖) (𝓝 p₀) (𝓝 0) := by
    simpa using hdir_cont.tendsto p₀
  have hbase_cont : Continuous fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦
      p.2 - p.1.starProjection p.2 :=
    continuous_snd.sub
      (((Grassmannian.continuous_starProjection n q).comp continuous_fst).clm_apply continuous_snd)
  have hbase_diff_cont : Continuous fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦
      ‖(p.2 - p.1.starProjection p.2) - (p₀.2 - p₀.1.starProjection p₀.2)‖ :=
    (hbase_cont.sub continuous_const).norm
  have hbase_tend : Filter.Tendsto (fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦
      ‖(p.2 - p.1.starProjection p.2) - (p₀.2 - p₀.1.starProjection p₀.2)‖) (𝓝 p₀) (𝓝 0) := by
    simpa using hbase_diff_cont.tendsto p₀
  have hsum : Filter.Tendsto (fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦
      dist (mkOfPoint p.1 p.2) (mkOfPoint p₀.1 p₀.2)) (𝓝 p₀) (𝓝 0) := by
    have hrew : (fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦
        dist (mkOfPoint p.1 p.2) (mkOfPoint p₀.1 p₀.2)) =
        fun p ↦ ‖p.1.starProjection - p₀.1.starProjection‖ +
          ‖(p.2 - p.1.starProjection p.2) - (p₀.2 - p₀.1.starProjection p₀.2)‖ := by
      funext p
      rw [EuclideanGeometry.AffineGrassmannian.dist_eq]
      congr 1
      · change ‖(mkOfPoint p.1 p.2).directionGrassmannian.starProjection -
            (mkOfPoint p₀.1 p₀.2).directionGrassmannian.starProjection‖ = _
        rw [directionGrassmannian_mkOfPoint, directionGrassmannian_mkOfPoint]
      · change ‖(mkOfPoint p.1 p.2).orthBasepoint - (mkOfPoint p₀.1 p₀.2).orthBasepoint‖ = _
        rw [orthBasepoint_mkOfPoint, orthBasepoint_mkOfPoint,
          ← ContinuousLinearMap.starProjection_orthCompl,
          ← ContinuousLinearMap.starProjection_orthCompl,
          ContinuousLinearMap.orthCompl_apply, ContinuousLinearMap.orthCompl_apply,
          Grassmannian.starProjection_def, Grassmannian.starProjection_def]
    rw [hrew]
    simpa using hdir_tend.add hbase_tend
  intro ε hε
  exact hsum (Iio_mem_nhds hε)

private lemma range_toProd_eq :
    Set.range (fun E : AffineGrassmannian n q ↦ (E.directionGrassmannian, E.orthBasepoint)) =
      {p : Grassmannian n q × EuclideanSpace ℝ (Fin n) | p.1.starProjection p.2 = 0} := by
  ext ⟨L, x⟩; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨E, hE⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hE
    rw [Grassmannian.starProjection_def, toSubmodule_directionGrassmannian]
    exact starProjection_eq_zero_iff_mem_orth.mpr E.orthBasepoint_mem_orthogonal
  · have hx_orth : x ∈ L.toSubmoduleᗮ := starProjection_eq_zero_iff_mem_orth.mp hx
    exact ⟨mkOfPoint L x, Prod.ext (directionGrassmannian_mkOfPoint L x)
      ((orthBasepoint_mkOfPoint L x).trans (Submodule.starProjection_eq_self_iff.mpr hx_orth))⟩

/-- `E ↦ (E.directionGrassmannian, E.orthBasepoint)` is a closed embedding. -/
theorem isClosedEmbedding_directionGrassmannian_prod_orthBasepoint :
    Topology.IsClosedEmbedding
      (fun E : AffineGrassmannian n q ↦ (E.directionGrassmannian, E.orthBasepoint)) := by
  refine ⟨Function.LeftInverse.isEmbedding
    (f := fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦ mkOfPoint p.1 p.2)
    (g := fun E : AffineGrassmannian n q ↦ (E.directionGrassmannian, E.orthBasepoint))
    (fun E ↦ mkOfPoint_directionGrassmannian_orthBasepoint E)
    (continuous_mkOfPoint n q)
    ((continuous_directionGrassmannian n q).prodMk (continuous_orthBasepoint n q)), ?_⟩
  rw [range_toProd_eq]
  exact isClosed_eq
    (((Grassmannian.continuous_starProjection n q).comp continuous_fst).clm_apply continuous_snd)
    continuous_const

/-- Canonical Borel measurable space on `AffineGrassmannian n q`. -/
scoped instance instMeasurableSpace : MeasurableSpace (AffineGrassmannian n q) :=
  borel (AffineGrassmannian n q)

/-- `AffineGrassmannian n q` is a `BorelSpace`. -/
scoped instance instBorelSpace : BorelSpace (AffineGrassmannian n q) := ⟨rfl⟩

/-- Borel measurability of `directionGrassmannian`. -/
@[fun_prop] theorem measurable_directionGrassmannian :
    Measurable (directionGrassmannian : AffineGrassmannian n q → Grassmannian n q) :=
  (continuous_directionGrassmannian n q).measurable

/-- Borel measurability of `orthBasepoint`. -/
@[fun_prop] theorem measurable_orthBasepoint :
    Measurable (orthBasepoint : AffineGrassmannian n q → EuclideanSpace ℝ (Fin n)) :=
  (continuous_orthBasepoint n q).measurable

/-- Joint Borel measurability of `(L, x) ↦ mkOfPoint L x`. -/
@[fun_prop] theorem measurable_mkOfPoint :
    Measurable fun p : Grassmannian n q × EuclideanSpace ℝ (Fin n) ↦ mkOfPoint p.1 p.2 :=
  (continuous_mkOfPoint n q).measurable

/-- Continuity of origin distance `E ↦ Metric.infDist 0 (E : Set _)`. -/
@[continuity, fun_prop] theorem continuous_infDist_zero :
    Continuous fun E : AffineGrassmannian n q ↦
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) :=
  (continuous_norm.comp (continuous_orthBasepoint n q)).congr
    fun E ↦ (infDist_zero_eq_norm_orthBasepoint E).symm

/-- Borel measurability of origin distance `E ↦ Metric.infDist 0 (E : Set _)`. -/
@[fun_prop] theorem measurable_infDist_zero :
    Measurable fun E : AffineGrassmannian n q ↦
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) :=
  (continuous_infDist_zero n q).measurable

end Topology

open scoped AffineGrassmannian

/-! ### 2. Rigid-Motion Actions and Motion-Invariant Measure -/

section Actions

private lemma map_orthogonal_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ E) : (W.map U.toLinearMap)ᗮ = Wᗮ.map U.toLinearMap := by
  ext y; simp only [Submodule.mem_orthogonal, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨U.symm y, fun w hw ↦ ?_, U.apply_symm_apply y⟩, ?_⟩
  · rw [← U.inner_map_map w (U.symm y), U.apply_symm_apply]; exact hy (U w) ⟨w, hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩; change ⟪U w, U x⟫_ℝ = 0; rw [U.inner_map_map]; exact hx w hw

variable {n q : ℕ}

private def mapLinearIsometryBase
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) : AffineGrassmannian n q where
  toAffineSubspace := E.toAffineSubspace.map U.toLinearMap.toAffineMap
  nonempty := by rw [AffineSubspace.coe_map]; exact E.nonempty.image U
  finrank_direction := by
    rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear,
      LinearEquiv.finrank_map_eq U.toLinearEquiv, E.finrank_direction]

private lemma directionGrassmannian_mapLinearIsometryBase
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) :
    (mapLinearIsometryBase U E).directionGrassmannian =
      Grassmannian.mapLinearIsometryEquiv U E.directionGrassmannian := by
  apply Grassmannian.ext
  rw [toSubmodule_directionGrassmannian, Grassmannian.toSubmodule_mapLinearIsometryEquiv,
    toSubmodule_directionGrassmannian]
  change (E.toAffineSubspace.map U.toLinearMap.toAffineMap).direction = _
  rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear]

private lemma orthBasepoint_mapLinearIsometryBase
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) :
    (mapLinearIsometryBase U E).orthBasepoint = U E.orthBasepoint := by
  symm; rw [eq_orthBasepoint_iff]; refine ⟨?_, ?_⟩
  · change U E.orthBasepoint ∈ (E.toAffineSubspace.map U.toLinearMap.toAffineMap : Set _)
    rw [AffineSubspace.coe_map]; exact ⟨E.orthBasepoint, E.orthBasepoint_mem, rfl⟩
  · change U E.orthBasepoint ∈ (E.toAffineSubspace.map U.toLinearMap.toAffineMap).directionᗮ
    rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear,
      map_orthogonal_linearIsometryEquiv]
    exact ⟨E.orthBasepoint, E.orthBasepoint_mem_orthogonal, rfl⟩

private lemma mapLinearIsometryBase_eq_mkOfPoint
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) :
    mapLinearIsometryBase U E =
      mkOfPoint (Grassmannian.mapLinearIsometryEquiv U E.directionGrassmannian)
        (U E.orthBasepoint) := by
  rw [← directionGrassmannian_mapLinearIsometryBase U E,
    ← orthBasepoint_mapLinearIsometryBase U E,
    mkOfPoint_directionGrassmannian_orthBasepoint]

/-- Homeomorphism of `AffineGrassmannian n q` induced by a linear isometry equivalence `U`. -/
def mapLinearIsometryEquiv (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    AffineGrassmannian n q ≃ₜ AffineGrassmannian n q where
  toFun := mapLinearIsometryBase U
  invFun := mapLinearIsometryBase U.symm
  left_inv E := EuclideanGeometry.AffineGrassmannian.ext <| SetLike.ext_iff.mpr fun x ↦ by
    change x ∈ ((E.toAffineSubspace.map U.toLinearMap.toAffineMap).map
      U.symm.toLinearMap.toAffineMap : Set _) ↔ x ∈ (E.toAffineSubspace : Set _)
    simp
  right_inv E := EuclideanGeometry.AffineGrassmannian.ext <| SetLike.ext_iff.mpr fun x ↦ by
    change x ∈ ((E.toAffineSubspace.map U.symm.toLinearMap.toAffineMap).map
      U.toLinearMap.toAffineMap : Set _) ↔ x ∈ (E.toAffineSubspace : Set _)
    simp
  continuous_toFun := ((continuous_mkOfPoint n q).comp
    (((Grassmannian.mapLinearIsometryEquiv U).continuous.comp
      (continuous_directionGrassmannian n q)).prodMk
      (U.continuous.comp (continuous_orthBasepoint n q)))).congr fun E ↦
    (mapLinearIsometryBase_eq_mkOfPoint U E).symm
  continuous_invFun := ((continuous_mkOfPoint n q).comp
    (((Grassmannian.mapLinearIsometryEquiv U.symm).continuous.comp
      (continuous_directionGrassmannian n q)).prodMk
      (U.symm.continuous.comp (continuous_orthBasepoint n q)))).congr fun E ↦
    (mapLinearIsometryBase_eq_mkOfPoint U.symm E).symm

private lemma coe_mapLinearIsometryEquiv_eq_base
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) : mapLinearIsometryEquiv U E = mapLinearIsometryBase U E := rfl

@[simp, grind =] theorem coe_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) :
    (mapLinearIsometryEquiv U E : Set (EuclideanSpace ℝ (Fin n))) =
      U '' (E : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [coe_mapLinearIsometryEquiv_eq_base]
  exact AffineSubspace.coe_map U.toLinearMap.toAffineMap E.toAffineSubspace

@[simp, grind =] theorem mem_mapLinearIsometryEquiv_iff
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ mapLinearIsometryEquiv U E ↔ U.symm x ∈ E := by
  rw [← SetLike.mem_coe, coe_mapLinearIsometryEquiv]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨U.symm x, hx, U.apply_symm_apply x⟩⟩

@[simp, grind =] theorem directionGrassmannian_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) :
    (mapLinearIsometryEquiv U E).directionGrassmannian =
      Grassmannian.mapLinearIsometryEquiv U E.directionGrassmannian := by
  rw [coe_mapLinearIsometryEquiv_eq_base]; exact directionGrassmannian_mapLinearIsometryBase U E

@[simp, grind =] theorem orthBasepoint_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) :
    (mapLinearIsometryEquiv U E).orthBasepoint = U E.orthBasepoint := by
  rw [coe_mapLinearIsometryEquiv_eq_base]; exact orthBasepoint_mapLinearIsometryBase U E

@[simp, grind =] theorem mapLinearIsometryEquiv_mkOfPoint
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (L : Grassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    mapLinearIsometryEquiv U (mkOfPoint L x) =
      mkOfPoint (Grassmannian.mapLinearIsometryEquiv U L) (U x) :=
  SetLike.ext fun y ↦ by
    rw [mem_mapLinearIsometryEquiv_iff, mem_mkOfPoint_iff, mem_mkOfPoint_iff,
      ← Grassmannian.mem_toSubmodule L,
      ← Grassmannian.mem_toSubmodule (Grassmannian.mapLinearIsometryEquiv U L),
      Grassmannian.toSubmodule_mapLinearIsometryEquiv, Submodule.mem_map]
    refine ⟨fun hy ↦ ⟨U.symm y - x, hy, by simp [map_sub]⟩, ?_⟩
    rintro ⟨w, hw, hw_eq⟩
    have h : U.symm y - x = w := by simpa [map_sub] using congrArg U.symm hw_eq.symm
    rwa [h]

@[simp, grind =] theorem mapLinearIsometryEquiv_symm
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (mapLinearIsometryEquiv (q := q) U).symm = mapLinearIsometryEquiv U.symm := rfl.symm

/-- Canonical action of `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` on `AffineGrassmannian n q`. -/
def orthAct (Q : Matrix.orthogonalGroup (Fin n) ℝ) (E : AffineGrassmannian n q) :
    AffineGrassmannian n q :=
  mapLinearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q) E

/-- Definitional unfolding of `AffineGrassmannian.orthAct`. -/
theorem orthAct_def (Q : Matrix.orthogonalGroup (Fin n) ℝ) (E : AffineGrassmannian n q) :
    orthAct Q E = mapLinearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q) E := rfl.symm

@[simp, grind =] theorem coe_orthAct (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) :
    (orthAct Q E : Set (EuclideanSpace ℝ (Fin n))) =
      MeasureTheory.orthToLinearIsometryEquiv Q '' (E : Set (EuclideanSpace ℝ (Fin n))) :=
  orthAct_def Q E ▸ coe_mapLinearIsometryEquiv _ E

@[simp, grind =] theorem mem_orthAct_iff (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ orthAct Q E ↔ (MeasureTheory.orthToLinearIsometryEquiv Q).symm x ∈ E :=
  orthAct_def Q E ▸ mem_mapLinearIsometryEquiv_iff _ E x

@[simp, grind =] theorem directionGrassmannian_orthAct (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) :
    (orthAct Q E).directionGrassmannian = Grassmannian.orthAct Q E.directionGrassmannian :=
  orthAct_def Q E ▸ directionGrassmannian_mapLinearIsometryEquiv _ E

@[simp, grind =] theorem orthBasepoint_orthAct (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) :
    (orthAct Q E).orthBasepoint = MeasureTheory.orthToLinearIsometryEquiv Q E.orthBasepoint :=
  orthAct_def Q E ▸ orthBasepoint_mapLinearIsometryEquiv _ E

@[simp, grind =] theorem orthAct_mkOfPoint (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    orthAct Q (mkOfPoint L x) =
      mkOfPoint (Grassmannian.orthAct Q L) (MeasureTheory.orthToLinearIsometryEquiv Q x) :=
  orthAct_def Q _ ▸ mapLinearIsometryEquiv_mkOfPoint _ L x

/-- Orthogonal transformations preserve distance from the origin. -/
theorem infDist_zero_orthAct (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (orthAct Q E : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [infDist_zero_eq_norm_orthBasepoint, orthBasepoint_orthAct, LinearIsometryEquiv.norm_map,
    infDist_zero_eq_norm_orthBasepoint]

@[simp, grind =] theorem orthAct_one (E : AffineGrassmannian n q) :
    orthAct (1 : Matrix.orthogonalGroup (Fin n) ℝ) E = E :=
  directionGrassmannian_prod_orthBasepoint_injective n q (by ext <;> simp)

@[simp, grind =] theorem orthAct_mul (Q₁ Q₂ : Matrix.orthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) : orthAct (Q₁ * Q₂) E = orthAct Q₁ (orthAct Q₂ E) :=
  directionGrassmannian_prod_orthBasepoint_injective n q (by ext <;> simp)

/-- `MulAction` of `Matrix.orthogonalGroup (Fin n) ℝ` on `AffineGrassmannian n q`. -/
scoped instance instMulActionOrthogonalGroup (n q : ℕ) :
    MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (AffineGrassmannian n q) :=
  { smul := orthAct, one_smul := orthAct_one, mul_smul := orthAct_mul }

/-- Joint continuity of `(Q, E) ↦ orthAct Q E`. -/
@[continuity, fun_prop] theorem continuous_orthAct (n q : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × AffineGrassmannian n q ↦
      orthAct p.1 p.2 :=
  ((continuous_mkOfPoint n q).comp
    (((Grassmannian.continuous_orthAct n q).comp
      (continuous_fst.prodMk ((continuous_directionGrassmannian n q).comp continuous_snd))).prodMk
      (((MeasureTheory.continuous_orthToLinearIsometryEquiv n).comp continuous_fst).clm_apply
        ((continuous_orthBasepoint n q).comp continuous_snd)))).congr fun p ↦ by
    change mkOfPoint (Grassmannian.orthAct p.1 p.2.directionGrassmannian)
      (MeasureTheory.orthToLinearIsometryEquiv p.1 p.2.orthBasepoint) = orthAct p.1 p.2
    rw [← directionGrassmannian_orthAct, ← orthBasepoint_orthAct,
      mkOfPoint_directionGrassmannian_orthBasepoint]

/-- Joint Borel measurability of `(Q, E) ↦ orthAct Q E`. -/
@[fun_prop] theorem measurable_orthAct (n q : ℕ) :
    Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ × AffineGrassmannian n q ↦
      orthAct p.1 p.2 :=
  (continuous_orthAct n q).measurable

/-- Canonical rotation action of `g ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ` on
`AffineGrassmannian n q`. -/
def rotAct (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (E : AffineGrassmannian n q) :
    AffineGrassmannian n q :=
  orthAct (MeasureTheory.specialOrthogonalToOrthogonal n g) E

/-- Definitional unfolding of `AffineGrassmannian.rotAct`. -/
theorem rotAct_def (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (E : AffineGrassmannian n q) :
    rotAct g E = orthAct (MeasureTheory.specialOrthogonalToOrthogonal n g) E := rfl.symm

@[simp, grind =] theorem coe_rotAct (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) :
    (rotAct g E : Set (EuclideanSpace ℝ (Fin n))) =
      MeasureTheory.specialOrthogonalToLinearIsometryEquiv g ''
        (E : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [rotAct_def, coe_orthAct, MeasureTheory.specialOrthogonalToLinearIsometryEquiv_def]

@[simp, grind =] theorem mem_rotAct_iff (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ rotAct g E ↔ (MeasureTheory.specialOrthogonalToLinearIsometryEquiv g).symm x ∈ E := by
  rw [rotAct_def, mem_orthAct_iff, MeasureTheory.specialOrthogonalToLinearIsometryEquiv_def]

@[simp, grind =] theorem directionGrassmannian_rotAct (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) :
    (rotAct g E).directionGrassmannian = Grassmannian.rotAct g E.directionGrassmannian := by
  rw [rotAct_def, directionGrassmannian_orthAct, Grassmannian.rotAct_def]

@[simp, grind =] theorem orthBasepoint_rotAct (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) :
    (rotAct g E).orthBasepoint =
      MeasureTheory.specialOrthogonalToLinearIsometryEquiv g E.orthBasepoint := by
  rw [rotAct_def, orthBasepoint_orthAct, MeasureTheory.specialOrthogonalToLinearIsometryEquiv_def]

@[simp, grind =] theorem rotAct_mkOfPoint (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    rotAct g (mkOfPoint L x) =
      mkOfPoint (Grassmannian.rotAct g L)
        (MeasureTheory.specialOrthogonalToLinearIsometryEquiv g x) := by
  rw [rotAct_def, orthAct_mkOfPoint, Grassmannian.rotAct_def,
    MeasureTheory.specialOrthogonalToLinearIsometryEquiv_def]

/-- Rotations preserve distance from the origin. -/
theorem infDist_zero_rotAct (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (rotAct g E : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [rotAct_def, infDist_zero_orthAct]

@[simp, grind =] theorem rotAct_one (E : AffineGrassmannian n q) :
    rotAct (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ) E = E := by
  rw [rotAct_def, map_one, orthAct_one]

@[simp, grind =] theorem rotAct_mul (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (E : AffineGrassmannian n q) : rotAct (g₁ * g₂) E = rotAct g₁ (rotAct g₂ E) := by
  rw [rotAct_def, rotAct_def, rotAct_def, map_mul, orthAct_mul]

/-- `MulAction` of `Matrix.specialOrthogonalGroup (Fin n) ℝ` on `AffineGrassmannian n q`. -/
scoped instance instMulActionSpecialOrthogonalGroup (n q : ℕ) :
    MulAction (Matrix.specialOrthogonalGroup (Fin n) ℝ) (AffineGrassmannian n q) :=
  { smul := rotAct, one_smul := rotAct_one, mul_smul := rotAct_mul }

/-- Joint continuity of `(g, E) ↦ rotAct g E`. -/
@[continuity, fun_prop] theorem continuous_rotAct (n q : ℕ) :
    Continuous fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × AffineGrassmannian n q ↦
      rotAct p.1 p.2 :=
  ((continuous_orthAct n q).comp
    (((MeasureTheory.continuous_specialOrthogonalToOrthogonal n).comp continuous_fst).prodMk
      continuous_snd)).congr fun p ↦ (rotAct_def p.1 p.2).symm

/-- Joint Borel measurability of `(g, E) ↦ rotAct g E`. -/
@[fun_prop] theorem measurable_rotAct (n q : ℕ) :
    Measurable fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × AffineGrassmannian n q ↦
      rotAct p.1 p.2 :=
  (continuous_rotAct n q).measurable

private lemma direction_pointwise_vadd (v : EuclideanSpace ℝ (Fin n))
    (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : (v +ᵥ s).direction = s.direction := by
  rcases s.eq_bot_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hvx : v + x ∈ v +ᵥ s := by
      rw [← AffineSubspace.mem_coe, AffineSubspace.coe_pointwise_vadd]
      exact ⟨x, hx, rfl⟩
    ext w
    rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨v + x, hvx⟩,
      AffineSubspace.mem_direction_iff_eq_vsub ⟨x, hx⟩]
    refine ⟨?_, ?_⟩
    · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      rw [← AffineSubspace.mem_coe, AffineSubspace.coe_pointwise_vadd] at hp₁ hp₂
      rcases hp₁ with ⟨z₁, hz₁, rfl⟩; rcases hp₂ with ⟨z₂, hz₂, rfl⟩
      exact ⟨z₁, hz₁, z₂, hz₂, by simp [vadd_eq_add, vsub_eq_sub]⟩
    · rintro ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      refine ⟨v + z₁, ?_, v + z₂, ?_, by simp [vsub_eq_sub]⟩
      · rw [← AffineSubspace.mem_coe, AffineSubspace.coe_pointwise_vadd]; exact ⟨z₁, hz₁, rfl⟩
      · rw [← AffineSubspace.mem_coe, AffineSubspace.coe_pointwise_vadd]; exact ⟨z₂, hz₂, rfl⟩

/-- Euclidean translation $E \mapsto v + E$ on `AffineGrassmannian n q`. -/
def vadd (v : EuclideanSpace ℝ (Fin n)) (E : AffineGrassmannian n q) : AffineGrassmannian n q where
  toAffineSubspace := v +ᵥ E.toAffineSubspace
  nonempty := by rw [AffineSubspace.coe_pointwise_vadd]; exact E.nonempty.vadd_set
  finrank_direction := by rw [direction_pointwise_vadd, E.finrank_direction]

/-- Definitional unfolding of `AffineGrassmannian.vadd`. -/
theorem vadd_def (v : EuclideanSpace ℝ (Fin n)) (E : AffineGrassmannian n q) :
    (vadd v E).toAffineSubspace = v +ᵥ E.toAffineSubspace := rfl.symm

@[simp, grind =] theorem coe_vadd (v : EuclideanSpace ℝ (Fin n)) (E : AffineGrassmannian n q) :
    (vadd v E : Set (EuclideanSpace ℝ (Fin n))) = v +ᵥ (E : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← EuclideanGeometry.AffineGrassmannian.coe_toAffineSubspace, vadd_def,
    AffineSubspace.coe_pointwise_vadd, EuclideanGeometry.AffineGrassmannian.coe_toAffineSubspace]

@[simp, grind =] theorem mem_vadd_iff (v : EuclideanSpace ℝ (Fin n)) (E : AffineGrassmannian n q)
    (y : EuclideanSpace ℝ (Fin n)) : y ∈ vadd v E ↔ y - v ∈ E := by
  rw [← SetLike.mem_coe, coe_vadd, Set.mem_vadd_set]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [vadd_eq_add] using hx,
    fun hy ↦ ⟨y - v, hy, by simp [vadd_eq_add]⟩⟩

@[simp, grind =] theorem directionGrassmannian_vadd (v : EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) :
    (vadd v E).directionGrassmannian = E.directionGrassmannian := by
  apply Grassmannian.ext
  rw [toSubmodule_directionGrassmannian, toSubmodule_directionGrassmannian, vadd_def,
    direction_pointwise_vadd]

@[simp, grind =] theorem orthBasepoint_vadd (v : EuclideanSpace ℝ (Fin n))
    (E : AffineGrassmannian n q) :
    (vadd v E).orthBasepoint =
      E.orthBasepoint + E.toAffineSubspace.directionᗮ.starProjection v := by
  have hmem : v + E.orthBasepoint ∈ vadd v E := by simp [E.orthBasepoint_mem]
  rw [orthBasepoint_eq_starProjection_of_mem hmem, vadd_def, direction_pointwise_vadd, map_add,
    Submodule.starProjection_eq_self_iff.mpr E.orthBasepoint_mem_orthogonal, add_comm]

@[simp, grind =] theorem vadd_mkOfPoint (v : EuclideanSpace ℝ (Fin n)) (L : Grassmannian n q)
    (x : EuclideanSpace ℝ (Fin n)) : vadd v (mkOfPoint L x) = mkOfPoint L (v + x) :=
  SetLike.ext fun y ↦ by rw [mem_vadd_iff, mem_mkOfPoint_iff, mem_mkOfPoint_iff, sub_sub, add_comm]

@[simp, grind =] theorem zero_vadd (E : AffineGrassmannian n q) :
    vadd (0 : EuclideanSpace ℝ (Fin n)) E = E := SetLike.ext fun y ↦ by simp

@[simp, grind =] theorem add_vadd (v₁ v₂ : EuclideanSpace ℝ (Fin n)) (E : AffineGrassmannian n q) :
    vadd (v₁ + v₂) E = vadd v₁ (vadd v₂ E) := SetLike.ext fun y ↦ by simp [sub_sub, add_comm v₁ v₂]

/-- `AddAction` of `EuclideanSpace ℝ (Fin n)` on `AffineGrassmannian n q` via translation. -/
scoped instance instAddAction (n q : ℕ) :
    AddAction (EuclideanSpace ℝ (Fin n)) (AffineGrassmannian n q) :=
  { vadd := vadd, zero_vadd := zero_vadd, add_vadd := add_vadd }

/-- Joint continuity of `(v, E) ↦ vadd v E`. -/
@[continuity, fun_prop] theorem continuous_vadd (n q : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × AffineGrassmannian n q ↦ vadd p.1 p.2 :=
  ((continuous_mkOfPoint n q).comp
    (((continuous_directionGrassmannian n q).comp continuous_snd).prodMk
      (continuous_fst.add ((continuous_orthBasepoint n q).comp continuous_snd)))).congr
    fun p ↦ by
      change mkOfPoint p.2.directionGrassmannian (p.1 + p.2.orthBasepoint) = vadd p.1 p.2
      rw [← vadd_mkOfPoint, mkOfPoint_directionGrassmannian_orthBasepoint]

/-- Joint Borel measurability of `(v, E) ↦ vadd v E`. -/
@[fun_prop] theorem measurable_vadd (n q : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × AffineGrassmannian n q ↦ vadd p.1 p.2 :=
  (continuous_vadd n q).measurable

end Actions

section InvariantMeasure

private def submoduleMapLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (M : Submodule ℝ E) : M ≃ₗᵢ[ℝ] M.map U.toLinearMap :=
  ⟨LinearEquiv.submoduleMap U.toLinearEquiv M, fun x ↦ U.norm_map x.val⟩

private def orthActOrthEquiv {n q : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) :
    L.toSubmoduleᗮ ≃ₗᵢ[ℝ] (Grassmannian.orthAct Q L).toSubmoduleᗮ :=
  (submoduleMapLinearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q)
    L.toSubmoduleᗮ).trans (LinearIsometryEquiv.ofEq _ _
      ((map_orthogonal_linearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q)
        L.toSubmodule).symm.trans (congrArg Submodule.orthogonal
        (Grassmannian.toSubmodule_orthAct Q L).symm)))

private lemma coe_orthActOrthEquiv {n q : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) (y : L.toSubmoduleᗮ) :
    (orthActOrthEquiv Q L y : EuclideanSpace ℝ (Fin n)) =
      MeasureTheory.orthToLinearIsometryEquiv Q y.val := rfl

private def measureParamMap (n q : ℕ) (hq : q ≤ n)
    (p : Matrix.orthogonalGroup (Fin n) ℝ × (Grassmannian.stdCoord n q hq).toSubmoduleᗮ) :
    AffineGrassmannian n q :=
  orthAct p.1 (mkOfPoint (Grassmannian.stdCoord n q hq) p.2.val)

private lemma continuous_measureParamMap (n q : ℕ) (hq : q ≤ n) :
    Continuous (measureParamMap n q hq) :=
  (continuous_orthAct n q).comp (continuous_fst.prodMk
    ((continuous_mkOfPoint n q).comp (continuous_const.prodMk
      (continuous_subtypeVal.comp continuous_snd))))

/-- Canonical Euclidean motion-invariant Borel measure $\mu_q$ on `AffineGrassmannian n q`. -/
def measure (n q : ℕ) (hq : q ≤ n) : Measure (AffineGrassmannian n q) :=
  ((MeasureTheory.orthogonalHaarProbMeasure n).prod
    (volume : Measure (Grassmannian.stdCoord n q hq).toSubmoduleᗮ)).map (measureParamMap n q hq)

/-- Definitional unfolding of `AffineGrassmannian.measure`. -/
theorem measure_def (n q : ℕ) (hq : q ≤ n) :
    measure n q hq =
      ((MeasureTheory.orthogonalHaarProbMeasure n).prod
        (volume : Measure (Grassmannian.stdCoord n q hq).toSubmoduleᗮ)).map
        (fun p ↦ orthAct p.1 (mkOfPoint (Grassmannian.stdCoord n q hq) p.2.val)) := by rfl

private lemma norm_orthBasepoint_measureParamMap {n q : ℕ} (hq : q ≤ n)
    (p : Matrix.orthogonalGroup (Fin n) ℝ × (Grassmannian.stdCoord n q hq).toSubmoduleᗮ) :
    ‖(measureParamMap n q hq p).orthBasepoint‖ = ‖p.2‖ := by
  rw [measureParamMap, orthBasepoint_orthAct, LinearIsometryEquiv.norm_map,
    orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr p.2.property]; rfl

/-- `measure n q hq` is a $\sigma$-finite Borel measure on `AffineGrassmannian n q`. -/
instance instSigmaFiniteMeasure (n q : ℕ) (hq : q ≤ n) : SigmaFinite (measure n q hq) := by
  refine ⟨⟨{
    set := fun k : ℕ ↦ {E : AffineGrassmannian n q | ‖E.orthBasepoint‖ < (k : ℝ) + 1}
    set_mem := fun _ ↦ trivial
    finite := fun k ↦ by
      have hm : MeasurableSet {E : AffineGrassmannian n q | ‖E.orthBasepoint‖ < (k : ℝ) + 1} :=
        (isOpen_lt (continuous_norm.comp (continuous_orthBasepoint n q))
          continuous_const).measurableSet
      rw [measure, Measure.map_apply (continuous_measureParamMap n q hq).measurable hm]
      have hpre : measureParamMap n q hq ⁻¹'
          {E : AffineGrassmannian n q | ‖E.orthBasepoint‖ < (k : ℝ) + 1} =
          Set.univ ×ˢ
            Metric.ball (0 : (Grassmannian.stdCoord n q hq).toSubmoduleᗮ) ((k : ℝ) + 1) := by
        ext p
        change ‖(measureParamMap n q hq p).orthBasepoint‖ < (k : ℝ) + 1 ↔
          p.1 ∈ Set.univ ∧ dist p.2 0 < (k : ℝ) + 1
        rw [norm_orthBasepoint_measureParamMap, dist_zero_right]; simp
      rw [hpre, Measure.prod_prod, measure_univ, one_mul]; exact measure_ball_lt_top
    spanning := Set.iUnion_eq_univ_iff.mpr fun E ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt ‖E.orthBasepoint‖
      exact ⟨k, hk.trans (lt_add_one (k : ℝ))⟩ }⟩⟩

private def orthSliceMeasure {n q : ℕ} (L : Grassmannian n q) : Measure (AffineGrassmannian n q) :=
  (volume : Measure L.toSubmoduleᗮ).map (fun x ↦ mkOfPoint L x.val)

private lemma orthSliceMeasure_orthAct {n q : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) :
    orthSliceMeasure (Grassmannian.orthAct Q L) = (orthSliceMeasure L).map (orthAct Q) := by
  have hm1 : Measurable fun x : (Grassmannian.orthAct Q L).toSubmoduleᗮ ↦
      mkOfPoint (Grassmannian.orthAct Q L) x.val :=
    ((continuous_mkOfPoint n q).comp (continuous_const.prodMk continuous_subtypeVal)).measurable
  have hm2 : Measurable fun x : L.toSubmoduleᗮ ↦ mkOfPoint L x.val :=
    ((continuous_mkOfPoint n q).comp (continuous_const.prodMk continuous_subtypeVal)).measurable
  have hmQ : Measurable (orthAct Q : AffineGrassmannian n q → AffineGrassmannian n q) :=
    ((continuous_orthAct n q).comp (continuous_const.prodMk continuous_id)).measurable
  rw [orthSliceMeasure, orthSliceMeasure, ← (orthActOrthEquiv Q L).measurePreserving.map_eq,
    Measure.map_map hm1 (orthActOrthEquiv Q L).continuous.measurable, Measure.map_map hmQ hm2]
  congr 1; funext y
  rw [Function.comp_apply, Function.comp_apply, orthAct_mkOfPoint, coe_orthActOrthEquiv]

private lemma volume_closedBall_submodule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (hk : Module.finrank ℝ V = k) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure V) (Metric.closedBall 0 R) = ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hk)).repr.symm
  have hpre : e ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by
    ext x; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, e.norm_map]
  rw [← e.measurePreserving.map_eq, Measure.map_apply e.continuous.measurable
    Metric.isClosed_closedBall.measurableSet, hpre, volume_closedBall_eq_ofReal k hR]

private lemma measurable_lintegral_subspace_family {α : Type*} [MeasurableSpace α] {n d : ℕ}
    {W : α → Grassmannian n d} (hW : Measurable W) {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.val) ∂volume := by
  let P : α × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (W p.1).starProjection p.2
  have hP : Measurable P :=
    ContinuousLinearMap.measurable_apply₂.comp
      (((Grassmannian.measurable_starProjection n d).comp (hW.comp measurable_fst)).prodMk
        measurable_snd)
  let A : Set (α × EuclideanSpace ℝ (Fin n)) := {p | ‖p.2 - P p‖ ≤ 1}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_norm.measurable.comp (measurable_snd.sub hP)) measurable_const
  let G : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := A.indicator fun p ↦ F (p.1, P p)
  have hG : Measurable G := (hF.comp (measurable_fst.prodMk hP)).indicator hA
  have heq : (fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.val) ∂volume) =
      fun a ↦ ENNReal.ofReal (unitBallVolume (n - d))⁻¹ *
        ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume := by
    funext a
    let L := W a
    let φ : EuclideanSpace ℝ (Fin n) → L.toSubmodule × L.toSubmoduleᗮ :=
      WithLp.ofLp ∘ L.toSubmodule.orthogonalDecomposition
    have hmp : MeasurePreserving φ (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((volume : Measure L.toSubmodule).prod (volume : Measure L.toSubmoduleᗮ)) := by
      rw [← Measure.volume_eq_prod]
      exact (WithLp.volume_preserving_ofLp L.toSubmodule L.toSubmoduleᗮ).comp
        L.toSubmodule.orthogonalDecomposition.measurePreserving
    let f1 : L.toSubmodule → ℝ≥0∞ := fun x ↦ F (a, x.val)
    let f2 : L.toSubmoduleᗮ → ℝ≥0∞ := (Metric.closedBall (0 : L.toSubmoduleᗮ) 1).indicator 1
    have hf1 : Measurable f1 := hF.comp (measurable_const.prodMk measurable_subtypeVal)
    have hf2 : Measurable f2 := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hdec : ∀ z : EuclideanSpace ℝ (Fin n), G (a, z) = f1 (φ z).1 * f2 (φ z).2 := fun z ↦ by
      have hz : z = (φ z).1.val + (φ z).2.val := by simp [φ]
      have hpr : L.starProjection z = (φ z).1.val := by
        conv_lhs => rw [hz]
        rw [Grassmannian.starProjection_def, map_add,
          Submodule.starProjection_eq_self_iff.mpr (φ z).1.property,
          starProjection_eq_zero_iff_mem_orth.mpr (φ z).2.property, add_zero]
      have horth : z - L.starProjection z = (φ z).2.val := by
        rw [hpr]
        exact sub_eq_of_eq_add' hz
      by_cases hmem : (φ z).2 ∈ Metric.closedBall (0 : L.toSubmoduleᗮ) 1
      · have hA_mem : (a, z) ∈ A := by
          change ‖z - L.starProjection z‖ ≤ 1
          rw [horth]; simpa [Metric.mem_closedBall, dist_zero_right] using hmem
        dsimp only [G, f1, f2]
        rw [Set.indicator_of_mem hA_mem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        change F (a, L.starProjection z) = F (a, (φ z).1.val); rw [hpr]
      · have hA_nmem : (a, z) ∉ A := by
          change ¬ ‖z - L.starProjection z‖ ≤ 1
          rw [horth]; simpa [Metric.mem_closedBall, dist_zero_right] using hmem
        dsimp only [G, f2]
        rw [Set.indicator_of_notMem hA_nmem, Set.indicator_of_notMem hmem, mul_zero]
    have hprod : ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume =
        (∫⁻ x : L.toSubmodule, f1 x ∂volume) * ENNReal.ofReal (unitBallVolume (n - d)) := by
      let fp : L.toSubmodule × L.toSubmoduleᗮ → ℝ≥0∞ := fun p ↦ f1 p.1 * f2 p.2
      have hfp : Measurable fp := (hf1.comp measurable_fst).mul (hf2.comp measurable_snd)
      calc ∫⁻ z, G (a, z) ∂volume
          = ∫⁻ z, fp (φ z) ∂volume := lintegral_congr hdec
        _ = ∫⁻ p, fp p ∂((volume : Measure L.toSubmodule).prod (volume : Measure L.toSubmoduleᗮ)) :=
            by rw [← hmp.map_eq, lintegral_map hfp hmp.measurable]
        _ = (∫⁻ x : L.toSubmodule, f1 x ∂volume) * (∫⁻ y : L.toSubmoduleᗮ, f2 y ∂volume) :=
            lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable
        _ = (∫⁻ x : L.toSubmodule, f1 x ∂volume) * ENNReal.ofReal (unitBallVolume (n - d)) := by
            rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
              volume_closedBall_submodule (by rw [finrank_orth_eq, L.finrank_eq]) zero_le_one,
              one_pow, mul_one]
    have hpos := unitBallVolume_pos (n - d)
    rw [hprod, mul_comm (∫⁻ x : L.toSubmodule, f1 x ∂volume), ← mul_assoc,
      ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [heq]; exact measurable_const.mul hG.lintegral_prod_right'

private lemma measurable_orthSliceMeasure {n q : ℕ} :
    Measurable (orthSliceMeasure : Grassmannian n q → Measure (AffineGrassmannian n q)) := by
  by_cases hqn : q ≤ n
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let F : Grassmannian n q × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun p ↦ s.indicator (1 : AffineGrassmannian n q → ℝ≥0∞) (mkOfPoint p.1 p.2)
    have hF : Measurable F := (measurable_const.indicator hs).comp (measurable_mkOfPoint n q)
    have hmeas := measurable_lintegral_subspace_family (W := Grassmannian.orthComplEquiv hqn)
      (Grassmannian.orthComplEquiv hqn).continuous.measurable hF
    have heq : (fun L : Grassmannian n q ↦ orthSliceMeasure L s) =
        fun L ↦ ∫⁻ x : (Grassmannian.orthComplEquiv hqn L).toSubmodule, F (L, x.val) ∂volume := by
      funext L
      have hm0 : Measurable fun x : L.toSubmoduleᗮ ↦ mkOfPoint L x.val :=
        ((continuous_mkOfPoint n q).comp
          (continuous_const.prodMk continuous_subtypeVal)).measurable
      rw [orthSliceMeasure, ← lintegral_indicator_one hs,
        lintegral_map (f := s.indicator 1) (measurable_const.indicator hs) hm0]; rfl
    rwa [heq]
  · intro s _
    convert MeasurableSet.empty
    ext L
    exact False.elim (hqn L.le_dim)

/-- Borel measurability of the orthogonal-complement translation slice integral
`L ↦ ∫⁻ x : L.toSubmoduleᗮ, f (mkOfPoint L x.1) ∂volume`. -/
theorem measurable_lintegral_orthBasepoint {n q : ℕ}
    {f : AffineGrassmannian n q → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun L : Grassmannian n q ↦
      ∫⁻ x : L.toSubmoduleᗮ, f (mkOfPoint L x.val) ∂volume := by
  by_cases hqn : q ≤ n
  · exact measurable_lintegral_subspace_family (W := Grassmannian.orthComplEquiv hqn)
      (Grassmannian.orthComplEquiv hqn).continuous.measurable
      (hf.comp (measurable_mkOfPoint n q))
  · intro s _
    convert MeasurableSet.empty
    ext L
    exact False.elim (hqn L.le_dim)

private lemma bind_orthSliceMeasure_eq_measure {n q : ℕ} (hq : q ≤ n) :
    (Grassmannian.probMeasure n q hq).bind orthSliceMeasure = measure n q hq := by
  let L₀ := Grassmannian.stdCoord n q hq
  have hκ : Measurable (orthSliceMeasure (n := n) (q := q)) := measurable_orthSliceMeasure
  have hmG : Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Grassmannian.orthAct Q L₀ :=
    ((Grassmannian.continuous_orthAct n q).comp (continuous_id.prodMk continuous_const)).measurable
  ext s hs
  rw [Measure.bind_apply hs hκ.aemeasurable,
    Grassmannian.probMeasure_eq_map_orthogonalHaarProbMeasure hq L₀,
    lintegral_map (f := fun L ↦ orthSliceMeasure L s)
      (g := fun Q ↦ Grassmannian.orthAct Q L₀) ((Measure.measurable_coe hs).comp hκ) hmG,
    measure, Measure.map_apply (continuous_measureParamMap n q hq).measurable hs,
    Measure.prod_apply ((continuous_measureParamMap n q hq).measurable hs)]
  refine lintegral_congr fun Q ↦ ?_
  have hmQ : Measurable (orthAct Q : AffineGrassmannian n q → AffineGrassmannian n q) :=
    ((continuous_orthAct n q).comp (continuous_const.prodMk continuous_id)).measurable
  have hm0 : Measurable fun y : L₀.toSubmoduleᗮ ↦ mkOfPoint L₀ y.val :=
    ((continuous_mkOfPoint n q).comp (continuous_const.prodMk continuous_subtypeVal)).measurable
  rw [orthSliceMeasure_orthAct Q L₀, Measure.map_apply hmQ hs, orthSliceMeasure,
    Measure.map_apply hm0 (hmQ hs), Set.preimage_preimage]; rfl

/-- Canonical disintegration (`lintegral` form) of `measure n q hq` along directions
`L ∈ Grassmannian n q` and orthogonal translations `x ∈ L.toSubmoduleᗮ`. -/
theorem lintegral_measure {n q : ℕ} (hq : q ≤ n)
    {f : AffineGrassmannian n q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ E, f E ∂measure n q hq =
      ∫⁻ L : Grassmannian n q,
        (∫⁻ x : L.toSubmoduleᗮ, f (mkOfPoint L x.val) ∂volume)
        ∂Grassmannian.probMeasure n q hq := by
  have hκ : Measurable (orthSliceMeasure (n := n) (q := q)) := measurable_orthSliceMeasure
  rw [← bind_orthSliceMeasure_eq_measure hq,
    Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun L ↦ lintegral_map hf
    ((continuous_mkOfPoint n q).comp (continuous_const.prodMk continuous_subtypeVal)).measurable

/-- Canonical disintegration (Bochner `integral` form) of `measure n q hq`. -/
theorem integral_measure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n q : ℕ}
    (hq : q ≤ n) {f : AffineGrassmannian n q → F} (hf : Integrable f (measure n q hq)) :
    ∫ E, f E ∂measure n q hq =
      ∫ L : Grassmannian n q,
        (∫ x : L.toSubmoduleᗮ, f (mkOfPoint L x.val) ∂volume)
        ∂Grassmannian.probMeasure n q hq := by
  let η : ProbabilityTheory.Kernel (Grassmannian n q) (AffineGrassmannian n q) :=
    ⟨orthSliceMeasure, measurable_orthSliceMeasure⟩
  let κ₀ : ProbabilityTheory.Kernel Unit (Grassmannian n q) :=
    ProbabilityTheory.Kernel.const Unit (Grassmannian.probMeasure n q hq)
  have hcomp_eq : (η ∘ₖ κ₀) () = measure n q hq := by
    rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply]
    exact bind_orthSliceMeasure_eq_measure hq
  have hf' : Integrable f ((η ∘ₖ κ₀) ()) := hcomp_eq.symm ▸ hf
  have hint := ProbabilityTheory.Kernel.integral_comp hf'
  rw [hcomp_eq, ProbabilityTheory.Kernel.const_apply] at hint; rw [hint]
  refine integral_congr_ae ?_; filter_upwards [hf'.ae_of_comp] with L hL
  exact integral_map
    ((continuous_mkOfPoint n q).comp
      (continuous_const.prodMk continuous_subtypeVal)).measurable.aemeasurable
    hL.aestronglyMeasurable

/-- `orthAct Q` preserves `measure n q hq` for every `Q ∈ O(n)`. -/
theorem measurePreserving_orthAct {n q : ℕ} (hq : q ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (orthAct Q) (measure n q hq) (measure n q hq) where
  measurable := ((continuous_orthAct n q).comp (continuous_const.prodMk continuous_id)).measurable
  map_eq := by
    have hκ : Measurable (orthSliceMeasure (n := n) (q := q)) := measurable_orthSliceMeasure
    have hmQ : Measurable (orthAct Q : AffineGrassmannian n q → AffineGrassmannian n q) :=
      ((continuous_orthAct n q).comp (continuous_const.prodMk continuous_id)).measurable
    have hmG : Measurable (Grassmannian.orthAct Q : Grassmannian n q → Grassmannian n q) :=
      ((Grassmannian.continuous_orthAct n q).comp
        (continuous_const.prodMk continuous_id)).measurable
    rw [← bind_orthSliceMeasure_eq_measure hq,
      Measure.map_bind hκ.aemeasurable hmQ.aemeasurable,
      show (fun L : Grassmannian n q ↦ (orthSliceMeasure L).map (orthAct Q)) =
        fun L ↦ orthSliceMeasure (Grassmannian.orthAct Q L) from
        funext fun L ↦ (orthSliceMeasure_orthAct Q L).symm,
      ← Measure.bind_map hmG.aemeasurable hκ.aemeasurable,
      (Grassmannian.measurePreserving_orthAct hq Q).map_eq]

/-- `rotAct g` preserves `measure n q hq` for every `g ∈ SO(n)`. -/
theorem measurePreserving_rotAct {n q : ℕ} (hq : q ≤ n)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (rotAct g) (measure n q hq) (measure n q hq) where
  measurable := ((continuous_rotAct n q).comp (continuous_const.prodMk continuous_id)).measurable
  map_eq := (funext (rotAct_def g)) ▸
    (measurePreserving_orthAct hq (MeasureTheory.specialOrthogonalToOrthogonal n g)).map_eq

/-- Every linear isometry equivalence `U` of `EuclideanSpace ℝ (Fin n)` preserves
`measure n q hq`. -/
theorem measurePreserving_mapLinearIsometryEquiv {n q : ℕ} (hq : q ≤ n)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (mapLinearIsometryEquiv U) (measure n q hq) (measure n q hq) where
  measurable := (mapLinearIsometryEquiv U).continuous.measurable
  map_eq := by
    obtain ⟨Q, rfl⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective n U
    exact (funext (orthAct_def Q)).symm ▸ (measurePreserving_orthAct hq Q).map_eq

/-- Translation `vadd v` preserves `measure n q hq` for every `v ∈ EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_vadd {n q : ℕ} (hq : q ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (vadd v) (measure n q hq) (measure n q hq) where
  measurable := ((continuous_vadd n q).comp (continuous_const.prodMk continuous_id)).measurable
  map_eq := by
    have hκ : Measurable (orthSliceMeasure (n := n) (q := q)) := measurable_orthSliceMeasure
    have hmv : Measurable (vadd v : AffineGrassmannian n q → AffineGrassmannian n q) :=
      ((continuous_vadd n q).comp (continuous_const.prodMk continuous_id)).measurable
    have hslice : ∀ L : Grassmannian n q, (orthSliceMeasure L).map (vadd v) = orthSliceMeasure L :=
      fun L ↦ by
        let w : L.toSubmoduleᗮ := ⟨L.toSubmoduleᗮ.starProjection v, starProjection_apply_mem _ v⟩
        have hm0 : Measurable fun x : L.toSubmoduleᗮ ↦ mkOfPoint L x.val :=
          ((continuous_mkOfPoint n q).comp
            (continuous_const.prodMk continuous_subtypeVal)).measurable
        have hcomp : vadd v ∘ (fun x : L.toSubmoduleᗮ ↦ mkOfPoint L x.val) =
            (fun x : L.toSubmoduleᗮ ↦ mkOfPoint L x.val) ∘ (w + ·) := by
          funext x
          rw [Function.comp_apply, Function.comp_apply, vadd_mkOfPoint, mkOfPoint_eq_iff]
          exact ⟨rfl, by
            rw [map_add, Submodule.coe_add, map_add, Submodule.starProjection_eq_self_iff.mpr
                w.property]⟩
        rw [orthSliceMeasure, Measure.map_map hmv hm0, hcomp,
          ← Measure.map_map hm0 (measurable_const_add w), map_add_left_eq_self]
    rw [← bind_orthSliceMeasure_eq_measure hq,
      Measure.map_bind hκ.aemeasurable hmv.aemeasurable]
    simp_rw [hslice]

end InvariantMeasure


end AffineGrassmannian

end EuclideanSpace

end
