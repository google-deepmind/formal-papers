module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Half-Open Coordinate Cubes, Dyadic Subcubes, and Integer Lattice Grids in $\mathbb{R}^d$

This module develops half-open axis-aligned coordinate cubes `Metric.axisCube`, their centers
`Metric.cubeCenter` and $2$-dilations `Metric.dilatedAxisCube`, $2^j$-subdivisions into pairwise
disjoint dyadic subcubes `Metric.dyadicSubcube` (`Metric.dyadicCoverFinset`), and the global
integer dyadic grid `Metric.gridCube` of scale $2^{-j}$ in `EuclideanSpace ℝ (Fin d)` together
with its $3^d$ closed-intersection neighbors `Metric.gridCubeNeighbors`, thickening inclusions,
and lattice ball-counting bounds.

## Main declarations

- `Metric.axisCube`, `Metric.cubeCenter`, `Metric.dilatedAxisCube`, `Metric.interior_axisCube`,
  `Metric.closure_axisCube`, `Metric.dist_le_sqrt_mul_of_mem_closure_axisCube`,
  `Metric.isBounded_axisCube`, `Metric.ball_cubeCenter_subset_interior_axisCube`,
  `Metric.dist_le_two_mul_sqrt_mul_of_mem_dilatedAxisCube`.
- `Metric.dyadicSubcube`, `Metric.dyadicParent`, `Metric.dyadicCoverFinset`,
  `Metric.dyadicSubcube_subset_axisCube`, `Metric.iUnion_dyadicSubcube`,
  `Metric.pairwise_disjoint_dyadicSubcube`,
  `Metric.dyadicSubcube_subset_dyadicSubcube_dyadicParent`,
  `Metric.exists_dyadicSubcube_subset`, `Metric.dyadicCoverFinset_card_mono`,
  `Metric.card_dyadicCoverFinset_add_le`.
- `Metric.gridCube`, `Metric.gridCubeCenter`, `Metric.dilatedGridCube`,
  `Metric.pairwise_disjoint_gridCube`, `Metric.iUnion_gridCube`, `Metric.gridCubeNeighbors`,
  `Metric.card_gridCubeNeighbors`, `Metric.mem_gridCubeNeighbors_iff_closure_inter_nonempty`,
  `Metric.finite_closure_dilatedGridCube_inter`,
  `Metric.finite_gridCube_inter`, `Metric.card_closure_gridCube_inter_closedBall_le`,
  `Metric.gridCubeCoverFinset`, `Metric.gridCubeDilatedCoverFinset`,
  `Metric.thickening_subset_iUnion_gridCube_neighbor`,
  `Metric.thickening_subset_iUnion_gridCubeDilatedCoverFinset`,
  `Metric.disjoint_closure_dilatedGridCube_thickening`,
  `Metric.exists_axisCube_dyadicSubcube_eq_gridCube_of_closedBall`.

## References

* Nikolai A. Shirokov, Andrei V. Vasin, *On harmonic approximation of Lipschitz functions on
  compacts in $\mathbb{R}^d$*, arXiv:2508.02798 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Coordinate Distance Helpers on `EuclideanSpace ℝ (Fin d)` -/

section Helpers

private lemma abs_sub_le_dist_euclidean {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  simpa only [Real.dist_eq, Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using
    PiLp.norm_apply_le (x - y) i

private lemma dist_le_sqrt_mul_of_coord_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, |x i - y i| ≤ C) : dist x y ≤ Real.sqrt d * C := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) * C ^ 2 := by
    calc
      ∑ i : Fin d, dist (x i) (y i) ^ 2
        ≤ ∑ _i : Fin d, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq, sq_abs]
          exact sq_le_sq' (by linarith [abs_le.mp (h i)]) (abs_le.mp (h i)).2
      _ = (d : ℝ) * C ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * C := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC]

private lemma grid_coord_bounds {j : ℕ} {a : ℤ} {x t L₁ L₂ M : ℝ}
    (hx1 : ((a : ℝ) + L₁) * 2⁻¹ ^ j ≤ x) (hx2 : x ≤ ((a : ℝ) + L₂) * 2⁻¹ ^ j)
    (hxt : |x - t| ≤ M * 2⁻¹ ^ j) :
    (⌊t * (2 : ℝ) ^ j⌋ : ℝ) - M - L₂ ≤ (a : ℝ) ∧
      (a : ℝ) < (⌊t * (2 : ℝ) ^ j⌋ : ℝ) + M + 1 - L₁ := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hmul : (2⁻¹ : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [inv_pow, inv_mul_cancel₀ hpow.ne']
  obtain ⟨hxt1, hxt2⟩ := abs_le.mp hxt
  have hfl : (⌊t * (2 : ℝ) ^ j⌋ : ℝ) ≤ t * (2 : ℝ) ^ j := Int.floor_le _
  have hlt : t * (2 : ℝ) ^ j < (⌊t * (2 : ℝ) ^ j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : (a : ℝ) + L₁ ≤ x * (2 : ℝ) ^ j := by
    have := mul_le_mul_of_nonneg_right hx1 hpow.le
    rwa [mul_assoc, hmul, mul_one] at this
  have hhi : x * (2 : ℝ) ^ j ≤ (a : ℝ) + L₂ := by
    have := mul_le_mul_of_nonneg_right hx2 hpow.le
    rwa [mul_assoc, hmul, mul_one] at this
  have hxt_lo : t * (2 : ℝ) ^ j - M ≤ x * (2 : ℝ) ^ j := by
    have := mul_le_mul_of_nonneg_right (by linarith : t - M * 2⁻¹ ^ j ≤ x) hpow.le
    rwa [sub_mul, mul_assoc, hmul, mul_one] at this
  have hxt_hi : x * (2 : ℝ) ^ j ≤ t * (2 : ℝ) ^ j + M := by
    have := mul_le_mul_of_nonneg_right (by linarith : x ≤ t + M * 2⁻¹ ^ j) hpow.le
    rwa [add_mul, mul_assoc, hmul, mul_one] at this
  exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Half-Open Coordinate Cubes and Dyadic Decompositions -/

section AxisAndDyadicCubes

/-- The half-open axis-aligned cube $\prod_{i=0}^{d-1} [a_i, a_i + \ell)$ in
`EuclideanSpace ℝ (Fin d)`. -/
def axisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, a i ≤ x i ∧ x i < a i + ℓ}

/-- Definitional unfolding of `Metric.axisCube`. -/
theorem axisCube_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    axisCube a ℓ = {x | ∀ i, a i ≤ x i ∧ x i < a i + ℓ} :=
  rfl

/-- Membership characterization for `Metric.axisCube`. -/
@[simp, grind =]
theorem mem_axisCube {d : ℕ} {a x : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} :
    x ∈ axisCube a ℓ ↔ ∀ i, a i ≤ x i ∧ x i < a i + ℓ :=
  Iff.rfl

/-- Every half-open coordinate cube of positive side length is nonempty (containing its corner). -/
theorem axisCube_nonempty {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (axisCube a ℓ).Nonempty :=
  ⟨a, fun i ↦ ⟨le_rfl, lt_add_of_pos_right (a i) hℓ⟩⟩

/-- In positive dimension, a half-open coordinate cube of nonpositive side length is empty. -/
theorem axisCube_eq_empty_of_nonpos {d : ℕ} [NeZero d] (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}
    (hℓ : ℓ ≤ 0) : axisCube a ℓ = ∅ := by
  ext x
  simp only [mem_axisCube, mem_empty_iff_false, iff_false, not_forall]
  exact ⟨⟨0, NeZero.pos d⟩, fun h ↦ by linarith [h.1, h.2]⟩

/-- The topological interior of `Metric.axisCube a ℓ` is the open coordinate cube
$\prod_i (a_i, a_i + \ell)$. -/
theorem interior_axisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    interior (axisCube a ℓ) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i < x i ∧ x i < a i + ℓ} := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : axisCube a ℓ = e ⁻¹' (Set.univ.pi fun i ↦ Set.Ico (a i) (a i + ℓ)) := by
    ext x; simp [mem_axisCube, e]
  rw [hpre, ← e.preimage_interior, interior_pi_set finite_univ]
  ext x; simp [interior_Ico, e]

/-- The topological closure of a positive-side-length cube `Metric.axisCube a ℓ` is the closed
coordinate cube $\prod_i [a_i, a_i + \ell]$. -/
theorem closure_axisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    closure (axisCube a ℓ) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ a i + ℓ} := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : axisCube a ℓ = e ⁻¹' (Set.univ.pi fun i ↦ Set.Ico (a i) (a i + ℓ)) := by
    ext x; simp [mem_axisCube, e]
  rw [hpre, ← e.preimage_closure, closure_pi_set]
  have hcl : (Set.univ.pi fun i : Fin d ↦ closure (Set.Ico (a i) (a i + ℓ))) =
      Set.univ.pi fun i ↦ Set.Icc (a i) (a i + ℓ) :=
    pi_congr rfl fun i _ ↦ closure_Ico (lt_add_of_pos_right (a i) hℓ).ne
  rw [hcl]
  ext x; simp [e, Pi.le_def, forall_and]

/-- Two points in the closure of `Metric.axisCube a ℓ` ($\ell \ge 0$) lie at Euclidean distance at
most $\sqrt{d}\,\ell$. -/
theorem dist_le_sqrt_mul_of_mem_closure_axisCube {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (axisCube a ℓ)) (hy : y ∈ closure (axisCube a ℓ)) :
    dist x y ≤ Real.sqrt d * ℓ := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ_pos
  · have hsub : axisCube a 0 ⊆ {a} := fun z hz ↦ by
      ext i; linarith [(hz i).1, (hz i).2]
    have hx' : x = a := by
      simpa only [closure_singleton, mem_singleton_iff] using closure_mono hsub hx
    have hy' : y = a := by
      simpa only [closure_singleton, mem_singleton_iff] using closure_mono hsub hy
    subst hx' hy'; simp
  · rw [closure_axisCube a hℓ_pos] at hx hy
    exact dist_le_sqrt_mul_of_coord_le hℓ fun i ↦
      abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩

/-- Any half-open coordinate cube `Metric.axisCube a ℓ` is bounded. -/
theorem isBounded_axisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    Bornology.IsBounded (axisCube a ℓ) := by
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact (Set.finite_univ.subset (Set.subset_univ _)).isBounded
    · have : NeZero d := ⟨hd.ne'⟩
      rw [axisCube_eq_empty_of_nonpos a hℓ]
      exact isBounded_empty
  · exact isBounded_iff.mpr ⟨Real.sqrt d * ℓ, fun x hx y hy ↦
      dist_le_sqrt_mul_of_mem_closure_axisCube hℓ.le (subset_closure hx) (subset_closure hy)⟩

/-- The geometric center `a + (ℓ / 2, ..., ℓ / 2)` of `Metric.axisCube a ℓ`. -/
def cubeCenter {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ a i + ℓ / 2

/-- Definitional unfolding of `Metric.cubeCenter`. -/
theorem cubeCenter_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    cubeCenter a ℓ = WithLp.toLp 2 fun i ↦ a i + ℓ / 2 :=
  rfl

/-- Coordinate evaluation of `Metric.cubeCenter`. -/
@[simp, grind =]
theorem cubeCenter_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) (i : Fin d) :
    cubeCenter a ℓ i = a i + ℓ / 2 :=
  rfl

/-- For $\ell > 0$, `Metric.cubeCenter a ℓ` belongs to `interior (Metric.axisCube a ℓ)`. -/
theorem cubeCenter_mem_interior_axisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : cubeCenter a ℓ ∈ interior (axisCube a ℓ) := by
  rw [interior_axisCube]
  exact fun i ↦ by simp only [cubeCenter_apply]; constructor <;> linarith

/-- Any open Euclidean ball around `Metric.cubeCenter a ℓ` of radius $r \le \ell / 2$ is contained
in `interior (Metric.axisCube a ℓ)`. -/
theorem ball_cubeCenter_subset_interior_axisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {ℓ r : ℝ}
    (hr : r ≤ ℓ / 2) : Metric.ball (cubeCenter a ℓ) r ⊆ interior (axisCube a ℓ) := by
  intro z hz
  rw [interior_axisCube]
  intro i
  have hdist : |z i - cubeCenter a ℓ i| < r :=
    (abs_sub_le_dist_euclidean z (cubeCenter a ℓ) i).trans_lt (mem_ball.mp hz)
  rw [cubeCenter_apply] at hdist
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hdist
  constructor <;> linarith

/-- The concentric $2$-dilation $2Q$ of `Metric.axisCube a ℓ`, with corner $a_i - \ell / 2$ and
side length $2\ell$. -/
def dilatedAxisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  axisCube (WithLp.toLp 2 fun i ↦ a i - ℓ / 2) (2 * ℓ)

/-- Definitional unfolding of `Metric.dilatedAxisCube`. -/
theorem dilatedAxisCube_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    dilatedAxisCube a ℓ = axisCube (WithLp.toLp 2 fun i ↦ a i - ℓ / 2) (2 * ℓ) :=
  rfl

/-- Membership characterization for `Metric.dilatedAxisCube`. -/
@[simp, grind =]
theorem mem_dilatedAxisCube {d : ℕ} {a x : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} :
    x ∈ dilatedAxisCube a ℓ ↔ ∀ i, a i - ℓ / 2 ≤ x i ∧ x i < a i + 3 * ℓ / 2 := by
  change (∀ i, a i - ℓ / 2 ≤ x i ∧ x i < a i - ℓ / 2 + 2 * ℓ) ↔ _
  exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- Every half-open cube is contained in its $2$-dilation. -/
theorem axisCube_subset_dilatedAxisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) :
    axisCube a ℓ ⊆ dilatedAxisCube a ℓ := fun _ hx ↦
  mem_dilatedAxisCube.mpr fun i ↦ ⟨by linarith [(hx i).1, (hx i).2],
    by linarith [(hx i).1, (hx i).2]⟩

/-- Distance bound between a point in `closure (Metric.dilatedAxisCube a ℓ)` and a point in
`closure (Metric.axisCube a ℓ)`. -/
theorem dist_le_two_mul_sqrt_mul_of_mem_dilatedAxisCube {d : ℕ} {a : EuclideanSpace ℝ (Fin d)}
    {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closure (dilatedAxisCube a ℓ)) (hz : z ∈ closure (axisCube a ℓ)) :
    dist y z ≤ 2 * Real.sqrt d * ℓ := by
  rw [dilatedAxisCube_def, closure_axisCube _ (by positivity)] at hy
  rw [closure_axisCube a hℓ] at hz
  have hle : dist y z ≤ Real.sqrt d * (2 * ℓ) := by
    refine dist_le_sqrt_mul_of_coord_le (by positivity) fun i ↦ ?_
    obtain ⟨hy1, hy2⟩ := hy i
    change a i - ℓ / 2 ≤ y i at hy1
    change y i ≤ a i - ℓ / 2 + 2 * ℓ at hy2
    exact abs_le.mpr ⟨by linarith [(hz i).2], by linarith [(hz i).1]⟩
  linarith

/-- The $m$-th level-$j$ dyadic subcube of `Metric.axisCube a ℓ`, for
$m : \mathrm{Fin}\,d \to \mathrm{Fin}\,(2^j)$. -/
def dyadicSubcube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) (j : ℕ)
    (m : Fin d → Fin (2 ^ j)) : Set (EuclideanSpace ℝ (Fin d)) :=
  axisCube (WithLp.toLp 2 fun i ↦ a i + (m i : ℝ) * (ℓ / (2 : ℝ) ^ j)) (ℓ / (2 : ℝ) ^ j)

/-- Definitional unfolding of `Metric.dyadicSubcube`. -/
theorem dyadicSubcube_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) (j : ℕ)
    (m : Fin d → Fin (2 ^ j)) :
    dyadicSubcube a ℓ j m =
      axisCube (WithLp.toLp 2 fun i ↦ a i + (m i : ℝ) * (ℓ / (2 : ℝ) ^ j)) (ℓ / (2 : ℝ) ^ j) :=
  rfl

/-- Membership characterization for `Metric.dyadicSubcube`. -/
@[simp, grind =]
theorem mem_dyadicSubcube {d : ℕ} {a x : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} {j : ℕ}
    {m : Fin d → Fin (2 ^ j)} :
    x ∈ dyadicSubcube a ℓ j m ↔
      ∀ i, a i + (m i : ℝ) * (ℓ / (2 : ℝ) ^ j) ≤ x i ∧
        x i < a i + ((m i : ℝ) + 1) * (ℓ / (2 : ℝ) ^ j) := by
  change (∀ i, a i + (m i : ℝ) * (ℓ / (2 : ℝ) ^ j) ≤ x i ∧
    x i < a i + (m i : ℝ) * (ℓ / (2 : ℝ) ^ j) + ℓ / (2 : ℝ) ^ j) ↔ _
  exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- At level $j = 0$, the unique dyadic subcube equals `Metric.axisCube a ℓ`. -/
@[simp]
theorem dyadicSubcube_zero {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ)
    (m : Fin d → Fin (2 ^ 0)) : dyadicSubcube a ℓ 0 m = axisCube a ℓ := by
  ext x
  simp [Fin.eq_zero]

/-- Every dyadic subcube of `Metric.axisCube a ℓ` ($\ell \ge 0$) is contained in `axisCube a ℓ`. -/
theorem dyadicSubcube_subset_axisCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (j : ℕ) (m : Fin d → Fin (2 ^ j)) : dyadicSubcube a ℓ j m ⊆ axisCube a ℓ := by
  intro x hx
  rw [mem_dyadicSubcube] at hx
  rw [mem_axisCube]
  have hs : 0 ≤ ℓ / (2 : ℝ) ^ j := div_nonneg hℓ (by positivity)
  intro i
  obtain ⟨hlo, hhi⟩ := hx i
  have hm1 : (m i : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast (m i).isLt
  refine ⟨le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs)) hlo, ?_⟩
  calc
    x i < a i + ((m i : ℝ) + 1) * (ℓ / (2 : ℝ) ^ j) := hhi
    _ ≤ a i + (2 : ℝ) ^ j * (ℓ / (2 : ℝ) ^ j) := by gcongr
    _ = a i + ℓ := by rw [mul_div_cancel₀ _ (by positivity)]

/-- For $\ell \ge 0$, `Metric.axisCube a ℓ` is the union of its $2^{jd}$ level-$j$ dyadic
subcubes. -/
theorem iUnion_dyadicSubcube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (j : ℕ) : (⋃ m : Fin d → Fin (2 ^ j), dyadicSubcube a ℓ j m) = axisCube a ℓ := by
  ext x
  simp only [mem_iUnion]
  refine ⟨fun ⟨m, hx⟩ ↦ dyadicSubcube_subset_axisCube a hℓ j m hx, fun hx ↦ ?_⟩
  rw [mem_axisCube] at hx
  rcases eq_or_lt_of_le hℓ with rfl | hℓ_pos
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · exfalso; linarith [(hx ⟨0, hd⟩).1, (hx ⟨0, hd⟩).2]
  · let s : ℝ := ℓ / (2 : ℝ) ^ j
    have hs : 0 < s := div_pos hℓ_pos (by positivity)
    have hidx : ∀ i : Fin d, ⌊(x i - a i) / s⌋₊ < 2 ^ j := fun i ↦ by
      have hq0 : 0 ≤ (x i - a i) / s := div_nonneg (sub_nonneg.mpr (hx i).1) hs.le
      refine (Nat.floor_lt hq0).mpr ?_
      rw [div_lt_iff₀ hs]
      have hmul : ((2 ^ j : ℕ) : ℝ) * s = ℓ := by
        push_cast; dsimp [s]; rw [mul_div_cancel₀ _ (by positivity)]
      linarith [(hx i).2]
    refine ⟨fun i ↦ ⟨⌊(x i - a i) / s⌋₊, hidx i⟩, mem_dyadicSubcube.mpr fun i ↦ ?_⟩
    have hq0 : 0 ≤ (x i - a i) / s := div_nonneg (sub_nonneg.mpr (hx i).1) hs.le
    have h1 := (le_div_iff₀ hs).mp (Nat.floor_le hq0)
    have h2 := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((x i - a i) / s))
    change a i + ((⌊(x i - a i) / s⌋₊ : ℕ) : ℝ) * s ≤ x i ∧
      x i < a i + (((⌊(x i - a i) / s⌋₊ : ℕ) : ℝ) + 1) * s
    exact ⟨by linarith, by linarith⟩

/-- Distinct level-$j$ dyadic subcubes of `Metric.axisCube a ℓ` are disjoint. -/
theorem pairwise_disjoint_dyadicSubcube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) (j : ℕ) :
    Pairwise fun m n ↦ Disjoint (dyadicSubcube a ℓ j m) (dyadicSubcube a ℓ j n) := by
  intro m n hne
  rw [Set.disjoint_left]
  intro x hxm hxn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rcases le_or_gt ℓ 0 with hℓ | hℓ_pos
  · have hs : ℓ / (2 : ℝ) ^ j ≤ 0 := div_nonpos_of_nonpos_of_nonneg hℓ (by positivity)
    linarith [((mem_dyadicSubcube.mp hxm) i).1, ((mem_dyadicSubcube.mp hxm) i).2]
  · have hs : 0 < ℓ / (2 : ℝ) ^ j := div_pos hℓ_pos (by positivity)
    obtain ⟨hm1, hm2⟩ := (mem_dyadicSubcube.mp hxm) i
    obtain ⟨hn1, hn2⟩ := (mem_dyadicSubcube.mp hxn) i
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hle : (m i : ℝ) + 1 ≤ (n i : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hle : (n i : ℝ) + 1 ≤ (m i : ℝ) := by exact_mod_cast hgt
      nlinarith

/-- The ancestor index at level $j$ of a level-$(j + k)$ dyadic multi-index. -/
def dyadicParent {d : ℕ} (j k : ℕ) (m : Fin d → Fin (2 ^ (j + k))) : Fin d → Fin (2 ^ j) :=
  fun i ↦ ⟨(m i : ℕ) / 2 ^ k, Nat.div_lt_of_lt_mul (by
    rw [mul_comm, ← pow_add]; exact (m i).isLt)⟩

/-- Definitional unfolding of `Metric.dyadicParent`. -/
theorem dyadicParent_def {d : ℕ} (j k : ℕ) (m : Fin d → Fin (2 ^ (j + k))) :
    dyadicParent j k m = fun i ↦ ⟨(m i : ℕ) / 2 ^ k, Nat.div_lt_of_lt_mul (by
      rw [mul_comm, ← pow_add]; exact (m i).isLt)⟩ :=
  rfl

/-- Every level-$(j + k)$ dyadic subcube is contained in its level-$j$ parent subcube. -/
theorem dyadicSubcube_subset_dyadicSubcube_dyadicParent {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (j k : ℕ) (m : Fin d → Fin (2 ^ (j + k))) :
    dyadicSubcube a ℓ (j + k) m ⊆ dyadicSubcube a ℓ j (dyadicParent j k m) := by
  intro x hx
  rw [mem_dyadicSubcube] at hx ⊢
  intro i
  obtain ⟨hlo, hhi⟩ := hx i
  have hs_nonneg : 0 ≤ ℓ / (2 : ℝ) ^ (j + k) := div_nonneg hℓ (by positivity)
  have hdiv_r : ((dyadicParent j k m i : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ (m i : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (m i : ℕ) (2 ^ k)
  have hrem : (m i : ℕ) + 1 ≤ ((m i : ℕ) / 2 ^ k + 1) * 2 ^ k := by
    have hmod : (m i : ℕ) = 2 ^ k * ((m i : ℕ) / 2 ^ k) + (m i : ℕ) % 2 ^ k :=
      (Nat.div_add_mod _ _).symm
    have hlt := Nat.mod_lt (m i : ℕ) (by positivity : 0 < 2 ^ k)
    nlinarith
  have hrem_r : (m i : ℝ) + 1 ≤ (((dyadicParent j k m i : ℕ) : ℝ) + 1) * (2 : ℝ) ^ k := by
    exact_mod_cast hrem
  have hscale : (2 : ℝ) ^ k * (ℓ / (2 : ℝ) ^ (j + k)) = ℓ / (2 : ℝ) ^ j := by
    rw [pow_add]; field_simp
  constructor
  · calc
      a i + ((dyadicParent j k m i : ℕ) : ℝ) * (ℓ / (2 : ℝ) ^ j)
        = a i + (((dyadicParent j k m i : ℕ) : ℝ) * (2 : ℝ) ^ k) *
            (ℓ / (2 : ℝ) ^ (j + k)) := by rw [mul_assoc, hscale]
      _ ≤ a i + (m i : ℝ) * (ℓ / (2 : ℝ) ^ (j + k)) := by gcongr
      _ ≤ x i := hlo
  · calc
      x i < a i + ((m i : ℝ) + 1) * (ℓ / (2 : ℝ) ^ (j + k)) := hhi
      _ ≤ a i + ((((dyadicParent j k m i : ℕ) : ℝ) + 1) * (2 : ℝ) ^ k) *
            (ℓ / (2 : ℝ) ^ (j + k)) := by gcongr
      _ = a i + (((dyadicParent j k m i : ℕ) : ℝ) + 1) * (ℓ / (2 : ℝ) ^ j) := by
          rw [mul_assoc, hscale]

/-- Every level-$j$ dyadic subcube contains a level-$(j + k)$ dyadic subcube. -/
theorem exists_dyadicSubcube_subset {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (j k : ℕ) (m : Fin d → Fin (2 ^ j)) :
    ∃ m' : Fin d → Fin (2 ^ (j + k)), dyadicSubcube a ℓ (j + k) m' ⊆ dyadicSubcube a ℓ j m := by
  let m' : Fin d → Fin (2 ^ (j + k)) := fun i ↦ ⟨(m i : ℕ) * 2 ^ k, by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (m i).isLt (by positivity)⟩
  have hpar : dyadicParent j k m' = m := by
    ext i; simp [dyadicParent, m', Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ k)]
  exact ⟨m', hpar ▸ dyadicSubcube_subset_dyadicSubcube_dyadicParent a hℓ j k m'⟩

private def dyadicConcat {d : ℕ} (k j : ℕ) (m₀ : Fin d → Fin (2 ^ k))
    (m₁ : Fin d → Fin (2 ^ j)) : Fin d → Fin (2 ^ (k + j)) :=
  fun i ↦ ⟨(m₀ i : ℕ) * 2 ^ j + (m₁ i : ℕ), by
    have hm₀ : (m₀ i : ℕ) + 1 ≤ 2 ^ k := (m₀ i).isLt
    have hm₁ : (m₁ i : ℕ) < 2 ^ j := (m₁ i).isLt
    rw [pow_add]; nlinarith⟩

private lemma dyadicParent_dyadicConcat {d k j : ℕ} (m₀ : Fin d → Fin (2 ^ k))
    (m₁ : Fin d → Fin (2 ^ j)) : dyadicParent k j (dyadicConcat k j m₀ m₁) = m₀ := by
  ext i
  simp only [dyadicParent, dyadicConcat, Fin.val_mk]
  rw [Nat.add_div_of_dvd_right (dvd_mul_left (2 ^ j) _),
    Nat.div_eq_of_lt (m₁ i).isLt, add_zero, Nat.mul_div_cancel _ (by positivity)]

private lemma dyadicSubcube_concat {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) (k j : ℕ)
    (m₀ : Fin d → Fin (2 ^ k)) (m₁ : Fin d → Fin (2 ^ j)) :
    dyadicSubcube (WithLp.toLp 2 fun i ↦ a i + (m₀ i : ℝ) * (ℓ / (2 : ℝ) ^ k))
      (ℓ / (2 : ℝ) ^ k) j m₁ = dyadicSubcube a ℓ (k + j) (dyadicConcat k j m₀ m₁) := by
  ext x
  simp only [mem_dyadicSubcube]
  refine forall_congr' fun i ↦ ?_
  have hscale : ((ℓ / (2 : ℝ) ^ k) / (2 : ℝ) ^ j) = ℓ / (2 : ℝ) ^ (k + j) := by
    rw [div_div, ← pow_add]
  have h1 : (WithLp.toLp 2 fun i ↦ a i + (m₀ i : ℝ) * (ℓ / (2 : ℝ) ^ k)) i +
      (m₁ i : ℝ) * ((ℓ / (2 : ℝ) ^ k) / (2 : ℝ) ^ j) =
      a i + (dyadicConcat k j m₀ m₁ i : ℝ) * (ℓ / (2 : ℝ) ^ (k + j)) := by
    change a i + (m₀ i : ℝ) * (ℓ / (2 : ℝ) ^ k) +
      (m₁ i : ℝ) * ((ℓ / (2 : ℝ) ^ k) / (2 : ℝ) ^ j) =
      a i + (((m₀ i : ℕ) * 2 ^ j + (m₁ i : ℕ) : ℕ) : ℝ) * (ℓ / (2 : ℝ) ^ (k + j))
    push_cast; rw [hscale, pow_add]; field_simp; ring
  have h2 : (WithLp.toLp 2 fun i ↦ a i + (m₀ i : ℝ) * (ℓ / (2 : ℝ) ^ k)) i +
      ((m₁ i : ℝ) + 1) * ((ℓ / (2 : ℝ) ^ k) / (2 : ℝ) ^ j) =
      a i + ((dyadicConcat k j m₀ m₁ i : ℝ) + 1) * (ℓ / (2 : ℝ) ^ (k + j)) := by
    change a i + (m₀ i : ℝ) * (ℓ / (2 : ℝ) ^ k) +
      ((m₁ i : ℝ) + 1) * ((ℓ / (2 : ℝ) ^ k) / (2 : ℝ) ^ j) =
      a i + ((((m₀ i : ℕ) * 2 ^ j + (m₁ i : ℕ) : ℕ) : ℝ) + 1) * (ℓ / (2 : ℝ) ^ (k + j))
    push_cast; rw [hscale, pow_add]; field_simp; ring
  rw [h1, h2]

private lemma dyadicConcat_surj {d k j : ℕ} (m : Fin d → Fin (2 ^ (k + j))) :
    ∃ m₀ m₁, dyadicConcat k j m₀ m₁ = m := by
  refine ⟨fun i ↦ ⟨(m i : ℕ) / 2 ^ j, Nat.div_lt_of_lt_mul (by
    rw [mul_comm, ← pow_add]; exact (m i).isLt)⟩,
    fun i ↦ ⟨(m i : ℕ) % 2 ^ j, Nat.mod_lt _ (by positivity)⟩, ?_⟩
  ext i
  simp only [dyadicConcat, Fin.val_mk]
  rw [mul_comm ((m i : ℕ) / 2 ^ j) (2 ^ j)]
  exact Nat.div_add_mod _ _

/-- The finite set of level-$j$ dyadic subcubes of `Metric.axisCube a ℓ` that intersect `K`. -/
noncomputable def dyadicCoverFinset {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) (j : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) : Finset (Fin d → Fin (2 ^ j)) :=
  @Finset.filter _ (fun m ↦ (dyadicSubcube a ℓ j m ∩ K).Nonempty)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Metric.dyadicCoverFinset`. -/
theorem dyadicCoverFinset_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) (j : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    dyadicCoverFinset a ℓ j K = @Finset.filter _ (fun m ↦ (dyadicSubcube a ℓ j m ∩ K).Nonempty)
      (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Metric.dyadicCoverFinset`. -/
@[simp, grind =]
theorem mem_dyadicCoverFinset {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} {j : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {m : Fin d → Fin (2 ^ j)} :
    m ∈ dyadicCoverFinset a ℓ j K ↔ (dyadicSubcube a ℓ j m ∩ K).Nonempty := by
  simp [dyadicCoverFinset]

/-- For $\ell \ge 0$, the cardinality of `Metric.dyadicCoverFinset a ℓ j K` is monotone in $j$. -/
theorem dyadicCoverFinset_card_mono {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (K : Set (EuclideanSpace ℝ (Fin d))) {j₁ j₂ : ℕ} (hjk : j₁ ≤ j₂) :
    (dyadicCoverFinset a ℓ j₁ K).card ≤ (dyadicCoverFinset a ℓ j₂ K).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjk
  refine Finset.card_le_card_of_surjOn (dyadicParent j₁ k) ?_
  intro m hm
  obtain ⟨x, hxm, hxK⟩ := mem_dyadicCoverFinset.mp (Finset.mem_coe.mp hm)
  have hx_iUnion : x ∈ ⋃ m' : Fin d → Fin (2 ^ (j₁ + k)), dyadicSubcube a ℓ (j₁ + k) m' := by
    rw [iUnion_dyadicSubcube a hℓ (j₁ + k)]
    exact dyadicSubcube_subset_axisCube a hℓ j₁ m hxm
  obtain ⟨m', hxm'⟩ := mem_iUnion.mp hx_iUnion
  have hpar : dyadicParent j₁ k m' = m := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_dyadicSubcube a ℓ j₁ hne)
      (dyadicSubcube_subset_dyadicSubcube_dyadicParent a hℓ j₁ k m' hxm') hxm
  exact ⟨m', Finset.mem_coe.mpr (mem_dyadicCoverFinset.mpr ⟨x, hxm', hxK⟩), hpar⟩

/-- Submultiplicative refinement bound for `Metric.dyadicCoverFinset`: if every cube of positive
side length has at most $N$ level-$j_2$ subcubes meeting $K$, then level $j_1 + j_2$ has at most
$|\mathrm{cover}(j_1)| \cdot N$ subcubes meeting $K$. -/
theorem card_dyadicCoverFinset_add_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 < ℓ) (j₁ j₂ N : ℕ)
    (hN : ∀ b : EuclideanSpace ℝ (Fin d), ∀ {s : ℝ}, 0 < s →
      (dyadicCoverFinset b s j₂ K).card ≤ N) :
    (dyadicCoverFinset a ℓ (j₁ + j₂) K).card ≤ (dyadicCoverFinset a ℓ j₁ K).card * N := by
  let F := dyadicCoverFinset a ℓ j₁ K
  let S := F.sigma fun m₀ ↦
    dyadicCoverFinset (WithLp.toLp 2 fun i ↦ a i + (m₀ i : ℝ) * (ℓ / (2 : ℝ) ^ j₁))
      (ℓ / (2 : ℝ) ^ j₁) j₂ K
  let φ : (Σ _m₀ : Fin d → Fin (2 ^ j₁), Fin d → Fin (2 ^ j₂)) →
      Fin d → Fin (2 ^ (j₁ + j₂)) := fun p ↦ dyadicConcat j₁ j₂ p.1 p.2
  have hsurj : Set.SurjOn φ (S : Set _) (dyadicCoverFinset a ℓ (j₁ + j₂) K : Set _) := by
    intro m hm
    have hm' : (dyadicSubcube a ℓ (j₁ + j₂) m ∩ K).Nonempty :=
      mem_dyadicCoverFinset.mp (Finset.mem_coe.mp hm)
    obtain ⟨m₀, m₁, rfl⟩ := dyadicConcat_surj (k := j₁) (j := j₂) m
    rw [← dyadicSubcube_concat] at hm'
    have hm₀_mem : m₀ ∈ F := by
      obtain ⟨x, hx_sub, hxK⟩ := hm'
      rw [dyadicSubcube_concat] at hx_sub
      refine mem_dyadicCoverFinset.mpr ⟨x, ?_, hxK⟩
      simpa [dyadicParent_dyadicConcat] using
        dyadicSubcube_subset_dyadicSubcube_dyadicParent a hℓ.le j₁ j₂
          (dyadicConcat j₁ j₂ m₀ m₁) hx_sub
    exact ⟨⟨m₀, m₁⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hm₀_mem,
      mem_dyadicCoverFinset.mpr hm'⟩), rfl⟩
  calc
    (dyadicCoverFinset a ℓ (j₁ + j₂) K).card
      ≤ S.card := Finset.card_le_card_of_surjOn φ hsurj
    _ = ∑ m₀ ∈ F, (dyadicCoverFinset
          (WithLp.toLp 2 fun i ↦ a i + (m₀ i : ℝ) * (ℓ / (2 : ℝ) ^ j₁))
          (ℓ / (2 : ℝ) ^ j₁) j₂ K).card := Finset.card_sigma _ _
    _ ≤ ∑ _m₀ ∈ F, N := Finset.sum_le_sum fun m₀ _ ↦ hN _ (by positivity)
    _ = F.card * N := by simp

end AxisAndDyadicCubes

/-! ### Integer Dyadic Grid $\mathcal{D}_j$, Neighbors, and Thickenings -/

section GridCubes

/-- The level-$j$ dyadic grid cube indexed by $a \in \mathbb{Z}^d$, with side length $2^{-j}$
and lower corner $2^{-j} a$. -/
def gridCube {d : ℕ} (j : ℕ) (a : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  axisCube (WithLp.toLp 2 fun i ↦ (a i : ℝ) * 2⁻¹ ^ j) (2⁻¹ ^ j)

/-- Definitional unfolding of `Metric.gridCube`. -/
theorem gridCube_def {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    gridCube j a = axisCube (WithLp.toLp 2 fun i ↦ (a i : ℝ) * 2⁻¹ ^ j) (2⁻¹ ^ j) :=
  rfl

/-- Membership characterization for `Metric.gridCube`. -/
@[simp, grind =]
theorem mem_gridCube {d : ℕ} {j : ℕ} {a : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gridCube j a ↔
      ∀ i, (a i : ℝ) * 2⁻¹ ^ j ≤ x i ∧ x i < ((a i : ℝ) + 1) * 2⁻¹ ^ j := by
  change (∀ i, (a i : ℝ) * 2⁻¹ ^ j ≤ x i ∧ x i < (a i : ℝ) * 2⁻¹ ^ j + 2⁻¹ ^ j) ↔ _
  exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- The center of `Metric.gridCube j a`. -/
def gridCubeCenter {d : ℕ} (j : ℕ) (a : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  cubeCenter (WithLp.toLp 2 fun i ↦ (a i : ℝ) * 2⁻¹ ^ j) (2⁻¹ ^ j)

/-- Definitional unfolding of `Metric.gridCubeCenter`. -/
theorem gridCubeCenter_def {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    gridCubeCenter j a = cubeCenter (WithLp.toLp 2 fun i ↦ (a i : ℝ) * 2⁻¹ ^ j) (2⁻¹ ^ j) :=
  rfl

/-- Coordinate evaluation of `Metric.gridCubeCenter`. -/
@[simp, grind =]
theorem gridCubeCenter_apply {d : ℕ} (j : ℕ) (a : Fin d → ℤ) (i : Fin d) :
    gridCubeCenter j a i = ((a i : ℝ) + 2⁻¹) * 2⁻¹ ^ j := by
  change (a i : ℝ) * 2⁻¹ ^ j + 2⁻¹ ^ j / 2 = ((a i : ℝ) + 2⁻¹) * 2⁻¹ ^ j
  ring

/-- Every `Metric.gridCube j a` contains its center `Metric.gridCubeCenter j a`. -/
theorem gridCubeCenter_mem_gridCube {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    gridCubeCenter j a ∈ gridCube j a :=
  interior_subset (cubeCenter_mem_interior_axisCube _ (by positivity))

/-- The $2$-dilation $2Q$ of `Metric.gridCube j a`. -/
def dilatedGridCube {d : ℕ} (j : ℕ) (a : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  dilatedAxisCube (WithLp.toLp 2 fun i ↦ (a i : ℝ) * 2⁻¹ ^ j) (2⁻¹ ^ j)

/-- Definitional unfolding of `Metric.dilatedGridCube`. -/
theorem dilatedGridCube_def {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    dilatedGridCube j a =
      dilatedAxisCube (WithLp.toLp 2 fun i ↦ (a i : ℝ) * 2⁻¹ ^ j) (2⁻¹ ^ j) :=
  rfl

/-- Membership characterization for `Metric.dilatedGridCube`. -/
@[simp, grind =]
theorem mem_dilatedGridCube {d : ℕ} {j : ℕ} {a : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dilatedGridCube j a ↔
      ∀ i, ((a i : ℝ) - 2⁻¹) * 2⁻¹ ^ j ≤ x i ∧ x i < ((a i : ℝ) + 3 / 2) * 2⁻¹ ^ j := by
  rw [dilatedGridCube_def, mem_dilatedAxisCube]
  refine forall_congr' fun i ↦ ?_
  change ((a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 ≤ x i ∧
      x i < (a i : ℝ) * 2⁻¹ ^ j + 3 * 2⁻¹ ^ j / 2) ↔ _
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every grid cube is contained in its $2$-dilation. -/
theorem gridCube_subset_dilatedGridCube {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    gridCube j a ⊆ dilatedGridCube j a :=
  axisCube_subset_dilatedAxisCube _ (2⁻¹ ^ j)

/-- Distinct grid cubes of the same level $j$ are disjoint. -/
theorem pairwise_disjoint_gridCube {d : ℕ} (j : ℕ) :
    Pairwise fun a b : Fin d → ℤ ↦ Disjoint (gridCube j a) (gridCube j b) := by
  intro a b hne
  rw [Set.disjoint_left]
  intro x hxa hxb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨ha1, ha2⟩ := (mem_gridCube.mp hxa) i
  obtain ⟨hb1, hb2⟩ := (mem_gridCube.mp hxb) i
  have hℓ : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (a i : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have hle : (b i : ℝ) + 1 ≤ (a i : ℝ) := by exact_mod_cast hgt
    nlinarith

/-- The level-$j$ grid cubes cover `EuclideanSpace ℝ (Fin d)`. -/
theorem iUnion_gridCube {d : ℕ} (j : ℕ) :
    (⋃ a : Fin d → ℤ, gridCube (d := d) j a) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun i ↦ ⌊x i * (2 : ℝ) ^ j⌋, ?_⟩
  rw [mem_gridCube]
  intro i
  have hinv : (2⁻¹ : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ := inv_pow 2 j
  rw [hinv]
  exact ⟨(mul_inv_le_iff₀ (by positivity)).mpr (Int.floor_le _),
    (lt_mul_inv_iff₀ (by positivity)).mpr (Int.lt_floor_add_one _)⟩

/-- Two points in `closure (Metric.gridCube j a)` lie at distance at most $\sqrt{d}\, 2^{-j}$. -/
theorem dist_le_sqrt_mul_of_mem_closure_gridCube {d : ℕ} {j : ℕ} {a : Fin d → ℤ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (gridCube j a))
    (hy : y ∈ closure (gridCube j a)) : dist x y ≤ Real.sqrt d * 2⁻¹ ^ j :=
  dist_le_sqrt_mul_of_mem_closure_axisCube (by positivity) hx hy

/-- Distance bound between `closure (Metric.dilatedGridCube j a)` and
`closure (Metric.gridCube j a)`. -/
theorem dist_le_two_mul_sqrt_mul_of_mem_dilatedGridCube {d : ℕ} {j : ℕ} {a : Fin d → ℤ}
    {y z : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closure (dilatedGridCube j a))
    (hz : z ∈ closure (gridCube j a)) : dist y z ≤ 2 * Real.sqrt d * 2⁻¹ ^ j :=
  dist_le_two_mul_sqrt_mul_of_mem_dilatedAxisCube (by positivity) hy hz

/-- The $3^d$-element finset of closed-intersection neighbor indices around $a \in \mathbb{Z}^d$.
-/
def gridCubeNeighbors {d : ℕ} (a : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ ({a i - 1, a i, a i + 1} : Finset ℤ)

/-- Definitional unfolding of `Metric.gridCubeNeighbors`. -/
theorem gridCubeNeighbors_def {d : ℕ} (a : Fin d → ℤ) :
    gridCubeNeighbors a = Fintype.piFinset fun i ↦ ({a i - 1, a i, a i + 1} : Finset ℤ) :=
  rfl

/-- Coordinate characterization of `Metric.gridCubeNeighbors`: $b$ neighbors $a$ iff
$|a_i - b_i| \le 1$ for all $i$. -/
@[simp, grind =]
theorem mem_gridCubeNeighbors_iff {d : ℕ} {a b : Fin d → ℤ} :
    b ∈ gridCubeNeighbors a ↔ ∀ i, |a i - b i| ≤ 1 := by
  simp only [gridCubeNeighbors, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    abs_le]
  exact forall_congr' fun i ↦ by omega

/-- Symmetry of `Metric.gridCubeNeighbors`. -/
theorem mem_gridCubeNeighbors_comm {d : ℕ} {a b : Fin d → ℤ} :
    b ∈ gridCubeNeighbors a ↔ a ∈ gridCubeNeighbors b := by
  simp only [mem_gridCubeNeighbors_iff]
  exact forall_congr' fun i ↦ by rw [abs_sub_comm]

/-- Every cube index belongs to its own neighbor finset. -/
theorem mem_gridCubeNeighbors_self {d : ℕ} (a : Fin d → ℤ) : a ∈ gridCubeNeighbors a := by
  simp

/-- Each cube index has exactly $3^d$ closed-intersection neighbors. -/
@[simp]
theorem card_gridCubeNeighbors {d : ℕ} (a : Fin d → ℤ) :
    (gridCubeNeighbors a).card = 3 ^ d := by
  rw [gridCubeNeighbors, Fintype.card_piFinset]
  have hcard : ∀ i : Fin d, ({a i - 1, a i, a i + 1} : Finset ℤ).card = 3 := fun i ↦ by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  simp [hcard]

/-- Geometric characterization of `Metric.gridCubeNeighbors`: $b$ neighbors $a$ iff
`closure (gridCube j a)` meets `closure (gridCube j b)`. -/
theorem mem_gridCubeNeighbors_iff_closure_inter_nonempty {d : ℕ} (j : ℕ) {a b : Fin d → ℤ} :
    b ∈ gridCubeNeighbors a ↔ (closure (gridCube j a) ∩ closure (gridCube j b)).Nonempty := by
  have hℓ : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  rw [mem_gridCubeNeighbors_iff, gridCube_def, closure_axisCube _ hℓ, gridCube_def,
    closure_axisCube _ hℓ]
  constructor
  · intro h
    refine ⟨WithLp.toLp 2 fun i ↦ (max (a i) (b i) : ℝ) * 2⁻¹ ^ j, ?_, ?_⟩ <;>
    · intro i
      have hi : |a i - b i| ≤ 1 := h i
      rw [abs_le] at hi
      have hmax : (a i : ℝ) ≤ (max (a i) (b i) : ℝ) ∧
          (b i : ℝ) ≤ (max (a i) (b i) : ℝ) ∧
          (max (a i) (b i) : ℝ) ≤ (a i : ℝ) + 1 ∧
          (max (a i) (b i) : ℝ) ≤ (b i : ℝ) + 1 := by
        norm_cast; omega
      change (_ : ℝ) ≤ (max (a i) (b i) : ℝ) * 2⁻¹ ^ j ∧
        (max (a i) (b i) : ℝ) * 2⁻¹ ^ j ≤ _
      constructor
      · refine mul_le_mul_of_nonneg_right ?_ hℓ.le
        first | exact hmax.1 | exact hmax.2.1
      · have hadd : ∀ u : ℤ, (u : ℝ) * 2⁻¹ ^ j + 2⁻¹ ^ j = ((u : ℝ) + 1) * 2⁻¹ ^ j :=
          fun u ↦ by ring
        change (max (a i) (b i) : ℝ) * 2⁻¹ ^ j ≤ _ * 2⁻¹ ^ j + 2⁻¹ ^ j
        rw [hadd]
        refine mul_le_mul_of_nonneg_right ?_ hℓ.le
        first | exact hmax.2.2.1 | exact hmax.2.2.2
  · rintro ⟨x, hxa, hxb⟩ i
    obtain ⟨ha1, ha2⟩ := hxa i
    obtain ⟨hb1, hb2⟩ := hxb i
    change ((a i : ℝ) * 2⁻¹ ^ j) ≤ x i at ha1
    change x i ≤ ((a i : ℝ) * 2⁻¹ ^ j + 2⁻¹ ^ j) at ha2
    change ((b i : ℝ) * 2⁻¹ ^ j) ≤ x i at hb1
    change x i ≤ ((b i : ℝ) * 2⁻¹ ^ j + 2⁻¹ ^ j) at hb2
    have hi1 : a i ≤ b i + 1 := by exact_mod_cast (by nlinarith : (a i : ℝ) ≤ (b i : ℝ) + 1)
    have hi2 : b i ≤ a i + 1 := by exact_mod_cast (by nlinarith : (b i : ℝ) ≤ (a i : ℝ) + 1)
    rw [abs_le]; omega

private lemma closure_dilatedGridCube_coord_mem {d j : ℕ} {a : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure (dilatedGridCube j a)) (i : Fin d) :
    ((a i : ℝ) - 2⁻¹) * 2⁻¹ ^ j ≤ x i ∧ x i ≤ ((a i : ℝ) + 3 / 2) * 2⁻¹ ^ j := by
  rw [dilatedGridCube_def, dilatedAxisCube_def, closure_axisCube _ (by positivity)] at hx
  obtain ⟨h1, h2⟩ := hx i
  change (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 ≤ x i at h1
  change x i ≤ (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 + 2 * 2⁻¹ ^ j at h2
  exact ⟨by linarith, by linarith⟩

/-- For any bounded set $S \subseteq \mathbb{R}^d$, only finitely many dilated grid cubes at
level $j$ have closures meeting $S$. -/
theorem finite_closure_dilatedGridCube_inter {d : ℕ} (j : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    {a : Fin d → ℤ | (closure (dilatedGridCube j a) ∩ S).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let M : ℝ := max R 0 * (2 : ℝ) ^ j
  let B : ℤ := ⌈M + 2⌉
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-B) B
  refine F.finite_toSet.subset fun a ⟨x, hx_cl, hx_S⟩ ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hdist : dist x 0 ≤ M * 2⁻¹ ^ j := by
    have h1 : dist x 0 ≤ max R 0 := (mem_closedBall.mp (hR hx_S)).trans (le_max_left R 0)
    have hmul : M * 2⁻¹ ^ j = max R 0 := by
      dsimp [M]; rw [mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
    linarith
  obtain ⟨h1, h2⟩ := closure_dilatedGridCube_coord_mem hx_cl i
  have hbounds := grid_coord_bounds (a := a i) (L₁ := -2⁻¹) (L₂ := 3 / 2) (M := M)
    (by linarith) (by linarith) ((abs_sub_le_dist_euclidean x 0 i).trans hdist)
  have h0 : ⌊(0 : EuclideanSpace ℝ (Fin d)) i * (2 : ℝ) ^ j⌋ = 0 := by simp
  rw [h0] at hbounds
  have hceil : M + 3 / 2 < (B : ℝ) := by linarith [Int.le_ceil (M + 2)]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (by linarith : -(B : ℝ) < (a i : ℝ)).le,
    by exact_mod_cast (by linarith : (a i : ℝ) < (B : ℝ)).le⟩

/-- For any bounded set $S \subseteq \mathbb{R}^d$, only finitely many level-$j$ grid cubes
intersect $S$. -/
theorem finite_gridCube_inter {d : ℕ} (j : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    {a : Fin d → ℤ | (gridCube j a ∩ S).Nonempty}.Finite :=
  (finite_closure_dilatedGridCube_inter j hS).subset fun a ⟨x, hxa, hxS⟩ ↦
    ⟨x, subset_closure (gridCube_subset_dilatedGridCube j a hxa), hxS⟩

/-- Pure lattice ball-counting estimate: for any $j \in \mathbb{N}$, $t \in \mathbb{R}^d$, and
$M \in \mathbb{R}$, at most $(2\lceil \max(M, 0) \rceil_+ + 3)^d$ grid cubes of level $j$ have
closures meeting $\overline{B}(t, M \cdot 2^{-j})$. -/
theorem card_closure_gridCube_inter_closedBall_le {d : ℕ} (j : ℕ) (t : EuclideanSpace ℝ (Fin d))
    (M : ℝ) (S : Finset (Fin d → ℤ))
    (hS : ∀ a ∈ S, (closure (gridCube j a) ∩ Metric.closedBall t (M * 2⁻¹ ^ j)).Nonempty) :
    S.card ≤ (2 * ⌈max M 0⌉₊ + 3) ^ d := by
  let K : ℕ := ⌈max M 0⌉₊ + 1
  let idx : Fin d → ℤ := fun i ↦ ⌊t i * (2 : ℝ) ^ j⌋
  let F : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i ↦ Finset.Icc (idx i - (K : ℤ)) (idx i + (K : ℤ))
  have hsub : S ⊆ F := by
    intro a ha
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨x, hxa, hxt⟩ := hS a ha
    rw [gridCube_def, closure_axisCube _ (by positivity)] at hxa
    obtain ⟨ha1, ha2⟩ := hxa i
    change (a i : ℝ) * 2⁻¹ ^ j ≤ x i at ha1
    change x i ≤ (a i : ℝ) * 2⁻¹ ^ j + 2⁻¹ ^ j at ha2
    have hxt_le : dist x t ≤ max M 0 * 2⁻¹ ^ j :=
      (mem_closedBall.mp hxt).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
    have hb := grid_coord_bounds (a := a i) (L₁ := 0) (L₂ := 1) (M := max M 0)
      (by linarith) (by linarith) ((abs_sub_le_dist_euclidean x t i).trans hxt_le)
    have hceil : max M 0 ≤ (⌈max M 0⌉₊ : ℝ) := Nat.le_ceil _
    have hK_r : (K : ℝ) = (⌈max M 0⌉₊ : ℝ) + 1 := by push_cast [K]; rfl
    have hz1 : idx i - (K : ℤ) ≤ a i := by
      exact_mod_cast (by push_cast; linarith : ((idx i - (K : ℤ) : ℤ) : ℝ) ≤ (a i : ℝ))
    have hz2 : a i < idx i + (K : ℤ) + 1 := by
      exact_mod_cast (by push_cast; linarith : (a i : ℝ) < ((idx i + (K : ℤ) + 1 : ℤ) : ℝ))
    exact Finset.mem_Icc.mpr ⟨hz1, by omega⟩
  calc
    S.card ≤ F.card := Finset.card_le_card hsub
    _ = ∏ i : Fin d, (Finset.Icc (idx i - (K : ℤ)) (idx i + (K : ℤ))).card :=
      Fintype.card_piFinset _
    _ = (2 * ⌈max M 0⌉₊ + 3) ^ d := by
      have hcard : ∀ i : Fin d,
          (Finset.Icc (idx i - (K : ℤ)) (idx i + (K : ℤ))).card = 2 * ⌈max M 0⌉₊ + 3 := fun i ↦ by
        rw [Int.card_Icc]; omega
      simp [hcard]

/-- Realizes all level-$j$ grid cubes whose closures meet $\overline{B}(t, M \cdot 2^{-j})$
($M \ge 1$) as exact level-$N$ dyadic subcubes of a single coordinate cube `Metric.axisCube b L`
with $0 < L$ and $2^N < 16 M$. -/
theorem exists_axisCube_dyadicSubcube_eq_gridCube_of_closedBall {d : ℕ} (j : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM : 1 ≤ M) :
    ∃ (b : EuclideanSpace ℝ (Fin d)) (L : ℝ) (N : ℕ)
      (φ : (Fin d → ℤ) → (Fin d → Fin (2 ^ N))),
      0 < L ∧ (2 : ℝ) ^ N < 16 * M ∧
        (∀ a : Fin d → ℤ,
          (closure (gridCube j a) ∩ Metric.closedBall t (M * 2⁻¹ ^ j)).Nonempty →
          dyadicSubcube b L N (φ a) = gridCube j a) ∧
        ∀ a₁ a₂ : Fin d → ℤ,
          (closure (gridCube j a₁) ∩ Metric.closedBall t (M * 2⁻¹ ^ j)).Nonempty →
          (closure (gridCube j a₂) ∩ Metric.closedBall t (M * 2⁻¹ ^ j)).Nonempty →
          φ a₁ = φ a₂ → a₁ = a₂ := by
  let ℓ : ℝ := 2⁻¹ ^ j
  have hℓ : 0 < ℓ := by positivity
  let tIdx : Fin d → ℤ := fun i ↦ ⌊t i * (2 : ℝ) ^ j⌋
  let K_nat : ℕ := ⌈M + 2⌉₊
  have hK_ge3 : 3 ≤ K_nat := by
    have : (2 : ℝ) < (K_nat : ℝ) := (by linarith : (2 : ℝ) < M + 2).trans_le (Nat.le_ceil _)
    exact_mod_cast (by linarith : (2 : ℝ) < (K_nat : ℝ))
  let c_log : ℕ := Nat.clog 2 K_nat
  have hc_pos : 1 ≤ c_log := Nat.clog_pos one_lt_two (by omega)
  let N : ℕ := c_log + 1
  have hK_le_pow : K_nat ≤ 2 ^ c_log := Nat.le_pow_clog one_lt_two K_nat
  have hpow_lt_K : 2 ^ (c_log - 1) < K_nat := by
    by_contra! hle
    have hclog_le := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
    omega
  have hM_lt_pow : M + 1 < (2 : ℝ) ^ c_log := by
    have h1 : M + 2 ≤ (K_nat : ℝ) := Nat.le_ceil _
    have h2 : (K_nat : ℝ) ≤ (2 : ℝ) ^ c_log := by exact_mod_cast hK_le_pow
    linarith
  have h2N_lt : (2 : ℝ) ^ N < 16 * M := by
    have h0 : (0 : ℝ) ≤ M + 2 := by linarith
    have hK_lt : (K_nat : ℝ) < M + 3 := (Nat.ceil_lt_add_one h0).trans_eq (by ring)
    have hpow_lt_r : (2 : ℝ) ^ (c_log - 1) < (K_nat : ℝ) := by exact_mod_cast hpow_lt_K
    have hN_eq : N = (c_log - 1) + 2 := by omega
    rw [hN_eq, pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith [mul_lt_mul_of_pos_right hpow_lt_r (by norm_num : (0 : ℝ) < 4)]
  let p : Fin d → ℤ := fun i ↦ tIdx i - ((2 ^ c_log : ℕ) : ℤ)
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (p i : ℝ) * ℓ
  let L : ℝ := (2 : ℝ) ^ N * ℓ
  have hL_div : L / (2 : ℝ) ^ N = ℓ := by dsimp [L]; rw [mul_div_cancel_left₀ _ (by positivity)]
  have hrange : ∀ a : Fin d → ℤ,
      (closure (gridCube j a) ∩ Metric.closedBall t (M * 2⁻¹ ^ j)).Nonempty →
      ∀ i : Fin d, 0 ≤ a i - p i ∧ a i - p i < ((2 ^ N : ℕ) : ℤ) := by
    rintro a ⟨x, hxa, hxt⟩ i
    rw [gridCube_def, closure_axisCube _ hℓ] at hxa
    obtain ⟨ha1, ha2⟩ := hxa i
    change (a i : ℝ) * 2⁻¹ ^ j ≤ x i at ha1
    change x i ≤ (a i : ℝ) * 2⁻¹ ^ j + 2⁻¹ ^ j at ha2
    have hb := grid_coord_bounds (a := a i) (L₁ := 0) (L₂ := 1) (M := M)
      (by linarith) (by linarith) ((abs_sub_le_dist_euclidean x t i).trans (mem_closedBall.mp hxt))
    have h2N_eq : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ c_log := by dsimp [N]; rw [pow_succ, mul_comm]
    have hdiff_gt0 : (0 : ℝ) < ((a i - p i : ℤ) : ℝ) := by dsimp [p]; push_cast; linarith
    have hdiff_lt2N : ((a i - p i : ℤ) : ℝ) < ((2 ^ N : ℕ) : ℝ) := by
      dsimp [p]; push_cast; linarith
    exact ⟨(by exact_mod_cast hdiff_gt0 : (0 : ℤ) < a i - p i).le, by exact_mod_cast hdiff_lt2N⟩
  let φ : (Fin d → ℤ) → (Fin d → Fin (2 ^ N)) := fun a i ↦
    ⟨(a i - p i).toNat % 2 ^ N, Nat.mod_lt _ (by positivity)⟩
  refine ⟨b, L, N, φ, by positivity, h2N_lt, fun a ha ↦ ?_, fun a₁ a₂ ha₁ ha₂ heq ↦ ?_⟩
  · ext x
    simp only [mem_dyadicSubcube, mem_gridCube, hL_div]
    refine forall_congr' fun i ↦ ?_
    have hi := hrange a ha i
    have hφ_eq : ((φ a i : ℕ) : ℝ) = (a i : ℝ) - (p i : ℝ) := by
      have hval : (φ a i : ℕ) = (a i - p i).toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hval]
      exact_mod_cast Int.toNat_of_nonneg hi.1
    change (p i : ℝ) * ℓ + ((φ a i : ℕ) : ℝ) * ℓ ≤ x i ∧
      x i < (p i : ℝ) * ℓ + (((φ a i : ℕ) : ℝ) + 1) * ℓ ↔
      (a i : ℝ) * ℓ ≤ x i ∧ x i < ((a i : ℝ) + 1) * ℓ
    rw [hφ_eq, show (p i : ℝ) * ℓ + ((a i : ℝ) - (p i : ℝ)) * ℓ = (a i : ℝ) * ℓ by ring,
      show (p i : ℝ) * ℓ + ((a i : ℝ) - (p i : ℝ) + 1) * ℓ = ((a i : ℝ) + 1) * ℓ by ring]
  · ext i
    have h1 := hrange a₁ ha₁ i
    have h2 := hrange a₂ ha₂ i
    have hval : (a₁ i - p i).toNat % 2 ^ N = (a₂ i - p i).toNat % 2 ^ N :=
      congrArg Fin.val (congrFun heq i)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- The finset $\mathcal{D}_{j, K}$ of level-$j$ grid cubes intersecting a bounded set $K$. -/
noncomputable def gridCubeCoverFinset {d : ℕ} (j : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : Bornology.IsBounded K) : Finset (Fin d → ℤ) :=
  (finite_gridCube_inter j hK).toFinset

/-- Membership characterization for `Metric.gridCubeCoverFinset`. -/
@[simp, grind =]
theorem mem_gridCubeCoverFinset {d : ℕ} {j : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {hK : Bornology.IsBounded K} {a : Fin d → ℤ} :
    a ∈ gridCubeCoverFinset j K hK ↔ (gridCube j a ∩ K).Nonempty :=
  Set.Finite.mem_toFinset _

/-- The neighbor-enlarged finset $\mathcal{D}'_{j, K}$ of level-$j$ grid cubes having a neighbor
in $\mathcal{D}_{j, K}$. -/
noncomputable def gridCubeDilatedCoverFinset {d : ℕ} (j : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : Bornology.IsBounded K) : Finset (Fin d → ℤ) :=
  (gridCubeCoverFinset j K hK).biUnion gridCubeNeighbors

/-- Membership characterization for `Metric.gridCubeDilatedCoverFinset`. -/
@[simp, grind =]
theorem mem_gridCubeDilatedCoverFinset {d : ℕ} {j : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {hK : Bornology.IsBounded K} {b : Fin d → ℤ} :
    b ∈ gridCubeDilatedCoverFinset j K hK ↔
      ∃ a : Fin d → ℤ, (gridCube j a ∩ K).Nonempty ∧ b ∈ gridCubeNeighbors a := by
  simp [gridCubeDilatedCoverFinset, mem_gridCubeCoverFinset]

/-- The $2^{-j}$-thickening of $K$ is covered by the level-$j$ grid cubes that neighbor a cube
meeting $K$. -/
theorem thickening_subset_iUnion_gridCube_neighbor {d : ℕ} (j : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.thickening (2⁻¹ ^ j) K ⊆
      ⋃ b ∈ {b : Fin d → ℤ | ∃ a, (gridCube j a ∩ K).Nonempty ∧ b ∈ gridCubeNeighbors a},
        gridCube j b := by
  intro x hx
  obtain ⟨y, hyK, hxy⟩ := Metric.mem_thickening_iff.mp hx
  have hx_cov : x ∈ ⋃ b : Fin d → ℤ, gridCube j b := by rw [iUnion_gridCube]; trivial
  have hy_cov : y ∈ ⋃ a : Fin d → ℤ, gridCube j a := by rw [iUnion_gridCube]; trivial
  obtain ⟨b, hxb⟩ := mem_iUnion.mp hx_cov
  obtain ⟨a, hya⟩ := mem_iUnion.mp hy_cov
  refine mem_iUnion₂.mpr ⟨b, ⟨a, ⟨y, hya, hyK⟩, ?_⟩, hxb⟩
  rw [mem_gridCubeNeighbors_iff]
  intro i
  have hℓ : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  obtain ⟨hx1, hx2⟩ := mem_gridCube.mp hxb i
  obtain ⟨hy1, hy2⟩ := mem_gridCube.mp hya i
  obtain ⟨hd1, hd2⟩ := abs_lt.mp ((abs_sub_le_dist_euclidean x y i).trans_lt hxy)
  have hi1 : a i < b i + 2 := by exact_mod_cast (by nlinarith : (a i : ℝ) < (b i : ℝ) + 2)
  have hi2 : b i < a i + 2 := by exact_mod_cast (by nlinarith : (b i : ℝ) < (a i : ℝ) + 2)
  rw [abs_le]; omega

/-- For bounded $K$, the $2^{-j}$-thickening of $K$ is covered by the finset
`Metric.gridCubeDilatedCoverFinset j K hK`. -/
theorem thickening_subset_iUnion_gridCubeDilatedCoverFinset {d : ℕ} (j : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K) :
    Metric.thickening (2⁻¹ ^ j) K ⊆
      ⋃ b ∈ gridCubeDilatedCoverFinset j K hK, gridCube j b := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (thickening_subset_iUnion_gridCube_neighbor j K hx)
  exact mem_iUnion₂.mpr ⟨b, mem_gridCubeDilatedCoverFinset.mpr hb, hxb⟩

/-- If `gridCube j b` has no neighbor meeting $K$, then `closure (Metric.dilatedGridCube j b)` is
disjoint from `Metric.thickening (2⁻¹ ^ j / 2) K`. -/
theorem disjoint_closure_dilatedGridCube_thickening {d : ℕ} (j : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) {b : Fin d → ℤ}
    (hb : ∀ a : Fin d → ℤ, (gridCube j a ∩ K).Nonempty → b ∉ gridCubeNeighbors a) :
    Disjoint (closure (dilatedGridCube j b)) (Metric.thickening (2⁻¹ ^ j / 2) K) := by
  rw [Set.disjoint_left]
  intro x hxb hxK
  obtain ⟨y, hyK, hxy⟩ := Metric.mem_thickening_iff.mp hxK
  obtain ⟨a, hya⟩ := mem_iUnion.mp ((iUnion_gridCube j).symm ▸ mem_univ y)
  have hb_not := mt (mem_gridCubeNeighbors_iff.mpr) (hb a ⟨y, hya, hyK⟩)
  obtain ⟨i, hi⟩ := not_forall.mp hb_not
  rw [abs_le, not_and_or, not_le, not_le] at hi
  have hℓ : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  obtain ⟨hx1, hx2⟩ := closure_dilatedGridCube_coord_mem hxb i
  obtain ⟨hy1, hy2⟩ := mem_gridCube.mp hya i
  obtain ⟨hd1, hd2⟩ := abs_lt.mp ((abs_sub_le_dist_euclidean x y i).trans_lt hxy)
  rcases hi with hlt | hgt
  · have : (a i : ℝ) + 2 ≤ (b i : ℝ) := by exact_mod_cast (by omega : a i + 2 ≤ b i)
    nlinarith
  · have : (b i : ℝ) + 2 ≤ (a i : ℝ) := by exact_mod_cast (by omega : b i + 2 ≤ a i)
    nlinarith

end GridCubes

end Metric
