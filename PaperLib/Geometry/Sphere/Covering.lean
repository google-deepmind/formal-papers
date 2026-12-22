module

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chordal Angles and Polynomial Coverings on Spheres

In a real inner product space `V`, the chordal distance between unit vectors `u, v : V` equals
`2 * sin (angle u v / 2)` and is bounded above by the unoriented angle `angle u v`. Combined with
the chordal-ball characterization of `Metric.closedSphericalCap`, any angular neighborhood
`angle x a ≤ α` on `Metric.sphere (0 : V) 1` embeds into
`closedSphericalCap (a : V) (1 - α ^ 2 / 2)`.

On the finite-dimensional Euclidean unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`,
partitioning `[-1, 1] ^ n` into `K ^ n` coordinate cubes of side `2 / K` with
`K = ⌊2 * √n / ρ⌋₊ + 1` and choosing one representative per occupied cube intersecting `S` yields
an explicit finite `ρ`-cover `C : Finset _` inside `S` of cardinality polynomial in `ρ⁻¹`.

## Main declarations

* `InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle`,
  `InnerProductGeometry.norm_sub_le_angle`: chordal-distance formula `2 * sin (angle u v / 2)`
  and upper bound `‖u - v‖ ≤ angle u v` for unit vectors.
* `Metric.mem_closedSphericalCap_iff_norm_sub_le`, `Metric.mem_closedSphericalCap_of_angle_le`:
  membership equivalence for `Metric.closedSphericalCap` via chordal distance `≤ ρ` and
  containment of angular caps `angle (x : V) (a : V) ≤ α`.
* `Metric.exists_finset_closedBall_sphere_cover`,
  `Metric.exists_finset_closedSphericalCap_cover`,
  `Metric.exists_finset_closedSphericalCap_cover_le`: constructive internal finite coverings of
  arbitrary subsets of `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` by closed metric balls
  and closed spherical caps with polynomial cardinality bounds.
* `Metric.euclideanFinTwo_east_mem_closedSphericalCap_pi_div_two`,
  `Metric.exists_nonempty_closedSphericalCap_cover_euclideanFinTwo`,
  `Metric.euclideanFinTwo_east_notMem_closedSphericalCap_chordHalf`,
  `Metric.not_univ_subset_single_closedSphericalCap_euclideanFinTwo`: concrete nontrivial positive
  and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open scoped RealInnerProductSpace

/-! ### Unoriented Angles and Spherical Cap Bridges -/

namespace InnerProductGeometry

section UnitAngle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For unit vectors `u` and `v` in a real inner product space, the chordal norm `‖u - v‖`
equals `2 * Real.sin (angle u v / 2)`. -/
theorem norm_sub_eq_two_mul_sin_half_angle {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ = 2 * Real.sin (angle u v / 2) := by
  have hsin_nonneg : 0 ≤ Real.sin (angle u v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (angle_nonneg u v) zero_le_two)
      (by linarith [angle_le_pi u v, Real.pi_pos])
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le hsin_nonneg)]
  rw [norm_sub_sq_real, hu, hv, inner_eq_cos_angle_of_norm_eq_one hu hv]
  have hcos : Real.cos (angle u v) = 1 - 2 * Real.sin (angle u v / 2) ^ 2 := by
    conv_lhs => rw [show angle u v = 2 * (angle u v / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (angle u v / 2)]
  rw [hcos]
  ring

/-- For unit vectors `u` and `v` in a real inner product space, the chordal norm `‖u - v‖` is
bounded above by the unoriented angle `angle u v`. -/
theorem norm_sub_le_angle {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ≤ angle u v := by
  rw [norm_sub_eq_two_mul_sin_half_angle hu hv]
  have hsin : Real.sin (angle u v / 2) ≤ angle u v / 2 :=
    (le_abs_self _).trans
      (Real.abs_sin_le_abs.trans_eq
        (abs_of_nonneg (div_nonneg (angle_nonneg u v) zero_le_two)))
  linarith

end UnitAngle

end InnerProductGeometry

namespace Metric

section SphericalCapAngle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On `sphere (0 : V) 1`, for `0 ≤ ρ`, a unit vector `x` lies in the closed spherical cap around
`a` at threshold `1 - ρ ^ 2 / 2` if and only if `‖(x : V) - (a : V)‖ ≤ ρ`. -/
theorem mem_closedSphericalCap_iff_norm_sub_le {x a : sphere (0 : V) 1} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x ∈ closedSphericalCap (a : V) (1 - ρ ^ 2 / 2) ↔ ‖(x : V) - (a : V)‖ ≤ ρ := by
  rw [← closedBall_unitSphere_eq_closedSphericalCap a hρ, mem_closedBall, Subtype.dist_eq,
    dist_eq_norm]

/-- On `sphere (0 : V) 1`, for `0 ≤ α`, any unit vector `x` within unoriented angle `α` of `a`
lies in `closedSphericalCap (a : V) (1 - α ^ 2 / 2)`. -/
theorem mem_closedSphericalCap_of_angle_le {x a : sphere (0 : V) 1} {α : ℝ} (hα : 0 ≤ α)
    (hxa : InnerProductGeometry.angle (x : V) (a : V) ≤ α) :
    x ∈ closedSphericalCap (a : V) (1 - α ^ 2 / 2) :=
  (mem_closedSphericalCap_iff_norm_sub_le hα).2 <|
    (InnerProductGeometry.norm_sub_le_angle
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere a)).trans hxa

end SphericalCapAngle

/-! ### Constructive Polynomial Coverings on `EuclideanSpace ℝ (Fin n)` -/

private noncomputable def gridSide (n : ℕ) (ρ : ℝ) : ℕ :=
  ⌊2 * √(n : ℝ) / ρ⌋₊ + 1

private noncomputable def coordCell (K : ℕ) (hK : 0 < K) (t : ℝ) : Fin K :=
  ⟨min ⌊(K : ℝ) * (t + 1) / 2⌋₊ (K - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hK zero_lt_one)⟩

private noncomputable def gridCell (n : ℕ) (ρ : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Fin n → Fin (gridSide n ρ) :=
  fun i ↦ coordCell (gridSide n ρ) (Nat.succ_pos _) ((x : EuclideanSpace ℝ (Fin n)) i)

private lemma coordCell_bounds {K : ℕ} (hK : 0 < K) {t : ℝ} (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) :
    ((coordCell K hK t : ℕ) : ℝ) ≤ (K : ℝ) * (t + 1) / 2 ∧
      (K : ℝ) * (t + 1) / 2 ≤ ((coordCell K hK t : ℕ) : ℝ) + 1 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hu_nonneg : 0 ≤ (K : ℝ) * (t + 1) / 2 := by positivity [show 0 ≤ t + 1 by linarith]
  have hu_le : (K : ℝ) * (t + 1) / 2 ≤ K := by nlinarith
  dsimp only [coordCell]
  rcases le_or_gt ⌊(K : ℝ) * (t + 1) / 2⌋₊ (K - 1) with hle | hlt
  · rw [min_eq_left hle]
    exact ⟨Nat.floor_le hu_nonneg, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right hlt.le]
    have hK_le : K ≤ ⌊(K : ℝ) * (t + 1) / 2⌋₊ := by omega
    have hK_le_u : (K : ℝ) ≤ (K : ℝ) * (t + 1) / 2 :=
      (Nat.cast_le (α := ℝ).2 hK_le).trans (Nat.floor_le hu_nonneg)
    have hKm1_le : ((K - 1 : ℕ) : ℝ) ≤ K := Nat.cast_le.2 (Nat.sub_le K 1)
    have hKm1_add : ((K - 1 : ℕ) : ℝ) + 1 = K := by exact_mod_cast Nat.sub_add_cancel hK
    exact ⟨hKm1_le.trans hK_le_u, hKm1_add.symm ▸ hu_le⟩

private lemma abs_sub_le_of_coordCell_eq {K : ℕ} (hK : 0 < K) {s t : ℝ}
    (hs₁ : -1 ≤ s) (hs₂ : s ≤ 1) (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1)
    (heq : coordCell K hK s = coordCell K hK t) :
    |s - t| ≤ 2 / (K : ℝ) := by
  have hs := coordCell_bounds hK hs₁ hs₂
  have ht := coordCell_bounds hK ht₁ ht₂
  rw [heq] at hs
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hdiff : |(K : ℝ) * (s - t) / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hscaled : (K : ℝ) / 2 * |s - t| ≤ 1 := by
    rwa [show (K : ℝ) * (s - t) / 2 = (K : ℝ) / 2 * (s - t) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) / 2)] at hdiff
  calc |s - t| = (2 / (K : ℝ)) * ((K : ℝ) / 2 * |s - t|) := by field_simp
    _ ≤ (2 / (K : ℝ)) * 1 := mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = 2 / (K : ℝ) := mul_one _

private lemma abs_coord_le_one_of_mem_sphere {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin n) :
    -1 ≤ (x : EuclideanSpace ℝ (Fin n)) i ∧ (x : EuclideanSpace ℝ (Fin n)) i ≤ 1 := by
  rw [← abs_le, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ i).trans_eq (norm_eq_of_mem_sphere x)

private lemma dist_le_of_gridCell_eq {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hxy : gridCell n ρ x = gridCell n ρ y) :
    dist x y ≤ ρ := by
  have hKpos : (0 : ℝ) < gridSide n ρ := Nat.cast_pos.2 (Nat.succ_pos _)
  have hcoord : ∀ i : Fin n,
      |(x : EuclideanSpace ℝ (Fin n)) i - (y : EuclideanSpace ℝ (Fin n)) i| ≤
        2 / (gridSide n ρ : ℝ) := fun i ↦ by
    have hx := abs_coord_le_one_of_mem_sphere x i
    have hy := abs_coord_le_one_of_mem_sphere y i
    exact abs_sub_le_of_coordCell_eq (Nat.succ_pos _) hx.1 hx.2 hy.1 hy.2 (congr_fun hxy i)
  have hsq : dist x y ^ 2 ≤ (n : ℝ) * (2 / (gridSide n ρ : ℝ)) ^ 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n, ((x : EuclideanSpace ℝ (Fin n)) i - (y : EuclideanSpace ℝ (Fin n)) i) ^ 2
        ≤ ∑ _i : Fin n, (2 / (gridSide n ρ : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (n : ℝ) * (2 / (gridSide n ρ : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hside_gt : 2 * √(n : ℝ) / ρ < (gridSide n ρ : ℝ) := by
    simpa [gridSide] using Nat.lt_floor_add_one (2 * √(n : ℝ) / ρ)
  have hmul : √(n : ℝ) * (2 / (gridSide n ρ : ℝ)) < ρ := by
    have h1 : 2 * √(n : ℝ) < (gridSide n ρ : ℝ) * ρ := (div_lt_iff₀ hρ).1 hside_gt
    rw [← mul_div_assoc, mul_comm √(n : ℝ) 2, div_lt_iff₀ hKpos]
    linarith
  have hbound : (n : ℝ) * (2 / (gridSide n ρ : ℝ)) ^ 2 ≤ ρ ^ 2 := by
    calc (n : ℝ) * (2 / (gridSide n ρ : ℝ)) ^ 2
        = (√(n : ℝ) * (2 / (gridSide n ρ : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hmul.le 2
  exact (sq_le_sq₀ dist_nonneg hρ.le).1 (hsq.trans hbound)

/-- Any subset `S` of the unit sphere in `EuclideanSpace ℝ (Fin n)` admits a finite internal
cover `C ⊆ S` by closed metric balls of radius `ρ > 0` with cardinality at most
`(⌊2 * √n / ρ⌋₊ + 1) ^ n`. -/
theorem exists_finset_closedBall_sphere_cover {n : ℕ}
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (C : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆ S ∧
        S ⊆ ⋃ ω ∈ C, closedBall ω ρ ∧
        C.card ≤ (⌊2 * √(n : ℝ) / ρ⌋₊ + 1) ^ n := by
  let side := gridSide n ρ
  let univCells : Finset (Fin n → Fin side) := Finset.univ
  classical
  let cells : Finset (Fin n → Fin side) :=
    univCells.filter (fun c ↦ ∃ x ∈ S, gridCell n ρ x = c)
  let rep : ∀ c ∈ cells, sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun c hc ↦ Classical.choose (Finset.mem_filter.1 hc).2
  let C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    cells.attach.image fun c ↦ rep c.val c.property
  refine ⟨C, ?_, ?_, ?_⟩
  · intro ω hω
    rcases Finset.mem_image.1 hω with ⟨c, _, rfl⟩
    exact (Classical.choose_spec (Finset.mem_filter.1 c.property).2).1
  · intro x hx
    have hcell : gridCell n ρ x ∈ cells := Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
    refine Set.mem_iUnion₂.2 ⟨rep (gridCell n ρ x) hcell,
      Finset.mem_image.2 ⟨⟨gridCell n ρ x, hcell⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [mem_closedBall]
    exact dist_le_of_gridCell_eq hρ (Classical.choose_spec (Finset.mem_filter.1 hcell).2).2.symm
  · calc C.card ≤ cells.attach.card := Finset.card_image_le
      _ = cells.card := Finset.card_attach
      _ ≤ univCells.card := Finset.card_filter_le _ _
      _ = (⌊2 * √(n : ℝ) / ρ⌋₊ + 1) ^ n := by
        dsimp [univCells]
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl

/-- Any subset `S` of the unit sphere in `EuclideanSpace ℝ (Fin n)` admits a finite internal
cover `C ⊆ S` by closed spherical caps of threshold `1 - ρ ^ 2 / 2` for `ρ > 0`, with
cardinality at most `(2 * √n + ρ) ^ n * ρ ^ (-n)`. -/
theorem exists_finset_closedSphericalCap_cover {n : ℕ}
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (C : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆ S ∧
        S ⊆ ⋃ ω ∈ C, closedSphericalCap (ω : EuclideanSpace ℝ (Fin n)) (1 - ρ ^ 2 / 2) ∧
        (C.card : ℝ) ≤ (2 * √(n : ℝ) + ρ) ^ n * ρ ^ (-(n : ℝ)) := by
  obtain ⟨C, hCS, hcov, hcard⟩ := exists_finset_closedBall_sphere_cover S hρ
  refine ⟨C, hCS, ?_, ?_⟩
  · simpa only [closedBall_unitSphere_eq_closedSphericalCap _ hρ.le] using hcov
  · have hfloor : (⌊2 * √(n : ℝ) / ρ⌋₊ : ℝ) + 1 ≤ (2 * √(n : ℝ) + ρ) / ρ := by
      calc (⌊2 * √(n : ℝ) / ρ⌋₊ : ℝ) + 1
          ≤ 2 * √(n : ℝ) / ρ + 1 := add_le_add_left (Nat.floor_le (by positivity)) 1
        _ = (2 * √(n : ℝ) + ρ) / ρ := by field_simp
    calc (C.card : ℝ) ≤ ((⌊2 * √(n : ℝ) / ρ⌋₊ + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast hcard
      _ = ((⌊2 * √(n : ℝ) / ρ⌋₊ : ℝ) + 1) ^ n := by push_cast; rfl
      _ ≤ ((2 * √(n : ℝ) + ρ) / ρ) ^ n := pow_le_pow_left₀ (by positivity) hfloor n
      _ = (2 * √(n : ℝ) + ρ) ^ n * ρ ^ (-(n : ℝ)) := by
        rw [div_pow, div_eq_mul_inv, Real.rpow_neg hρ.le, Real.rpow_natCast]

private lemma sphereCoverBound_le_of_le_one (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (2 * √(n : ℝ) + ρ) ^ n * ρ ^ (-(n : ℝ)) ≤ (2 * (n : ℝ) + 1) ^ n * ρ ^ (-(n : ℝ)) := by
  have hsqrt : √(n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg n), sq]
    exact_mod_cast Nat.le_mul_self n
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) n) (Real.rpow_nonneg hρ.le _)

/-- For `0 < ρ ≤ 1`, any subset `S` of the unit sphere in `EuclideanSpace ℝ (Fin n)` admits a
finite internal cover `C ⊆ S` by closed spherical caps of threshold `1 - ρ ^ 2 / 2` with
cardinality at most `(2 * n + 1) ^ n * ρ ^ (-n)`. -/
theorem exists_finset_closedSphericalCap_cover_le {n : ℕ}
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (C : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆ S ∧
        S ⊆ ⋃ ω ∈ C, closedSphericalCap (ω : EuclideanSpace ℝ (Fin n)) (1 - ρ ^ 2 / 2) ∧
        (C.card : ℝ) ≤ (2 * (n : ℝ) + 1) ^ n * ρ ^ (-(n : ℝ)) := by
  obtain ⟨C, hCS, hcov, hcard⟩ := exists_finset_closedSphericalCap_cover S hρ
  exact ⟨C, hCS, hcov, hcard.trans (sphereCoverBound_le_of_le_one n hρ hρ₁)⟩

/-! ### Concrete Nontrivial Covering Witnesses on `ℝ²` -/

/-- Active positive witness on `EuclideanSpace ℝ (Fin 2)`: `(1, 0)` and `(0, 1)` form angle
`π / 2`, so `(1, 0)` lies in `closedSphericalCap (0, 1) (1 - (π / 2) ^ 2 / 2)`. -/
theorem euclideanFinTwo_east_mem_closedSphericalCap_pi_div_two :
    (⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈
      closedSphericalCap (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (1 - (Real.pi / 2) ^ 2 / 2) :=
  mem_closedSphericalCap_of_angle_le
    (a := (⟨EuclideanSpace.single 1 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (by positivity)
    ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1
      (by norm_num [EuclideanSpace.inner_single_right])).le

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the unit circle admits a nonempty finite cover
`C` by closed spherical caps of threshold `1 - (1 / 2) ^ 2 / 2` satisfying the polynomial bound
`(2 * 2 + 1) ^ 2 * (1 / 2) ^ (-2)`. -/
theorem exists_nonempty_closedSphericalCap_cover_euclideanFinTwo :
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      C.Nonempty ∧
        (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ⊆
          ⋃ ω ∈ C, closedSphericalCap (ω : EuclideanSpace ℝ (Fin 2)) (1 - (1 / 2 : ℝ) ^ 2 / 2) ∧
        (C.card : ℝ) ≤ (2 * (2 : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (-(2 : ℝ)) := by
  obtain ⟨C, _, hcov, hcard⟩ :=
    exists_finset_closedSphericalCap_cover_le
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hnorth : (⟨EuclideanSpace.single 1 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈
      ⋃ ω ∈ C, closedSphericalCap (ω : EuclideanSpace ℝ (Fin 2)) (1 - (1 / 2 : ℝ) ^ 2 / 2) :=
    hcov (Set.mem_univ _)
  rcases Set.mem_iUnion₂.1 hnorth with ⟨ω, hω, _⟩
  exact ⟨C, ⟨ω, hω⟩, hcov, hcard⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the east pole `(1, 0)` does not lie in the
closed spherical cap around the north pole `(0, 1)` at threshold `1 - (1 / 2) ^ 2 / 2`. -/
theorem euclideanFinTwo_east_notMem_closedSphericalCap_chordHalf :
    (⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∉
      closedSphericalCap (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (1 - (1 / 2 : ℝ) ^ 2 / 2) := by
  simp only [mem_closedSphericalCap]
  norm_num [EuclideanSpace.inner_single_right]

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: a single closed spherical cap around the north
pole `(0, 1)` at threshold `1 - (1 / 2) ^ 2 / 2` does not cover the unit circle. -/
theorem not_univ_subset_single_closedSphericalCap_euclideanFinTwo :
    ¬ ((Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ⊆
      closedSphericalCap (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (1 - (1 / 2 : ℝ) ^ 2 / 2)) :=
  fun h ↦ euclideanFinTwo_east_notMem_closedSphericalCap_chordHalf (h (Set.mem_univ _))

end Metric

end
