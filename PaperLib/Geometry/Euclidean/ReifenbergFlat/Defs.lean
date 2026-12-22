module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Reifenberg Flat Domains, Oriented Frame Cylinders, and Sharp Geometric Benchmarks

This module develops the foundational Euclidean geometry of `(δ, R)`-Reifenberg flat domains
`U ⊆ ℝⁿ` in oriented orthonormal coordinate frames `V ∈ SO(n)`:

1. **First-coordinate splitting `(x¹, x')` on `ℝⁿ`**: `EuclideanGeometry.headCoord`,
   `EuclideanGeometry.tailCoords`, `EuclideanGeometry.consCoords`, their algebraic and Lipschitz/
   continuity properties, and the unconditional Pythagorean decomposition
   `‖x‖ ^ 2 = headCoord x ^ 2 + ‖tailCoords x‖ ^ 2`.
2. **Oriented orthonormal frames and coordinate cylinders**: `EuclideanGeometry.frameVec`,
   `EuclideanGeometry.frameFirstVec`, `EuclideanGeometry.outwardNormalOfFrame`,
   `EuclideanGeometry.toFrameCoords`, and `EuclideanGeometry.reifenbergCylinder`, together with
   row-orthonormality, coordinate-free cylinder characterizations, openness, and sharp ball
   inclusions `ball y r ⊆ reifenbergCylinder V y r ⊆ ball y (√2 * r)`.
3. **Reifenberg flat frames and domains**: `EuclideanGeometry.IsReifenbergFlatFrame` and
   `EuclideanGeometry.IsReifenbergFlatDomain`, frontier slab trapping
   `|⟪z - y, frameFirstVec V⟫_ℝ| ≤ δ * r`, frontier invariance
   `frontier (closure U) = frontier U = frontier (interior U)`, parameter monotonicity, rigid-motion
   invariance, and exterior-closure duality `IsReifenbergFlatDomain.compl_closure` (`2 ≤ n`).
4. **Positive and negative geometric benchmarks**: empty/ambient witnesses, upper and lower open
   half-spaces (`EuclideanGeometry.upperHalfSpaceFirst`, `EuclideanGeometry.lowerHalfSpaceFirst`),
   and refutation of `(δ, R)`-Reifenberg flatness for `0 < δ ≤ 1 / 4` on the orthogonal quadrant
   wedge `EuclideanGeometry.quadrantWedge` (`2 ≤ n`).

## Main declarations

* `EuclideanGeometry.headCoord`, `EuclideanGeometry.tailCoords`, `EuclideanGeometry.consCoords`,
  `EuclideanGeometry.norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq`
* `EuclideanGeometry.frameVec`, `EuclideanGeometry.frameFirstVec`,
  `EuclideanGeometry.outwardNormalOfFrame`, `EuclideanGeometry.toFrameCoords`,
  `EuclideanGeometry.reifenbergCylinder`
* `EuclideanGeometry.mem_reifenbergCylinder_iff_of_mem_orthogonalGroup`,
  `EuclideanGeometry.ball_subset_reifenbergCylinder`,
  `EuclideanGeometry.reifenbergCylinder_subset_ball_sqrt_two`
* `EuclideanGeometry.IsReifenbergFlatFrame`, `EuclideanGeometry.IsReifenbergFlatDomain`,
  `EuclideanGeometry.IsReifenbergFlatFrame.abs_inner_le_of_mem_frontier`,
  `EuclideanGeometry.IsReifenbergFlatDomain.frontier_closure_eq`,
  `EuclideanGeometry.IsReifenbergFlatDomain.frontier_interior_eq`,
  `EuclideanGeometry.IsReifenbergFlatDomain.compl_closure`
* `EuclideanGeometry.upperHalfSpaceFirst`, `EuclideanGeometry.lowerHalfSpaceFirst`,
  `EuclideanGeometry.isReifenbergFlatDomain_upperHalfSpaceFirst`,
  `EuclideanGeometry.isReifenbergFlatDomain_lowerHalfSpaceFirst`,
  `EuclideanGeometry.quadrantWedge`, `EuclideanGeometry.not_isReifenbergFlatDomain_quadrantWedge`

## References

* Youchan Kim, Pilsoo Shin, *A geometric result for composite materials with
  $C^{1,\gamma}$-boundaries*, arXiv:2206.08291 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Matrix
open scoped InnerProductSpace BigOperators

namespace EuclideanGeometry

/-! ### 1. First-Coordinate Split `(x¹, x')` on `EuclideanSpace ℝ (Fin n)` -/

section FirstCoordSplit

variable {n : ℕ}

/-- First (normal) coordinate `x 0 ∈ ℝ` of `x ∈ ℝⁿ` when `0 < n`, and `0` when `n = 0`. -/
def headCoord (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then x ⟨0, h⟩ else 0

/-- Unfolding of `headCoord`. -/
theorem headCoord_def (x : EuclideanSpace ℝ (Fin n)) :
    headCoord x = if h : 0 < n then x ⟨0, h⟩ else 0 := by
  rfl

@[simp, grind =]
theorem headCoord_apply_of_pos (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    headCoord x = x ⟨0, hn⟩ := by
  simp [headCoord_def, hn]

@[simp, grind =]
theorem headCoord_zero : headCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  by_cases hn : 0 < n <;> simp [headCoord_def, hn]

@[simp, grind =]
theorem headCoord_add (x y : EuclideanSpace ℝ (Fin n)) :
    headCoord (x + y) = headCoord x + headCoord y := by
  by_cases hn : 0 < n <;> simp [headCoord_def, hn]

@[simp, grind =]
theorem headCoord_neg (x : EuclideanSpace ℝ (Fin n)) :
    headCoord (-x) = -headCoord x := by
  by_cases hn : 0 < n <;> simp [headCoord_def, hn]

@[simp, grind =]
theorem headCoord_sub (x y : EuclideanSpace ℝ (Fin n)) :
    headCoord (x - y) = headCoord x - headCoord y := by
  by_cases hn : 0 < n <;> simp [headCoord_def, hn]

@[simp, grind =]
theorem headCoord_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    headCoord (c • x) = c * headCoord x := by
  by_cases hn : 0 < n <;> simp [headCoord_def, hn]

/-- Continuity of `headCoord` on `ℝⁿ`. -/
theorem continuous_headCoord (n : ℕ) : Continuous (@headCoord n) := by
  by_cases hn : 0 < n
  · have hfn : (@headCoord n) = fun x ↦ x ⟨0, hn⟩ := funext (headCoord_apply_of_pos hn)
    rw [hfn]
    exact (EuclideanSpace.proj ⟨0, hn⟩ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  · have hfn : (@headCoord n) = fun _ ↦ 0 := funext fun x ↦ by simp [headCoord_def, hn]
    rw [hfn]
    exact continuous_const

/-- Orthogonal projection onto the last `n - 1` tangential coordinates
`(x₁, ..., x_{n-1}) ∈ ℝⁿ⁻¹` of `x ∈ ℝⁿ`. -/
def tailCoords (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.val + 1, by omega⟩

/-- Unfolding of `tailCoords`. -/
theorem tailCoords_def (x : EuclideanSpace ℝ (Fin n)) :
    tailCoords x = WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.val + 1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem tailCoords_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    tailCoords x i = x ⟨i.val + 1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem tailCoords_zero : tailCoords (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp

@[simp, grind =]
theorem tailCoords_add (x y : EuclideanSpace ℝ (Fin n)) :
    tailCoords (x + y) = tailCoords x + tailCoords y := by
  ext i; simp

@[simp, grind =]
theorem tailCoords_neg (x : EuclideanSpace ℝ (Fin n)) :
    tailCoords (-x) = -tailCoords x := by
  ext i; simp

@[simp, grind =]
theorem tailCoords_sub (x y : EuclideanSpace ℝ (Fin n)) :
    tailCoords (x - y) = tailCoords x - tailCoords y := by
  ext i; simp

@[simp, grind =]
theorem tailCoords_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tailCoords (c • x) = c • tailCoords x := by
  ext i; simp

/-- Orthogonal recombination `(t, x') ↦ (t, x'₀, ..., x'_{n-2}) ∈ ℝⁿ`. -/
def consCoords (t : ℝ) (x' : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if hi : i.val = 0 then t else x' ⟨i.val - 1, by omega⟩

/-- Unfolding of `consCoords`. -/
theorem consCoords_def (t : ℝ) (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    @consCoords n t x' =
      WithLp.toLp 2 fun i : Fin n ↦ if hi : i.val = 0 then t else x' ⟨i.val - 1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem consCoords_apply (t : ℝ) (x' : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin n) :
    @consCoords n t x' i = if hi : i.val = 0 then t else x' ⟨i.val - 1, by omega⟩ := by
  rfl

@[grind =]
theorem headCoord_consCoords (hn : 0 < n) (t : ℝ) (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    headCoord (@consCoords n t x') = t := by
  simp [hn]

@[simp, grind =]
theorem tailCoords_consCoords (t : ℝ) (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    tailCoords (@consCoords n t x') = x' := by
  ext i; simp

@[simp, grind =]
theorem consCoords_headCoord_tailCoords (x : EuclideanSpace ℝ (Fin n)) :
    consCoords (headCoord x) (tailCoords x) = x := by
  ext i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · simp only [consCoords_apply, headCoord_apply_of_pos hn, tailCoords_apply]
    split_ifs with hi
    · have hidx : i = ⟨0, hn⟩ := Fin.ext hi
      rw [hidx]
    · have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
      rw [hidx]

/-- Unconditional Pythagorean norm-square decomposition
`‖x‖ ^ 2 = headCoord x ^ 2 + ‖tailCoords x‖ ^ 2` valid for every `n : ℕ`. -/
theorem norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = headCoord x ^ 2 + ‖tailCoords x‖ ^ 2 := by
  cases n with
  | zero =>
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    simp
  | succ m =>
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
      headCoord_apply_of_pos (Nat.succ_pos m)]
    rfl

/-- The tangential projection `tailCoords` is norm-nonincreasing. -/
theorem norm_tailCoords_le (x : EuclideanSpace ℝ (Fin n)) : ‖tailCoords x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq x]
  linarith [sq_nonneg (headCoord x)]

/-- The first coordinate satisfies `|headCoord x| ≤ ‖x‖`. -/
theorem abs_headCoord_le_norm (x : EuclideanSpace ℝ (Fin n)) : |headCoord x| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs,
    norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq]
  linarith [sq_nonneg ‖tailCoords x‖]

/-- Continuity of `tailCoords` on `ℝⁿ`. -/
theorem continuous_tailCoords (n : ℕ) : Continuous (@tailCoords n) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← tailCoords_sub]
  exact norm_tailCoords_le (x - y)

end FirstCoordSplit

/-! ### 2. Oriented Orthonormal Frames and Coordinate Cylinders -/

section FramesAndCylinders

variable {n : ℕ}

/-- The `k`-th coordinate row vector `V_k ∈ ℝⁿ` of a matrix `V ∈ ℝ^{n × n}`. -/
def frameVec (V : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (V k)

/-- Unfolding of `frameVec`. -/
theorem frameVec_def (V : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    frameVec V k = WithLp.toLp 2 (V k) := by
  rfl

@[simp, grind =]
theorem frameVec_apply (V : Matrix (Fin n) (Fin n) ℝ) (k j : Fin n) :
    frameVec V k j = V k j := by
  rfl

@[simp, grind =]
theorem frameVec_one (k : Fin n) :
    frameVec (1 : Matrix (Fin n) (Fin n) ℝ) k = EuclideanSpace.single k 1 := by
  ext j
  simp [frameVec_apply, PiLp.single_apply, Matrix.one_apply, eq_comm]

/-- First coordinate vector `V₁ ∈ ℝⁿ` of frame `V` (`0` when `n = 0`), pointing into the upper
half-cylinder `{c¹ > 0}`. -/
def frameFirstVec (V : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  if h : 0 < n then frameVec V ⟨0, h⟩ else 0

/-- Unfolding of `frameFirstVec`. -/
theorem frameFirstVec_def (V : Matrix (Fin n) (Fin n) ℝ) :
    frameFirstVec V = if h : 0 < n then frameVec V ⟨0, h⟩ else 0 := by
  rfl

@[simp, grind =]
theorem frameFirstVec_of_pos (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℝ) :
    frameFirstVec V = frameVec V ⟨0, hn⟩ := by
  simp [frameFirstVec_def, hn]

theorem frameFirstVec_one (hn : 0 < n) :
    frameFirstVec (1 : Matrix (Fin n) (Fin n) ℝ) = EuclideanSpace.single ⟨0, hn⟩ 1 := by
  rw [frameFirstVec_of_pos hn, frameVec_one]

/-- Outward frame vector `-V₁ ∈ ℝⁿ` associated with frame `V` (pointing out of `{c¹ > 0}`). -/
def outwardNormalOfFrame (V : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  -frameFirstVec V

/-- Unfolding of `outwardNormalOfFrame`. -/
theorem outwardNormalOfFrame_def (V : Matrix (Fin n) (Fin n) ℝ) :
    outwardNormalOfFrame V = -frameFirstVec V := by
  rfl

@[simp, grind =]
theorem neg_outwardNormalOfFrame (V : Matrix (Fin n) (Fin n) ℝ) :
    -outwardNormalOfFrame V = frameFirstVec V :=
  neg_neg _

@[simp, grind =]
theorem norm_outwardNormalOfFrame_eq (V : Matrix (Fin n) (Fin n) ℝ) :
    ‖outwardNormalOfFrame V‖ = ‖frameFirstVec V‖ :=
  norm_neg _

/-- Local `V`-frame coordinate tuple `c_V(y, x) = V(x - y) ∈ ℝⁿ` of `x` centered at `y`. -/
def toFrameCoords (V : Matrix (Fin n) (Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (V *ᵥ (x - y).ofLp)

/-- Unfolding of `toFrameCoords`. -/
theorem toFrameCoords_def (V : Matrix (Fin n) (Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    toFrameCoords V y x = WithLp.toLp 2 (V *ᵥ (x - y).ofLp) := by
  rfl

@[simp, grind =]
theorem toFrameCoords_self (V : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    toFrameCoords V y y = 0 := by
  ext k
  simp [toFrameCoords_def]

/-- The `k`-th coordinate of `toFrameCoords V y x` equals `⟪x - y, frameVec V k⟫_ℝ`. -/
@[simp, grind =]
theorem toFrameCoords_apply (V : Matrix (Fin n) (Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n))
    (k : Fin n) :
    toFrameCoords V y x k = ⟪x - y, frameVec V k⟫_ℝ := by
  simp only [toFrameCoords_def, PiLp.toLp_apply, mulVec, dotProduct, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, frameVec_apply]

/-- The first coordinate of `toFrameCoords V y x` equals `⟪x - y, frameFirstVec V⟫_ℝ` for all
`n : ℕ`. -/
@[simp, grind =]
theorem headCoord_toFrameCoords (V : Matrix (Fin n) (Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    headCoord (toFrameCoords V y x) = ⟪x - y, frameFirstVec V⟫_ℝ := by
  by_cases hn : 0 < n
  · rw [headCoord_apply_of_pos hn, toFrameCoords_apply, frameFirstVec_of_pos hn]
  · simp [headCoord_def, frameFirstVec_def, hn]

@[grind =]
theorem tailCoords_toFrameCoords_apply (V : Matrix (Fin n) (Fin n) ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    tailCoords (toFrameCoords V y x) i = ⟪x - y, frameVec V ⟨i.val + 1, by omega⟩⟫_ℝ := by
  rw [tailCoords_apply, toFrameCoords_apply]

/-- Continuity of `x ↦ toFrameCoords V y x` on `ℝⁿ`. -/
theorem continuous_toFrameCoords (V : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Continuous (toFrameCoords V y) := by
  have hfn : toFrameCoords V y = fun x ↦ (Matrix.toEuclideanLin V) (x - y) := by
    ext x k
    rfl
  rw [hfn]
  exact (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin V)).comp
    (continuous_id.sub continuous_const)

/-- Open coordinate cylinder `Q_r^V(y) = {x | |⟪x - y, V₁⟫| < r ∧ ‖c'_V(y, x)‖ < r}` of radius
`r` centered at `y` in frame `V`. -/
def reifenbergCylinder (V : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | |⟪x - y, frameFirstVec V⟫_ℝ| < r ∧ ‖tailCoords (toFrameCoords V y x)‖ < r}

/-- Unfolding of `reifenbergCylinder`. -/
theorem reifenbergCylinder_def (V : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    reifenbergCylinder V y r =
      {x | |⟪x - y, frameFirstVec V⟫_ℝ| < r ∧ ‖tailCoords (toFrameCoords V y x)‖ < r} := by
  rfl

@[simp, grind =]
theorem mem_reifenbergCylinder {V : Matrix (Fin n) (Fin n) ℝ} {y x : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} :
    x ∈ reifenbergCylinder V y r ↔
      |⟪x - y, frameFirstVec V⟫_ℝ| < r ∧ ‖tailCoords (toFrameCoords V y x)‖ < r :=
  Iff.rfl

/-- Every coordinate cylinder `reifenbergCylinder V y r` is open in `ℝⁿ`. -/
theorem isOpen_reifenbergCylinder (V : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    IsOpen (reifenbergCylinder V y r) := by
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ |⟪x - y, frameFirstVec V⟫_ℝ| :=
    continuous_abs.comp ((continuous_id.sub continuous_const).inner continuous_const)
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ‖tailCoords (toFrameCoords V y x)‖ :=
    continuous_norm.comp ((continuous_tailCoords n).comp (continuous_toFrameCoords V y))
  exact (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)

/-- The center `y` belongs to `reifenbergCylinder V y r` whenever `0 < r`. -/
theorem center_mem_reifenbergCylinder (V : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    y ∈ reifenbergCylinder V y r := by
  simp [hr]

/-- Inner product of two rows of an orthogonal matrix `V ∈ O(n)`. -/
theorem inner_frameVec_of_mem_orthogonalGroup {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    ⟪frameVec V i, frameVec V j⟫_ℝ = if i = j then 1 else 0 := by
  have hVVt : V * Vᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hmul : (V * Vᵀ) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [hVVt]
  rw [Matrix.mul_apply, Matrix.one_apply] at hmul
  rw [PiLp.inner_apply]
  simpa [RCLike.inner_apply, mul_comm] using hmul

/-- Every row vector `frameVec V k` of `V ∈ O(n)` has unit norm. -/
theorem norm_frameVec_of_mem_orthogonalGroup {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (k : Fin n) :
    ‖frameVec V k‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    inner_frameVec_of_mem_orthogonalGroup hV k k]
  simp

/-- Distinct row vectors of `V ∈ O(n)` are orthogonal. -/
theorem inner_frameVec_eq_zero_of_ne {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    ⟪frameVec V i, frameVec V j⟫_ℝ = 0 := by
  rw [inner_frameVec_of_mem_orthogonalGroup hV]
  simp [hij]

/-- For `V ∈ O(n)` and `0 < n`, `frameFirstVec V` is a unit vector. -/
theorem norm_frameFirstVec_of_mem_orthogonalGroup {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hn : 0 < n) :
    ‖frameFirstVec V‖ = 1 := by
  rw [frameFirstVec_of_pos hn]
  exact norm_frameVec_of_mem_orthogonalGroup hV ⟨0, hn⟩

/-- For `V ∈ O(n)` and `0 < n`, `outwardNormalOfFrame V` is a unit vector. -/
theorem norm_outwardNormalOfFrame_of_mem_orthogonalGroup {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hn : 0 < n) :
    ‖outwardNormalOfFrame V‖ = 1 := by
  rw [norm_outwardNormalOfFrame_eq]
  exact norm_frameFirstVec_of_mem_orthogonalGroup hV hn

/-- Orthogonality of `V ∈ O(n)` preserves Euclidean distance: `‖toFrameCoords V y x‖ = ‖x - y‖`. -/
theorem norm_toFrameCoords_of_mem_orthogonalGroup {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    ‖toFrameCoords V y x‖ = ‖x - y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have hVtV : Vᵀ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  let w : Fin n → ℝ := (x - y).ofLp
  calc
    ⟪toFrameCoords V y x, toFrameCoords V y x⟫_ℝ
        = (V *ᵥ w) ⬝ᵥ (V *ᵥ w) := by
          rw [toFrameCoords_def, PiLp.inner_apply, dotProduct]
          simp [w, sq]
    _ = ((w ᵥ* Vᵀ) ᵥ* V) ⬝ᵥ w := by
          rw [Matrix.dotProduct_mulVec]
          conv_lhs => rw [← Matrix.vecMul_transpose V w]
    _ = w ⬝ᵥ w := by rw [Matrix.vecMul_vecMul, hVtV, Matrix.vecMul_one]
    _ = ⟪x - y, x - y⟫_ℝ := by
          rw [PiLp.inner_apply, dotProduct]
          simp [w, sq]

/-- Coordinate-free tangential norm-square identity for `V ∈ O(n)`:
`‖tailCoords (toFrameCoords V y x)‖ ^ 2 = ‖x - y‖ ^ 2 - ⟪x - y, frameFirstVec V⟫_ℝ ^ 2`. -/
theorem norm_sq_tailCoords_toFrameCoords_of_mem_orthogonalGroup {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    ‖tailCoords (toFrameCoords V y x)‖ ^ 2 =
      ‖x - y‖ ^ 2 - ⟪x - y, frameFirstVec V⟫_ℝ ^ 2 := by
  have hsq := norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq (toFrameCoords V y x)
  rw [norm_toFrameCoords_of_mem_orthogonalGroup hV, headCoord_toFrameCoords] at hsq
  linarith

/-- Coordinate-free characterization of `reifenbergCylinder V y r` for `V ∈ O(n)` and `0 < r`:
`Q_r^V(y)` depends on `V` only through `±frameFirstVec V`. -/
theorem mem_reifenbergCylinder_iff_of_mem_orthogonalGroup {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {y x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) :
    x ∈ reifenbergCylinder V y r ↔
      |⟪x - y, frameFirstVec V⟫_ℝ| < r ∧
        ‖x - y‖ ^ 2 - ⟪x - y, frameFirstVec V⟫_ℝ ^ 2 < r ^ 2 := by
  rw [mem_reifenbergCylinder, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
    norm_sq_tailCoords_toFrameCoords_of_mem_orthogonalGroup hV]

/-- For every orthogonal frame `V ∈ O(n)`, the open Euclidean ball `ball y r` is contained in the
coordinate cylinder `reifenbergCylinder V y r`. -/
theorem ball_subset_reifenbergCylinder {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ball y r ⊆ reifenbergCylinder V y r := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  rw [mem_reifenbergCylinder, ← headCoord_toFrameCoords]
  have hnorm : ‖toFrameCoords V y x‖ = ‖x - y‖ :=
    norm_toFrameCoords_of_mem_orthogonalGroup hV y x
  exact ⟨(abs_headCoord_le_norm _).trans_lt (hnorm.trans_lt hx),
    (norm_tailCoords_le _).trans_lt (hnorm.trans_lt hx)⟩

/-- For every orthogonal frame `V ∈ O(n)` and `0 < r`, `reifenbergCylinder V y r` is contained in
`ball y (√2 * r)`. -/
theorem reifenbergCylinder_subset_ball_sqrt_two {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    reifenbergCylinder V y r ⊆ ball y (Real.sqrt 2 * r) := by
  intro x hx
  rw [mem_reifenbergCylinder_iff_of_mem_orthogonalGroup hV hr] at hx
  rw [mem_ball, dist_eq_norm]
  have hpos : 0 < Real.sqrt 2 * r := by positivity
  rw [← sq_lt_sq₀ (norm_nonneg _) hpos.le, mul_pow, Real.sq_sqrt (by norm_num)]
  have hc1 : ⟪x - y, frameFirstVec V⟫_ℝ ^ 2 < r ^ 2 := by
    rw [← sq_abs]
    exact sq_lt_sq₀ (abs_nonneg _) hr.le |>.mpr hx.1
  linarith [hx.2]

end FramesAndCylinders

/-! ### 3. Reifenberg Flat Frames, Domains, Frontier Alignment, and Exterior Duality -/

section ReifenbergFlat

variable {n : ℕ}

/-- A matrix `V` is a `(δ, r)`-Reifenberg flat frame for `U ⊆ ℝⁿ` at `y` if `V ∈ SO(n)` and
`{x ∈ Q_r^V(y) | δ r < ⟪x - y, V₁⟫} ⊆ Q_r^V(y) ∩ U ⊆ {x ∈ Q_r^V(y) | -δ r < ⟪x - y, V₁⟫}`. -/
def IsReifenbergFlatFrame (U : Set (EuclideanSpace ℝ (Fin n))) (δ r : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    {x ∈ reifenbergCylinder V y r | δ * r < ⟪x - y, frameFirstVec V⟫_ℝ} ⊆
      reifenbergCylinder V y r ∩ U ∧
    reifenbergCylinder V y r ∩ U ⊆
      {x ∈ reifenbergCylinder V y r | -(δ * r) < ⟪x - y, frameFirstVec V⟫_ℝ}

/-- Unfolding of `IsReifenbergFlatFrame`. -/
theorem isReifenbergFlatFrame_def {U : Set (EuclideanSpace ℝ (Fin n))} {δ r : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin n) (Fin n) ℝ} :
    IsReifenbergFlatFrame U δ r y V ↔
      V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        {x ∈ reifenbergCylinder V y r | δ * r < ⟪x - y, frameFirstVec V⟫_ℝ} ⊆
          reifenbergCylinder V y r ∩ U ∧
        reifenbergCylinder V y r ∩ U ⊆
          {x ∈ reifenbergCylinder V y r | -(δ * r) < ⟪x - y, frameFirstVec V⟫_ℝ} :=
  Iff.rfl

@[simp, grind =]
theorem isReifenbergFlatFrame_iff {U : Set (EuclideanSpace ℝ (Fin n))} {δ r : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin n) (Fin n) ℝ} :
    IsReifenbergFlatFrame U δ r y V ↔
      V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        {x ∈ reifenbergCylinder V y r | δ * r < ⟪x - y, frameFirstVec V⟫_ℝ} ⊆
          reifenbergCylinder V y r ∩ U ∧
        reifenbergCylinder V y r ∩ U ⊆
          {x ∈ reifenbergCylinder V y r | -(δ * r) < ⟪x - y, frameFirstVec V⟫_ℝ} :=
  Iff.rfl

namespace IsReifenbergFlatFrame

variable {U : Set (EuclideanSpace ℝ (Fin n))} {δ r : ℝ}
  {y : EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin n) (Fin n) ℝ}

/-- Membership of `V` in `SO(n)`. -/
theorem mem_specialOrthogonalGroup (h : IsReifenbergFlatFrame U δ r y V) :
    V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  h.1

/-- Membership of `V` in `O(n)`. -/
theorem mem_orthogonalGroup (h : IsReifenbergFlatFrame U δ r y V) :
    V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp h.1).1

/-- Unit determinant `V.det = 1`. -/
theorem det_eq_one (h : IsReifenbergFlatFrame U δ r y V) : V.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp h.1).2

/-- Unit norm of `frameFirstVec V` when `0 < n`. -/
theorem norm_frameFirstVec (h : IsReifenbergFlatFrame U δ r y V) (hn : 0 < n) :
    ‖frameFirstVec V‖ = 1 :=
  norm_frameFirstVec_of_mem_orthogonalGroup h.mem_orthogonalGroup hn

/-- Unit norm of `outwardNormalOfFrame V` when `0 < n`. -/
theorem norm_outwardNormalOfFrame (h : IsReifenbergFlatFrame U δ r y V) (hn : 0 < n) :
    ‖outwardNormalOfFrame V‖ = 1 :=
  norm_outwardNormalOfFrame_of_mem_orthogonalGroup h.mem_orthogonalGroup hn

/-- Lower cylinder inclusion `{x ∈ Q_r^V(y) | δ r < ⟪x - y, V₁⟫} ⊆ Q_r^V(y) ∩ U`. -/
theorem lower_subset (h : IsReifenbergFlatFrame U δ r y V) :
    {x ∈ reifenbergCylinder V y r | δ * r < ⟪x - y, frameFirstVec V⟫_ℝ} ⊆
      reifenbergCylinder V y r ∩ U :=
  h.2.1

/-- Upper cylinder inclusion `Q_r^V(y) ∩ U ⊆ {x ∈ Q_r^V(y) | -δ r < ⟪x - y, V₁⟫}`. -/
theorem upper_subset (h : IsReifenbergFlatFrame U δ r y V) :
    reifenbergCylinder V y r ∩ U ⊆
      {x ∈ reifenbergCylinder V y r | -(δ * r) < ⟪x - y, frameFirstVec V⟫_ℝ} :=
  h.2.2

/-- Every point `x ∈ Q_r^V(y)` with `δ * r < ⟪x - y, V₁⟫` lies in `U`. -/
theorem mem_of_lt (h : IsReifenbergFlatFrame U δ r y V) {x : EuclideanSpace ℝ (Fin n)}
    (hxQ : x ∈ reifenbergCylinder V y r) (hlt : δ * r < ⟪x - y, frameFirstVec V⟫_ℝ) :
    x ∈ U :=
  (h.lower_subset ⟨hxQ, hlt⟩).2

/-- Every point `x ∈ Q_r^V(y) ∩ U` satisfies `-(δ * r) < ⟪x - y, V₁⟫`. -/
theorem lt_of_mem (h : IsReifenbergFlatFrame U δ r y V) {x : EuclideanSpace ℝ (Fin n)}
    (hxQ : x ∈ reifenbergCylinder V y r) (hxU : x ∈ U) :
    -(δ * r) < ⟪x - y, frameFirstVec V⟫_ℝ :=
  (h.upper_subset ⟨hxQ, hxU⟩).2

/-- Every point `x ∈ Q_r^V(y)` with `⟪x - y, V₁⟫ ≤ -(δ * r)` lies outside `U`. -/
theorem notMem_of_le (h : IsReifenbergFlatFrame U δ r y V) {x : EuclideanSpace ℝ (Fin n)}
    (hxQ : x ∈ reifenbergCylinder V y r) (hle : ⟪x - y, frameFirstVec V⟫_ℝ ≤ -(δ * r)) :
    x ∉ U :=
  fun hxU ↦ not_lt_of_ge hle (h.lt_of_mem hxQ hxU)

/-- Monotonicity of `IsReifenbergFlatFrame` in `δ` when `0 ≤ r`. -/
theorem mono_delta {δ' : ℝ} (h : IsReifenbergFlatFrame U δ r y V) (hδ : δ ≤ δ') (hr : 0 ≤ r) :
    IsReifenbergFlatFrame U δ' r y V := by
  refine ⟨h.1, fun x hx ↦ ⟨hx.1, h.mem_of_lt hx.1 ?_⟩, fun x hx ↦ ⟨hx.1, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hδ hr).trans_lt hx.2
  · exact (neg_le_neg (mul_le_mul_of_nonneg_right hδ hr)).trans_lt (h.lt_of_mem hx.1 hx.2)

/-- Frontier slab trapping: every frontier point `z ∈ frontier U ∩ reifenbergCylinder V y r`
satisfies `|⟪z - y, frameFirstVec V⟫_ℝ| ≤ δ * r`. -/
theorem abs_inner_le_of_mem_frontier (h : IsReifenbergFlatFrame U δ r y V)
    {z : EuclideanSpace ℝ (Fin n)} (hzf : z ∈ frontier U) (hzQ : z ∈ reifenbergCylinder V y r) :
    |⟪z - y, frameFirstVec V⟫_ℝ| ≤ δ * r := by
  rw [abs_le]
  constructor
  · by_contra! hlt
    let O : Set (EuclideanSpace ℝ (Fin n)) :=
      reifenbergCylinder V y r ∩ {x | ⟪x - y, frameFirstVec V⟫_ℝ < -(δ * r)}
    have hO_open : IsOpen O :=
      (isOpen_reifenbergCylinder V y r).inter
        (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
    have hO_disj : Disjoint O U :=
      Set.disjoint_left.mpr fun x hxO hxU ↦
        (h.notMem_of_le hxO.1 hxO.2.le) hxU
    exact (hO_disj.closure_right hO_open).le_bot ⟨⟨hzQ, hlt⟩, hzf.1⟩
  · by_contra! hgt
    let O : Set (EuclideanSpace ℝ (Fin n)) :=
      reifenbergCylinder V y r ∩ {x | δ * r < ⟪x - y, frameFirstVec V⟫_ℝ}
    have hO_open : IsOpen O :=
      (isOpen_reifenbergCylinder V y r).inter
        (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
    have hO_sub : O ⊆ U := fun x hx ↦ h.mem_of_lt hx.1 hx.2
    have hz_int : z ∈ interior U := mem_interior.mpr ⟨O, hO_sub, hO_open, ⟨hzQ, hgt⟩⟩
    exact hzf.2 hz_int

end IsReifenbergFlatFrame

/-- A subset `U ⊆ ℝⁿ` is a `(δ, R)`-Reifenberg flat domain if `0 < δ < 1`, `0 < R`, and for every
`y ∈ frontier U` and `r ∈ (0, R]` there exists an oriented frame `V ∈ SO(n)` satisfying
`IsReifenbergFlatFrame U δ r y V`. -/
def IsReifenbergFlatDomain (U : Set (EuclideanSpace ℝ (Fin n))) (δ R : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ 0 < R ∧
    ∀ y ∈ frontier U, ∀ r ∈ Ioc 0 R, ∃ V, IsReifenbergFlatFrame U δ r y V

/-- Unfolding of `IsReifenbergFlatDomain`. -/
theorem isReifenbergFlatDomain_def {U : Set (EuclideanSpace ℝ (Fin n))} {δ R : ℝ} :
    IsReifenbergFlatDomain U δ R ↔
      0 < δ ∧ δ < 1 ∧ 0 < R ∧
        ∀ y ∈ frontier U, ∀ r ∈ Ioc 0 R, ∃ V, IsReifenbergFlatFrame U δ r y V :=
  Iff.rfl

@[simp, grind =]
theorem isReifenbergFlatDomain_iff {U : Set (EuclideanSpace ℝ (Fin n))} {δ R : ℝ} :
    IsReifenbergFlatDomain U δ R ↔
      0 < δ ∧ δ < 1 ∧ 0 < R ∧
        ∀ y ∈ frontier U, ∀ r ∈ Ioc 0 R, ∃ V, IsReifenbergFlatFrame U δ r y V :=
  Iff.rfl

namespace IsReifenbergFlatDomain

variable {U : Set (EuclideanSpace ℝ (Fin n))} {δ R : ℝ}

/-- Positivity `0 < δ`. -/
theorem delta_pos (h : IsReifenbergFlatDomain U δ R) : 0 < δ :=
  h.1

/-- Upper parameter bound `δ < 1`. -/
theorem delta_lt_one (h : IsReifenbergFlatDomain U δ R) : δ < 1 :=
  h.2.1

/-- Positivity `0 < R`. -/
theorem radius_pos (h : IsReifenbergFlatDomain U δ R) : 0 < R :=
  h.2.2.1

/-- Existence of an oriented `(δ, r)`-Reifenberg flat frame at `(y, r)`. -/
theorem exists_frame (h : IsReifenbergFlatDomain U δ R) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ frontier U) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, IsReifenbergFlatFrame U δ r y V := by
  obtain ⟨V, hV⟩ := h.2.2.2 y hy r hr
  exact ⟨V, hV.mem_specialOrthogonalGroup, hV⟩

/-- Monotonicity of `(δ, R)`-Reifenberg flatness in `δ` (increasing) and `R` (decreasing). -/
theorem mono {δ' R' : ℝ} (h : IsReifenbergFlatDomain U δ R) (hδ : δ ≤ δ') (hδ' : δ' < 1)
    (hR'0 : 0 < R') (hR : R' ≤ R) :
    IsReifenbergFlatDomain U δ' R' := by
  refine ⟨h.delta_pos.trans_le hδ, hδ', hR'0, fun y hy r hr ↦ ?_⟩
  obtain ⟨V, _, hV⟩ := h.exists_frame hy ⟨hr.1, hr.2.trans hR⟩
  exact ⟨V, hV.mono_delta hδ hr.1.le⟩

/-- Translation invariance of `(δ, R)`-Reifenberg flatness. -/
theorem image_add_left (h : IsReifenbergFlatDomain U δ R) (v₀ : EuclideanSpace ℝ (Fin n)) :
    IsReifenbergFlatDomain ((v₀ + ·) '' U) δ R := by
  refine ⟨h.delta_pos, h.delta_lt_one, h.radius_pos, fun y hy r hr ↦ ?_⟩
  let hhomeo : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := (v₀ + ·)
      invFun := fun x ↦ x - v₀
      left_inv := fun x ↦ add_sub_cancel_left v₀ x
      right_inv := fun x ↦ add_sub_cancel v₀ x
      continuous_toFun := continuous_const.add continuous_id
      continuous_invFun := continuous_id.sub continuous_const }
  have hy' : y - v₀ ∈ frontier U := by
    change y ∈ frontier (⇑hhomeo '' U) at hy
    rw [← hhomeo.image_frontier U] at hy
    rcases hy with ⟨z, hz, rfl⟩
    simpa [hhomeo] using hz
  obtain ⟨V, _, hV⟩ := h.exists_frame hy' hr
  refine ⟨V, hV.mem_specialOrthogonalGroup, ?_, ?_⟩
  · intro x hx
    have hsub : (x - v₀) - (y - v₀) = x - y := by abel
    have hx' : x - v₀ ∈ reifenbergCylinder V (y - v₀) r := by
      rw [mem_reifenbergCylinder, toFrameCoords_def, hsub]
      exact hx.1
    have hlt' : δ * r < ⟪(x - v₀) - (y - v₀), frameFirstVec V⟫_ℝ := by
      rw [hsub]; exact hx.2
    exact ⟨hx.1, x - v₀, hV.mem_of_lt hx' hlt', add_sub_cancel v₀ x⟩
  · rintro x ⟨hxQ, z, hzU, rfl⟩
    refine ⟨hxQ, ?_⟩
    have hsub : (v₀ + z) - y = z - (y - v₀) := by abel
    have hzQ : z ∈ reifenbergCylinder V (y - v₀) r := by
      rw [mem_reifenbergCylinder, toFrameCoords_def, ← hsub]
      exact hxQ
    rw [hsub]
    exact hV.lt_of_mem hzQ hzU

/-- Invariance of `(δ, R)`-Reifenberg flatness under special orthogonal rotations `B ∈ SO(n)`. -/
theorem image_specialOrthogonal (h : IsReifenbergFlatDomain U δ R)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    IsReifenbergFlatDomain (Matrix.toEuclideanLin B '' U) δ R := by
  have hBo : B ∈ Matrix.orthogonalGroup (Fin n) ℝ := (Matrix.mem_specialOrthogonalGroup_iff.mp hB).1
  have hBtB : Bᵀ * B = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hBo
  have hBBt : B * Bᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hBo
  let f : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := Matrix.toEuclideanLin B
      invFun := Matrix.toEuclideanLin Bᵀ
      left_inv := fun x ↦ by
        ext k; change (Bᵀ *ᵥ (B *ᵥ x.ofLp)) k = x k
        rw [Matrix.mulVec_mulVec, hBtB, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        ext k; change (B *ᵥ (Bᵀ *ᵥ x.ofLp)) k = x k
        rw [Matrix.mulVec_mulVec, hBBt, Matrix.one_mulVec]
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  refine ⟨h.delta_pos, h.delta_lt_one, h.radius_pos, fun y hy r hr ↦ ?_⟩
  have hy_fr : f.symm y ∈ frontier U := by
    have hfr : frontier (f '' U) = f '' frontier U := (f.image_frontier U).symm
    change y ∈ frontier (f '' U) at hy
    rw [hfr] at hy
    rcases hy with ⟨z, hz, rfl⟩
    simpa using hz
  obtain ⟨V, hVso, hV⟩ := h.exists_frame hy_fr hr
  have hBt_so : Bᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hBo,
      by rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp hB).2]⟩
  let W : Matrix (Fin n) (Fin n) ℝ := V * Bᵀ
  have hWso : W ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := mul_mem hVso hBt_so
  have hcoords : ∀ x : EuclideanSpace ℝ (Fin n),
      toFrameCoords W y x = toFrameCoords V (f.symm y) (f.symm x) := by
    intro x; ext k
    change ((V * Bᵀ) *ᵥ (x - y).ofLp) k = (V *ᵥ (Bᵀ *ᵥ x.ofLp - Bᵀ *ᵥ y.ofLp)) k
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec]; rfl
  have hhead : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪x - y, frameFirstVec W⟫_ℝ = ⟪f.symm x - f.symm y, frameFirstVec V⟫_ℝ := by
    intro x
    rw [← headCoord_toFrameCoords, ← headCoord_toFrameCoords, hcoords]
  have hcyl : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ reifenbergCylinder W y r ↔ f.symm x ∈ reifenbergCylinder V (f.symm y) r := by
    intro x
    simp only [mem_reifenbergCylinder, hhead, hcoords]
  refine ⟨W, hWso, ?_, ?_⟩
  · intro x hx
    refine ⟨hx.1, f.symm x, hV.mem_of_lt ((hcyl x).mp hx.1) (by rw [← hhead]; exact hx.2),
      f.apply_symm_apply x⟩
  · rintro x ⟨hxQ, z, hzU, hzx⟩
    have hfx : f.symm x = z := by
      have hfzx : f z = x := hzx
      rw [← hfzx, f.symm_apply_apply]
    refine ⟨hxQ, ?_⟩
    rw [hhead, hfx]
    have hzQ : z ∈ reifenbergCylinder V (f.symm y) r := by
      rw [← hfx]
      exact (hcyl x).mp hxQ
    exact hV.lt_of_mem hzQ hzU

/-- For `0 < n`, every frontier point of a `(δ, R)`-Reifenberg flat domain `U` is accumulated by
both `interior U` and `(closure U)ᶜ`, so `frontier (closure U) = frontier U`. -/
theorem frontier_closure_eq (h : IsReifenbergFlatDomain U δ R) (hn : 0 < n) :
    frontier (closure U) = frontier U := by
  apply Subset.antisymm frontier_closure_subset
  intro y hy
  refine ⟨by rw [closure_closure]; exact hy.1, fun hy_int ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy_int
  obtain ⟨ε, hε, hball⟩ := hy_int
  let r : ℝ := min R (ε / 2)
  have hr_pos : 0 < r := lt_min h.radius_pos (half_pos hε)
  have hr_mem : r ∈ Ioc 0 R := ⟨hr_pos, min_le_left _ _⟩
  obtain ⟨V, _, hV⟩ := h.exists_frame hy hr_mem
  set t : ℝ := (1 + δ) / 2 * r with ht_def
  have ht_pos : 0 < t := by rw [ht_def]; have := h.delta_pos; positivity
  have ht_lt_r : t < r := by rw [ht_def]; have := h.delta_lt_one; nlinarith
  have ht_gt : δ * r < t := by rw [ht_def]; have := h.delta_lt_one; nlinarith
  let z : EuclideanSpace ℝ (Fin n) := y - t • frameFirstVec V
  have hnorm_v : ‖frameFirstVec V‖ = 1 := hV.norm_frameFirstVec hn
  have hdist_z : dist z y = t := by
    rw [dist_eq_norm, show z - y = -(t • frameFirstVec V) by simp [z], norm_neg, norm_smul,
      Real.norm_eq_abs, hnorm_v, mul_one, abs_of_pos ht_pos]
  have hz_eps : z ∈ ball y ε := by
    rw [mem_ball, hdist_z]
    exact ht_lt_r.trans ((min_le_right R (ε / 2)).trans_lt (half_lt_self hε))
  have hz_Q : z ∈ reifenbergCylinder V y r :=
    ball_subset_reifenbergCylinder hV.mem_orthogonalGroup y r (by rwa [mem_ball, hdist_z])
  let O : Set (EuclideanSpace ℝ (Fin n)) :=
    reifenbergCylinder V y r ∩ {x | ⟪x - y, frameFirstVec V⟫_ℝ < -(δ * r)}
  have hO_open : IsOpen O :=
    (isOpen_reifenbergCylinder V y r).inter
      (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
  have hO_disj : Disjoint O U :=
    Set.disjoint_left.mpr fun x hxO hxU ↦ (hV.notMem_of_le hxO.1 hxO.2.le) hxU
  have hz_O : z ∈ O := by
    refine ⟨hz_Q, show ⟪z - y, frameFirstVec V⟫_ℝ < -(δ * r) from ?_⟩
    have hinner : ⟪z - y, frameFirstVec V⟫_ℝ = -t := by
      rw [show z - y = -(t • frameFirstVec V) by simp [z], inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hnorm_v]
      ring
    linarith
  exact (hO_disj.closure_right hO_open).le_bot ⟨hz_O, hball hz_eps⟩

/-- For `0 < n`, every `(δ, R)`-Reifenberg flat domain satisfies
`frontier (interior U) = frontier U`. -/
theorem frontier_interior_eq (h : IsReifenbergFlatDomain U δ R) (hn : 0 < n) :
    frontier (interior U) = frontier U := by
  apply Subset.antisymm frontier_interior_subset
  intro y hy
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by simpa [interior_interior] using hy.2⟩
  let r : ℝ := min R (ε / 2)
  have hr_pos : 0 < r := lt_min h.radius_pos (half_pos hε)
  have hr_mem : r ∈ Ioc 0 R := ⟨hr_pos, min_le_left _ _⟩
  obtain ⟨V, _, hV⟩ := h.exists_frame hy hr_mem
  set t : ℝ := (1 + δ) / 2 * r with ht_def
  have ht_pos : 0 < t := by rw [ht_def]; have := h.delta_pos; positivity
  have ht_lt_r : t < r := by rw [ht_def]; have := h.delta_lt_one; nlinarith
  have ht_gt : δ * r < t := by rw [ht_def]; have := h.delta_lt_one; nlinarith
  let z : EuclideanSpace ℝ (Fin n) := y + t • frameFirstVec V
  have hnorm_v : ‖frameFirstVec V‖ = 1 := hV.norm_frameFirstVec hn
  have hdist_z : dist y z = t := by
    rw [dist_comm, dist_eq_norm, show z - y = t • frameFirstVec V by simp [z], norm_smul,
      Real.norm_eq_abs, hnorm_v, mul_one, abs_of_pos ht_pos]
  have hz_Q : z ∈ reifenbergCylinder V y r :=
    ball_subset_reifenbergCylinder hV.mem_orthogonalGroup y r
      (by rw [mem_ball, dist_comm, hdist_z]; exact ht_lt_r)
  let O : Set (EuclideanSpace ℝ (Fin n)) :=
    reifenbergCylinder V y r ∩ {x | δ * r < ⟪x - y, frameFirstVec V⟫_ℝ}
  have hO_open : IsOpen O :=
    (isOpen_reifenbergCylinder V y r).inter
      (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
  have hz_O : z ∈ O := by
    refine ⟨hz_Q, show δ * r < ⟪z - y, frameFirstVec V⟫_ℝ from ?_⟩
    have hinner : ⟪z - y, frameFirstVec V⟫_ℝ = t := by
      rw [show z - y = t • frameFirstVec V by simp [z], real_inner_smul_left,
        real_inner_self_eq_norm_sq, hnorm_v]
      ring
    linarith
  refine ⟨z, mem_interior.mpr ⟨O, fun x hx ↦ hV.mem_of_lt hx.1 hx.2, hO_open, hz_O⟩, ?_⟩
  exact hdist_z.trans_lt (ht_lt_r.trans ((min_le_right R (ε / 2)).trans_lt (half_lt_self hε)))

end IsReifenbergFlatDomain

/-- Orientation-preserving involution `diag(-1, -1, 1, ..., 1) ∈ SO(n)` for `2 ≤ n` that flips the
first two coordinate axes while preserving tangential norms. -/
def flipFirstTwoMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val = 0 ∨ i.val = 1 then -1 else 1

/-- Unfolding of `flipFirstTwoMatrix`. -/
theorem flipFirstTwoMatrix_def (n : ℕ) :
    flipFirstTwoMatrix n = Matrix.diagonal fun i : Fin n ↦ if i.val = 0 ∨
      i.val = 1 then -1 else 1 := by
  rfl

/-- For `2 ≤ n`, `flipFirstTwoMatrix n` belongs to `SO(n)`. -/
theorem flipFirstTwoMatrix_mem_specialOrthogonalGroup {n : ℕ} (hn : 2 ≤ n) :
    flipFirstTwoMatrix n ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, flipFirstTwoMatrix_def,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · rw [flipFirstTwoMatrix_def, Matrix.det_diagonal]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; injection h; omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∀ i ∈ (Finset.univ.erase i0).erase i1,
        (if i.val = 0 ∨ i.val = 1 then (-1 : ℝ) else 1) = 1 := by
      intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hi1, hi0'⟩
      rcases Finset.mem_erase.mp hi0' with ⟨hi0, _⟩
      have hne0 : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
      have hne1 : i.val ≠ 1 := fun h1 ↦ hi1 (Fin.ext h1)
      simp [hne0, hne1]
    rw [Finset.prod_eq_one hrest]
    simp [i0, i1]

/-- Multiplying `V` on the left by `flipFirstTwoMatrix n` negates `frameFirstVec V` while keeping
`reifenbergCylinder` unchanged. -/
theorem frameFirstVec_flipFirstTwoMatrix_mul {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    frameFirstVec (flipFirstTwoMatrix n * V) = -frameFirstVec V := by
  by_cases hn : 0 < n
  · ext j
    simp [frameFirstVec_of_pos hn, frameVec_apply, flipFirstTwoMatrix_def, Matrix.diagonal_mul]
  · simp [frameFirstVec_def, hn]

theorem reifenbergCylinder_flipFirstTwoMatrix_mul {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    reifenbergCylinder (flipFirstTwoMatrix n * V) y r = reifenbergCylinder V y r := by
  ext x
  have hnorm : ‖tailCoords (toFrameCoords (flipFirstTwoMatrix n * V) y x)‖ =
      ‖tailCoords (toFrameCoords V y x)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tailCoords_toFrameCoords_apply, tailCoords_toFrameCoords_apply]
    have hfv : frameVec (flipFirstTwoMatrix n * V) ⟨i.val + 1, by omega⟩ =
        if i.val = 0 then -frameVec V ⟨i.val + 1, by omega⟩ else frameVec V ⟨i.val +
          1, by omega⟩ := by
      ext j
      simp only [frameVec_apply, flipFirstTwoMatrix_def, Matrix.diagonal_mul]
      by_cases hi : i.val = 0 <;> simp [hi]
    rw [hfv]
    split_ifs <;> simp
  simp only [mem_reifenbergCylinder, frameFirstVec_flipFirstTwoMatrix_mul, inner_neg_right,
    abs_neg, hnorm]

/-- If `V` is a `(δ, r)`-Reifenberg flat frame for `U` at `y` (`2 ≤ n`, `δ < 1`, `0 < r`), then
`flipFirstTwoMatrix n * V` is a `(δ, r)`-Reifenberg flat frame for `(closure U)ᶜ` at `y`. -/
theorem IsReifenbergFlatFrame.compl_closure {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {δ r : ℝ} {y : EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsReifenbergFlatFrame U δ r y V) (hn : 2 ≤ n) (hδ1 : δ < 1) (hr : 0 < r) :
    IsReifenbergFlatFrame (closure U)ᶜ δ r y (flipFirstTwoMatrix n * V) := by
  have hn0 : 0 < n := by omega
  refine ⟨mul_mem (flipFirstTwoMatrix_mem_specialOrthogonalGroup hn) hV.mem_specialOrthogonalGroup,
    ?_, ?_⟩
  · rintro x ⟨hx1, hx2⟩
    rw [reifenbergCylinder_flipFirstTwoMatrix_mul] at hx1 ⊢
    rw [frameFirstVec_flipFirstTwoMatrix_mul, inner_neg_right] at hx2
    refine ⟨hx1, ?_⟩
    let O : Set (EuclideanSpace ℝ (Fin n)) :=
      reifenbergCylinder V y r ∩ {z | ⟪z - y, frameFirstVec V⟫_ℝ < -(δ * r)}
    have hO_open : IsOpen O :=
      (isOpen_reifenbergCylinder V y r).inter
        (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
    have hO_disj : Disjoint O U :=
      Set.disjoint_left.mpr fun z hzO hzU ↦ (hV.notMem_of_le hzO.1 hzO.2.le) hzU
    have hxO : x ∈ O := ⟨hx1, show ⟪x - y, frameFirstVec V⟫_ℝ < -(δ * r) by linarith [hx2]⟩
    exact fun hxcl ↦ (hO_disj.closure_right hO_open).le_bot ⟨hxO, hxcl⟩
  · rintro x ⟨hxQ, hx_ncl⟩
    rw [reifenbergCylinder_flipFirstTwoMatrix_mul] at hxQ ⊢
    refine ⟨hxQ, ?_⟩
    rw [frameFirstVec_flipFirstTwoMatrix_mul, inner_neg_right]
    by_contra! hle
    have hge : δ * r ≤ ⟪x - y, frameFirstVec V⟫_ℝ := by linarith
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact hx_ncl (subset_closure (hV.mem_of_lt hxQ hgt))
    · apply hx_ncl
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hgap : 0 < r - δ * r := by nlinarith
      let η : ℝ := min ((r - δ * r) / 2) (ε / 2)
      have hη_pos : 0 < η := lt_min (half_pos hgap) (half_pos hε)
      have hη_lt1 : η < r - δ * r := (min_le_left _ _).trans_lt (half_lt_self hgap)
      have hη_lt2 : η < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      let z : EuclideanSpace ℝ (Fin n) := x + η • frameFirstVec V
      have hnorm_v : ‖frameFirstVec V‖ = 1 := hV.norm_frameFirstVec hn0
      have hz_inner : ⟪z - y, frameFirstVec V⟫_ℝ = δ * r + η := by
        have hsub : z - y = (x - y) + η • frameFirstVec V := by simp [z]; abel
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_v, ← heq]
        ring
      have hz_tail : tailCoords (toFrameCoords V y z) = tailCoords (toFrameCoords V y x) := by
        ext i
        rw [tailCoords_toFrameCoords_apply, tailCoords_toFrameCoords_apply]
        have hsub : z - y = (x - y) + η • frameFirstVec V := by simp [z]; abel
        rw [hsub, inner_add_left, real_inner_smul_left, frameFirstVec_of_pos hn0]
        have horth := inner_frameVec_eq_zero_of_ne hV.mem_orthogonalGroup
          (i := ⟨0, hn0⟩) (j := ⟨i.val + 1, by omega⟩) (by intro h; injection h; omega)
        rw [horth, mul_zero, add_zero]
      have hz_Q : z ∈ reifenbergCylinder V y r := by
        rw [mem_reifenbergCylinder, hz_inner, hz_tail]
        refine ⟨abs_lt.mpr ⟨?_, by linarith⟩, hxQ.2⟩
        have h2 : |⟪x - y, frameFirstVec V⟫_ℝ| < r := hxQ.1
        rw [← heq] at h2
        have : -r < δ * r := (abs_lt.mp h2).1
        linarith
      refine ⟨z, hV.mem_of_lt hz_Q (by linarith [hz_inner]), ?_⟩
      rw [dist_comm, dist_eq_norm, show z - x = η • frameFirstVec V by simp [z], norm_smul,
        Real.norm_eq_abs, hnorm_v, mul_one, abs_of_pos hη_pos]
      exact hη_lt2

/-- Exterior-closure duality (`2 ≤ n`): if `U ⊆ ℝⁿ` is a `(δ, R)`-Reifenberg flat domain, then
`(closure U)ᶜ = ℝⁿ \ closure U` is also a `(δ, R)`-Reifenberg flat domain. -/
theorem IsReifenbergFlatDomain.compl_closure {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {δ R : ℝ} (h : IsReifenbergFlatDomain U δ R) (hn : 2 ≤ n) :
    IsReifenbergFlatDomain (closure U)ᶜ δ R := by
  refine ⟨h.delta_pos, h.delta_lt_one, h.radius_pos, fun y hy r hr ↦ ?_⟩
  rw [frontier_compl] at hy
  obtain ⟨V, _, hV⟩ := h.exists_frame (frontier_closure_subset hy) hr
  exact ⟨flipFirstTwoMatrix n * V, hV.compl_closure hn h.delta_lt_one hr.1⟩

end ReifenbergFlat

/-! ### 4. Positive Half-Space Witnesses and Quadrant-Wedge Counterexample -/

section Benchmarks

variable {n : ℕ}

/-- The empty set `∅ ⊆ ℝⁿ` is `(δ, R)`-Reifenberg flat whenever `0 < δ < 1` and `0 < R`. -/
theorem isReifenbergFlatDomain_empty {δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) :
    IsReifenbergFlatDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) δ R :=
  ⟨hδ0, hδ1, hR, by simp⟩

/-- The ambient space `univ ⊆ ℝⁿ` is `(δ, R)`-Reifenberg flat whenever `0 < δ < 1` and `0 < R`. -/
theorem isReifenbergFlatDomain_univ {δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) :
    IsReifenbergFlatDomain (univ : Set (EuclideanSpace ℝ (Fin n))) δ R :=
  ⟨hδ0, hδ1, hR, by simp⟩

/-- Open upper half-space `{x ∈ ℝⁿ | a < headCoord x}` along the first coordinate. -/
def upperHalfSpaceFirst (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | a < headCoord x}

/-- Unfolding of `upperHalfSpaceFirst`. -/
theorem upperHalfSpaceFirst_def (n : ℕ) (a : ℝ) :
    upperHalfSpaceFirst n a = {x | a < headCoord x} := by
  rfl

@[simp, grind =]
theorem mem_upperHalfSpaceFirst {a : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ upperHalfSpaceFirst n a ↔ a < headCoord x :=
  Iff.rfl

/-- Open lower half-space `{x ∈ ℝⁿ | headCoord x < a}` along the first coordinate. -/
def lowerHalfSpaceFirst (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | headCoord x < a}

/-- Unfolding of `lowerHalfSpaceFirst`. -/
theorem lowerHalfSpaceFirst_def (n : ℕ) (a : ℝ) :
    lowerHalfSpaceFirst n a = {x | headCoord x < a} := by
  rfl

@[simp, grind =]
theorem mem_lowerHalfSpaceFirst {a : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lowerHalfSpaceFirst n a ↔ headCoord x < a :=
  Iff.rfl

/-- Openness of `upperHalfSpaceFirst n a`. -/
theorem isOpen_upperHalfSpaceFirst (n : ℕ) (a : ℝ) : IsOpen (upperHalfSpaceFirst n a) :=
  isOpen_lt continuous_const (continuous_headCoord n)

/-- Openness of `lowerHalfSpaceFirst n a`. -/
theorem isOpen_lowerHalfSpaceFirst (n : ℕ) (a : ℝ) : IsOpen (lowerHalfSpaceFirst n a) :=
  isOpen_lt (continuous_headCoord n) continuous_const

/-- For `0 < n`, `closure (upperHalfSpaceFirst n a) = {x | a ≤ headCoord x}`. -/
theorem closure_upperHalfSpaceFirst (hn : 0 < n) (a : ℝ) :
    closure (upperHalfSpaceFirst n a) = {x | a ≤ headCoord x} := by
  apply Subset.antisymm
  · exact isClosed_le continuous_const (continuous_headCoord n) |>.closure_subset_iff.mpr
      fun x hx ↦ le_of_lt hx
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    refine ⟨x + (ε / 2) • e0, ?_, ?_⟩
    · rw [mem_upperHalfSpaceFirst, headCoord_add, headCoord_smul, headCoord_apply_of_pos hn e0]
      have he00 : e0 ⟨0, hn⟩ = 1 := by simp [e0]
      rw [he00, mul_one]
      have hx' : a ≤ headCoord x := hx
      linarith
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have he0 : ‖e0‖ = 1 := by simp [e0]
      rw [he0, mul_one, abs_of_pos (half_pos hε)]
      exact half_lt_self hε

/-- For `0 < n`, `frontier (upperHalfSpaceFirst n a) = {x | headCoord x = a}`. -/
theorem frontier_upperHalfSpaceFirst (hn : 0 < n) (a : ℝ) :
    frontier (upperHalfSpaceFirst n a) = {x | headCoord x = a} := by
  rw [frontier, closure_upperHalfSpaceFirst hn, (isOpen_upperHalfSpaceFirst n a).interior_eq]
  ext x
  simp only [mem_sdiff, mem_upperHalfSpaceFirst, mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- For `0 < n`, the identity matrix `1 ∈ SO(n)` is a `(δ, r)`-Reifenberg flat frame for
`upperHalfSpaceFirst n a` at every `y ∈ frontier (upperHalfSpaceFirst n a)` (`0 ≤ δ`, `0 ≤ r`). -/
theorem isReifenbergFlatFrame_upperHalfSpaceFirst (hn : 0 < n) {a δ r : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ frontier (upperHalfSpaceFirst n a)) :
    IsReifenbergFlatFrame (upperHalfSpaceFirst n a) δ r y 1 := by
  rw [frontier_upperHalfSpaceFirst hn] at hy
  have hy0 : y ⟨0, hn⟩ = a := by simpa [hn] using hy
  have h1so : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    one_mem _
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪x - y, frameFirstVec (1 : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ = headCoord x - a := by
    intro x
    rw [frameFirstVec_one hn, PiLp.inner_apply]
    simp [PiLp.single_apply, headCoord_apply_of_pos hn, hy0]
  refine ⟨h1so, fun x hx ↦ ⟨hx.1, ?_⟩, fun x hx ↦ ⟨hx.1, ?_⟩⟩
  · rw [mem_upperHalfSpaceFirst]
    have hlt := hx.2
    rw [hinner] at hlt
    have : 0 ≤ δ * r := mul_nonneg hδ hr
    linarith
  · rw [hinner]
    have hx' : a < headCoord x := hx.2
    have : 0 ≤ δ * r := mul_nonneg hδ hr
    linarith

/-- For `0 < n`, `0 < δ < 1`, and `0 < R`, `upperHalfSpaceFirst n a` is a `(δ, R)`-Reifenberg flat
domain. -/
theorem isReifenbergFlatDomain_upperHalfSpaceFirst (hn : 0 < n) (a : ℝ) {δ R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) :
    IsReifenbergFlatDomain (upperHalfSpaceFirst n a) δ R :=
  ⟨hδ0, hδ1, hR, fun y hy r hr ↦
    ⟨1, isReifenbergFlatFrame_upperHalfSpaceFirst hn hδ0.le hr.1.le (y := y) (r := r) hy⟩⟩

/-- For `2 ≤ n`, `0 < δ < 1`, and `0 < R`, `lowerHalfSpaceFirst n a` is a `(δ, R)`-Reifenberg flat
domain. -/
theorem isReifenbergFlatDomain_lowerHalfSpaceFirst (hn : 2 ≤ n) (a : ℝ) {δ R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) :
    IsReifenbergFlatDomain (lowerHalfSpaceFirst n a) δ R := by
  have heq : lowerHalfSpaceFirst n a = (closure (upperHalfSpaceFirst n a))ᶜ := by
    rw [closure_upperHalfSpaceFirst (by omega : 0 < n)]
    ext x
    simp [not_le]
  rw [heq]
  exact (isReifenbergFlatDomain_upperHalfSpaceFirst (by omega) a hδ0 hδ1 hR).compl_closure hn

/-- Orthogonal quadrant wedge `{x ∈ ℝⁿ | 0 < x₀ ∧ 0 < x₁}` (`2 ≤ n`). -/
def quadrantWedge (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < headCoord x ∧ 0 < headCoord (tailCoords x)}

/-- Unfolding of `quadrantWedge`. -/
theorem quadrantWedge_def (n : ℕ) :
    quadrantWedge n = {x | 0 < headCoord x ∧ 0 < headCoord (tailCoords x)} := by
  rfl

@[simp, grind =]
theorem mem_quadrantWedge {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ quadrantWedge n ↔ 0 < headCoord x ∧ 0 < headCoord (tailCoords x) :=
  Iff.rfl

/-- Openness of `quadrantWedge n`. -/
theorem isOpen_quadrantWedge (n : ℕ) : IsOpen (quadrantWedge n) :=
  (isOpen_lt continuous_const (continuous_headCoord n)).inter
    (isOpen_lt continuous_const ((continuous_headCoord (n - 1)).comp (continuous_tailCoords n)))

/-- For `2 ≤ n`, the origin `0 ∈ ℝⁿ` belongs to `frontier (quadrantWedge n)`. -/
theorem zero_mem_frontier_quadrantWedge (hn : 2 ≤ n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier (quadrantWedge n) := by
  rw [frontier, (isOpen_quadrantWedge n).interior_eq]
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by simp⟩
  let u : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, by omega⟩ 1 + EuclideanSpace.single ⟨1, by omega⟩ 1
  have hu_norm : ‖u‖ ≤ 2 := by
    calc
      ‖u‖ ≤ ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ +
            ‖EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)‖ := norm_add_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  let t : ℝ := ε / 4
  have ht : 0 < t := by positivity
  refine ⟨t • u, ?_, ?_⟩
  · rw [mem_quadrantWedge]
    have h0 : headCoord (t • u) = t := by
      rw [headCoord_smul, headCoord_apply_of_pos (by omega)]
      simp [u]
    have h1 : headCoord (tailCoords (t • u)) = t := by
      rw [tailCoords_smul, headCoord_smul, headCoord_apply_of_pos (by omega), tailCoords_apply]
      simp [u]
    exact ⟨by rw [h0]; exact ht, by rw [h1]; exact ht⟩
  · rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc
      t * ‖u‖ ≤ (ε / 4) * 2 := mul_le_mul_of_nonneg_left hu_norm ht.le
      _ < ε := by linarith

/-- Sharp corner counterexample: for `2 ≤ n`, `0 < δ ≤ 1 / 4`, and `0 < R`, the orthogonal
quadrant wedge `quadrantWedge n` is NOT a `(δ, R)`-Reifenberg flat domain. -/
theorem not_isReifenbergFlatDomain_quadrantWedge (hn : 2 ≤ n) {δ R : ℝ}
    (hδ : δ ≤ 1 / 4) :
    ¬ IsReifenbergFlatDomain (quadrantWedge n) δ R := by
  intro hW
  have hR : 0 < R := hW.radius_pos
  obtain ⟨V, _, hV⟩ := hW.exists_frame (zero_mem_frontier_quadrantWedge hn) ⟨hR, le_rfl⟩
  let v : EuclideanSpace ℝ (Fin n) := frameFirstVec V
  have hv_norm : ‖v‖ = 1 := hV.norm_frameFirstVec (by omega)
  -- Step 1: testing `(R / 2) • v` shows `v₀ > 0` and `v₁ > 0`.
  have hv_mem : (R / 2) • v ∈ quadrantWedge n := by
    have hball : (R / 2) • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hv_norm, mul_one,
        abs_of_pos (half_pos hR)]
      linarith
    refine hV.mem_of_lt (ball_subset_reifenbergCylinder hV.mem_orthogonalGroup 0 R hball) ?_
    have : ⟪(R / 2) • v - 0, v⟫_ℝ = R / 2 := by
      rw [sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm]
      ring
    rw [this]
    nlinarith
  rw [mem_quadrantWedge, headCoord_smul, tailCoords_smul, headCoord_smul] at hv_mem
  have hv0_pos : 0 < v ⟨0, by omega⟩ := by
    have h := hv_mem.1
    rw [headCoord_apply_of_pos (by omega)] at h
    nlinarith
  have hv1_pos : 0 < v ⟨1, by omega⟩ := by
    have h := hv_mem.2
    rw [headCoord_apply_of_pos (by omega), tailCoords_apply] at h
    nlinarith
  -- Step 2: `(v₀)^2 + (v₁)^2 ≤ ‖v‖^2 = 1`, so `v₀ ≤ 3/4` or `v₁ ≤ 3/4`.
  have hv01_sq : v ⟨0, by omega⟩ ^ 2 + v ⟨1, by omega⟩ ^ 2 ≤ 1 := by
    have hsq := norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq v
    have hsq' := norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq (tailCoords v)
    rw [hv_norm, one_pow, headCoord_apply_of_pos (by omega)] at hsq
    rw [headCoord_apply_of_pos (by omega), tailCoords_apply] at hsq'
    have hnn : 0 ≤ ‖tailCoords (tailCoords v)‖ ^ 2 := sq_nonneg _
    linarith
  have hv_small : v ⟨0, by omega⟩ ≤ 3 / 4 ∨ v ⟨1, by omega⟩ ≤ 3 / 4 := by
    by_contra! hboth
    nlinarith [hboth.1, hboth.2, hv01_sq]
  -- Step 3: test `z = (3/4 * R) • v - (3/5 * R) • e_j` along whichever coordinate is `≤ 3/4`.
  have hcontradict : ∀ (j : Fin n), 0 < v j → v j ≤ 3 / 4 →
      (∀ z ∈ quadrantWedge n, 0 < z j) → False := by
    intro j hvj_pos hvj_le hproj
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have hej_norm : ‖ej‖ = 1 := by simp [ej]
    have hinner_vej : ⟪v, ej⟫_ℝ = v j := by
      rw [PiLp.inner_apply]
      simp [ej, PiLp.single_apply]
    let z : EuclideanSpace ℝ (Fin n) := (3 / 4 * R) • v - (3 / 5 * R) • ej
    have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hR.le, ← real_inner_self_eq_norm_sq]
      calc
        ⟪z, z⟫_ℝ = (3 / 4 * R) ^ 2 * ⟪v, v⟫_ℝ - 2 * (3 / 4 * R) * (3 / 5 * R) * ⟪v, ej⟫_ℝ +
              (3 / 5 * R) ^ 2 * ⟪ej, ej⟫_ℝ := by
            simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_comm v ej]
            ring
        _ = (9 / 16 - 9 / 10 * v j + 9 / 25) * R ^ 2 := by
            rw [real_inner_self_eq_norm_sq, hv_norm, real_inner_self_eq_norm_sq, hej_norm,
              hinner_vej]
            ring
        _ < R ^ 2 := by nlinarith
    have hz_in : z ∈ quadrantWedge n := by
      refine hV.mem_of_lt (ball_subset_reifenbergCylinder hV.mem_orthogonalGroup 0 R hz_ball) ?_
      have hzv : ⟪z - 0, v⟫_ℝ = (3 / 4 - 3 / 5 * v j) * R := by
        rw [sub_zero, show z = (3 / 4 * R) • v - (3 / 5 * R) • ej from rfl, inner_sub_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm,
          real_inner_comm v ej, hinner_vej]
        ring
      rw [hzv]
      nlinarith
    have hzj_pos : 0 < z j := hproj z hz_in
    have hzj_val : z j = (3 / 4 * v j - 3 / 5) * R := by
      simp [z, ej]
      ring
    nlinarith
  rcases hv_small with hv0_le | hv1_le
  · exact hcontradict ⟨0, by omega⟩ hv0_pos hv0_le fun z hz ↦ by
      have h := hz.1; rwa [headCoord_apply_of_pos (by omega)] at h
  · exact hcontradict ⟨1, by omega⟩ hv1_pos hv1_le fun z hz ↦ by
      have h := hz.2; rwa [headCoord_apply_of_pos (by omega), tailCoords_apply] at h

end Benchmarks

end EuclideanGeometry
