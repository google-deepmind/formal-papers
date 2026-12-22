module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Axis-Aligned Hyperrectangles, Weighted Diagonal $L^2$ Extrema, and Longest-Edge Bisection

Foundational geometric and combinatorial primitives for spatial branch-and-bound in
`EuclideanSpace ℝ (Fin D)`:

1. **Axis-aligned hyperrectangles**: `PaperLib.Optimization.Hyperrectangle`, its carrier set
   `PaperLib.Optimization.Hyperrectangle.toSet`, strict non-degeneracy predicate
   `PaperLib.Optimization.Hyperrectangle.IsStrict`, coordinate side lengths
   `PaperLib.Optimization.Hyperrectangle.sideLength`, maximum side length
   `PaperLib.Optimization.Hyperrectangle.maxSideLength`, topological and convex permanence, and
   exact Euclidean diameter `PaperLib.Optimization.Hyperrectangle.diam_toSet_eq_norm`.
2. **Coordinatewise projection, farthest vertex, and weighted diagonal $L^2$ (ARD) extrema**:
   exact scalar interval distance extrema `PaperLib.Optimization.nearCoordGap` and
   `PaperLib.Optimization.farCoordGap`, box projection
   `PaperLib.Optimization.Hyperrectangle.nearestPoint`, farthest box vertex
   `PaperLib.Optimization.Hyperrectangle.farthestVertex`, diagonal inverse scaling
   `PaperLib.Optimization.diagInvScale`, weighted squared distance
   `PaperLib.Optimization.diagScaledDistSq` and weighted distance
   `PaperLib.Optimization.diagScaledDist`, exact box extrema
   `PaperLib.Optimization.Hyperrectangle.minScaledDistSq`,
   `PaperLib.Optimization.Hyperrectangle.maxScaledDistSq`,
   `PaperLib.Optimization.Hyperrectangle.minScaledDist`,
   `PaperLib.Optimization.Hyperrectangle.maxScaledDist`, subset monotonicity, strict separation on
   strict boxes, and uniform Lipschitz range bounds.
3. **Coordinate and longest-edge bisection with exhaustiveness**:
   `PaperLib.Optimization.Hyperrectangle.bisectAt`,
   `PaperLib.Optimization.Hyperrectangle.longestEdgeIndex`,
   `PaperLib.Optimization.Hyperrectangle.longestEdgeBisect`, exact partition and strictness
   preservation, the $D$-step halving bound
   `PaperLib.Optimization.longestEdgeBisect_maxSideLength_le_half`, the geometric decay bounds
   `PaperLib.Optimization.longestEdgeBisect_maxSideLength_le` and
   `PaperLib.Optimization.longestEdgeBisect_diam_le`, and vanishing diameters along every infinite
   longest-edge bisection branch `PaperLib.Optimization.tendsto_diam_longestEdgeBisect`.

## Main declarations

- `PaperLib.Optimization.Hyperrectangle`, `PaperLib.Optimization.Hyperrectangle.toSet`,
  `PaperLib.Optimization.Hyperrectangle.IsStrict`,
  `PaperLib.Optimization.Hyperrectangle.sideLength`,
  `PaperLib.Optimization.Hyperrectangle.maxSideLength`,
  `PaperLib.Optimization.Hyperrectangle.diam_toSet_eq_norm`,
  `PaperLib.Optimization.Hyperrectangle.diam_toSet_le_sqrt_mul_maxSideLength`.
- `PaperLib.Optimization.nearCoordGap`, `PaperLib.Optimization.farCoordGap`,
  `PaperLib.Optimization.Hyperrectangle.nearestPoint`,
  `PaperLib.Optimization.Hyperrectangle.farthestVertex`, `PaperLib.Optimization.diagInvScale`,
  `PaperLib.Optimization.diagScaledDistSq`, `PaperLib.Optimization.diagScaledDist`,
  `PaperLib.Optimization.abs_diagScaledDist_sub_le`,
  `PaperLib.Optimization.Hyperrectangle.minScaledDistSq`,
  `PaperLib.Optimization.Hyperrectangle.maxScaledDistSq`,
  `PaperLib.Optimization.Hyperrectangle.minScaledDist`,
  `PaperLib.Optimization.Hyperrectangle.maxScaledDist`,
  `PaperLib.Optimization.Hyperrectangle.maxScaledDist_sub_minScaledDist_le`,
  `PaperLib.Optimization.Hyperrectangle.maxScaledDistSq_sub_minScaledDistSq_le`.
- `PaperLib.Optimization.Hyperrectangle.bisectAt`,
  `PaperLib.Optimization.Hyperrectangle.longestEdgeIndex`,
  `PaperLib.Optimization.Hyperrectangle.longestEdgeBisect`,
  `PaperLib.Optimization.longestEdgeBisect_maxSideLength_le_half`,
  `PaperLib.Optimization.longestEdgeBisect_maxSideLength_le`,
  `PaperLib.Optimization.longestEdgeBisect_diam_le`,
  `PaperLib.Optimization.tendsto_diam_longestEdgeBisect`.

(A private two-dimensional anisotropic box non-vacuity witness is also proved internally.)

## References

- R. Horst, P. M. Pardalos, and N. V. Thoai, *Introduction to Global Optimization*,
  Springer, 2000, doi:10.1007/978-1-4615-0015-5.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002, doi:10.1007/978-1-4757-3532-1.
- H. S. Ryoo and N. V. Sahinidis, *A branch-and-reduce approach to global optimization*,
  J. Global Optim. **8** (1996), 107–138, doi:10.1007/BF00138689.
- E. M. B. Smith and C. C. Pantelides, *A symbolic reformulation/spatial branch-and-bound
  algorithm for the global optimisation of nonconvex MINLPs*, Comput. Chem. Eng. **23** (1999),
  457–478, doi:10.1016/S0098-1354(98)00286-5.
* Wei-Ting Tang, Akshay Kudva, Calvin Tsay, Joel A. Paulson, *An Efficient Spatial
  Branch-and-Bound Algorithm for Global Optimization of Gaussian Process Posterior Mean
  Functions*, arXiv:2605.00855 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### Axis-Aligned Hyperrectangles -/

section HyperrectangleGeometry

/-- An axis-aligned closed hyperrectangle `[lower, upper]` in `EuclideanSpace ℝ (Fin D)`. -/
@[ext]
structure Hyperrectangle (D : ℕ) where
  /-- Componentwise lower corner of the hyperrectangle. -/
  lower : EuclideanSpace ℝ (Fin D)
  /-- Componentwise upper corner of the hyperrectangle. -/
  upper : EuclideanSpace ℝ (Fin D)
  /-- Componentwise feasibility constraint `lower j ≤ upper j`. -/
  lower_le : ∀ j, lower j ≤ upper j

namespace Hyperrectangle

variable {D : ℕ}

/-- The closed axis-aligned box `{x | ∀ j, B.lower j ≤ x j ∧ x j ≤ B.upper j}` represented by
`B`. -/
def toSet (B : Hyperrectangle D) : Set (EuclideanSpace ℝ (Fin D)) :=
  {x | ∀ j, B.lower j ≤ x j ∧ x j ≤ B.upper j}

theorem toSet_def (B : Hyperrectangle D) :
    B.toSet = {x | ∀ j, B.lower j ≤ x j ∧ x j ≤ B.upper j} := by rfl

@[grind =]
theorem mem_toSet_iff {B : Hyperrectangle D} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ B.toSet ↔ ∀ j, B.lower j ≤ x j ∧ x j ≤ B.upper j := by rfl

/-- The lower corner of a hyperrectangle belongs to `B.toSet`. -/
theorem lower_mem_toSet (B : Hyperrectangle D) : B.lower ∈ B.toSet :=
  fun j ↦ ⟨le_rfl, B.lower_le j⟩

/-- The upper corner of a hyperrectangle belongs to `B.toSet`. -/
theorem upper_mem_toSet (B : Hyperrectangle D) : B.upper ∈ B.toSet :=
  fun j ↦ ⟨B.lower_le j, le_rfl⟩

/-- Every hyperrectangle represents a nonempty subset of `EuclideanSpace ℝ (Fin D)`. -/
theorem nonempty_toSet (B : Hyperrectangle D) : B.toSet.Nonempty := ⟨B.lower, B.lower_mem_toSet⟩

/-- The set `B.toSet` of a hyperrectangle is closed in `EuclideanSpace ℝ (Fin D)`. -/
theorem isClosed_toSet (B : Hyperrectangle D) : IsClosed B.toSet := by
  have heq : B.toSet =
      ⋂ j : Fin D, {x : EuclideanSpace ℝ (Fin D) | B.lower j ≤ x j} ∩
        {x : EuclideanSpace ℝ (Fin D) | x j ≤ B.upper j} := by
    ext x; simp [toSet_def]
  rw [heq]
  exact isClosed_iInter fun j ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)

/-- The set `B.toSet` of a hyperrectangle is convex in `EuclideanSpace ℝ (Fin D)`. -/
theorem convex_toSet (B : Hyperrectangle D) : Convex ℝ B.toSet := by
  intro x hx y hy a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hl : a * B.lower j + b * B.lower j = B.lower j := by rw [← add_mul, hab, one_mul]
  have hu : a * B.upper j + b * B.upper j = B.upper j := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith [(hx j).1, (hy j).1], by nlinarith [(hx j).2, (hy j).2]⟩

/-- The set `B.toSet` of a hyperrectangle is bounded in `EuclideanSpace ℝ (Fin D)`. -/
theorem isBounded_toSet (B : Hyperrectangle D) : Bornology.IsBounded B.toSet := by
  have hb : Bornology.IsBounded (Metric.closedBall B.lower ‖B.upper - B.lower‖) :=
    Metric.isBounded_closedBall
  refine hb.subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hx0 : 0 ≤ x j - B.lower j := sub_nonneg.mpr (hx j).1
  have hxu : x j - B.lower j ≤ B.upper j - B.lower j := sub_le_sub_right (hx j).2 _
  simpa only [PiLp.sub_apply] using pow_le_pow_left₀ hx0 hxu 2

/-- The set `B.toSet` of a hyperrectangle is compact in `EuclideanSpace ℝ (Fin D)`. -/
theorem isCompact_toSet (B : Hyperrectangle D) : IsCompact B.toSet :=
  Metric.isCompact_of_isClosed_isBounded B.isClosed_toSet B.isBounded_toSet

/-- Set inclusion between two hyperrectangles holds iff their corner bounds are nested. -/
theorem toSet_subset_toSet_iff {B₁ B₂ : Hyperrectangle D} :
    B₁.toSet ⊆ B₂.toSet ↔ ∀ j, B₂.lower j ≤ B₁.lower j ∧ B₁.upper j ≤ B₂.upper j :=
  ⟨fun h j ↦ ⟨(h B₁.lower_mem_toSet j).1, (h B₁.upper_mem_toSet j).2⟩,
    fun h _ hx j ↦ ⟨(h j).1.trans (hx j).1, (hx j).2.trans (h j).2⟩⟩

/-- Strict non-degeneracy predicate: every coordinate interval has positive length. -/
def IsStrict (B : Hyperrectangle D) : Prop := ∀ j, B.lower j < B.upper j

theorem isStrict_def (B : Hyperrectangle D) : B.IsStrict ↔ ∀ j, B.lower j < B.upper j := by rfl

@[grind =]
theorem isStrict_iff {B : Hyperrectangle D} : B.IsStrict ↔ ∀ j, B.lower j < B.upper j := by rfl

/-- Coordinate side length `B.upper j - B.lower j` along axis `j`. -/
def sideLength (B : Hyperrectangle D) (j : Fin D) : ℝ := B.upper j - B.lower j

theorem sideLength_def (B : Hyperrectangle D) (j : Fin D) :
    B.sideLength j = B.upper j - B.lower j := by rfl

/-- Every coordinate side length of a hyperrectangle is nonnegative. -/
theorem sideLength_nonneg (B : Hyperrectangle D) (j : Fin D) : 0 ≤ B.sideLength j :=
  sub_nonneg.mpr (B.lower_le j)

/-- Every coordinate side length of a strict hyperrectangle is strictly positive. -/
theorem sideLength_pos_of_isStrict {B : Hyperrectangle D} (hB : B.IsStrict) (j : Fin D) :
    0 < B.sideLength j := sub_pos.mpr (hB j)

/-- Maximum coordinate side length of `B`, or `0` when `D = 0`. -/
def maxSideLength (B : Hyperrectangle D) : ℝ :=
  if h : 0 < D then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.sideLength else 0

theorem maxSideLength_def (B : Hyperrectangle D) :
    B.maxSideLength =
      if h : 0 < D then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ B.sideLength else 0 := by rfl

/-- The maximum side length of any hyperrectangle is nonnegative. -/
theorem maxSideLength_nonneg (B : Hyperrectangle D) : 0 ≤ B.maxSideLength := by
  rw [maxSideLength_def]
  split_ifs with h
  · exact (B.sideLength_nonneg ⟨0, h⟩).trans
      (Finset.le_sup' (f := B.sideLength) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every coordinate side length is bounded above by `B.maxSideLength`. -/
theorem sideLength_le_maxSideLength (B : Hyperrectangle D) (j : Fin D) :
    B.sideLength j ≤ B.maxSideLength := by
  have hD : 0 < D := Fin.pos j
  rw [maxSideLength_def]; simp only [hD, ↓reduceDIte]
  exact Finset.le_sup' (f := B.sideLength) (Finset.mem_univ j)

/-- In positive dimension `0 < D`, some coordinate attains `B.maxSideLength`. -/
theorem exists_sideLength_eq_maxSideLength (B : Hyperrectangle D) (hD : 0 < D) :
    ∃ j : Fin D, B.sideLength j = B.maxSideLength := by
  rw [maxSideLength_def]; simp only [hD, ↓reduceDIte]
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) ⟨⟨0, hD⟩, Finset.mem_univ _⟩ B.sideLength
  exact ⟨j, hj.symm⟩

/-- Maximum side length is monotone under hyperrectangle inclusion. -/
theorem maxSideLength_mono {B₁ B₂ : Hyperrectangle D} (h : B₁.toSet ⊆ B₂.toSet) :
    B₁.maxSideLength ≤ B₂.maxSideLength := by
  have hsub := toSet_subset_toSet_iff.mp h
  rw [maxSideLength_def, maxSideLength_def]
  split_ifs with hD
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hside : B₁.sideLength j ≤ B₂.sideLength j := by
      simp only [sideLength_def]; linarith [(hsub j).1, (hsub j).2]
    exact hside.trans (Finset.le_sup' (f := B₂.sideLength) (Finset.mem_univ j))
  · exact le_rfl

/-- The exact Euclidean diameter of `B.toSet` equals the diagonal norm `‖B.upper - B.lower‖`. -/
theorem diam_toSet_eq_norm (B : Hyperrectangle D) :
    Metric.diam B.toSet = ‖B.upper - B.lower‖ := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (norm_nonneg _) fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have habs : |x j - y j| ≤ B.upper j - B.lower j := abs_le.mpr
      ⟨by linarith [(hx j).1, (hy j).2], by linarith [(hx j).2, (hy j).1]⟩
    simpa only [PiLp.sub_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  · rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem B.isBounded_toSet B.upper_mem_toSet B.lower_mem_toSet

/-- The Euclidean diameter of `B.toSet` is at most `√D * B.maxSideLength`. -/
theorem diam_toSet_le_sqrt_mul_maxSideLength (B : Hyperrectangle D) :
    Metric.diam B.toSet ≤ Real.sqrt D * B.maxSideLength := by
  rw [diam_toSet_eq_norm]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) B.maxSideLength_nonneg)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
  calc
    ∑ j : Fin D, (B.upper - B.lower) j ^ 2
      ≤ ∑ _j : Fin D, B.maxSideLength ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        simpa only [PiLp.sub_apply, ← sideLength_def] using
          pow_le_pow_left₀ (B.sideLength_nonneg j) (B.sideLength_le_maxSideLength j) 2
    _ = (D : ℝ) * B.maxSideLength ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

end Hyperrectangle

end HyperrectangleGeometry

/-! ### Coordinate Projection, Farthest Vertex, and Weighted Diagonal $L^2$ Extrema -/

section WeightedDistance

/-- Minimum distance from a scalar `c` to the closed interval `[lo, hi]`. -/
noncomputable def nearCoordGap (lo hi c : ℝ) : ℝ :=
  if c < lo then lo - c else if hi < c then c - hi else 0

theorem nearCoordGap_def (lo hi c : ℝ) :
    nearCoordGap lo hi c = if c < lo then lo - c else if hi < c then c - hi else 0 := by rfl

/-- The scalar nearest-coordinate gap `nearCoordGap lo hi c` is nonnegative. -/
theorem nearCoordGap_nonneg (lo hi c : ℝ) : 0 ≤ nearCoordGap lo hi c := by
  rw [nearCoordGap_def]; split_ifs <;> linarith

/-- Every point `x ∈ [lo, hi]` lies at distance at least `nearCoordGap lo hi c` from `c`. -/
theorem nearCoordGap_le_abs_sub {lo hi c x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    nearCoordGap lo hi c ≤ |x - c| := by
  rw [nearCoordGap_def]
  split_ifs with h₁ h₂
  · rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  · rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
  · exact abs_nonneg _

/-- Maximum distance from a scalar `c` to the closed interval `[lo, hi]`. -/
def farCoordGap (lo hi c : ℝ) : ℝ := max |lo - c| |hi - c|

theorem farCoordGap_def (lo hi c : ℝ) : farCoordGap lo hi c = max |lo - c| |hi - c| := by rfl

/-- The scalar farthest-coordinate gap `farCoordGap lo hi c` is nonnegative. -/
theorem farCoordGap_nonneg (lo hi c : ℝ) : 0 ≤ farCoordGap lo hi c :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Every point `x ∈ [lo, hi]` lies at distance at most `farCoordGap lo hi c` from `c`. -/
theorem abs_sub_le_farCoordGap {lo hi c x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    |x - c| ≤ farCoordGap lo hi c := by
  rw [farCoordGap_def, abs_le]
  exact ⟨by linarith [hx.1, neg_le_abs (lo - c), le_max_left |lo - c| |hi - c|],
    by linarith [hx.2, le_abs_self (hi - c), le_max_right |lo - c| |hi - c|]⟩

/-- For a valid interval `lo ≤ hi`, `nearCoordGap lo hi c ≤ farCoordGap lo hi c`. -/
theorem nearCoordGap_le_farCoordGap {lo hi : ℝ} (h : lo ≤ hi) (c : ℝ) :
    nearCoordGap lo hi c ≤ farCoordGap lo hi c :=
  (nearCoordGap_le_abs_sub (Set.left_mem_Icc.mpr h)).trans
    (abs_sub_le_farCoordGap (Set.left_mem_Icc.mpr h))

/-- On a non-degenerate interval `lo < hi`, `nearCoordGap lo hi c < farCoordGap lo hi c`. -/
theorem nearCoordGap_lt_farCoordGap {lo hi : ℝ} (h : lo < hi) (c : ℝ) :
    nearCoordGap lo hi c < farCoordGap lo hi c := by
  rw [nearCoordGap_def, farCoordGap_def]
  split_ifs with h₁ h₂
  · refine lt_of_lt_of_le ?_ (le_max_right |lo - c| |hi - c|)
    rw [abs_of_pos (by linarith)]; linarith
  · refine lt_of_lt_of_le ?_ (le_max_left |lo - c| |hi - c|)
    rw [abs_of_neg (by linarith)]; linarith
  · push Not at h₁ h₂
    by_cases hmid : c = lo
    · refine lt_of_lt_of_le ?_ (le_max_right |lo - c| |hi - c|)
      rw [hmid, abs_of_pos (by linarith)]; linarith
    · refine lt_of_lt_of_le ?_ (le_max_left |lo - c| |hi - c|)
      exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hmid))

variable {D : ℕ}

/-- Componentwise Euclidean projection of `c` onto the hyperrectangle `B`. -/
def Hyperrectangle.nearestPoint (B : Hyperrectangle D) (c : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j ↦ max (B.lower j) (min (B.upper j) (c j))

theorem Hyperrectangle.nearestPoint_def (B : Hyperrectangle D) (c : EuclideanSpace ℝ (Fin D)) :
    B.nearestPoint c = WithLp.toLp 2 fun j ↦ max (B.lower j) (min (B.upper j) (c j)) := by rfl

@[simp, grind =]
theorem Hyperrectangle.nearestPoint_apply (B : Hyperrectangle D) (c : EuclideanSpace ℝ (Fin D))
    (j : Fin D) :
    B.nearestPoint c j = max (B.lower j) (min (B.upper j) (c j)) := by rfl

/-- The coordinatewise projection `B.nearestPoint c` belongs to `B.toSet`. -/
theorem Hyperrectangle.nearestPoint_mem_toSet (B : Hyperrectangle D)
    (c : EuclideanSpace ℝ (Fin D)) : B.nearestPoint c ∈ B.toSet := fun j ↦ by
  simp only [nearestPoint_apply]
  exact ⟨le_max_left _ _, max_le (B.lower_le j) (min_le_left _ _)⟩

/-- Along each axis `j`, `|B.nearestPoint c j - c j|` equals `nearCoordGap`. -/
theorem Hyperrectangle.abs_nearestPoint_sub_eq_nearCoordGap (B : Hyperrectangle D)
    (c : EuclideanSpace ℝ (Fin D)) (j : Fin D) :
    |B.nearestPoint c j - c j| = nearCoordGap (B.lower j) (B.upper j) (c j) := by
  have hlu := B.lower_le j
  rw [nearestPoint_apply, nearCoordGap_def]
  split_ifs with h₁ h₂
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_pos (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_right hlu, abs_of_neg (by linarith)]; ring
  · push Not at h₁ h₂
    rw [min_eq_right h₂, max_eq_right h₁, sub_self, abs_zero]

/-- Vertex of `B` maximizing coordinatewise distance from `c`. -/
noncomputable def Hyperrectangle.farthestVertex (B : Hyperrectangle D)
    (c : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j ↦ if |B.upper j - c j| ≤ |B.lower j - c j| then B.lower j else B.upper j

theorem Hyperrectangle.farthestVertex_def (B : Hyperrectangle D) (c : EuclideanSpace ℝ (Fin D)) :
    B.farthestVertex c =
      WithLp.toLp 2 fun j ↦
        if |B.upper j - c j| ≤ |B.lower j - c j| then B.lower j else B.upper j := by rfl

@[simp, grind =]
theorem Hyperrectangle.farthestVertex_apply (B : Hyperrectangle D) (c : EuclideanSpace ℝ (Fin D))
    (j : Fin D) :
    B.farthestVertex c j =
      if |B.upper j - c j| ≤ |B.lower j - c j| then B.lower j else B.upper j := by rfl

/-- The farthest vertex `B.farthestVertex c` belongs to `B.toSet`. -/
theorem Hyperrectangle.farthestVertex_mem_toSet (B : Hyperrectangle D)
    (c : EuclideanSpace ℝ (Fin D)) : B.farthestVertex c ∈ B.toSet := fun j ↦ by
  simp only [farthestVertex_apply]
  split_ifs
  · exact ⟨le_rfl, B.lower_le j⟩
  · exact ⟨B.lower_le j, le_rfl⟩

/-- Along each axis `j`, `|B.farthestVertex c j - c j|` equals `farCoordGap`. -/
theorem Hyperrectangle.abs_farthestVertex_sub_eq_farCoordGap (B : Hyperrectangle D)
    (c : EuclideanSpace ℝ (Fin D)) (j : Fin D) :
    |B.farthestVertex c j - c j| = farCoordGap (B.lower j) (B.upper j) (c j) := by
  rw [farthestVertex_apply, farCoordGap_def]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

/-- Coordinatewise inverse scaling `v j / ℓ j` in `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def diagInvScale (ℓ : Fin D → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun j ↦ v j / ℓ j

theorem diagInvScale_def (ℓ : Fin D → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    diagInvScale ℓ v = WithLp.toLp 2 fun j ↦ v j / ℓ j := by rfl

@[simp, grind =]
theorem diagInvScale_apply (ℓ : Fin D → ℝ) (v : EuclideanSpace ℝ (Fin D)) (j : Fin D) :
    diagInvScale ℓ v j = v j / ℓ j := by rfl

private lemma diagInvScale_sub (ℓ : Fin D → ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    diagInvScale ℓ (x - y) = diagInvScale ℓ x - diagInvScale ℓ y := by
  ext j; simp [sub_div]

/-- Weighted diagonal squared Euclidean (ARD) distance `∑ j, ((x j - c j) / ℓ j) ^ 2`. -/
noncomputable def diagScaledDistSq (ℓ : Fin D → ℝ) (c x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ j, ((x j - c j) / ℓ j) ^ 2

theorem diagScaledDistSq_def (ℓ : Fin D → ℝ) (c x : EuclideanSpace ℝ (Fin D)) :
    diagScaledDistSq ℓ c x = ∑ j, ((x j - c j) / ℓ j) ^ 2 := by rfl

/-- Weighted diagonal Euclidean (ARD) distance `√(diagScaledDistSq ℓ c x)`. -/
noncomputable def diagScaledDist (ℓ : Fin D → ℝ) (c x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.sqrt (diagScaledDistSq ℓ c x)

theorem diagScaledDist_def (ℓ : Fin D → ℝ) (c x : EuclideanSpace ℝ (Fin D)) :
    diagScaledDist ℓ c x = Real.sqrt (diagScaledDistSq ℓ c x) := by rfl

/-- `diagScaledDistSq ℓ c x` is nonnegative. -/
theorem diagScaledDistSq_nonneg (ℓ : Fin D → ℝ) (c x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ diagScaledDistSq ℓ c x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `diagScaledDist ℓ c x` is nonnegative. -/
theorem diagScaledDist_nonneg (ℓ : Fin D → ℝ) (c x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ diagScaledDist ℓ c x := Real.sqrt_nonneg _

/-- Squaring `diagScaledDist ℓ c x` recovers `diagScaledDistSq ℓ c x`. -/
theorem diagScaledDist_sq (ℓ : Fin D → ℝ) (c x : EuclideanSpace ℝ (Fin D)) :
    diagScaledDist ℓ c x ^ 2 = diagScaledDistSq ℓ c x :=
  Real.sq_sqrt (diagScaledDistSq_nonneg ℓ c x)

/-- `diagScaledDist ℓ c x` equals the Euclidean norm of `diagInvScale ℓ (x - c)`. -/
theorem diagScaledDist_eq_norm (ℓ : Fin D → ℝ) (c x : EuclideanSpace ℝ (Fin D)) :
    diagScaledDist ℓ c x = ‖diagInvScale ℓ (x - c)‖ := by
  rw [diagScaledDist_def, diagScaledDistSq_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagInvScale_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Continuity of `x ↦ diagScaledDistSq ℓ c x` on `EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_diagScaledDistSq (ℓ : Fin D → ℝ) (c : EuclideanSpace ℝ (Fin D)) :
    Continuous (diagScaledDistSq ℓ c) := by
  unfold diagScaledDistSq
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact (((PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) j).sub continuous_const).div_const
    (ℓ j)).pow 2

/-- Continuity of `x ↦ diagScaledDist ℓ c x` on `EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_diagScaledDist (ℓ : Fin D → ℝ) (c : EuclideanSpace ℝ (Fin D)) :
    Continuous (diagScaledDist ℓ c) :=
  Real.continuous_sqrt.comp (continuous_diagScaledDistSq ℓ c)

/-- Reverse triangle inequality for the weighted diagonal Euclidean distance `diagScaledDist`. -/
theorem abs_diagScaledDist_sub_le (ℓ : Fin D → ℝ) (c x y : EuclideanSpace ℝ (Fin D)) :
    |diagScaledDist ℓ c x - diagScaledDist ℓ c y| ≤ diagScaledDist ℓ x y := by
  rw [diagScaledDist_eq_norm, diagScaledDist_eq_norm, diagScaledDist_eq_norm]
  have hdiff : diagInvScale ℓ (x - c) - diagInvScale ℓ (y - c) = diagInvScale ℓ (x - y) := by
    rw [← diagInvScale_sub, show x - c - (y - c) = x - y by abel]
  have hsym : ‖diagInvScale ℓ (x - y)‖ = ‖diagInvScale ℓ (y - x)‖ := by
    have hneg : diagInvScale ℓ (y - x) = -diagInvScale ℓ (x - y) := by
      ext j; simp only [diagInvScale_apply, PiLp.sub_apply, PiLp.neg_apply]; ring
    rw [hneg, norm_neg]
  calc
    |‖diagInvScale ℓ (x - c)‖ - ‖diagInvScale ℓ (y - c)‖|
      ≤ ‖diagInvScale ℓ (x - c) - diagInvScale ℓ (y - c)‖ := abs_norm_sub_norm_le _ _
    _ = ‖diagInvScale ℓ (x - y)‖ := by rw [hdiff]
    _ = ‖diagInvScale ℓ (y - x)‖ := hsym

namespace Hyperrectangle

/-- Exact minimum weighted squared distance from `c` to the hyperrectangle `B`. -/
noncomputable def minScaledDistSq (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ j, (nearCoordGap (B.lower j) (B.upper j) (c j) / ℓ j) ^ 2

theorem minScaledDistSq_def (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) :
    B.minScaledDistSq ℓ c = ∑ j, (nearCoordGap (B.lower j) (B.upper j) (c j) / ℓ j) ^ 2 := by
  rfl

/-- Exact maximum weighted squared distance from `c` to the hyperrectangle `B`. -/
noncomputable def maxScaledDistSq (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ j, (farCoordGap (B.lower j) (B.upper j) (c j) / ℓ j) ^ 2

theorem maxScaledDistSq_def (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) :
    B.maxScaledDistSq ℓ c = ∑ j, (farCoordGap (B.lower j) (B.upper j) (c j) / ℓ j) ^ 2 := by rfl

/-- Exact minimum weighted Euclidean distance from `c` to the hyperrectangle `B`. -/
noncomputable def minScaledDist (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) : ℝ := Real.sqrt (B.minScaledDistSq ℓ c)

theorem minScaledDist_def (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) :
    B.minScaledDist ℓ c = Real.sqrt (B.minScaledDistSq ℓ c) := by rfl

/-- Exact maximum weighted Euclidean distance from `c` to the hyperrectangle `B`. -/
noncomputable def maxScaledDist (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) : ℝ := Real.sqrt (B.maxScaledDistSq ℓ c)

theorem maxScaledDist_def (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) :
    B.maxScaledDist ℓ c = Real.sqrt (B.maxScaledDistSq ℓ c) := by rfl

/-- `B.minScaledDistSq ℓ c` is attained at `B.nearestPoint c`. -/
theorem minScaledDistSq_eq_nearestPoint (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) :
    B.minScaledDistSq ℓ c = diagScaledDistSq ℓ c (B.nearestPoint c) := by
  rw [minScaledDistSq_def, diagScaledDistSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← B.abs_nearestPoint_sub_eq_nearCoordGap c j, div_pow, div_pow, sq_abs]

/-- `B.maxScaledDistSq ℓ c` is attained at `B.farthestVertex c`. -/
theorem maxScaledDistSq_eq_farthestVertex (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) :
    B.maxScaledDistSq ℓ c = diagScaledDistSq ℓ c (B.farthestVertex c) := by
  rw [maxScaledDistSq_def, diagScaledDistSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← B.abs_farthestVertex_sub_eq_farCoordGap c j, div_pow, div_pow, sq_abs]

/-- `B.minScaledDist ℓ c` is attained at `B.nearestPoint c`. -/
theorem minScaledDist_eq_nearestPoint (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) :
    B.minScaledDist ℓ c = diagScaledDist ℓ c (B.nearestPoint c) := by
  rw [minScaledDist_def, diagScaledDist_def, B.minScaledDistSq_eq_nearestPoint]

/-- `B.maxScaledDist ℓ c` is attained at `B.farthestVertex c`. -/
theorem maxScaledDist_eq_farthestVertex (B : Hyperrectangle D) (ℓ : Fin D → ℝ)
    (c : EuclideanSpace ℝ (Fin D)) :
    B.maxScaledDist ℓ c = diagScaledDist ℓ c (B.farthestVertex c) := by
  rw [maxScaledDist_def, diagScaledDist_def, B.maxScaledDistSq_eq_farthestVertex]

/-- Lower bound: `B.minScaledDistSq ℓ c ≤ diagScaledDistSq ℓ c x` for every `x ∈ B.toSet`. -/
theorem minScaledDistSq_le {B : Hyperrectangle D} {ℓ : Fin D → ℝ}
    {c x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ B.toSet) :
    B.minScaledDistSq ℓ c ≤ diagScaledDistSq ℓ c x := by
  rw [minScaledDistSq_def, diagScaledDistSq_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [div_pow, div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (nearCoordGap_nonneg _ _ _)
    (nearCoordGap_le_abs_sub (hx j)) 2

/-- Upper bound: `diagScaledDistSq ℓ c x ≤ B.maxScaledDistSq ℓ c` for every `x ∈ B.toSet`. -/
theorem le_maxScaledDistSq {B : Hyperrectangle D} {ℓ : Fin D → ℝ}
    {c x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ B.toSet) :
    diagScaledDistSq ℓ c x ≤ B.maxScaledDistSq ℓ c := by
  rw [diagScaledDistSq_def, maxScaledDistSq_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [div_pow, div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_farCoordGap (hx j)) 2

/-- Lower bound: `B.minScaledDist ℓ c ≤ diagScaledDist ℓ c x` for every `x ∈ B.toSet`. -/
theorem minScaledDist_le {B : Hyperrectangle D} {ℓ : Fin D → ℝ}
    {c x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ B.toSet) :
    B.minScaledDist ℓ c ≤ diagScaledDist ℓ c x :=
  Real.sqrt_le_sqrt (B.minScaledDistSq_le hx)

/-- Upper bound: `diagScaledDist ℓ c x ≤ B.maxScaledDist ℓ c` for every `x ∈ B.toSet`. -/
theorem le_maxScaledDist {B : Hyperrectangle D} {ℓ : Fin D → ℝ}
    {c x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ B.toSet) :
    diagScaledDist ℓ c x ≤ B.maxScaledDist ℓ c :=
  Real.sqrt_le_sqrt (B.le_maxScaledDistSq hx)

/-- Strict separation of minimum and maximum weighted squared distances on a strict box in
positive dimension with positive coordinate scales. -/
theorem minScaledDistSq_lt_maxScaledDistSq {B : Hyperrectangle D} {ℓ : Fin D → ℝ}
    (hD : 0 < D) (hB : B.IsStrict) (hℓ : ∀ j, 0 < ℓ j) (c : EuclideanSpace ℝ (Fin D)) :
    B.minScaledDistSq ℓ c < B.maxScaledDistSq ℓ c := by
  rw [minScaledDistSq_def, maxScaledDistSq_def]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨0, hD⟩, Finset.mem_univ _, ?_⟩
  · have hle : nearCoordGap (B.lower j) (B.upper j) (c j) / ℓ j ≤
        farCoordGap (B.lower j) (B.upper j) (c j) / ℓ j :=
      div_le_div_of_nonneg_right (nearCoordGap_le_farCoordGap (B.lower_le j) (c j)) (hℓ j).le
    exact pow_le_pow_left₀ (div_nonneg (nearCoordGap_nonneg _ _ _) (hℓ j).le) hle 2
  · have hlt : nearCoordGap (B.lower ⟨0, hD⟩) (B.upper ⟨0, hD⟩) (c ⟨0, hD⟩) / ℓ ⟨0, hD⟩ <
        farCoordGap (B.lower ⟨0, hD⟩) (B.upper ⟨0, hD⟩) (c ⟨0, hD⟩) / ℓ ⟨0, hD⟩ :=
      div_lt_div_of_pos_right (nearCoordGap_lt_farCoordGap (hB ⟨0, hD⟩) (c ⟨0, hD⟩)) (hℓ ⟨0, hD⟩)
    exact pow_lt_pow_left₀ hlt
      (div_nonneg (nearCoordGap_nonneg _ _ _) (hℓ ⟨0, hD⟩).le) (by decide)

/-- Strict separation of minimum and maximum weighted distances on a strict box in positive
dimension with positive coordinate scales. -/
theorem minScaledDist_lt_maxScaledDist {B : Hyperrectangle D} {ℓ : Fin D → ℝ}
    (hD : 0 < D) (hB : B.IsStrict) (hℓ : ∀ j, 0 < ℓ j) (c : EuclideanSpace ℝ (Fin D)) :
    B.minScaledDist ℓ c < B.maxScaledDist ℓ c := by
  rw [minScaledDist_def, maxScaledDist_def]
  exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (B.minScaledDistSq_lt_maxScaledDistSq hD hB hℓ c)

/-- Minimum weighted squared distance is antitone under hyperrectangle inclusion. -/
theorem minScaledDistSq_anti_subset {B₁ B₂ : Hyperrectangle D} (h : B₁.toSet ⊆ B₂.toSet)
    (ℓ : Fin D → ℝ) (c : EuclideanSpace ℝ (Fin D)) :
    B₂.minScaledDistSq ℓ c ≤ B₁.minScaledDistSq ℓ c := by
  rw [B₁.minScaledDistSq_eq_nearestPoint]
  exact B₂.minScaledDistSq_le (h (B₁.nearestPoint_mem_toSet c))

/-- Maximum weighted squared distance is monotone under hyperrectangle inclusion. -/
theorem maxScaledDistSq_mono_subset {B₁ B₂ : Hyperrectangle D} (h : B₁.toSet ⊆ B₂.toSet)
    (ℓ : Fin D → ℝ) (c : EuclideanSpace ℝ (Fin D)) :
    B₁.maxScaledDistSq ℓ c ≤ B₂.maxScaledDistSq ℓ c := by
  rw [B₁.maxScaledDistSq_eq_farthestVertex]
  exact B₂.le_maxScaledDistSq (h (B₁.farthestVertex_mem_toSet c))

/-- Minimum weighted distance is antitone under hyperrectangle inclusion. -/
theorem minScaledDist_anti_subset {B₁ B₂ : Hyperrectangle D} (h : B₁.toSet ⊆ B₂.toSet)
    (ℓ : Fin D → ℝ) (c : EuclideanSpace ℝ (Fin D)) :
    B₂.minScaledDist ℓ c ≤ B₁.minScaledDist ℓ c :=
  Real.sqrt_le_sqrt (minScaledDistSq_anti_subset h ℓ c)

/-- Maximum weighted distance is monotone under hyperrectangle inclusion. -/
theorem maxScaledDist_mono_subset {B₁ B₂ : Hyperrectangle D} (h : B₁.toSet ⊆ B₂.toSet)
    (ℓ : Fin D → ℝ) (c : EuclideanSpace ℝ (Fin D)) :
    B₁.maxScaledDist ℓ c ≤ B₂.maxScaledDist ℓ c :=
  Real.sqrt_le_sqrt (maxScaledDistSq_mono_subset h ℓ c)

/-- Uniform Lipschitz bound on the range of `diagScaledDist ℓ c` over `B.toSet` when every scale
satisfies `0 < lmin ≤ ℓ j`. -/
theorem maxScaledDist_sub_minScaledDist_le {B : Hyperrectangle D} {ℓ : Fin D → ℝ} {lmin : ℝ}
    (hlmin : 0 < lmin) (hℓ : ∀ j, lmin ≤ ℓ j) (c : EuclideanSpace ℝ (Fin D)) :
    B.maxScaledDist ℓ c - B.minScaledDist ℓ c ≤ lmin⁻¹ * Metric.diam B.toSet := by
  have hstep1 : B.maxScaledDist ℓ c - B.minScaledDist ℓ c ≤
      diagScaledDist ℓ (B.farthestVertex c) (B.nearestPoint c) := by
    rw [B.maxScaledDist_eq_farthestVertex, B.minScaledDist_eq_nearestPoint]
    exact (le_abs_self _).trans (abs_diagScaledDist_sub_le ℓ c _ _)
  have hstep2 : diagScaledDist ℓ (B.farthestVertex c) (B.nearestPoint c) ≤
      lmin⁻¹ * dist (B.nearestPoint c) (B.farthestVertex c) := by
    rw [diagScaledDist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr hlmin.le) (norm_nonneg _))
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hℓpos : 0 < ℓ j := lt_of_lt_of_le hlmin (hℓ j)
    have hinv_sq : (ℓ j)⁻¹ ^ 2 ≤ lmin⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hℓpos.le) (inv_anti₀ hlmin (hℓ j)) 2
    simp only [diagInvScale_apply, PiLp.sub_apply, div_eq_mul_inv, mul_pow]
    rw [mul_comm (lmin⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg _)
  have hstep3 : dist (B.nearestPoint c) (B.farthestVertex c) ≤ Metric.diam B.toSet :=
    Metric.dist_le_diam_of_mem B.isBounded_toSet (B.nearestPoint_mem_toSet c)
      (B.farthestVertex_mem_toSet c)
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (inv_nonneg.mpr hlmin.le)))

/-- Uniform range bound on `diagScaledDistSq ℓ c` over `B.toSet` when `0 < lmin ≤ ℓ j`. -/
theorem maxScaledDistSq_sub_minScaledDistSq_le {B : Hyperrectangle D} {ℓ : Fin D → ℝ} {lmin : ℝ}
    (hlmin : 0 < lmin) (hℓ : ∀ j, lmin ≤ ℓ j) (c : EuclideanSpace ℝ (Fin D)) :
    B.maxScaledDistSq ℓ c - B.minScaledDistSq ℓ c ≤
      2 * B.maxScaledDist ℓ c * lmin⁻¹ * Metric.diam B.toSet := by
  have hle : B.minScaledDist ℓ c ≤ B.maxScaledDist ℓ c :=
    (B.minScaledDist_le B.lower_mem_toSet).trans (B.le_maxScaledDist B.lower_mem_toSet)
  have hfac : B.maxScaledDistSq ℓ c - B.minScaledDistSq ℓ c =
      (B.maxScaledDist ℓ c + B.minScaledDist ℓ c) *
        (B.maxScaledDist ℓ c - B.minScaledDist ℓ c) := by
    have h1 : B.maxScaledDist ℓ c ^ 2 = B.maxScaledDistSq ℓ c :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : B.minScaledDist ℓ c ^ 2 = B.minScaledDistSq ℓ c :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  rw [hfac]
  calc
    (B.maxScaledDist ℓ c + B.minScaledDist ℓ c) * (B.maxScaledDist ℓ c - B.minScaledDist ℓ c)
      ≤ (2 * B.maxScaledDist ℓ c) * (B.maxScaledDist ℓ c - B.minScaledDist ℓ c) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle)
    _ ≤ (2 * B.maxScaledDist ℓ c) * (lmin⁻¹ * Metric.diam B.toSet) :=
        mul_le_mul_of_nonneg_left (B.maxScaledDist_sub_minScaledDist_le hlmin hℓ c)
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = 2 * B.maxScaledDist ℓ c * lmin⁻¹ * Metric.diam B.toSet := by ring

end Hyperrectangle

end WeightedDistance

/-! ### Coordinate and Longest-Edge Bisection with Exhaustiveness -/

section Bisection

namespace Hyperrectangle

variable {D : ℕ}

/-- Bisect `B` along coordinate `j` at its midpoint `(B.lower j + B.upper j) / 2`, returning the
lower and upper child hyperrectangles. -/
noncomputable def bisectAt (B : Hyperrectangle D) (j : Fin D) :
    Hyperrectangle D × Hyperrectangle D :=
  ( { lower := B.lower
      upper := WithLp.toLp 2 fun i ↦ if i = j then (B.lower j + B.upper j) / 2 else B.upper i
      lower_le := fun i ↦ by
        dsimp; split_ifs with hij
        · subst hij; linarith [B.lower_le i]
        · exact B.lower_le i },
    { lower := WithLp.toLp 2 fun i ↦ if i = j then (B.lower j + B.upper j) / 2 else B.lower i
      upper := B.upper
      lower_le := fun i ↦ by
        dsimp; split_ifs with hij
        · subst hij; linarith [B.lower_le i]
        · exact B.lower_le i } )

theorem bisectAt_def (B : Hyperrectangle D) (j : Fin D) :
    B.bisectAt j =
      ( { lower := B.lower
          upper := WithLp.toLp 2 fun i ↦ if i = j then (B.lower j + B.upper j) / 2 else B.upper i
          lower_le := fun i ↦ by
            dsimp; split_ifs with hij
            · subst hij; linarith [B.lower_le i]
            · exact B.lower_le i },
        { lower := WithLp.toLp 2 fun i ↦ if i = j then (B.lower j + B.upper j) / 2 else B.lower i
          upper := B.upper
          lower_le := fun i ↦ by
            dsimp; split_ifs with hij
            · subst hij; linarith [B.lower_le i]
            · exact B.lower_le i } ) := by rfl

@[simp, grind =]
theorem bisectAt_fst_lower (B : Hyperrectangle D) (j : Fin D) :
    (B.bisectAt j).1.lower = B.lower := by rfl

@[simp, grind =]
theorem bisectAt_fst_upper_apply (B : Hyperrectangle D) (j i : Fin D) :
    (B.bisectAt j).1.upper i =
      if i = j then (B.lower j + B.upper j) / 2 else B.upper i := by rfl

@[simp, grind =]
theorem bisectAt_snd_lower_apply (B : Hyperrectangle D) (j i : Fin D) :
    (B.bisectAt j).2.lower i =
      if i = j then (B.lower j + B.upper j) / 2 else B.lower i := by rfl

@[simp, grind =]
theorem bisectAt_snd_upper (B : Hyperrectangle D) (j : Fin D) :
    (B.bisectAt j).2.upper = B.upper := by rfl

/-- The lower child of `B.bisectAt j` is contained in `B.toSet`. -/
theorem bisectAt_fst_subset (B : Hyperrectangle D) (j : Fin D) :
    (B.bisectAt j).1.toSet ⊆ B.toSet := by
  rw [toSet_subset_toSet_iff]
  intro i; simp only [bisectAt_fst_lower, bisectAt_fst_upper_apply]
  refine ⟨le_rfl, ?_⟩
  split_ifs with hij
  · subst hij; linarith [B.lower_le i]
  · exact le_rfl

/-- The upper child of `B.bisectAt j` is contained in `B.toSet`. -/
theorem bisectAt_snd_subset (B : Hyperrectangle D) (j : Fin D) :
    (B.bisectAt j).2.toSet ⊆ B.toSet := by
  rw [toSet_subset_toSet_iff]
  intro i; simp only [bisectAt_snd_lower_apply, bisectAt_snd_upper]
  refine ⟨?_, le_rfl⟩
  split_ifs with hij
  · subst hij; linarith [B.lower_le i]
  · exact le_rfl

/-- The two children of `B.bisectAt j` cover `B.toSet` exactly. -/
theorem bisectAt_union_eq (B : Hyperrectangle D) (j : Fin D) :
    (B.bisectAt j).1.toSet ∪ (B.bisectAt j).2.toSet = B.toSet := by
  refine subset_antisymm (Set.union_subset (B.bisectAt_fst_subset j) (B.bisectAt_snd_subset j)) ?_
  intro x hx
  by_cases hmid : x j ≤ (B.lower j + B.upper j) / 2
  · left; intro i; simp only [bisectAt_fst_lower, bisectAt_fst_upper_apply]
    refine ⟨(hx i).1, ?_⟩
    split_ifs with hij
    · subst hij; exact hmid
    · exact (hx i).2
  · right; intro i; simp only [bisectAt_snd_lower_apply, bisectAt_snd_upper]
    refine ⟨?_, (hx i).2⟩
    split_ifs with hij
    · subst hij; linarith
    · exact (hx i).1

/-- Strictness is preserved by the lower child of `B.bisectAt j`. -/
theorem bisectAt_fst_isStrict {B : Hyperrectangle D} (hB : B.IsStrict) (j : Fin D) :
    (B.bisectAt j).1.IsStrict := by
  intro i; simp only [bisectAt_fst_lower, bisectAt_fst_upper_apply]
  split_ifs with hij
  · subst hij; linarith [hB i]
  · exact hB i

/-- Strictness is preserved by the upper child of `B.bisectAt j`. -/
theorem bisectAt_snd_isStrict {B : Hyperrectangle D} (hB : B.IsStrict) (j : Fin D) :
    (B.bisectAt j).2.IsStrict := by
  intro i; simp only [bisectAt_snd_lower_apply, bisectAt_snd_upper]
  split_ifs with hij
  · subst hij; linarith [hB i]
  · exact hB i

/-- Side lengths of the lower child of `B.bisectAt j`: coordinate `j` halves and all other
coordinates are unchanged. -/
theorem bisectAt_fst_sideLength (B : Hyperrectangle D) (j i : Fin D) :
    (B.bisectAt j).1.sideLength i =
      if i = j then B.sideLength j / 2 else B.sideLength i := by
  simp only [sideLength_def, bisectAt_fst_lower, bisectAt_fst_upper_apply]
  split_ifs with hij
  · subst hij; ring
  · rfl

/-- Side lengths of the upper child of `B.bisectAt j`: coordinate `j` halves and all other
coordinates are unchanged. -/
theorem bisectAt_snd_sideLength (B : Hyperrectangle D) (j i : Fin D) :
    (B.bisectAt j).2.sideLength i =
      if i = j then B.sideLength j / 2 else B.sideLength i := by
  simp only [sideLength_def, bisectAt_snd_lower_apply, bisectAt_snd_upper]
  split_ifs with hij
  · subst hij; ring
  · rfl

/-- A coordinate index attaining `B.maxSideLength` when `0 < D`. -/
noncomputable def longestEdgeIndex (B : Hyperrectangle D) (hD : 0 < D) : Fin D :=
  (B.exists_sideLength_eq_maxSideLength hD).choose

/-- `B.longestEdgeIndex hD` attains `B.maxSideLength`. -/
theorem sideLength_longestEdgeIndex (B : Hyperrectangle D) (hD : 0 < D) :
    B.sideLength (B.longestEdgeIndex hD) = B.maxSideLength :=
  (B.exists_sideLength_eq_maxSideLength hD).choose_spec

/-- Bisect `B` along a longest-edge coordinate `B.longestEdgeIndex hD`. -/
noncomputable def longestEdgeBisect (B : Hyperrectangle D) (hD : 0 < D) :
    Hyperrectangle D × Hyperrectangle D :=
  B.bisectAt (B.longestEdgeIndex hD)

theorem longestEdgeBisect_def (B : Hyperrectangle D) (hD : 0 < D) :
    B.longestEdgeBisect hD = B.bisectAt (B.longestEdgeIndex hD) := by rfl

/-- The two children of `B.longestEdgeBisect hD` cover `B.toSet` exactly. -/
theorem longestEdgeBisect_union_eq (B : Hyperrectangle D) (hD : 0 < D) :
    (B.longestEdgeBisect hD).1.toSet ∪ (B.longestEdgeBisect hD).2.toSet = B.toSet :=
  B.bisectAt_union_eq (B.longestEdgeIndex hD)

/-- The lower child of `B.longestEdgeBisect hD` is contained in `B.toSet`. -/
theorem longestEdgeBisect_fst_subset (B : Hyperrectangle D) (hD : 0 < D) :
    (B.longestEdgeBisect hD).1.toSet ⊆ B.toSet :=
  B.bisectAt_fst_subset (B.longestEdgeIndex hD)

/-- The upper child of `B.longestEdgeBisect hD` is contained in `B.toSet`. -/
theorem longestEdgeBisect_snd_subset (B : Hyperrectangle D) (hD : 0 < D) :
    (B.longestEdgeBisect hD).2.toSet ⊆ B.toSet :=
  B.bisectAt_snd_subset (B.longestEdgeIndex hD)

/-- Strictness is preserved by the lower child of `B.longestEdgeBisect hD`. -/
theorem longestEdgeBisect_fst_isStrict {B : Hyperrectangle D} (hB : B.IsStrict) (hD : 0 < D) :
    (B.longestEdgeBisect hD).1.IsStrict :=
  B.bisectAt_fst_isStrict hB (B.longestEdgeIndex hD)

/-- Strictness is preserved by the upper child of `B.longestEdgeBisect hD`. -/
theorem longestEdgeBisect_snd_isStrict {B : Hyperrectangle D} (hB : B.IsStrict) (hD : 0 < D) :
    (B.longestEdgeBisect hD).2.IsStrict :=
  B.bisectAt_snd_isStrict hB (B.longestEdgeIndex hD)

end Hyperrectangle

private lemma sideLength_step_longestEdgeBisect {D : ℕ} (hD : 0 < D)
    {seq : ℕ → Hyperrectangle D}
    (hstep : ∀ k, seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).1 ∨
      seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).2)
    (k : ℕ) (i : Fin D) :
    (seq (k + 1)).sideLength i =
      if i = (seq k).longestEdgeIndex hD then (seq k).sideLength i / 2
      else (seq k).sideLength i := by
  rcases hstep k with h1 | h2
  · rw [h1, Hyperrectangle.longestEdgeBisect_def, Hyperrectangle.bisectAt_fst_sideLength]
    split_ifs with hij
    · subst hij; rfl
    · rfl
  · rw [h2, Hyperrectangle.longestEdgeBisect_def, Hyperrectangle.bisectAt_snd_sideLength]
    split_ifs with hij
    · subst hij; rfl
    · rfl

private lemma sideLength_antitone_longestEdgeBisect {D : ℕ} (hD : 0 < D)
    {seq : ℕ → Hyperrectangle D}
    (hstep : ∀ k, seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).1 ∨
      seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).2)
    (i : Fin D) {m n : ℕ} (hmn : m ≤ n) :
    (seq n).sideLength i ≤ (seq m).sideLength i := by
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih =>
    refine le_trans ?_ ih
    rw [sideLength_step_longestEdgeBisect hD hstep n i]
    split_ifs
    · linarith [(seq n).sideLength_nonneg i]
    · exact le_rfl

private lemma maxSideLength_antitone_longestEdgeBisect {D : ℕ} (hD : 0 < D)
    {seq : ℕ → Hyperrectangle D}
    (hstep : ∀ k, seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).1 ∨
      seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).2)
    {m n : ℕ} (hmn : m ≤ n) :
    (seq n).maxSideLength ≤ (seq m).maxSideLength := by
  obtain ⟨j, hj⟩ := (seq n).exists_sideLength_eq_maxSideLength hD
  rw [← hj]
  exact (sideLength_antitone_longestEdgeBisect hD hstep j hmn).trans
    ((seq m).sideLength_le_maxSideLength j)

/-- Along any infinite branch of longest-edge bisection in dimension `D > 0`, the maximum side
length halves at least once every `D` steps. -/
theorem longestEdgeBisect_maxSideLength_le_half {D : ℕ} (hD : 0 < D)
    {seq : ℕ → Hyperrectangle D}
    (hstep : ∀ k, seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).1 ∨
      seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).2)
    (k : ℕ) :
    (seq (k + D)).maxSideLength ≤ (seq k).maxSideLength / 2 := by
  let f : Fin D → Fin D := fun t ↦ (seq (k + t.val)).longestEdgeIndex hD
  by_cases hsurj : Function.Surjective f
  · obtain ⟨j, hj⟩ := (seq (k + D)).exists_sideLength_eq_maxSideLength hD
    obtain ⟨t, ht⟩ := hsurj j
    have ht_step : (seq (k + t.val + 1)).sideLength j = (seq (k + t.val)).sideLength j / 2 := by
      rw [sideLength_step_longestEdgeBisect hD hstep (k + t.val) j]
      have htj : (seq (k + t.val)).longestEdgeIndex hD = j := ht
      simp [htj]
    have h1 : (seq (k + D)).sideLength j ≤ (seq (k + t.val + 1)).sideLength j :=
      sideLength_antitone_longestEdgeBisect hD hstep j (Nat.add_le_add_left t.isLt k)
    have h2 : (seq (k + t.val)).sideLength j ≤ (seq k).maxSideLength :=
      (sideLength_antitone_longestEdgeBisect hD hstep j (Nat.le_add_right k t.val)).trans
        ((seq k).sideLength_le_maxSideLength j)
    rw [← hj]; linarith
  · have hnotinj : ¬ Function.Injective f := fun hinj ↦
      hsurj ((Finite.injective_iff_surjective (f := f)).mp hinj)
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨t₁, t₂, heq, hne⟩ := hnotinj
    have hne' : t₁ ≠ t₂ := hne
    wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
    · exact this t₂ t₁ heq.symm hne'.symm hne'.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne'.symm))
    let j : Fin D := f t₂
    have hmax2 : (seq (k + t₂.val)).maxSideLength = (seq (k + t₂.val)).sideLength j :=
      ((seq (k + t₂.val)).sideLength_longestEdgeIndex hD).symm
    have ht1_eq : (seq (k + t₁.val)).longestEdgeIndex hD = j := heq
    have h1 : (seq (k + D)).maxSideLength ≤ (seq (k + t₂.val)).maxSideLength :=
      maxSideLength_antitone_longestEdgeBisect hD hstep (Nat.add_le_add_left t₂.isLt.le k)
    have h2 : (seq (k + t₂.val)).sideLength j ≤ (seq (k + t₁.val + 1)).sideLength j :=
      sideLength_antitone_longestEdgeBisect hD hstep j (Nat.add_le_add_left hlt k)
    have h3 : (seq (k + t₁.val + 1)).sideLength j = (seq (k + t₁.val)).sideLength j / 2 := by
      rw [sideLength_step_longestEdgeBisect hD hstep (k + t₁.val) j]
      simp [ht1_eq.symm]
    have h4 : (seq (k + t₁.val)).sideLength j ≤ (seq k).maxSideLength :=
      (sideLength_antitone_longestEdgeBisect hD hstep j (Nat.le_add_right k t₁.val)).trans
        ((seq k).sideLength_le_maxSideLength j)
    linarith

private lemma maxSideLength_mul_D_le {D : ℕ} (hD : 0 < D) {seq : ℕ → Hyperrectangle D}
    (hstep : ∀ k, seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).1 ∨
      seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).2)
    (m : ℕ) :
    (seq (m * D)).maxSideLength ≤ (1 / 2 : ℝ) ^ m * (seq 0).maxSideLength := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul]
    calc
      (seq (m * D + D)).maxSideLength
        ≤ (seq (m * D)).maxSideLength / 2 := longestEdgeBisect_maxSideLength_le_half hD hstep _
      _ ≤ ((1 / 2 : ℝ) ^ m * (seq 0).maxSideLength) / 2 :=
          div_le_div_of_nonneg_right ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (m + 1) * (seq 0).maxSideLength := by ring

/-- Geometric decay of maximum side length along any longest-edge bisection branch in dimension
`D > 0`: `(seq k).maxSideLength ≤ (1 / 2) ^ (k / D) * (seq 0).maxSideLength` for all `k`. -/
theorem longestEdgeBisect_maxSideLength_le {D : ℕ} (hD : 0 < D) {seq : ℕ → Hyperrectangle D}
    (hstep : ∀ k, seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).1 ∨
      seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).2)
    (k : ℕ) :
    (seq k).maxSideLength ≤ (1 / 2 : ℝ) ^ (k / D) * (seq 0).maxSideLength :=
  (maxSideLength_antitone_longestEdgeBisect hD hstep (Nat.div_mul_le_self k D)).trans
    (maxSideLength_mul_D_le hD hstep (k / D))

/-- Geometric decay of Euclidean diameter along any longest-edge bisection branch in dimension
`D > 0`: `Metric.diam (seq k).toSet ≤ √D * ((1 / 2) ^ (k / D) * (seq 0).maxSideLength)` for
all `k`. -/
theorem longestEdgeBisect_diam_le {D : ℕ} (hD : 0 < D) {seq : ℕ → Hyperrectangle D}
    (hstep : ∀ k, seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).1 ∨
      seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).2)
    (k : ℕ) :
    Metric.diam (seq k).toSet ≤
      Real.sqrt D * ((1 / 2 : ℝ) ^ (k / D) * (seq 0).maxSideLength) :=
  ((seq k).diam_toSet_le_sqrt_mul_maxSideLength).trans
    (mul_le_mul_of_nonneg_left (longestEdgeBisect_maxSideLength_le hD hstep k)
      (Real.sqrt_nonneg D))

/-- Exhaustiveness of longest-edge bisection: along every infinite branch, the Euclidean diameter
converges to `0`. -/
theorem tendsto_diam_longestEdgeBisect {D : ℕ} (hD : 0 < D) {seq : ℕ → Hyperrectangle D}
    (hstep : ∀ k, seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).1 ∨
      seq (k + 1) = (Hyperrectangle.longestEdgeBisect (seq k) hD).2) :
    Filter.Tendsto (fun k ↦ Metric.diam (seq k).toSet) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto
      (fun k : ℕ ↦ Real.sqrt D * ((1 / 2 : ℝ) ^ (k / D) * (seq 0).maxSideLength))
      Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ k / D) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b ↦ ⟨b * D, fun k hk ↦ (Nat.le_div_iff_mul_le hD).mpr hk⟩
    have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [Function.comp_def] using
      (((hpow.comp hdiv).mul_const (seq 0).maxSideLength).const_mul (Real.sqrt D))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ Metric.diam_nonneg) (longestEdgeBisect_diam_le hD hstep)

end Bisection

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Concrete two-dimensional anisotropic witness on `[0, 2] × [0, 4]` with length scales
`ℓ = ![1, 2]` and center `(1, -1)`: verifies strictness, exact Euclidean diameter `√20`, strict
separation `minScaledDist < maxScaledDist`, and longest-edge bisection splitting the second axis
(`maxSideLength` halving from `4` to `2`). -/
private theorem hyperrectangle_fin2_witness :
    ∃ (B : Hyperrectangle 2) (ℓ : Fin 2 → ℝ) (c : EuclideanSpace ℝ (Fin 2)),
      B.IsStrict ∧
      (∀ j, 0 < ℓ j) ∧
      Metric.diam B.toSet = Real.sqrt 20 ∧
      B.minScaledDist ℓ c < B.maxScaledDist ℓ c ∧
      (B.longestEdgeBisect (by decide)).1.maxSideLength = 2 ∧
      (B.longestEdgeBisect (by decide)).2.maxSideLength = 2 := by
  let B : Hyperrectangle 2 :=
    { lower := !₂[0, 0]
      upper := !₂[2, 4]
      lower_le := fun j ↦ by fin_cases j <;> norm_num }
  let ℓ : Fin 2 → ℝ := ![1, 2]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  have hstrict : B.IsStrict := fun j ↦ by fin_cases j <;> norm_num [B]
  have hℓ : ∀ j, 0 < ℓ j := fun j ↦ by fin_cases j <;> norm_num [ℓ]
  have hdiam : Metric.diam B.toSet = Real.sqrt 20 := by
    rw [B.diam_toSet_eq_norm, EuclideanSpace.norm_eq]
    congr 1; simp [B, Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
  have hlt : B.minScaledDist ℓ c < B.maxScaledDist ℓ c :=
    B.minScaledDist_lt_maxScaledDist (by decide) hstrict hℓ c
  have hside0 : B.sideLength 0 = 2 := by simp [B, Hyperrectangle.sideLength_def]
  have hside1 : B.sideLength 1 = 4 := by simp [B, Hyperrectangle.sideLength_def]
  have hmax : B.maxSideLength = 4 := by
    obtain ⟨j, hj⟩ := B.exists_sideLength_eq_maxSideLength (by decide)
    have hge : (4 : ℝ) ≤ B.maxSideLength := hside1 ▸ B.sideLength_le_maxSideLength 1
    have hle : B.maxSideLength ≤ 4 := by
      rw [← hj]
      fin_cases j
      · simpa only [Fin.zero_eta] using (by linarith [hside0] : B.sideLength 0 ≤ 4)
      · simpa only [Fin.mk_one] using (by linarith [hside1] : B.sideLength 1 ≤ 4)
    exact le_antisymm hle hge
  have hidx : B.longestEdgeIndex (by decide) = 1 := by
    have hspec := B.sideLength_longestEdgeIndex (by decide)
    rw [hmax] at hspec
    rcases Fin.eq_zero_or_eq_succ (B.longestEdgeIndex (by decide)) with h0 | ⟨k, hk⟩
    · rw [h0, hside0] at hspec; norm_num at hspec
    · rw [hk, Subsingleton.elim k 0]; rfl
  have hchild1 : (B.longestEdgeBisect (by decide)).1.maxSideLength = 2 := by
    rw [Hyperrectangle.longestEdgeBisect_def, hidx]
    obtain ⟨j, hj⟩ := (B.bisectAt 1).1.exists_sideLength_eq_maxSideLength (by decide)
    have hs : ∀ i : Fin 2, (B.bisectAt 1).1.sideLength i = 2 := fun i ↦ by
      rw [B.bisectAt_fst_sideLength]; fin_cases i
      · simp [hside0]
      · simp [hside1]; norm_num
    rw [← hj, hs j]
  have hchild2 : (B.longestEdgeBisect (by decide)).2.maxSideLength = 2 := by
    rw [Hyperrectangle.longestEdgeBisect_def, hidx]
    obtain ⟨j, hj⟩ := (B.bisectAt 1).2.exists_sideLength_eq_maxSideLength (by decide)
    have hs : ∀ i : Fin 2, (B.bisectAt 1).2.sideLength i = 2 := fun i ↦ by
      rw [B.bisectAt_snd_sideLength]; fin_cases i
      · simp [hside0]
      · simp [hside1]; norm_num
    rw [← hj, hs j]
  exact ⟨B, ℓ, c, hstrict, hℓ, hdiam, hlt, hchild1, hchild2⟩

end Witnesses

end PaperLib.Optimization

end
