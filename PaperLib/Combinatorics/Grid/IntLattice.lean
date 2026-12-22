module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integer Lattice Norms, Balls, Spheres, Metric, and Rooted Walk Counts

This module develops $\ell_1$ and $\ell_\infty$ norms, distances, closed balls, and spheres on the
$d$-dimensional integer lattice $\mathbb{Z}^d$ (`Fin d → ℤ`), the nearest-neighbor integer lattice
graph `SimpleGraph.intLatticeGraph`, explicit $2d$-element neighbor finsets, $2d$-regularity,
translation and reflection automorphisms, connectedness, exact $\ell_1$ graph distance,
sphere-crossing walk lemmas, and bounded-degree rooted walk enumeration
`SimpleGraph.finsetRootedWalkLength` on locally finite simple graphs.

## Main declarations

- `Combinatorics.Grid.intL1Norm`, `Combinatorics.Grid.intL1Dist`,
  `Combinatorics.Grid.intLInfNorm`, `Combinatorics.Grid.intLInfDist`,
  `Combinatorics.Grid.intAxisPoint`: $\ell_1$ and $\ell_\infty$ norms and distances on
  $\mathbb{Z}^d$ and axis lattice points $m e_i$.
- `Combinatorics.Grid.intLInfBall`, `Combinatorics.Grid.intLInfSphere`,
  `Combinatorics.Grid.intL1Ball`, `Combinatorics.Grid.intL1Sphere`: finite $\ell_\infty$ and
  $\ell_1$ closed balls and spheres in $\mathbb{Z}^d$.
- `SimpleGraph.intLatticeGraph`, `SimpleGraph.intLatticeNeighbors`,
  `SimpleGraph.intLatticeTranslateIso`, `SimpleGraph.intLatticeNegIso`,
  `SimpleGraph.intLatticeSwapCoordIso`, `SimpleGraph.intLatticeFlipCoordIso`: the nearest-neighbor
  integer lattice graph on $\mathbb{Z}^d$, its explicit $2d$-element neighbor finsets, and its
  lattice automorphisms.
- `SimpleGraph.connected_intLatticeGraph`, `SimpleGraph.intLatticeGraph_dist_eq_intL1Dist`,
  `SimpleGraph.exists_mem_intL1Sphere_adj_of_walk`,
  `SimpleGraph.exists_mem_intLInfSphere_adj_of_walk`: connectedness, exact $\ell_1$ graph metric,
  and discrete sphere-crossing walk lemmas.
- `SimpleGraph.finsetRootedWalkLength`, `SimpleGraph.card_finsetRootedWalkLength_le`,
  `SimpleGraph.card_finsetRootedWalkLength_intLatticeGraph_le`: rooted length-$n$ walk finsets and
  the $\Delta^n$ and $(2d)^n$ walk-count bounds.

## References

* Yacine Aoun, *Short proof of the sharpness of the phase transition for the random-cluster
  model with $q=2$*, arXiv:2012.03276 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

section IntLatticeNormsAndDistances

namespace Combinatorics.Grid

/-- The $\ell_1$ norm $\|x\|_1 = \sum_{i=0}^{d-1} |x_i|$ of a lattice point
$x \in \mathbb{Z}^d$ (`Fin d → ℤ`), valued in $\mathbb{N}$. -/
def intL1Norm {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i).natAbs

/-- Definitional unfolding of `Combinatorics.Grid.intL1Norm`. -/
lemma intL1Norm_def {d : ℕ} (x : Fin d → ℤ) :
    intL1Norm x = ∑ i : Fin d, (x i).natAbs := rfl

/-- The $\ell_1$ norm of the zero lattice point $0 \in \mathbb{Z}^d$ is $0$. -/
@[simp, grind =]
lemma intL1Norm_zero (d : ℕ) : intL1Norm (0 : Fin d → ℤ) = 0 := by simp [intL1Norm]

/-- Negation preserves `Combinatorics.Grid.intL1Norm`. -/
@[simp, grind =]
lemma intL1Norm_neg {d : ℕ} (x : Fin d → ℤ) : intL1Norm (-x) = intL1Norm x := by
  simp [intL1Norm]

/-- `Combinatorics.Grid.intL1Norm` vanishes if and only if the lattice point is $0$. -/
lemma intL1Norm_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} :
    intL1Norm x = 0 ↔ x = 0 := by simp [intL1Norm, funext_iff]

/-- Subadditivity (triangle inequality) of `Combinatorics.Grid.intL1Norm`. -/
lemma intL1Norm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    intL1Norm (x + y) ≤ intL1Norm x + intL1Norm y := by
  rw [intL1Norm_def, intL1Norm_def, intL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

/-- Integer coercion of `Combinatorics.Grid.intL1Norm` equals $\sum_{i=0}^{d-1} |x_i|$. -/
lemma natCast_intL1Norm {d : ℕ} (x : Fin d → ℤ) :
    (intL1Norm x : ℤ) = ∑ i : Fin d, |x i| := by
  let f : ℕ →+ ℤ := ⟨⟨fun n ↦ (n : ℤ), rfl⟩, fun _ _ ↦ rfl⟩
  exact (map_sum f (fun i : Fin d ↦ (x i).natAbs) Finset.univ).trans
    (by simp [f, Int.natCast_natAbs])

/-- The $\ell_1$ distance $\|x - y\|_1 = \sum_{i=0}^{d-1} |x_i - y_i|$ between two lattice points
$x, y \in \mathbb{Z}^d$ (`Fin d → ℤ`), valued in $\mathbb{N}$. -/
def intL1Dist {d : ℕ} (x y : Fin d → ℤ) : ℕ :=
  intL1Norm (x - y)

/-- Definitional unfolding of `Combinatorics.Grid.intL1Dist`. -/
lemma intL1Dist_def {d : ℕ} (x y : Fin d → ℤ) :
    intL1Dist x y = intL1Norm (x - y) := rfl

/-- Reflexivity of `Combinatorics.Grid.intL1Dist`. -/
@[simp, grind =]
lemma intL1Dist_self {d : ℕ} (x : Fin d → ℤ) : intL1Dist x x = 0 := by simp [intL1Dist]

/-- The $\ell_1$ distance from the origin equals `Combinatorics.Grid.intL1Norm`. -/
@[simp, grind =]
lemma intL1Dist_zero_left {d : ℕ} (x : Fin d → ℤ) : intL1Dist 0 x = intL1Norm x := by
  simp [intL1Dist]

/-- The $\ell_1$ distance to the origin equals `Combinatorics.Grid.intL1Norm`. -/
@[simp, grind =]
lemma intL1Dist_zero_right {d : ℕ} (x : Fin d → ℤ) : intL1Dist x 0 = intL1Norm x := by
  simp [intL1Dist]

/-- Symmetry of `Combinatorics.Grid.intL1Dist`. -/
lemma intL1Dist_comm {d : ℕ} (x y : Fin d → ℤ) : intL1Dist x y = intL1Dist y x := by
  rw [intL1Dist_def, intL1Dist_def, ← intL1Norm_neg, neg_sub]

/-- `Combinatorics.Grid.intL1Dist` vanishes if and only if the two points are equal. -/
lemma intL1Dist_eq_zero_iff {d : ℕ} {x y : Fin d → ℤ} :
    intL1Dist x y = 0 ↔ x = y := by
  rw [intL1Dist_def, intL1Norm_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `Combinatorics.Grid.intL1Dist`. -/
lemma intL1Dist_triangle {d : ℕ} (x y z : Fin d → ℤ) :
    intL1Dist x z ≤ intL1Dist x y + intL1Dist y z := by
  rw [intL1Dist_def, intL1Dist_def, intL1Dist_def, ← sub_add_sub_cancel x y z]
  exact intL1Norm_add_le (x - y) (y - z)

/-- Left translation invariance of `Combinatorics.Grid.intL1Dist`. -/
@[simp, grind =]
lemma intL1Dist_add_left {d : ℕ} (t x y : Fin d → ℤ) :
    intL1Dist (t + x) (t + y) = intL1Dist x y := by
  rw [intL1Dist_def, intL1Dist_def, add_sub_add_left_eq_sub]

/-- Right translation invariance of `Combinatorics.Grid.intL1Dist`. -/
@[simp, grind =]
lemma intL1Dist_add_right {d : ℕ} (x y t : Fin d → ℤ) :
    intL1Dist (x + t) (y + t) = intL1Dist x y := by
  rw [intL1Dist_def, intL1Dist_def, add_sub_add_right_eq_sub]

/-- Central inversion preserves `Combinatorics.Grid.intL1Dist`. -/
@[simp, grind =]
lemma intL1Dist_neg {d : ℕ} (x y : Fin d → ℤ) :
    intL1Dist (-x) (-y) = intL1Dist x y := by
  rw [intL1Dist_def, neg_sub_neg, ← intL1Dist_def, intL1Dist_comm]

/-- Integer coercion of `Combinatorics.Grid.intL1Dist` equals $\sum_{i=0}^{d-1} |x_i - y_i|$. -/
lemma natCast_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    (intL1Dist x y : ℤ) = ∑ i : Fin d, |x i - y i| :=
  natCast_intL1Norm (x - y)

/-- The $\ell_\infty$ norm $\|x\|_\infty = \max_{0 \le i < d} |x_i|$ of a lattice point
$x \in \mathbb{Z}^d$ (`Fin d → ℤ`), valued in $\mathbb{N}$ (and equal to $0$ when $d = 0$). -/
def intLInfNorm {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (x i).natAbs

/-- Definitional unfolding of `Combinatorics.Grid.intLInfNorm`. -/
lemma intLInfNorm_def {d : ℕ} (x : Fin d → ℤ) :
    intLInfNorm x = Finset.univ.sup fun i : Fin d ↦ (x i).natAbs := rfl

/-- The $\ell_\infty$ norm of the zero lattice point $0 \in \mathbb{Z}^d$ is $0$. -/
@[simp, grind =]
lemma intLInfNorm_zero (d : ℕ) : intLInfNorm (0 : Fin d → ℤ) = 0 := by simp [intLInfNorm]

/-- Negation preserves `Combinatorics.Grid.intLInfNorm`. -/
@[simp, grind =]
lemma intLInfNorm_neg {d : ℕ} (x : Fin d → ℤ) : intLInfNorm (-x) = intLInfNorm x := by
  simp [intLInfNorm]

/-- Coordinatewise characterization of `intLInfNorm x ≤ r`: $|x_i| \le r$ for every
$i : \mathrm{Fin}\,d$. -/
lemma intLInfNorm_le_iff {d : ℕ} {x : Fin d → ℤ} {r : ℕ} :
    intLInfNorm x ≤ r ↔ ∀ i : Fin d, (x i).natAbs ≤ r := by simp [intLInfNorm]

/-- Every coordinate magnitude $|x_i|$ is bounded above by `Combinatorics.Grid.intLInfNorm` $x$. -/
lemma natAbs_le_intLInfNorm {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (x i).natAbs ≤ intLInfNorm x :=
  Finset.le_sup (f := fun j : Fin d ↦ (x j).natAbs) (Finset.mem_univ i)

/-- For $d > 0$, the $\ell_\infty$ norm of $x \in \mathbb{Z}^d$ is attained at some coordinate
$i : \mathrm{Fin}\,d$. -/
lemma exists_natAbs_eq_intLInfNorm {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) :
    ∃ i : Fin d, (x i).natAbs = intLInfNorm x := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin d ↦ (x j).natAbs)
  exact ⟨i, by rw [intLInfNorm_def, ← Finset.sup'_eq_sup hne, hi]⟩

/-- `Combinatorics.Grid.intLInfNorm` vanishes if and only if the lattice point is $0$. -/
lemma intLInfNorm_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} :
    intLInfNorm x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero, intLInfNorm_le_iff]
  simp [funext_iff]

/-- Subadditivity (triangle inequality) of `Combinatorics.Grid.intLInfNorm`. -/
lemma intLInfNorm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    intLInfNorm (x + y) ≤ intLInfNorm x + intLInfNorm y := by
  rw [intLInfNorm_le_iff]
  exact fun i ↦ (Int.natAbs_add_le (x i) (y i)).trans
    (Nat.add_le_add (natAbs_le_intLInfNorm x i) (natAbs_le_intLInfNorm y i))

/-- Norm comparison $\|x\|_\infty \le \|x\|_1$ on $\mathbb{Z}^d$. -/
lemma intLInfNorm_le_intL1Norm {d : ℕ} (x : Fin d → ℤ) :
    intLInfNorm x ≤ intL1Norm x := by
  rw [intLInfNorm_le_iff]
  exact fun i ↦ Finset.single_le_sum (f := fun j : Fin d ↦ (x j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Norm comparison $\|x\|_1 \le d \|x\|_\infty$ on $\mathbb{Z}^d$. -/
lemma intL1Norm_le_mul_intLInfNorm {d : ℕ} (x : Fin d → ℤ) :
    intL1Norm x ≤ d * intLInfNorm x := by
  calc
    intL1Norm x = ∑ i : Fin d, (x i).natAbs := rfl
    _ ≤ ∑ _i : Fin d, intLInfNorm x := Finset.sum_le_sum fun i _ ↦ natAbs_le_intLInfNorm x i
    _ = d * intLInfNorm x := by simp

/-- The $\ell_\infty$ distance $\|x - y\|_\infty = \max_{0 \le i < d} |x_i - y_i|$ between two
lattice points $x, y \in \mathbb{Z}^d$ (`Fin d → ℤ`), valued in $\mathbb{N}$. -/
def intLInfDist {d : ℕ} (x y : Fin d → ℤ) : ℕ :=
  intLInfNorm (x - y)

/-- Definitional unfolding of `Combinatorics.Grid.intLInfDist`. -/
lemma intLInfDist_def {d : ℕ} (x y : Fin d → ℤ) :
    intLInfDist x y = intLInfNorm (x - y) := rfl

/-- Reflexivity of `Combinatorics.Grid.intLInfDist`. -/
@[simp, grind =]
lemma intLInfDist_self {d : ℕ} (x : Fin d → ℤ) : intLInfDist x x = 0 := by simp [intLInfDist]

/-- The $\ell_\infty$ distance from the origin equals `Combinatorics.Grid.intLInfNorm`. -/
@[simp, grind =]
lemma intLInfDist_zero_left {d : ℕ} (x : Fin d → ℤ) : intLInfDist 0 x = intLInfNorm x := by
  simp [intLInfDist]

/-- The $\ell_\infty$ distance to the origin equals `Combinatorics.Grid.intLInfNorm`. -/
@[simp, grind =]
lemma intLInfDist_zero_right {d : ℕ} (x : Fin d → ℤ) : intLInfDist x 0 = intLInfNorm x := by
  simp [intLInfDist]

/-- Symmetry of `Combinatorics.Grid.intLInfDist`. -/
lemma intLInfDist_comm {d : ℕ} (x y : Fin d → ℤ) : intLInfDist x y = intLInfDist y x := by
  rw [intLInfDist_def, intLInfDist_def, ← intLInfNorm_neg, neg_sub]

/-- Coordinatewise characterization of `intLInfDist x y ≤ r`: $|x_i - y_i| \le r$ for every
$i : \mathrm{Fin}\,d$. -/
lemma intLInfDist_le_iff {d : ℕ} {x y : Fin d → ℤ} {r : ℕ} :
    intLInfDist x y ≤ r ↔ ∀ i : Fin d, (x i - y i).natAbs ≤ r :=
  intLInfNorm_le_iff

/-- `Combinatorics.Grid.intLInfDist` vanishes if and only if the two points are equal. -/
lemma intLInfDist_eq_zero_iff {d : ℕ} {x y : Fin d → ℤ} :
    intLInfDist x y = 0 ↔ x = y := by
  rw [intLInfDist_def, intLInfNorm_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `Combinatorics.Grid.intLInfDist`. -/
lemma intLInfDist_triangle {d : ℕ} (x y z : Fin d → ℤ) :
    intLInfDist x z ≤ intLInfDist x y + intLInfDist y z := by
  rw [intLInfDist_def, intLInfDist_def, intLInfDist_def, ← sub_add_sub_cancel x y z]
  exact intLInfNorm_add_le (x - y) (y - z)

/-- Left translation invariance of `Combinatorics.Grid.intLInfDist`. -/
@[simp, grind =]
lemma intLInfDist_add_left {d : ℕ} (t x y : Fin d → ℤ) :
    intLInfDist (t + x) (t + y) = intLInfDist x y := by
  rw [intLInfDist_def, intLInfDist_def, add_sub_add_left_eq_sub]

/-- Right translation invariance of `Combinatorics.Grid.intLInfDist`. -/
@[simp, grind =]
lemma intLInfDist_add_right {d : ℕ} (x y t : Fin d → ℤ) :
    intLInfDist (x + t) (y + t) = intLInfDist x y := by
  rw [intLInfDist_def, intLInfDist_def, add_sub_add_right_eq_sub]

/-- Central inversion preserves `Combinatorics.Grid.intLInfDist`. -/
@[simp, grind =]
lemma intLInfDist_neg {d : ℕ} (x y : Fin d → ℤ) :
    intLInfDist (-x) (-y) = intLInfDist x y := by
  rw [intLInfDist_def, neg_sub_neg, ← intLInfDist_def, intLInfDist_comm]

/-- Distance comparison $\|x - y\|_\infty \le \|x - y\|_1$ on $\mathbb{Z}^d$. -/
lemma intLInfDist_le_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    intLInfDist x y ≤ intL1Dist x y :=
  intLInfNorm_le_intL1Norm (x - y)

/-- Distance comparison $\|x - y\|_1 \le d \|x - y\|_\infty$ on $\mathbb{Z}^d$. -/
lemma intL1Dist_le_mul_intLInfDist {d : ℕ} (x y : Fin d → ℤ) :
    intL1Dist x y ≤ d * intLInfDist x y :=
  intL1Norm_le_mul_intLInfNorm (x - y)

end Combinatorics.Grid

end IntLatticeNormsAndDistances

section IntLatticeAxisPointsAndBalls

namespace Combinatorics.Grid

/-- The axis lattice point $m e_i \in \mathbb{Z}^d$ (`Fin d → ℤ`) with coordinate $m$ at index $i$
and $0$ in all other coordinates. -/
def intAxisPoint (d : ℕ) (i : Fin d) (m : ℤ) : Fin d → ℤ :=
  Pi.single i m

/-- Definitional unfolding of `Combinatorics.Grid.intAxisPoint`. -/
lemma intAxisPoint_def (d : ℕ) (i : Fin d) (m : ℤ) :
    intAxisPoint d i m = Pi.single i m := rfl

/-- Coordinate evaluation of `Combinatorics.Grid.intAxisPoint`. -/
@[simp, grind =]
lemma intAxisPoint_apply (d : ℕ) (i : Fin d) (m : ℤ) (j : Fin d) :
    intAxisPoint d i m j = if j = i then m else 0 :=
  Pi.single_apply i m j

/-- Evaluating `Combinatorics.Grid.intAxisPoint` $d\;i\;m$ at its own coordinate $i$ yields $m$. -/
lemma intAxisPoint_apply_self (d : ℕ) (i : Fin d) (m : ℤ) :
    intAxisPoint d i m i = m := by simp

/-- Evaluating `Combinatorics.Grid.intAxisPoint` $d\;i\;m$ at any coordinate $j \ne i$ yields
$0$. -/
lemma intAxisPoint_apply_of_ne (d : ℕ) {i j : Fin d} (m : ℤ) (h : j ≠ i) :
    intAxisPoint d i m j = 0 := by simp [h]

/-- The axis point $0 \cdot e_i$ is $0 \in \mathbb{Z}^d$. -/
@[simp, grind =]
lemma intAxisPoint_zero (d : ℕ) (i : Fin d) :
    intAxisPoint d i 0 = 0 :=
  Pi.single_zero i

/-- Negating the axis point $m e_i$ yields $(-m) e_i$. -/
@[simp, grind =]
lemma intAxisPoint_neg (d : ℕ) (i : Fin d) (m : ℤ) :
    -intAxisPoint d i m = intAxisPoint d i (-m) := by
  ext j; simp only [Pi.neg_apply, intAxisPoint_apply]; split_ifs <;> simp

/-- Additivity of `Combinatorics.Grid.intAxisPoint` in the scalar coordinate $m$. -/
lemma intAxisPoint_add (d : ℕ) (i : Fin d) (m n : ℤ) :
    intAxisPoint d i (m + n) = intAxisPoint d i m + intAxisPoint d i n := by
  ext j; simp only [Pi.add_apply, intAxisPoint_apply]; split_ifs <;> simp

/-- The $\ell_1$ norm of the axis point $m e_i$ is $|m|$. -/
@[simp, grind =]
lemma intL1Norm_intAxisPoint (d : ℕ) (i : Fin d) (m : ℤ) :
    intL1Norm (intAxisPoint d i m) = m.natAbs := by
  rw [intL1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- The $\ell_\infty$ norm of the axis point $m e_i$ is $|m|$. -/
@[simp, grind =]
lemma intLInfNorm_intAxisPoint (d : ℕ) (i : Fin d) (m : ℤ) :
    intLInfNorm (intAxisPoint d i m) = m.natAbs := by
  refine le_antisymm (intLInfNorm_le_iff.mpr fun j ↦ ?_)
    (by simpa using natAbs_le_intLInfNorm (intAxisPoint d i m) i)
  by_cases hj : j = i <;> simp [hj]

/-- The finite closed $\ell_\infty$ ball $B^\infty_r(c) = \{x \in \mathbb{Z}^d \mid
\|c - x\|_\infty \le r\}$ centered at $c \in \mathbb{Z}^d$ of radius $r \in \mathbb{N}$. -/
def intLInfBall {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ))

/-- Definitional unfolding of `Combinatorics.Grid.intLInfBall`. -/
lemma intLInfBall_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intLInfBall c r =
      Fintype.piFinset fun i : Fin d ↦ Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ)) := rfl

/-- Membership characterization for `Combinatorics.Grid.intLInfBall`: $x \in B^\infty_r(c)$ if
and only if $\|c - x\|_\infty \le r$. -/
@[simp, grind =]
lemma mem_intLInfBall {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} :
    x ∈ intLInfBall c r ↔ intLInfDist c x ≤ r := by
  rw [intLInfBall_def, Fintype.mem_piFinset, intLInfDist_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc]; omega

/-- The finite $\ell_\infty$ sphere $S^\infty_r(c) = \{x \in \mathbb{Z}^d \mid
\|c - x\|_\infty = r\}$ centered at $c \in \mathbb{Z}^d$ of radius $r \in \mathbb{N}$. -/
def intLInfSphere {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall c r).filter fun x ↦ intLInfDist c x = r

/-- Definitional unfolding of `Combinatorics.Grid.intLInfSphere`. -/
lemma intLInfSphere_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intLInfSphere c r = (intLInfBall c r).filter fun x ↦ intLInfDist c x = r := rfl

/-- Membership characterization for `Combinatorics.Grid.intLInfSphere`: $x \in S^\infty_r(c)$ if
and only if $\|c - x\|_\infty = r$. -/
@[simp, grind =]
lemma mem_intLInfSphere {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} :
    x ∈ intLInfSphere c r ↔ intLInfDist c x = r := by
  rw [intLInfSphere_def, Finset.mem_filter, mem_intLInfBall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- The finite closed $\ell_1$ ball $B^1_r(c) = \{x \in \mathbb{Z}^d \mid \|c - x\|_1 \le r\}$
centered at $c \in \mathbb{Z}^d$ of radius $r \in \mathbb{N}$. -/
def intL1Ball {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall c r).filter fun x ↦ intL1Dist c x ≤ r

/-- Definitional unfolding of `Combinatorics.Grid.intL1Ball`. -/
lemma intL1Ball_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intL1Ball c r = (intLInfBall c r).filter fun x ↦ intL1Dist c x ≤ r := rfl

/-- Membership characterization for `Combinatorics.Grid.intL1Ball`: $x \in B^1_r(c)$ if and only
if $\|c - x\|_1 \le r$. -/
@[simp, grind =]
lemma mem_intL1Ball {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} :
    x ∈ intL1Ball c r ↔ intL1Dist c x ≤ r := by
  rw [intL1Ball_def, Finset.mem_filter, mem_intLInfBall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(intLInfDist_le_intL1Dist c x).trans h, h⟩⟩

/-- The finite $\ell_1$ sphere $S^1_r(c) = \{x \in \mathbb{Z}^d \mid \|c - x\|_1 = r\}$ centered at
$c \in \mathbb{Z}^d$ of radius $r \in \mathbb{N}$. -/
def intL1Sphere {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall c r).filter fun x ↦ intL1Dist c x = r

/-- Definitional unfolding of `Combinatorics.Grid.intL1Sphere`. -/
lemma intL1Sphere_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intL1Sphere c r = (intLInfBall c r).filter fun x ↦ intL1Dist c x = r := rfl

/-- Membership characterization for `Combinatorics.Grid.intL1Sphere`: $x \in S^1_r(c)$ if and
only if $\|c - x\|_1 = r$. -/
@[simp, grind =]
lemma mem_intL1Sphere {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} :
    x ∈ intL1Sphere c r ↔ intL1Dist c x = r := by
  rw [intL1Sphere_def, Finset.mem_filter, mem_intLInfBall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(intLInfDist_le_intL1Dist c x).trans h.le, h⟩⟩

/-- Every center $c \in \mathbb{Z}^d$ belongs to its own $\ell_1$ closed ball $B^1_r(c)$. -/
lemma self_mem_intL1Ball {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : c ∈ intL1Ball c r := by simp

/-- Every center $c \in \mathbb{Z}^d$ belongs to its own $\ell_\infty$ closed ball
$B^\infty_r(c)$. -/
lemma self_mem_intLInfBall {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : c ∈ intLInfBall c r := by
  simp

/-- The radius-$0$ $\ell_1$ closed ball around $c$ is the singleton $\{c\}$. -/
lemma intL1Ball_zero {d : ℕ} (c : Fin d → ℤ) : intL1Ball c 0 = {c} := by
  ext x; rw [mem_intL1Ball, Finset.mem_singleton, Nat.le_zero, intL1Dist_eq_zero_iff, eq_comm]

/-- The radius-$0$ $\ell_1$ sphere around $c$ is the singleton $\{c\}$. -/
lemma intL1Sphere_zero {d : ℕ} (c : Fin d → ℤ) : intL1Sphere c 0 = {c} := by
  ext x; rw [mem_intL1Sphere, Finset.mem_singleton, intL1Dist_eq_zero_iff, eq_comm]

/-- The radius-$0$ $\ell_\infty$ closed ball around $c$ is the singleton $\{c\}$. -/
lemma intLInfBall_zero {d : ℕ} (c : Fin d → ℤ) : intLInfBall c 0 = {c} := by
  ext x; rw [mem_intLInfBall, Finset.mem_singleton, Nat.le_zero, intLInfDist_eq_zero_iff, eq_comm]

/-- The radius-$0$ $\ell_\infty$ sphere around $c$ is the singleton $\{c\}$. -/
lemma intLInfSphere_zero {d : ℕ} (c : Fin d → ℤ) : intLInfSphere c 0 = {c} := by
  ext x; rw [mem_intLInfSphere, Finset.mem_singleton, intLInfDist_eq_zero_iff, eq_comm]

/-- Every $\ell_1$ sphere $S^1_r(c)$ is a subset of $B^1_r(c)$. -/
lemma intL1Sphere_subset_intL1Ball {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intL1Sphere c r ⊆ intL1Ball c r :=
  fun _ hx ↦ mem_intL1Ball.mpr (mem_intL1Sphere.mp hx).le

/-- Every $\ell_\infty$ sphere $S^\infty_r(c)$ is a subset of $B^\infty_r(c)$. -/
lemma intLInfSphere_subset_intLInfBall {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intLInfSphere c r ⊆ intLInfBall c r :=
  fun _ hx ↦ mem_intLInfBall.mpr (mem_intLInfSphere.mp hx).le

/-- Monotonicity of $\ell_1$ closed balls with respect to radius: $r_1 \le r_2$ implies
$B^1_{r_1}(c) \subseteq B^1_{r_2}(c)$. -/
lemma intL1Ball_mono {d : ℕ} (c : Fin d → ℤ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    intL1Ball c r₁ ⊆ intL1Ball c r₂ :=
  fun _ hx ↦ mem_intL1Ball.mpr ((mem_intL1Ball.mp hx).trans h)

/-- Monotonicity of $\ell_\infty$ closed balls with respect to radius: $r_1 \le r_2$ implies
$B^\infty_{r_1}(c) \subseteq B^\infty_{r_2}(c)$. -/
lemma intLInfBall_mono {d : ℕ} (c : Fin d → ℤ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    intLInfBall c r₁ ⊆ intLInfBall c r₂ :=
  fun _ hx ↦ mem_intLInfBall.mpr ((mem_intLInfBall.mp hx).trans h)

/-- Shell decomposition: $S^1_{r+1}(c) = B^1_{r+1}(c) \setminus B^1_r(c)$. -/
lemma intL1Sphere_eq_sdiff {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intL1Sphere c (r + 1) = intL1Ball c (r + 1) \ intL1Ball c r := by
  ext x; simp only [mem_intL1Sphere, Finset.mem_sdiff, mem_intL1Ball]; omega

/-- Shell decomposition: $S^\infty_{r+1}(c) = B^\infty_{r+1}(c) \setminus B^\infty_r(c)$. -/
lemma intLInfSphere_eq_sdiff {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intLInfSphere c (r + 1) = intLInfBall c (r + 1) \ intLInfBall c r := by
  ext x; simp only [mem_intLInfSphere, Finset.mem_sdiff, mem_intLInfBall]; omega

/-- Every $\ell_1$ closed ball $B^1_r(c)$ is contained in the $\ell_\infty$ closed ball
$B^\infty_r(c)$ of the same center and radius. -/
theorem intL1Ball_subset_intLInfBall {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intL1Ball c r ⊆ intLInfBall c r :=
  fun x hx ↦ mem_intLInfBall.mpr ((intLInfDist_le_intL1Dist c x).trans (mem_intL1Ball.mp hx))

/-- Every $\ell_\infty$ closed ball $B^\infty_r(c)$ in $\mathbb{Z}^d$ is contained in the $\ell_1$
closed ball $B^1_{d r}(c)$. -/
theorem intLInfBall_subset_intL1Ball_mul {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intLInfBall c r ⊆ intL1Ball c (d * r) :=
  fun x hx ↦ mem_intL1Ball.mpr
    ((intL1Dist_le_mul_intLInfDist c x).trans (Nat.mul_le_mul_left d (mem_intLInfBall.mp hx)))

/-- The shifted axis point $c + r e_i$ belongs to the $\ell_1$ sphere $S^1_r(c)$. -/
lemma add_intAxisPoint_mem_intL1Sphere {d : ℕ} (c : Fin d → ℤ) (i : Fin d) (r : ℕ) :
    c + intAxisPoint d i (r : ℤ) ∈ intL1Sphere c r := by simp [intL1Dist_def]

/-- The shifted axis point $c - r e_i$ belongs to the $\ell_1$ sphere $S^1_r(c)$. -/
lemma sub_intAxisPoint_mem_intL1Sphere {d : ℕ} (c : Fin d → ℤ) (i : Fin d) (r : ℕ) :
    c - intAxisPoint d i (r : ℤ) ∈ intL1Sphere c r := by
  rw [mem_intL1Sphere, intL1Dist_def, sub_sub_cancel]; simp

/-- The shifted axis point $c + r e_i$ belongs to the $\ell_\infty$ sphere $S^\infty_r(c)$. -/
lemma add_intAxisPoint_mem_intLInfSphere {d : ℕ} (c : Fin d → ℤ) (i : Fin d) (r : ℕ) :
    c + intAxisPoint d i (r : ℤ) ∈ intLInfSphere c r := by simp [intLInfDist_def]

/-- The shifted axis point $c - r e_i$ belongs to the $\ell_\infty$ sphere $S^\infty_r(c)$. -/
lemma sub_intAxisPoint_mem_intLInfSphere {d : ℕ} (c : Fin d → ℤ) (i : Fin d) (r : ℕ) :
    c - intAxisPoint d i (r : ℤ) ∈ intLInfSphere c r := by
  rw [mem_intLInfSphere, intLInfDist_def, sub_sub_cancel]; simp

/-- The axis point $r e_i$ belongs to the origin-centered $\ell_1$ sphere $S^1_r(0)$. -/
lemma intAxisPoint_mem_intL1Sphere (d : ℕ) (i : Fin d) (r : ℕ) :
    intAxisPoint d i (r : ℤ) ∈ intL1Sphere 0 r := by simp

/-- The negated axis point $-r e_i$ belongs to the origin-centered $\ell_1$ sphere $S^1_r(0)$. -/
lemma neg_intAxisPoint_mem_intL1Sphere (d : ℕ) (i : Fin d) (r : ℕ) :
    -intAxisPoint d i (r : ℤ) ∈ intL1Sphere 0 r := by simp

/-- The axis point $r e_i$ belongs to the origin-centered $\ell_\infty$ sphere $S^\infty_r(0)$. -/
lemma intAxisPoint_mem_intLInfSphere (d : ℕ) (i : Fin d) (r : ℕ) :
    intAxisPoint d i (r : ℤ) ∈ intLInfSphere 0 r := by simp

/-- The negated axis point $-r e_i$ belongs to the origin-centered $\ell_\infty$ sphere
$S^\infty_r(0)$. -/
lemma neg_intAxisPoint_mem_intLInfSphere (d : ℕ) (i : Fin d) (r : ℕ) :
    -intAxisPoint d i (r : ℤ) ∈ intLInfSphere 0 r := by simp

end Combinatorics.Grid

end IntLatticeAxisPointsAndBalls

section IntLatticeGraphNeighborsAndAutomorphisms

open Combinatorics.Grid

namespace SimpleGraph

/-- The $d$-dimensional nearest-neighbor integer lattice graph on $\mathbb{Z}^d$ (`Fin d → ℤ`),
in which two lattice points $x, y$ are adjacent if and only if
$\sum_{i=0}^{d-1} |x_i - y_i| = 1$. -/
def intLatticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := ∑ i : Fin d, |x i - y i| = 1
  symm.symm _ _ h := by simp_rw [abs_sub_comm]; exact h
  loopless.irrefl _ h := by simp at h

/-- Decidable adjacency relation on `SimpleGraph.intLatticeGraph`. -/
instance instDecidableRelIntLatticeGraphAdj (d : ℕ) :
    DecidableRel (intLatticeGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (∑ i : Fin d, |x i - y i| = 1))

/-- Definitional unfolding of `SimpleGraph.intLatticeGraph`. -/
lemma intLatticeGraph_def (d : ℕ) :
    intLatticeGraph d =
      { Adj := fun x y ↦ ∑ i : Fin d, |x i - y i| = 1
        symm.symm := fun _ _ h ↦ by simp_rw [abs_sub_comm]; exact h
        loopless.irrefl := fun _ h ↦ by simp at h } := rfl

/-- Adjacency in `SimpleGraph.intLatticeGraph` is $\sum_{i=0}^{d-1} |x_i - y_i| = 1$. -/
@[simp, grind =]
lemma intLatticeGraph_adj {d : ℕ} {x y : Fin d → ℤ} :
    (intLatticeGraph d).Adj x y ↔ ∑ i : Fin d, |x i - y i| = 1 := Iff.rfl

/-- Adjacency in `SimpleGraph.intLatticeGraph` is unit $\ell_1$ distance
`Combinatorics.Grid.intL1Dist` $x\;y = 1$. -/
lemma intLatticeGraph_adj_iff_intL1Dist_eq_one {d : ℕ} {x y : Fin d → ℤ} :
    (intLatticeGraph d).Adj x y ↔ intL1Dist x y = 1 := by
  rw [intLatticeGraph_adj, ← natCast_intL1Dist]
  exact_mod_cast Iff.rfl

/-- Coordinate characterization of adjacency in `SimpleGraph.intLatticeGraph`: two lattice points
are adjacent if and only if they agree in all coordinates except a unique $i : \mathrm{Fin}\,d$
where $|x_i - y_i| = 1$. -/
lemma intLatticeGraph_adj_iff_exists_unique_coord {d : ℕ} {x y : Fin d → ℤ} :
    (intLatticeGraph d).Adj x y ↔
      ∃ i : Fin d, (∀ j : Fin d, j ≠ i → x j = y j) ∧ |x i - y i| = 1 := by
  rw [intLatticeGraph_adj]
  constructor
  · intro hsum
    obtain ⟨i, _, hi0⟩ : ∃ i ∈ (Finset.univ : Finset (Fin d)), |x i - y i| ≠ 0 := by
      by_contra! hall
      have := Finset.sum_eq_zero hall
      omega
    have hpos : 1 ≤ |x i - y i| := by have := abs_nonneg (x i - y i); omega
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |x j - y j|) (Finset.mem_univ i)] at hsum
    have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hi1 : |x i - y i| = 1 := by omega
    have hrest0 : ∑ j ∈ Finset.univ.erase i, |x j - y j| = 0 := by omega
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hrest0
    exact ⟨i, fun j hj ↦ sub_eq_zero.mp
      (abs_eq_zero.mp (hall0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))), hi1⟩
  · rintro ⟨i, heq, habs⟩
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [heq j hj])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))), habs]

/-- The explicit $2d$-element `Finset` of unit-step neighbors
$\{x + e_i \mid i < d\} \cup \{x - e_i \mid i < d\}$ of $x \in \mathbb{Z}^d$ in
`SimpleGraph.intLatticeGraph`. -/
def intLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image fun i : Fin d ↦ x + intAxisPoint d i 1) ∪
    (Finset.univ.image fun i : Fin d ↦ x - intAxisPoint d i 1)

/-- Definitional unfolding of `SimpleGraph.intLatticeNeighbors`. -/
lemma intLatticeNeighbors_def {d : ℕ} (x : Fin d → ℤ) :
    intLatticeNeighbors x =
      (Finset.univ.image fun i : Fin d ↦ x + intAxisPoint d i 1) ∪
        (Finset.univ.image fun i : Fin d ↦ x - intAxisPoint d i 1) := rfl

/-- A lattice point $y$ belongs to `SimpleGraph.intLatticeNeighbors` $x$ if and only if $x$ and
$y$ are adjacent in `SimpleGraph.intLatticeGraph`. -/
@[simp, grind =]
lemma mem_intLatticeNeighbors {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ intLatticeNeighbors x ↔ (intLatticeGraph d).Adj x y := by
  rw [intLatticeNeighbors_def, Finset.mem_union, Finset.mem_image, Finset.mem_image,
    intLatticeGraph_adj_iff_exists_unique_coord]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;>
      exact ⟨i, fun j hj ↦ by simp [hj], by simp [← Int.natCast_natAbs]⟩
  · rintro ⟨i, heq, habs⟩
    have hcases : x i - y i = 1 ∨ x i - y i = -1 := by
      simp only [← Int.natCast_natAbs] at habs; omega
    rcases hcases with hneg | hpos
    · right
      refine ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj, heq j hj]
    · left
      refine ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj, heq j hj]

/-- Every lattice point $x \in \mathbb{Z}^d$ has $2d$ neighbors in
`SimpleGraph.intLatticeNeighbors`. -/
@[simp, grind =]
lemma card_intLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) :
    (intLatticeNeighbors x).card = 2 * d := by
  rw [intLatticeNeighbors_def, Finset.card_union_of_disjoint]
  · have hinj₁ : Function.Injective (fun i : Fin d ↦ x + intAxisPoint d i 1) :=
      fun i j h ↦ by
        have h' := congr_fun h i
        simp only [Pi.add_apply, intAxisPoint_apply, ↓reduceIte, add_right_inj] at h'
        by_contra hij; simp [hij] at h'
    have hinj₂ : Function.Injective (fun i : Fin d ↦ x - intAxisPoint d i 1) :=
      fun i j h ↦ by
        have h' := congr_fun h i
        simp only [Pi.sub_apply, intAxisPoint_apply, ↓reduceIte, sub_right_inj] at h'
        by_contra hij; simp [hij] at h'
    rw [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
      Finset.card_fin, two_mul]
  · rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hy₂
    have hi := congr_fun hEq i
    by_cases hij : i = j
    · subst hij; simp at hi; omega
    · simp [hij] at hi

/-- Every vertex in `SimpleGraph.intLatticeGraph` has a finite neighbor set enumerated by
`SimpleGraph.intLatticeNeighbors`. -/
instance instFintypeIntLatticeGraphNeighborSet (d : ℕ) (x : Fin d → ℤ) :
    Fintype ((intLatticeGraph d).neighborSet x) :=
  Fintype.ofFinset (intLatticeNeighbors x) fun _ ↦ mem_intLatticeNeighbors

/-- The `neighborFinset` of $x$ in `SimpleGraph.intLatticeGraph` equals
`SimpleGraph.intLatticeNeighbors` $x$. -/
@[simp]
lemma intLatticeGraph_neighborFinset {d : ℕ} (x : Fin d → ℤ) :
    (intLatticeGraph d).neighborFinset x = intLatticeNeighbors x := by
  ext y; simp only [mem_neighborFinset, mem_intLatticeNeighbors]

/-- Every lattice point in $\mathbb{Z}^d$ has degree $2d$ in `SimpleGraph.intLatticeGraph`. -/
@[simp]
theorem intLatticeGraph_degree {d : ℕ} (x : Fin d → ℤ) :
    (intLatticeGraph d).degree x = 2 * d := by
  rw [← card_neighborFinset_eq_degree, intLatticeGraph_neighborFinset, card_intLatticeNeighbors]

/-- The $d$-dimensional integer lattice graph `SimpleGraph.intLatticeGraph` is regular of degree
$2d$. -/
theorem isRegularOfDegree_intLatticeGraph (d : ℕ) :
    (intLatticeGraph d).IsRegularOfDegree (2 * d) :=
  intLatticeGraph_degree

/-- Translation by $t \in \mathbb{Z}^d$ as a graph automorphism of `SimpleGraph.intLatticeGraph`. -/
def intLatticeTranslateIso {d : ℕ} (t : Fin d → ℤ) :
    intLatticeGraph d ≃g intLatticeGraph d where
  toFun x := x + t
  invFun x := x - t
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_add_right,
      implies_true]

/-- Definitional unfolding of the underlying map of `SimpleGraph.intLatticeTranslateIso`. -/
lemma intLatticeTranslateIso_def {d : ℕ} (t : Fin d → ℤ) :
    (intLatticeTranslateIso t : (Fin d → ℤ) → Fin d → ℤ) = fun x ↦ x + t := rfl

/-- Forward action of `SimpleGraph.intLatticeTranslateIso`: translation $x \mapsto x + t$. -/
@[simp, grind =]
lemma intLatticeTranslateIso_apply {d : ℕ} (t x : Fin d → ℤ) :
    intLatticeTranslateIso t x = x + t := rfl

/-- Inverse action of `SimpleGraph.intLatticeTranslateIso`: subtraction $x \mapsto x - t$. -/
@[simp, grind =]
lemma intLatticeTranslateIso_symm_apply {d : ℕ} (t x : Fin d → ℤ) :
    (intLatticeTranslateIso t).symm x = x - t := rfl

/-- Central inversion $x \mapsto -x$ as a graph automorphism of `SimpleGraph.intLatticeGraph`. -/
def intLatticeNegIso (d : ℕ) : intLatticeGraph d ≃g intLatticeGraph d where
  toEquiv := Equiv.neg (Fin d → ℤ)
  map_rel_iff' := by
    simp only [Equiv.neg_apply, intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_neg,
      implies_true]

/-- Definitional unfolding of the underlying map of `SimpleGraph.intLatticeNegIso`. -/
lemma intLatticeNegIso_def (d : ℕ) :
    (intLatticeNegIso d : (Fin d → ℤ) → Fin d → ℤ) = fun x ↦ -x := rfl

/-- Forward action of `SimpleGraph.intLatticeNegIso`: central inversion $x \mapsto -x$. -/
@[simp, grind =]
lemma intLatticeNegIso_apply (d : ℕ) (x : Fin d → ℤ) :
    intLatticeNegIso d x = -x := rfl

/-- Inverse action of `SimpleGraph.intLatticeNegIso`: central inversion $x \mapsto -x$. -/
@[simp, grind =]
lemma intLatticeNegIso_symm_apply (d : ℕ) (x : Fin d → ℤ) :
    (intLatticeNegIso d).symm x = -x := rfl

/-- Permuting coordinates by a bijection $\sigma : \mathrm{Fin}\,d \simeq \mathrm{Fin}\,d$ as a
graph automorphism of `SimpleGraph.intLatticeGraph`. -/
def intLatticeSwapCoordIso {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    intLatticeGraph d ≃g intLatticeGraph d where
  toEquiv := Equiv.piCongrLeft' (fun _ ↦ ℤ) σ
  map_rel_iff' {x y} := by
    simp only [Equiv.piCongrLeft'_apply, intLatticeGraph_adj]
    rw [Equiv.sum_comp σ.symm (fun i ↦ |x i - y i|)]

/-- Definitional unfolding of the underlying map of `SimpleGraph.intLatticeSwapCoordIso`. -/
lemma intLatticeSwapCoordIso_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (intLatticeSwapCoordIso σ : (Fin d → ℤ) → Fin d → ℤ) =
      fun x i ↦ x (σ.symm i) := rfl

/-- Forward coordinate evaluation of `SimpleGraph.intLatticeSwapCoordIso`. -/
@[simp, grind =]
lemma intLatticeSwapCoordIso_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ)
    (i : Fin d) :
    intLatticeSwapCoordIso σ x i = x (σ.symm i) := rfl

/-- Inverse coordinate evaluation of `SimpleGraph.intLatticeSwapCoordIso`. -/
@[simp, grind =]
lemma intLatticeSwapCoordIso_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ)
    (i : Fin d) :
    (intLatticeSwapCoordIso σ).symm x i = x (σ i) := by
  simp [intLatticeSwapCoordIso]

/-- Reflecting coordinate $i$ ($x_i \mapsto -x_i$) while fixing all other coordinates as a
self-inverse graph automorphism of `SimpleGraph.intLatticeGraph`. -/
def intLatticeFlipCoordIso {d : ℕ} (i : Fin d) :
    intLatticeGraph d ≃g intLatticeGraph d where
  toFun x := Function.update x i (-x i)
  invFun x := Function.update x i (-x i)
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, intLatticeGraph_adj]
    refine (congrArg (· = 1) (Finset.sum_congr rfl fun j _ ↦ ?_)).to_iff
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, neg_sub_neg, abs_sub_comm]
    · simp [hj]

/-- Definitional unfolding of the underlying map of `SimpleGraph.intLatticeFlipCoordIso`. -/
lemma intLatticeFlipCoordIso_def {d : ℕ} (i : Fin d) :
    (intLatticeFlipCoordIso i : (Fin d → ℤ) → Fin d → ℤ) =
      fun x ↦ Function.update x i (-x i) := rfl

/-- Forward coordinate evaluation of `SimpleGraph.intLatticeFlipCoordIso`. -/
@[simp, grind =]
lemma intLatticeFlipCoordIso_apply {d : ℕ} (i : Fin d) (x : Fin d → ℤ) (j : Fin d) :
    intLatticeFlipCoordIso i x j = if j = i then -x i else x j :=
  Function.update_apply x i (-x i) j

/-- Inverse coordinate evaluation of `SimpleGraph.intLatticeFlipCoordIso`. -/
@[simp, grind =]
lemma intLatticeFlipCoordIso_symm_apply {d : ℕ} (i : Fin d) (x : Fin d → ℤ) (j : Fin d) :
    (intLatticeFlipCoordIso i).symm x j = if j = i then -x i else x j :=
  Function.update_apply x i (-x i) j

end SimpleGraph

end IntLatticeGraphNeighborsAndAutomorphisms

section IntLatticeGraphMetricAndSphereCrossing

open Combinatorics.Grid

namespace SimpleGraph

/-- Under adjacency in `SimpleGraph.intLatticeGraph`, the $\ell_1$ distances from any fixed center
$c \in \mathbb{Z}^d$ to $x$ and $y$ differ by exactly $1$:
$|\|c - x\|_1 - \|c - y\|_1| = 1$. -/
theorem abs_intL1Dist_sub_eq_one_of_adj {d : ℕ} (c : Fin d → ℤ) {x y : Fin d → ℤ}
    (hadj : (intLatticeGraph d).Adj x y) :
    |((intL1Dist c x : ℤ) - (intL1Dist c y : ℤ))| = 1 := by
  obtain ⟨i, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
  rw [natCast_intL1Dist, natCast_intL1Dist,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ |c j - x j|) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ |c j - y j|) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, |c j - x j| =
      ∑ j ∈ Finset.univ.erase i, |c j - y j| :=
    Finset.sum_congr rfl fun j hj ↦ by rw [heq j (Finset.ne_of_mem_erase hj)]
  rw [hrest, add_sub_add_right_eq_sub]
  simp only [← Int.natCast_natAbs] at habs ⊢
  omega

/-- Under adjacency in `SimpleGraph.intLatticeGraph`, the $\ell_\infty$ distance from any center
$c \in \mathbb{Z}^d$ changes by at most $1$: $\|c - x\|_\infty \le \|c - y\|_\infty + 1$. -/
theorem intLInfDist_le_add_one_of_adj {d : ℕ} (c : Fin d → ℤ) {x y : Fin d → ℤ}
    (hadj : (intLatticeGraph d).Adj x y) :
    intLInfDist c x ≤ intLInfDist c y + 1 := by
  have h1 : intLInfDist y x ≤ 1 := by
    refine (intLInfDist_le_intL1Dist y x).trans ?_
    rw [intL1Dist_comm, intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj]
  exact (intLInfDist_triangle c y x).trans (Nat.add_le_add_left h1 _)

/-- Every walk from $x$ to $y$ in `SimpleGraph.intLatticeGraph` has length at least
`Combinatorics.Grid.intL1Dist` $x\;y$. -/
lemma intL1Dist_le_walk_length {d : ℕ} {x y : Fin d → ℤ} (w : (intLatticeGraph d).Walk x y) :
    intL1Dist x y ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    rw [Walk.length_cons]
    calc
      intL1Dist a c ≤ intL1Dist a b + intL1Dist b c := intL1Dist_triangle a b c
      _ = 1 + intL1Dist b c := by rw [intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj]
      _ ≤ 1 + p.length := Nat.add_le_add_left ih 1
      _ = p.length + 1 := Nat.add_comm 1 p.length

/-- Between any two lattice points $x, y \in \mathbb{Z}^d$, there exists a walk in
`SimpleGraph.intLatticeGraph` of length equal to `Combinatorics.Grid.intL1Dist` $x\;y$. -/
lemma exists_walk_length_eq_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    ∃ w : (intLatticeGraph d).Walk x y, w.length = intL1Dist x y := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, intL1Dist x y = n := ⟨intL1Dist x y, rfl⟩
  induction n generalizing x with
  | zero =>
    have hxy : x = y := intL1Dist_eq_zero_iff.mp hn
    subst hxy
    exact ⟨Walk.nil, by simp⟩
  | succ n ih =>
    have hne : x ≠ y := fun h ↦ by subst h; simp at hn
    obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ y i := by
      by_contra! h; exact hne (funext h)
    let step : ℤ := if x i < y i then 1 else -1
    let x' : Fin d → ℤ := x + intAxisPoint d i step
    have hadj : (intLatticeGraph d).Adj x x' := by
      rw [intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨i, fun j hj ↦ by simp [x', hj], ?_⟩
      simp only [x', Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step, ← Int.natCast_natAbs]
      split_ifs <;> omega
    have hdist : intL1Dist x' y = n := by
      have hcast : (intL1Dist x' y : ℤ) = (intL1Dist x y : ℤ) - 1 := by
        rw [natCast_intL1Dist, natCast_intL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x' j - y j|) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x j - y j|) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, |x' j - y j| =
            ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
          Finset.sum_congr rfl fun j hj ↦ by simp [x', Finset.ne_of_mem_erase hj]
        rw [hrest, show x' i = x i + step by simp [x']]
        simp only [step, ← Int.natCast_natAbs]
        split_ifs <;> omega
      omega
    obtain ⟨p, hp⟩ := ih x' hdist
    exact ⟨Walk.cons hadj p, by rw [Walk.length_cons, hp, hdist, hn]⟩

/-- The $d$-dimensional integer lattice graph `SimpleGraph.intLatticeGraph` is connected for every
dimension $d \in \mathbb{N}$. -/
theorem connected_intLatticeGraph (d : ℕ) : (intLatticeGraph d).Connected where
  preconnected x y := let ⟨w, _⟩ := exists_walk_length_eq_intL1Dist x y; ⟨w⟩
  nonempty := ⟨0⟩

/-- Graph distance on `SimpleGraph.intLatticeGraph` coincides with `Combinatorics.Grid.intL1Dist`
for all $x, y \in \mathbb{Z}^d$. -/
@[simp, grind =]
theorem intLatticeGraph_dist_eq_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    (intLatticeGraph d).dist x y = intL1Dist x y := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_length_eq_intL1Dist x y
    exact ((intLatticeGraph d).dist_le w).trans hw.le
  · obtain ⟨w, hw⟩ := (connected_intLatticeGraph d).exists_walk_length_eq_dist x y
    exact (intL1Dist_le_walk_length w).trans hw.le

/-- General discrete boundary-crossing lemma for step-bounded functions along walks: if
$f : V \to \mathbb{N}$ increases by at most $1$ along every edge of $G$, then any walk
$w : u \leadsto v$ starting at $f(u) \le r$ and ending at $f(v) > r$ traverses an edge
$s(a, b) \in w.\mathrm{edges}$ between vertices $a, b \in w.\mathrm{support}$ with
$G.\mathrm{Adj}\;a\;b$, $f(a) = r$, and $f(b) = r + 1$. -/
theorem Walk.exists_dart_of_step_le_one {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hstep : ∀ ⦃x y : V⦄, G.Adj x y → f y ≤ f x + 1)
    {u v : V} (w : G.Walk u v) {r : ℕ} (hu : f u ≤ r) (hv : r < f v) :
    ∃ a b : V, s(a, b) ∈ w.edges ∧ a ∈ w.support ∧ b ∈ w.support ∧
      G.Adj a b ∧ f a = r ∧ f b = r + 1 := by
  induction w with
  | nil => omega
  | @cons x y z hadj p ih =>
    by_cases hy : f y ≤ r
    · obtain ⟨a, b, he, ha, hb, hab, hfa, hfb⟩ := ih hy hv
      exact ⟨a, b, List.mem_cons_of_mem _ he, List.mem_cons_of_mem x ha,
        List.mem_cons_of_mem x hb, hab, hfa, hfb⟩
    · have hle := hstep hadj
      exact ⟨x, y, by simp, Walk.start_mem_support _, by simp, hadj, by omega, by omega⟩

/-- Any walk $w$ in `SimpleGraph.intLatticeGraph` starting inside the $\ell_1$ closed ball
$B^1_r(c)$ and ending outside $B^1_r(c)$ traverses an edge $s(a, b) \in w.\mathrm{edges}$ from
$a \in S^1_r(c)$ to $b \in S^1_{r+1}(c)$. -/
theorem exists_mem_intL1Sphere_adj_of_walk {d : ℕ} {c u v : Fin d → ℤ} {r : ℕ}
    (w : (intLatticeGraph d).Walk u v) (hu : u ∈ intL1Ball c r) (hv : v ∉ intL1Ball c r) :
    ∃ a b : Fin d → ℤ, s(a, b) ∈ w.edges ∧ a ∈ w.support ∧ b ∈ w.support ∧
      (intLatticeGraph d).Adj a b ∧ a ∈ intL1Sphere c r ∧ b ∈ intL1Sphere c (r + 1) := by
  rw [mem_intL1Ball] at hu hv
  have hstep : ∀ ⦃x y : Fin d → ℤ⦄, (intLatticeGraph d).Adj x y →
      intL1Dist c y ≤ intL1Dist c x + 1 := fun x y hadj ↦ by
    have h1 := abs_intL1Dist_sub_eq_one_of_adj c hadj
    simp only [← Int.natCast_natAbs] at h1; omega
  obtain ⟨a, b, he, ha, hb, hab, hfa, hfb⟩ :=
    Walk.exists_dart_of_step_le_one hstep w hu (by omega)
  exact ⟨a, b, he, ha, hb, hab, mem_intL1Sphere.mpr hfa, mem_intL1Sphere.mpr hfb⟩

/-- Any walk $w$ in `SimpleGraph.intLatticeGraph` starting inside the $\ell_\infty$ closed ball
$B^\infty_r(c)$ and ending outside $B^\infty_r(c)$ traverses an edge $s(a, b) \in w.\mathrm{edges}$
from $a \in S^\infty_r(c)$ to $b \in S^\infty_{r+1}(c)$. -/
theorem exists_mem_intLInfSphere_adj_of_walk {d : ℕ} {c u v : Fin d → ℤ} {r : ℕ}
    (w : (intLatticeGraph d).Walk u v) (hu : u ∈ intLInfBall c r) (hv : v ∉ intLInfBall c r) :
    ∃ a b : Fin d → ℤ, s(a, b) ∈ w.edges ∧ a ∈ w.support ∧ b ∈ w.support ∧
      (intLatticeGraph d).Adj a b ∧ a ∈ intLInfSphere c r ∧
        b ∈ intLInfSphere c (r + 1) := by
  rw [mem_intLInfBall] at hu hv
  have hstep : ∀ ⦃x y : Fin d → ℤ⦄, (intLatticeGraph d).Adj x y →
      intLInfDist c y ≤ intLInfDist c x + 1 :=
    fun _ _ hadj ↦ intLInfDist_le_add_one_of_adj c hadj.symm
  obtain ⟨a, b, he, ha, hb, hab, hfa, hfb⟩ :=
    Walk.exists_dart_of_step_le_one hstep w hu (by omega)
  exact ⟨a, b, he, ha, hb, hab, mem_intLInfSphere.mpr hfa, mem_intLInfSphere.mpr hfb⟩

end SimpleGraph

end IntLatticeGraphMetricAndSphereCrossing

section RootedWalkCounts

namespace SimpleGraph

/-- Prepending a fixed initial step $h : G.\mathrm{Adj}\;u\;w$ is injective on endpoint-bundled
walks starting at $w$. -/
lemma Walk.consSigma_injective {V : Type*} {G : SimpleGraph V} {u w : V} (h : G.Adj u w) :
    Function.Injective
      (fun p : Σ v : V, G.Walk w v ↦ (⟨p.1, Walk.cons h p.2⟩ : Σ v : V, G.Walk u v)) := by
  rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ hEq
  rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hEq⟩
  rcases Walk.cons.inj (eq_of_heq hEq) with ⟨_, hEq⟩
  exact Sigma.ext rfl hEq

/-- Prepending a fixed initial step $h : G.\mathrm{Adj}\;u\;w$ as an injective embedding from
endpoint-bundled walks starting at $w$ to endpoint-bundled walks starting at $u$. -/
def Walk.consSigmaEmbedding {V : Type*} {G : SimpleGraph V} {u w : V} (h : G.Adj u w) :
    (Σ v : V, G.Walk w v) ↪ (Σ v : V, G.Walk u v) :=
  ⟨fun p ↦ ⟨p.1, Walk.cons h p.2⟩, Walk.consSigma_injective h⟩

/-- Definitional unfolding of `SimpleGraph.Walk.consSigmaEmbedding`. -/
lemma Walk.consSigmaEmbedding_def {V : Type*} {G : SimpleGraph V} {u w : V} (h : G.Adj u w) :
    Walk.consSigmaEmbedding h =
      ⟨fun p ↦ ⟨p.1, Walk.cons h p.2⟩, Walk.consSigma_injective h⟩ := rfl

/-- Evaluation of `SimpleGraph.Walk.consSigmaEmbedding` on an endpoint-bundled walk. -/
@[simp, grind =]
lemma Walk.consSigmaEmbedding_apply {V : Type*} {G : SimpleGraph V} {u w : V}
    (h : G.Adj u w) (p : Σ v : V, G.Walk w v) :
    Walk.consSigmaEmbedding h p = ⟨p.1, Walk.cons h p.2⟩ := rfl

/-- The finite set of rooted walks of length $n$ starting at $u \in V$ in a locally finite simple
graph $G$, represented as endpoint-bundled pairs $\langle v, p \rangle \in \Sigma v : V,\,
G.\mathrm{Walk}\;u\;v$ with $p.\mathrm{length} = n$. -/
def finsetRootedWalkLength {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] :
    (n : ℕ) → (u : V) → Finset (Σ v : V, G.Walk u v)
  | 0, u => {⟨u, Walk.nil⟩}
  | n + 1, u =>
    Finset.univ.biUnion fun w : G.neighborSet u ↦
      (finsetRootedWalkLength G n w.val).map (Walk.consSigmaEmbedding w.property)

/-- The only rooted walk of length $0$ starting at $u$ is `SimpleGraph.Walk.nil`. -/
@[simp, grind =]
lemma finsetRootedWalkLength_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (u : V) :
    G.finsetRootedWalkLength 0 u = {⟨u, Walk.nil⟩} := rfl

/-- Step-recursion equation for `SimpleGraph.finsetRootedWalkLength` at length $n + 1$. -/
lemma finsetRootedWalkLength_succ {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (n : ℕ) (u : V) :
    G.finsetRootedWalkLength (n + 1) u =
      Finset.univ.biUnion fun w : G.neighborSet u ↦
        (G.finsetRootedWalkLength n w.val).map (Walk.consSigmaEmbedding w.property) := rfl

/-- Definitional pattern-matching unfolding of `SimpleGraph.finsetRootedWalkLength`. -/
lemma finsetRootedWalkLength_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (n : ℕ) (u : V) :
    G.finsetRootedWalkLength n u =
      match n with
      | 0 => {⟨u, Walk.nil⟩}
      | m + 1 =>
        Finset.univ.biUnion fun w : G.neighborSet u ↦
          (G.finsetRootedWalkLength m w.val).map (Walk.consSigmaEmbedding w.property) := by
  cases n <;> rfl

/-- An endpoint-bundled walk starting at $u$ belongs to `G.finsetRootedWalkLength n u` if and only
if its length is $n$. -/
@[simp, grind =]
theorem mem_finsetRootedWalkLength {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {n : ℕ} {u : V} {p : Σ v : V, G.Walk u v} :
    p ∈ G.finsetRootedWalkLength n u ↔ p.2.length = n := by
  induction n generalizing u with
  | zero =>
    rcases p with ⟨v, p⟩
    cases p with
    | nil => simp [finsetRootedWalkLength]
    | cons h q =>
      simp only [finsetRootedWalkLength, Finset.mem_singleton, Walk.length_cons,
        Nat.add_one_ne_zero, iff_false]
      intro hEq
      have hlen := congr_arg (fun x : Σ v : V, G.Walk u v ↦ x.2.length) hEq
      simp at hlen
  | succ n ih =>
    rcases p with ⟨v, p⟩
    cases p with
    | nil =>
      simp only [finsetRootedWalkLength, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, Walk.length_nil, Nat.zero_ne_add_one, iff_false, not_exists, not_and]
      rintro ⟨w, hw⟩ ⟨v', q'⟩ _ hEq
      exact Nat.succ_ne_zero q'.length (congr_arg (fun x : Σ v : V, G.Walk u v ↦ x.2.length) hEq)
    | @cons _ w _ hadj q =>
      simp only [finsetRootedWalkLength, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, Walk.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨⟨w', hw'⟩, ⟨v', q'⟩, hmem, hEq⟩
        rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hEq⟩
        rcases Walk.cons.inj (eq_of_heq hEq) with ⟨rfl, hEq⟩
        rw [heq_eq_eq] at hEq; subst hEq
        exact ih.mp hmem
      · exact fun hlen ↦ ⟨⟨w, hadj⟩, ⟨v, q⟩, ih.mpr hlen, rfl⟩

/-- **Bounded-Degree Rooted Walk Count**: in any locally finite simple graph $G$ whose neighbor
finsets have cardinality at most $\Delta$, the number of walks of length $n$ starting at any vertex
$u \in V$ is at most $\Delta^n$. -/
theorem card_finsetRootedWalkLength_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
    (n : ℕ) (u : V) :
    (G.finsetRootedWalkLength n u).card ≤ Δ ^ n := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [finsetRootedWalkLength_succ]
    calc
      (Finset.univ.biUnion fun w : G.neighborSet u ↦
          (G.finsetRootedWalkLength n w.val).map _).card
        ≤ ∑ w : G.neighborSet u, ((G.finsetRootedWalkLength n w.val).map _).card :=
          Finset.card_biUnion_le
      _ = ∑ w : G.neighborSet u, (G.finsetRootedWalkLength n w.val).card := by simp
      _ ≤ ∑ _w : G.neighborSet u, Δ ^ n := Finset.sum_le_sum fun w _ ↦ ih w.val
      _ = Fintype.card (G.neighborSet u) * Δ ^ n := by simp
      _ = (G.neighborFinset u).card * Δ ^ n := by
          rw [card_neighborSet_eq_degree, card_neighborFinset_eq_degree]
      _ ≤ Δ * Δ ^ n := Nat.mul_le_mul_right (Δ ^ n) (hdeg u)
      _ = Δ ^ (n + 1) := by rw [pow_succ']

/-- In `SimpleGraph.intLatticeGraph`, the number of walks of length $n$ starting at any vertex
$x \in \mathbb{Z}^d$ is at most $(2d)^n$. -/
theorem card_finsetRootedWalkLength_intLatticeGraph_le (d n : ℕ) (x : Fin d → ℤ) :
    ((intLatticeGraph d).finsetRootedWalkLength n x).card ≤ (2 * d) ^ n :=
  card_finsetRootedWalkLength_le (intLatticeGraph d) (fun v ↦ by simp) n x

end SimpleGraph

end RootedWalkCounts
